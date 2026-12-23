/-
The triangle image in the Fock–Goncharov torus under the change of the sign of the parameter.
-/
import Canon.Lemmas.QuantumTrace.SLn.CornerInstances
import Canon.Lemmas.QuantumTrace.SLn.TorusSign
import Canon.Lemmas.Skein.SLnTriangle.SignImage

/-!
# The triangle image in the torus under the change of the sign of the parameter

For three colours the sign automorphism of the torus of an ideal triangle fixes the entries of
both corner matrices, so it multiplies the image of a web by the sign of the number of its
vertices whenever the evaluations of webs of the half-plane change by these signs.

## Main results

* `SLnTriangle.signTwist_cornerArcs`: the corner entries are fixed.
* `SLnTriangle.signTwist_triangleImage`: the image of a web.
-/

open scoped Manifold ContDiff
open Surface

noncomputable section

namespace SLnTriangle

variable {R : Type*} [CommRing R] {σ : R →+* R} {w : Rˣ} {D : Type*} [TopologicalSpace D]
  {E : Type*} {τ : IdealTriangulation D Unit E}
  {Ψ : Skein.FockGoncharovTorus R w τ 3 →+* Skein.FockGoncharovTorus R w τ 3}

/-- **The sign automorphism fixes the entries of the corner matrices.** -/
theorem signTwist_cornerArcs
    (hside : Function.Injective fun p : Unit × Fin 3 => τ.side p.1 p.2)
    (hΨe : ∀ a, Ψ (Skein.QuantumTorus.e w (τ.nForm 3) a) =
      ((-1 : R) ^ (τ.sideParity a).val) • Skein.QuantumTorus.e w (τ.nForm 3) a)
    (a : Fin 3) (x : Bool) (p q : Fin 3) :
    let z := fun k => Skein.QuantumTorus.e w (τ.nForm 3) (Skein.triangleExponent τ () k)
    Ψ (firstCornerArcs z a x p q) = firstCornerArcs z a x p q ∧
      Ψ (lastCornerArcs z a x p q) = lastCornerArcs z a x p q := by
  intro z
  have h := fun s t => Skein.signTwist_cornerValue τ () hside hΨe a s t
  cases x <;> simp only [firstCornerArcs, lastCornerArcs, z, ← slnCornerValue_eq_topMatrix,
    ← slnReverseCornerValue_eq_bottomMatrix]
  · exact ⟨(h _ _).1, (h _ _).2⟩
  · exact ⟨(h _ _).2, (h _ _).1⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ι : S → EuclideanHalfSpace 2}
  {ε : Skein.StatedSLnSkein 3 Skein.halfPlaneOrientation R (w ^ 3) →ₗ[R] R}

/-- **The image of a web in the torus changes by the sign of its vertices.** -/
theorem signTwist_triangleImage (hw : σ (w : R) = -(w : R))
    (hside : Function.Injective fun p : Unit × Fin 3 => τ.side p.1 p.2)
    (hι : Skein.SLnTriangle.IsBandModel o ι) (hev : Skein.SLnTriangle.IsEvaluation ε)
    (hε : ∀ W, σ (ε (Skein.StatedSLnSkein.mk Skein.halfPlaneOrientation R (w ^ 3) W)) =
      (-1) ^ W.vertices.ncard *
        ε (Skein.StatedSLnSkein.mk Skein.halfPlaneOrientation R (w ^ 3) W))
    (hΨs : ∀ r x, Ψ (r • x) = σ r • Ψ x)
    (hΨe : ∀ a, Ψ (Skein.QuantumTorus.e w (τ.nForm 3) a) =
      ((-1 : R) ^ (τ.sideParity a).val) • Skein.QuantumTorus.e w (τ.nForm 3) a)
    (a b : Fin 3) (W : Skein.FramedWeb (𝓡∂ 2) S 3) :
    let z := fun k => Skein.QuantumTorus.e w (τ.nForm 3) (Skein.triangleExponent τ () k)
    Ψ (hι.triangleImage ε (firstCornerArcs z a) (lastCornerArcs z b) W) =
      (-1 : R) ^ W.vertices.ncard •
        hι.triangleImage ε (firstCornerArcs z a) (lastCornerArcs z b) W := by
  intro z
  have hv : σ ((w ^ 3 : Rˣ) : R) = -((w ^ 3 : Rˣ) : R) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hw, Odd.neg_pow (by decide)]
  exact hι.map_triangleImage hev (by decide) hv hΨs
    (fun x p q => (signTwist_cornerArcs hside hΨe a x p q).1)
    (fun x p q => (signTwist_cornerArcs hside hΨe b x p q).2) hε W

end SLnTriangle

end
