/-
The charge of a glued field against the centre of the exterior piece.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Reparam
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.ExteriorCharge
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.PieceLinking

/-!
# The charge against the centre

The class with twice the degrees of a field as coordinates is the centre plus twice the class of
the field.  So, when `π` reads loops by linking numbers, the charge of the glued field is
`π m + 2 π (fieldClass m u)`: the exponents of the polynomial of the parallels up to a
translation.  For the piece of a link in the 3-sphere the reading holds for the `π` which is the
unit vectors on the meridians.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_hasCharge_centre`: the charge.
* `SeibergWitten.TorsionSide.linkPiece_hom_reading`: the reading of the piece of a surgery.
-/

open scoped Manifold ContDiff
open Set Manifold Module Knot SingularHomology AlgebraicTopology
open Metric (sphere)

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (differential toSphereThree unitPoint)
open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- **The charge against a centre.**  Below every large height a field of the result of the
surgery is the given one and has the charge `π m + 2 π (fieldClass m u)`. -/
theorem TorusManifold.Data.exists_hasCharge_centre [ConnectedSpace M] {E : TorusManifold}
    [Nonempty E.carrier] {n : ℕ} {b : Basis (Fin n) ℤ E.H} (d : E.Data b) {Φ : E.carrier → M}
    (hp : IsExteriorPiece L o σ d.frame Φ) (g : L.IsSurgeryGluing o τ ψ σ)
    (ε : Fin E.numEnds ≃ Fin L.numComponents) {r : Fin E.numEnds → ℝ} (hr : ∀ i, 0 < r i)
    (A : Fin E.numEnds → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hend : ∀ i (v : Fin 3 → ℝ), 0 < v 2 → Φ (E.endCollar i v) = σ (ε i)
      ((A i (v 0, v 1)).1, (r i * Real.exp (-v 2)) • unitPoint (A i (v 0, v 1)).2))
    (π : E.H →+ Fin L.numComponents → ℤ)
    (hπ : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 3))
      (h : ∀ i, Canon.AreDisjointLoops δ (L.curve i))
      (γ : C(stdSimplex ℝ (Fin 2), E.carrier)),
      (∀ s, Φ (γ s) = ψ (toSphereThree (δ (s.1 1)))) → ∀ i,
        π (E.classMap (cycleClass ℤ (singularChainComplexB ℤ E.carrier) 1
          (singularChainComplexB.ofSimplex ℤ 1 γ))) i = Canon.linkingNumber (h i))
    {m : E.H} (hm : E.IsCentre m) {u : E.Field} (hu : IsEndField d.isFrame d.endField u) :
    ∃ R₀, ∀ R, R₀ ≤ R → ∃ G : Canon.NonsingularVectorField 3 M,
      (∀ x, d.exhaustion x ≤ R →
        (G (Φ x) : EuclideanSpace ℝ (Fin 3)) = differential (𝓡 3) (𝓡 3) Φ x (u x)) ∧
      L.HasCharge o τ ψ σ G (π m + 2 • π (d.fieldClass m u)) := by
  obtain ⟨R₀, hR⟩ := d.toPreData.exists_hasCharge_doubledDegree hp g ε hr A hend π hπ hu
  refine ⟨R₀, fun R hR' => ?_⟩
  obtain ⟨G, c, hG, hk, hc⟩ := hR R hR'
  have e : c = m + 2 • d.fieldClass m u := b.ext_elem fun j => by
    have h : (b.coord j c : ℝ) = b.coord j (m + 2 • d.fieldClass m u) := by
      rw [hc, map_add, map_nsmul, Int.cast_add, nsmul_eq_mul, Int.cast_mul,
        hm.coord_fieldClass d hu j]
      simp only [TorusManifold.Data.degree, Nat.cast_ofNat]
      ring
    simpa [Basis.coord_apply] using (Int.cast_inj.1 h)
  exact ⟨G, hG, by rwa [e, map_add, map_nsmul] at hk⟩

/-- **The reading of the exterior piece of a surgery.**  Through the gluing map the classes of
the piece of the link in the 3-sphere are read by linking numbers, in any coordinates on the
ends. -/
theorem linkPiece_hom_reading
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) L.numComponents}
    (R : Knot.Tube K)
    (hK : ∀ i t, K i t = toSphereThree (L.curve i ((2 * Real.pi)⁻¹ * t)))
    (hmer : ∀ i, ∃ γ : C(Circle, ↥L.imageᶜ),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) L.image (L.curve i) univ γ ∧
      ∀ z : Circle, toSphereThree (γ z) = R i (0, (z : ℂ)))
    (g : L.IsSurgeryGluing o τ ψ σ) (φ : Fin L.numComponents → TorusDiffeomorph)
    (π : ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ).H →+
      (Fin L.numComponents → ℤ))
    (hπ : ∀ i, π (R.pieceMeridian i) = Pi.single i 1)
    {Φ : ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ).carrier → M}
    (hΦ : ∀ x : K.complement, Φ x = ψ x.1) (δ : ℝ → EuclideanSpace ℝ (Fin 3))
    (h : ∀ i, Canon.AreDisjointLoops δ (L.curve i))
    (γ : C(stdSimplex ℝ (Fin 2),
      ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ).carrier))
    (hγ : ∀ s, Φ (γ s) = ψ (toSphereThree (δ (s.1 1)))) (i : Fin L.numComponents) :
    π (((linkPiece R (Manifold.sphereOrientation 3)).reparam φ).classMap (cycleClass ℤ
        (singularChainComplexB ℤ
          ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ).carrier) 1
        (singularChainComplexB.ofSimplex ℤ 1 γ))) i = Canon.linkingNumber (h i) := by
  refine linkPiece_hom_loop_eq_linkingNumber R hK hmer π hπ δ h γ (fun s => ?_) i
  refine g.exterior_injective (fun hx => ?_) (fun hx => ?_) ((hΦ _).symm.trans (hγ s))
  · obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    refine (K.mem_complement _).1 (γ s : K.complement).2 j (2 * Real.pi * t) ?_
    rw [hK, inv_mul_cancel_left₀ (by positivity), hxy]
    rfl
  · obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    exact (h j).apply_ne (s.1 1) t (Canon.toSphereThree_injective hxy).symm

end SeibergWitten.TorsionSide

end
