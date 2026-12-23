/-
The ends of the piece of a surgery link and a charged field against a centre.
-/
import Canon.Lemmas.Kirby.BraidExterior.ExteriorPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Reparam
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.DatumExists
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.CentreCharge
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.LinkPieceExterior

/-!
# The ends of the piece of a surgery link

In multiplicative coordinates on its tori the ends of the piece of a surgery link are the tube
ends about the new cores for every datum.  So the result of the surgery has a field whose charge
is that of a centre of the piece up to twice a class.

## Main results

* `SeibergWitten.TorsionSide.exists_isTubeEnds_linkPiece`: the ends.
* `SeibergWitten.TorsionSide.exists_hasCharge_isCentre_linkPiece`: a charged field.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Module AlgebraicTopology Knot

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (differential toSphereThree unitPoint)
open Cylinder

/-- The orientation of the sphere. -/
private abbrev o3 : Manifold.Orientation (𝓡 3) Canon.SphereThree := Manifold.sphereOrientation 3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {L' : Knot.Link (𝓡 3) Canon.SphereThree L.numComponents} {T T₀ : Knot.Tube L'}
  {k : Fin L.numComponents → ℤ}
  (g : L.IsSurgeryGluing o τ ψ σ)
  (hT : ∀ i t z, T i (2 * Real.pi * t, z) = toSphereThree (τ i (t, unitPoint (k i * t) * z)))
  {φ : Fin L.numComponents → TorusDiffeomorph} {p q : Fin L.numComponents → ℤ}
  (hm : Manifold3.IsSurgeryMap o3 T₀ p q (Manifold.Orientation.ofOther o) ψ)
  (hφ : ∀ i x y, φ i (x * y) = φ i x * φ i y)

include g hT hm hφ

/-- **The ends of the piece are tube ends** about the new cores. -/
theorem exists_isTubeEnds_linkPiece {m : ℕ} {b : Basis (Fin m) ℤ ((linkPiece T o3).reparam φ).H}
    (d : ((linkPiece T o3).reparam φ).PreData b) :
    ∃ r₀, IsTubeEnds σ d.isFrame (fun x : ((linkPiece T o3).reparam φ).carrier => ψ x.1)
      d.exhaustion (direction d.isFrame d.endField) r₀ := by
  obtain ⟨A, hA⟩ := exists_endCollar_linkPiece g (Equiv.refl _) hT φ hφ
  exact d.exists_isTubeEnds (isExteriorPiece_linkPiece g (Equiv.refl _) hT φ hm d) g (Equiv.refl _)
    (r := fun _ => 1) (fun _ => one_pos) A fun i v _ => (hA i v).trans (by rw [one_mul]; rfl)

/-- **A charged field against a centre** of the piece. -/
theorem exists_hasCharge_isCentre_linkPiece [ConnectedSpace M] [NeZero L.numComponents]
    [ConnectedSpace ((linkPiece T o3).reparam φ).carrier]
    (π : ((linkPiece T o3).reparam φ).H →+ Fin L.numComponents → ℤ)
    (hπ : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 3))
      (h : ∀ i, Canon.AreDisjointLoops δ (L.curve i))
      (γ : C(stdSimplex ℝ (Fin 2), ((linkPiece T o3).reparam φ).carrier)),
      (∀ s, ψ (γ s).1 = ψ (toSphereThree (δ (s.1 1)))) → ∀ i,
        π (((linkPiece T o3).reparam φ).classMap
          (cycleClass ℤ (singularChainComplexB ℤ ((linkPiece T o3).reparam φ).carrier) 1
            (singularChainComplexB.ofSimplex ℤ 1 γ))) i = Canon.linkingNumber (h i))
    (hmer : ∀ i, π (T.pieceMeridian i) = Pi.single i 1)
    {c : ((linkPiece T o3).reparam φ).H} (hc : ((linkPiece T o3).reparam φ).IsCentre c) :
    ∃ (G : Canon.NonsingularVectorField 3 M) (s : Fin L.numComponents → ℤ),
      L.HasCharge o τ ψ σ G (π c + 2 • s) := by
  classical
  let α : ((linkPiece T o3).reparam φ).H →+ ℤ :=
    (∑ i, Pi.evalAddMonoidHom (fun _ => ℤ) i).comp π
  have hα : ((linkPiece T o3).reparam φ).IsAdmissible α := by
    refine (TorusManifold.isAdmissible_reparam_iff (linkPiece T o3) φ α).2
      (T.isAdmissible_of_pieceMeridian α fun i => ?_)
    show (∑ j, Pi.evalAddMonoidHom (fun _ => ℤ) j : (Fin L.numComponents → ℤ) →+ ℤ)
      (π (T.pieceMeridian i)) ≠ 0
    simp [AddMonoidHom.finsetSum_apply, hmer, Pi.single_apply]
  obtain ⟨d, -⟩ := ((linkPiece T o3).reparam φ).exists_data_intClass
    (Module.finBasis ℤ _) hα
  obtain ⟨A, hA⟩ := exists_endCollar_linkPiece g (Equiv.refl _) hT φ hφ
  obtain ⟨R₀, hR⟩ := d.exists_hasCharge_centre
    (isExteriorPiece_linkPiece g (Equiv.refl _) hT φ hm d.toPreData) g (Equiv.refl _)
    (r := fun _ => 1) (fun _ => one_pos) A
    (fun i v _ => (hA i v).trans (by rw [one_mul]; rfl)) π hπ hc d.isEndField
  obtain ⟨G, -, hG⟩ := hR R₀ le_rfl
  exact ⟨G, _, hG⟩

end SeibergWitten.TorsionSide

end
