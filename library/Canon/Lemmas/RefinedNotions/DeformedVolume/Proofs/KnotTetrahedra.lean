/-
Glued ideal tetrahedra with the volume of a hyperbolic knot.
-/
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.LoopReversal
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.Representation

/-!
# Ideal tetrahedra of a hyperbolic knot

The octahedra at the crossings of a diagram of a hyperbolic knot are cut into ideal tetrahedra
whose faces the group of the knot glues in pairs, and which have the volume of the complement.

## Main results

* `RefinedNotions.nonempty_dart`: a diagram of a hyperbolic knot has crossings.
* `RefinedNotions.exists_gluedTetrahedra`
-/

noncomputable section

open Diagram Hyperbolic Hyperbolic.CompleteStructure KashaevVolumeConjecture
  KashaevVolumeConjecture.CornerCount KashaevVolumeConjecture.DiagramOctahedra
open scoped MatrixGroups OnePoint Manifold

namespace RefinedNotions

/-- A diagram of a hyperbolic knot has crossings. -/
theorem nonempty_dart {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hP : P.IsDiagramOfSphere o K) (hK : K.IsHyperbolic) : Nonempty P.Dart := by
  by_contra hne
  obtain ⟨L, hL, D, hPD, hD⟩ := hP
  have h0 : P.numCrossings = 0 := by
    by_contra h
    exact hne ⟨(⟨0, Nat.pos_of_ne_zero h⟩, 0)⟩
  have h1 := PlaneDiagram.IsDiagramOf.isotopic_unlink_of_crossings_eq_empty hD
    (D.crossingNumber_eq_zero_iff.1 (hPD.numCrossings_eq.symm.trans h0))
  rw [Knot.unlink_one_eq_unknot] at h1
  obtain ⟨e⟩ := (hL.trans (Knot.Link.isotopic_toSphere_iff.2 h1)).nonempty_homeomorph_complement
  obtain ⟨S, -, hS⟩ := hK
  have hA : Knot.unknot.toSphere.carrier = Sphere3.greatCircle :=
    Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot
  -- the group of the structure is infinite cyclic
  let F : Multiplicative ℤ ≃* S.Γᵐᵒᵖ := (Sphere3.groupEquivOfEq hA _).symm.trans
    ((MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e
      (S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)))).symm.trans
        (S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨_, rfl⟩))
  let z := (F (.ofAdd 1)).unop
  refine hS.ne (S.volume_eq_top_of_central z.1 z.2 (fun h => ?_) fun w hw => ?_)
  · have h2 : F (.ofAdd 1) = 1 := MulOpposite.unop_injective (Subtype.ext h)
    exact absurd (F.map_eq_one_iff.1 h2) (by decide)
  · have h2 := congrArg F (mul_comm (.ofAdd 1) (F.symm (.op ⟨w, hw⟩)))
    rw [map_mul, map_mul, F.apply_symm_apply] at h2
    exact congrArg (fun v => (MulOpposite.unop v).1) h2

/-- **A hyperbolic knot has glued ideal tetrahedra with its volume.** -/
theorem exists_gluedTetrahedra
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : CompleteStructure ↥K.complement} (hΓ : S.IsOriented) (hS : S.volume < ⊤) :
    letI := infinityAction hΓ
    ∃ (ι : Type) (_ : Fintype ι) (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4)
      (x : ι → Fin 4 → OnePoint ℂ) (y : ι → Fin 4 → Fin 4 → Hyperbolic.UpperHalfSpace),
      Function.Involutive pair ∧
      (∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ))) ∧
      (∀ f, ∃ γ : S.Γ,
        (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
        ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
          y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) ∧
      HasMaximalVolume hΓ ε x := by
  let _ := infinityAction hΓ
  obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOfSphere_link K
  obtain ⟨d₀⟩ := nonempty_dart hP ⟨S, hΓ, hS⟩
  obtain ⟨L, hL, hD⟩ := hP
  obtain ⟨e⟩ := hL.nonempty_homeomorph_complement
  obtain ⟨φ, p, hpar, hfix, hmax⟩ := exists_hasMaximalVolume hD e hΓ hS d₀
  obtain ⟨u, hu⟩ := exists_not_isParabolicFixedPoint S
  obtain ⟨-, m, l, g, a, b, -, hcusp, -⟩ := exists_holonomy hD e hΓ hS (d₀.1, true)
  have hpar' : ∀ (δ : S.Γ) d, δ • p d ≠ u := fun δ d h => hu (h ▸
    CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity (moebius_lift_mem hΓ δ) (hpar d))
  obtain ⟨y, hy⟩ := DiagramOctahedra.exists_edgePoints hΓ hcusp hpar (φ := φ.toMonoidHom) (u := u)
    (v := u) hfix fun d d' => ⟨fun h => hpar' 1 d (by rwa [one_smul]), fun h =>
      hpar' (φ.toMonoidHom (Knot.DehnGroup.of P d₀ d'))⁻¹ d (by rw [h, inv_smul_smul])⟩
  exact ⟨P.Dart, inferInstance, sign, facePair, _, y, facePair_involutive, sign_facePair,
    fun F => ⟨_, hy F⟩, hmax u u hu hu⟩

end RefinedNotions
