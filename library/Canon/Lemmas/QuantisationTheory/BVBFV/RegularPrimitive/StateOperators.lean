/-
The homotopy and the projection on states of bounded order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.LeadingPart
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.ProjectionRegular
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.Regularity
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Equivalence

/-!
# The homotopy and the projection on states of bounded order

The homotopy keeps states of bounded order and anticommutes with the Laplacian, and the projection
turns functionals of bounded order symmetric in the letters into such states, killed by the
derivation of the fields.  Divided by the constant of the derivation the homotopy inverts the
leading part of `ħ² Δ + Ω` up to the projection.

## Main definitions

* `QuantisationTheory.BVBFV.RegularPrimitive.masterHomotopy`: the divided homotopy.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.stateHomotopy_mem_boundedOrderStates`
* `QuantisationTheory.BVBFV.RegularPrimitive.stateProjection_mem_boundedOrderStates`
* `QuantisationTheory.BVBFV.RegularPrimitive.hasOrderAtLeast_remainder`: one order is gained.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

section Field

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N}
  (H : ∀ inA : Bool, SideHomotopy oN (bif inA then aPart else aPartᶜ))
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- The projection keeps the indices. -/
theorem map_pointProjection_fst (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    (l.map (pointProjection H)).map Sigma.fst = l.map Sigma.fst := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => by obtain ⟨c | ⟨inA, I, q⟩, α⟩ := x <;> rfl

/-- So it keeps the weight. -/
theorem listWeight_map_pointProjection (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    listWeight (l.map (pointProjection H)) = listWeight l := by
  simp only [listWeight, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => by
    obtain ⟨c | ⟨inA, I, q⟩, α⟩ := x <;> rfl)

/-- The projection keeps the order. -/
theorem hasOrderAtLeast_stateProjection {c : ℤ} (hc : HasOrderAtLeast listWeight c F) :
    HasOrderAtLeast listWeight c (stateProjection H F) := fun l e he =>
  hc _ e (by rwa [listWeight_map_pointProjection])

/-- The projection keeps the degree. -/
theorem hasDegree_stateProjection {d : ℤ} (hd : HasDegree d F) :
    HasDegree d (stateProjection H F) := fun l hl => hd _ (by
  have h := congrArg (fun m => (m.map (compositeSpace n N ι ρ aPart deg).degree).sum)
    (map_pointProjection_fst H l)
  simp only [List.map_map] at h
  simpa [GradedSpace.listDegree, Function.comp_def] using fun hc => hl (by
    simpa [GradedSpace.listDegree, Function.comp_def] using h.symm.trans hc))

/-- The homotopy is additive. -/
theorem stateHomotopy_add (F G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) :
    stateHomotopy H (F + G) = stateHomotopy H F + stateHomotopy H G :=
  funext fun l => slotHomotopy_add _ _ l F G 0 0

/-- The homotopy is linear over the series. -/
theorem stateHomotopy_smul (z : LaurentSeries ℂ)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) :
    stateHomotopy H (z • F) = z • stateHomotopy H F :=
  funext fun l => slotHomotopy_smul _ _ z l F 0 0

/-- The derivation kills the projection. -/
theorem fieldDerivation_stateProjection (hA : IsClopen aPart)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) :
    fieldDerivation (stateProjection H F) = 0 := by
  funext l
  rw [fieldDerivation_eq_derivation_fieldMap hA, Pi.zero_apply]
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [derivation_cons]
    have h : insertion x (stateProjection H F) =
        stateProjection H (insertion (pointProjection H x) F) := rfl
    rw [h, ih (insertion_mem hF _), mul_zero, add_zero]
    exact (isPointHomotopy H hA).projection_field F hF (l.map (pointProjection H)) x

/-- The projection keeps bounded symmetric functionals. -/
theorem stateProjection_mem (hA : IsClopen aPart)
    (hF : F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg) :
    stateProjection H F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg := by
  obtain ⟨⟨hf, c, hc⟩, hlet⟩ := hF
  refine ⟨⟨?_, c, hasOrderAtLeast_stateProjection H hc⟩, fun pre post inA u v a b q α => ?_⟩
  · have h := mixedSum_mem (isPointHomotopy H hA)
      (fun _ U => if U = 0 then 1 else 0) hf 0 0
    simp only [mixedSum_all] at h
    exact h
  · simp only [stateProjection, List.map_append, List.map_cons]
    exact hlet _ _ inA u v a b q ((H inA).projection q α)

/-- Bounded symmetric functionals with regular orders, whose derivation has regular orders, are
states of bounded order. -/
theorem mem_boundedOrderStates_of_regular (hA : IsClopen aPart)
    (hF : F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg)
    (h : ∀ (r : List ((Bool × ι × ρ) × ℝ)) (k : ℕ) (cs : Fin k → WordKind ι) (e : ℤ),
      IsLogSum oN cs (orderCoefficient F r cs e) ∧
        IsLogSum oN cs (orderCoefficient (fieldDerivation F) r cs e)) :
    F ∈ boundedOrderStates ι ρ aPart deg oN := by
  obtain ⟨⟨hf, c, hc⟩, hlet⟩ := hF
  refine ⟨⟨hf, hlet, (isRegularState_iff hA).2 fun r k cs => ?_⟩, c, hc⟩
  set w := (r.length : ℤ) + ∑ a, ((cs a).2.1.length : ℤ) with hw
  refine ⟨(c - w) / 2, fun e => ⟨fun he q β => ⟨?_, ?_⟩, h r k cs e⟩⟩
  · exact hc _ e (by rw [listWeight_variableList r cs q β, ← hw]; omega)
  · refine (coeff_fieldDerivation_congr (G := 0) _ fun m hm => hc m e ?_).trans ?_
    · rw [hm, listWeight_variableList r cs q β, ← hw]
      omega
    · rw [show fieldDerivation (0 : List (compositeSpace n N ι ρ aPart deg).Point →
          LaurentSeries ℂ) = 0 from left_eq_add.1 ((congrArg fieldDerivation (add_zero (0 : List
          (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)).symm).trans
            (fieldDerivation_add 0 0))]
      rfl

/-- **The projection of a bounded symmetric functional is a state.** -/
theorem stateProjection_mem_boundedOrderStates (hn : 1 ≤ n) (hA : IsClopen aPart)
    (hF : F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg) :
    stateProjection H F ∈ boundedOrderStates ι ρ aPart deg oN := by
  refine mem_boundedOrderStates_of_regular hA (stateProjection_mem H hA hF) fun r k cs e =>
    ⟨isLogSum_stateProjection_formal H hn hF.1.1 cs r e, ?_⟩
  rw [fieldDerivation_stateProjection H hA hF.1.1]
  exact isLogSum_zero oN cs

/-- **The homotopy keeps the states of bounded order.** -/
theorem stateHomotopy_mem_boundedOrderStates (hn : 1 ≤ n) (hA : IsClopen aPart)
    (hF : F ∈ boundedOrderStates ι ρ aPart deg oN) :
    stateHomotopy H F ∈ boundedOrderStates ι ρ aPart deg oN := by
  refine mem_boundedOrderStates_of_regular hA
    (stateHomotopy_mem H hA (mem_boundedSymmetric_of_mem_boundedOrderStates hF)) fun r k cs e => ?_
  obtain ⟨e₀, h⟩ := (isRegularState_iff hA).1 hF.1.2.2 r k cs
  have hD : fieldDerivation F ∈
      formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ) := by
    rw [show fieldDerivation F = derivation (fieldMap ι ρ deg hA) F from
      funext fun l => by rw [fieldDerivation_eq_derivation_fieldMap hA]]
    exact derivation_mem _ hF.1.1
  refine ⟨isLogSum_stateHomotopy H hn hF.1.1 r (h e).2.1, ?_⟩
  rw [eq_sub_of_add_eq (fieldDerivation_stateHomotopy H hA hF.1.1)]
  refine cast (congrArg _ (funext₂ fun q β => ?_)) (((h e).2.1.add
    ((isLogSum_stateProjection_formal H hn hF.1.1 cs r e).const_mul (-1))).add
      ((isLogSum_stateHomotopy H hn hD r (h e).2.2).const_mul (-1)))
  simp only [orderCoefficient, Pi.sub_apply, HahnSeries.coeff_sub]
  ring

end Field

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PolarisedManifold n}
  {V : Interaction n P.M ι}
  (W : ResidualSpace P)
  (H : ∀ inA : Bool, SideHomotopy P.boundaryOrientation (bif inA then P.aPart else P.aPartᶜ))
  {F F' G : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}

/-- The homotopy divided by the constant of the derivation in `Ω`. -/
def masterHomotopy
    (F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) :
    List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ :=
  (HahnSeries.single (-1) ((-1) ^ (n + 1) * Complex.I)⁻¹ : LaurentSeries ℂ) • stateHomotopy H F

omit [Fintype ι] [DecidableEq ι] in
/-- The divided homotopy lowers the order by two. -/
theorem hasOrderAtLeast_masterHomotopy {c : ℤ}
    (hF : F ∈ formalFunctionals (compositeSpace n P.N ι W.Res P.aPart W.deg) (LaurentSeries ℂ))
    (hc : HasOrderAtLeast listWeight c F) :
    HasOrderAtLeast listWeight (c - 2) (masterHomotopy W H F) := fun l e he => by
  rw [masterHomotopy, Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_single_mul,
    hasOrderAtLeast_stateHomotopy H hF hc l _ (by omega), mul_zero]

/-- **The homotopy and the projection gain one order.** -/
theorem hasOrderAtLeast_remainder (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V W.gaugeData) (h3 : ∀ t, 3 ≤ V.arity t) {c : ℤ}
    (hF : F ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg)
    (hc : HasOrderAtLeast listWeight c F) (h : IsFormalImage (W.master V) F F')
    (hG : IsFormalImage (W.master V) (masterHomotopy W H F) G) :
    HasOrderAtLeast listWeight (c + 1)
      (F - stateProjection H F - G - masterHomotopy W H F') := by
  have hA := P.isClopen_aPart
  set b : LaurentSeries ℂ := HahnSeries.single (-1) ((-1) ^ (n + 1) * Complex.I)⁻¹ with hb
  have hK : masterHomotopy W H F ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg :=
    Submodule.smul_mem _ _ (stateHomotopy_mem H hA hF)
  have hΔ : NormalisedMaster.laplacian W (stateHomotopy H F) =
      (-1 : LaurentSeries ℂ) • stateHomotopy H (NormalisedMaster.laplacian W F) := by
    rw [laplacian_eq_sum, laplacian_eq_sum,
      ← AddMonoidHom.mk'_apply (stateHomotopy H) (stateHomotopy_add H), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ir _ => ?_
    rw [AddMonoidHom.mk'_apply, stateHomotopy_smul, stateHomotopy_pairInsert H hF.1.1
      (degree_pair W ir), smul_comm]
  have hΔs : ∀ X : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ,
      NormalisedMaster.laplacian W (b • X) = b • NormalisedMaster.laplacian W X := fun X => by
    rw [laplacian_eq_sum, laplacian_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ir _ => ?_
    rw [smul_comm]
    rfl
  have hlead : leadingPart W (masterHomotopy W H F) + masterHomotopy W H (leadingPart W F) =
      F - stateProjection H F := by
    simp only [leadingPart, masterHomotopy, ← hb, stateHomotopy_add, stateHomotopy_smul,
      fieldDerivation_smul]
    funext l
    have hΔ₁ := congrFun (hΔs (stateHomotopy H F)) l
    have hΔ₂ := congrFun hΔ l
    have hD := congrFun (fieldDerivation_stateHomotopy H hA hF.1.1) l
    have hqb : (HahnSeries.single 1 ((-1) ^ (n + 1) * Complex.I) : LaurentSeries ℂ) * b = 1 := by
      rw [hb, HahnSeries.single_mul_single, mul_inv_cancel₀ (by simp)]
      rfl
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hD hΔ₁ hΔ₂ ⊢
    linear_combination hD + (HahnSeries.single 2 1 : LaurentSeries ℂ) * hΔ₁ +
      (HahnSeries.single 2 1 : LaurentSeries ℂ) * b * hΔ₂ + (fieldDerivation (stateHomotopy H F) l +
      stateHomotopy H (fieldDerivation F) l) * hqb
  have hlow : F - stateProjection H F - G - masterHomotopy W H F' =
      (0 - (G - leadingPart W (masterHomotopy W H F))) -
        masterHomotopy W H (F' - leadingPart W F) := by
    have hsub : masterHomotopy W H F' =
        masterHomotopy W H (F' - leadingPart W F) + masterHomotopy W H (leadingPart W F) := by
      rw [masterHomotopy, masterHomotopy, masterHomotopy, ← smul_add, ← stateHomotopy_add,
        sub_add_cancel]
    rw [← hlead, hsub]
    abel
  rw [hlow]
  have h1 := hasOrderAtLeast_master_sub W hn h3 hK.1.1
    (hasOrderAtLeast_masterHomotopy W H hF.1.1 hc) hG
  have hlin : leadingPart W F ∈
      formalFunctionals (compositeSpace n P.N ι W.Res P.aPart W.deg) (LaurentSeries ℂ) := by
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [laplacian_eq_sum]
      exact Submodule.sum_mem _ fun ir _ => Submodule.smul_mem _ _
        (pairInsert_mem_formalFunctionals hF.1.1)
    · rw [show fieldDerivation F = derivation (fieldMap ι W.Res W.deg hA) F from
        funext fun l => by rw [fieldDerivation_eq_derivation_fieldMap hA]]
      exact derivation_mem _ hF.1.1
  have h2 := hasOrderAtLeast_masterHomotopy W H
    (Submodule.sub_mem _ (mem_boundedSymmetric_master W hn hcme hV hhidden h3 hF h).1.1 hlin)
    (hasOrderAtLeast_master_sub W hn h3 hF.1.1 hc h)
  exact ((hasOrderAtLeast_zero.sub (h1.mono (by omega))).sub (h2.mono (by omega)))

end QuantisationTheory.BVBFV.RegularPrimitive

end
