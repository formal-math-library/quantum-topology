import Canon.Lemmas.Soergel.Yified.Lefschetz.Algebra
import Canon.Lemmas.Soergel.Yified.Lefschetz.CrossingLift

/-!
# The cone of a crossing change

The tautological operators commute with the lift `Φ` of the crossing change up to the homotopy
`H`, and the cone of `Φ` is homotopy equivalent, compatibly with the operators and the
tridegrees, to two copies of the complex of `M` with the differential
`Soergel.resolutionDifferential` and the operator `Soergel.resolutionClass`.

## Main definitions

* `Soergel.CrossingMaps.coneClass`: the homotopy `H`.

## Main results

* `Soergel.CrossingMaps.commute_cone`, `Soergel.CrossingMaps.exists_resolutionEquiv`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

open BimoduleComplex TwistedAction

namespace CrossingMaps

variable {k : Type} [CommRing k] {n : ℕ} (i : Fin (n - 1)) (M : BimoduleComplex k n)

section Cone

variable {M} {τ : Equiv.Perm (Fin n)} (T : TwistedAction M τ) {ι : Type} (lab : Fin n → ι)

theorem lift_identities :
    liftHom ι (raiseHom i M) ∘ₗ liftHom ι (backHom i M) = 0 ∧
    liftHom ι (backHom i M) ∘ₗ liftHom ι (raiseHom i M) = 0 ∧
    liftHom ι (negContractHom i M) ∘ₗ liftHom ι (changeHom i M) = 0 ∧
    liftHom ι (negContractHom i M) ∘ₗ liftHom ι (raiseHom i M) = liftHom ι (posContractHom i M) ∧
    liftHom ι (mulContractHom i M) ∘ₗ liftHom ι (raiseHom i M) = 0 ∧
    liftHom ι (posContractHom i M) ∘ₗ liftHom ι (backHom i M) = 0 := by
  simp only [liftHom_comp]
  simp only [liftHom, ← LinearMap.lTensor_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine congrArg (LinearMap.lTensor _) ?_
  · exact (congrArg _ (Subtype.ext (raiseMap_comp_backMap i M))).trans (map_zero _)
  · exact (congrArg _ (Subtype.ext (backMap_comp_raiseMap i M))).trans (map_zero _)
  · exact (congrArg _ (Subtype.ext (negContract_comp_changeMap i M))).trans (map_zero _)
  · exact congrArg _ (Subtype.ext (negContract_comp_raiseMap i M))
  · exact (congrArg _ (Subtype.ext (mulContract_comp_raiseMap i M))).trans (map_zero _)
  · exact (congrArg _ (Subtype.ext (posContract_comp_backMap i M))).trans (map_zero _)

theorem lift_inclusion_identities :
    liftHom ι (posContractHom i M) ∘ₗ liftHom ι (posInclusionHom i M) = LinearMap.id ∧
    liftHom ι (posContractHom i M) ∘ₗ liftHom ι (unitInclusionHom i M) = 0 ∧
    liftHom ι (negContractHom i M) ∘ₗ liftHom ι (negInclusionHom i M) = LinearMap.id ∧
    liftHom ι (mulContractHom i M) ∘ₗ liftHom ι (negInclusionHom i M) = 0 ∧
    liftHom ι (changeHom i M) ∘ₗ liftHom ι (posInclusionHom i M) = 0 ∧
    liftHom ι (raiseHom i M) ∘ₗ liftHom ι (posInclusionHom i M) =
      liftHom ι (negInclusionHom i M) ∧
    liftHom ι (raiseHom i M) ∘ₗ liftHom ι (unitInclusionHom i M) = 0 := by
  simp only [liftHom_comp]
  simp only [liftHom, ← LinearMap.lTensor_zero, ← LinearMap.lTensor_id]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine congrArg (LinearMap.lTensor _) ?_
  · exact (congrArg _ (Subtype.ext (posContract_comp_posInclusion i M))).trans
      (hochschildHom_id _)
  · exact (congrArg _ (Subtype.ext (posContract_comp_unitInclusion i M))).trans (map_zero _)
  · exact (congrArg _ (Subtype.ext (negContract_comp_negInclusion i M))).trans
      (hochschildHom_id _)
  · exact (congrArg _ (Subtype.ext (mulContract_comp_negInclusion i M))).trans (map_zero _)
  · exact (congrArg _ (Subtype.ext (changeMap_comp_posInclusion i M))).trans (map_zero _)
  · exact congrArg _ (Subtype.ext (raiseMap_comp_posInclusion i M))
  · exact (congrArg _ (Subtype.ext (raiseMap_comp_unitInclusion i M))).trans (map_zero _)

theorem lift_decompositions :
    liftHom ι (posInclusionHom i M) ∘ₗ liftHom ι (posContractHom i M) +
        liftHom ι (backHom i M) ∘ₗ liftHom ι (changeHom i M) = LinearMap.id ∧
    liftHom ι (negInclusionHom i M) ∘ₗ liftHom ι (negContractHom i M) +
        liftHom ι (changeHom i M) ∘ₗ liftHom ι (backHom i M) = LinearMap.id ∧
    liftHom ι (mulContractHom i M) ∘ₗ (liftHom ι (changeHom i M) ∘ₗ
        liftHom ι (unitInclusionHom i M)) = stepX i := by
  simp only [liftHom_comp]
  simp only [liftHom, ← LinearMap.lTensor_add, ← LinearMap.lTensor_id, ← map_add]
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg (LinearMap.lTensor _) ?_
  · exact (congrArg _ (Subtype.ext (posInclusion_add_backMap i M))).trans (hochschildHom_id _)
  · exact (congrArg _ (Subtype.ext (negInclusion_add_changeMap i M))).trans (hochschildHom_id _)
  · simp only [hochschildX, ← hochschildHom_eq_hochschildEnd, ← map_sub]
    exact congrArg _ (Subtype.ext (mulContract_comp_changeMap_comp_unitInclusion i M))

theorem coneMap_comp_back :
    coneMap i (M := M) lab ∘ₗ liftHom ι (backHom i M) =
      liftHom ι (changeHom i M) ∘ₗ liftHom ι (backHom i M) := by
  rw [coneMap, LinearMap.add_comp, LinearMap.comp_assoc, (lift_identities i (M := M)).1,
    LinearMap.comp_zero, add_zero]

theorem coneMap_comp_posInclusion :
    coneMap i (M := M) lab ∘ₗ liftHom ι (posInclusionHom i M) =
      stepY i lab _ ∘ₗ liftHom ι (negInclusionHom i M) := by
  rw [coneMap, LinearMap.add_comp, LinearMap.comp_assoc,
    (lift_inclusion_identities i (M := M)).2.2.2.2.1,
    (lift_inclusion_identities i (M := M)).2.2.2.2.2.1, zero_add]

theorem coneMap_comp_unitInclusion :
    coneMap i (M := M) lab ∘ₗ liftHom ι (unitInclusionHom i M) =
      liftHom ι (changeHom i M) ∘ₗ liftHom ι (unitInclusionHom i M) := by
  rw [coneMap, LinearMap.add_comp, LinearMap.comp_assoc,
    (lift_inclusion_identities i (M := M)).2.2.2.2.2.2, LinearMap.comp_zero, add_zero]

/-- The differential of the cone of `Φ`. -/
abbrev coneD : Module.End k
    ((MvPolynomial ι k ⊗[k] ((positiveEH k n i).tensor M).HochschildTotal Finset.univ) ×
      (MvPolynomial ι k ⊗[k] ((negativeEH k n i).tensor M).HochschildTotal Finset.univ)) :=
  coneEnd ((posAction i T).labelledD lab) (coneMap i lab) (-((negAction i T).labelledD lab))

/-- The projection `(v, w) ↦ (qR w, pR v - pB w)`. -/
abbrev coneProj :
    (MvPolynomial ι k ⊗[k] ((positiveEH k n i).tensor M).HochschildTotal Finset.univ) ×
      (MvPolynomial ι k ⊗[k] ((negativeEH k n i).tensor M).HochschildTotal Finset.univ) →ₗ[k]
    (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ) ×
      (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ) :=
  LinearMap.prod (liftHom ι (negContractHom i M) ∘ₗ LinearMap.snd k _ _)
    (liftHom ι (posContractHom i M) ∘ₗ LinearMap.fst k _ _ -
      liftHom ι (mulContractHom i M) ∘ₗ LinearMap.snd k _ _)

/-- The inclusion `(a, b) ↦ (iU a + iP b, iN a)`. -/
abbrev coneIncl :
    (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ) ×
      (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ) →ₗ[k]
    (MvPolynomial ι k ⊗[k] ((positiveEH k n i).tensor M).HochschildTotal Finset.univ) ×
      (MvPolynomial ι k ⊗[k] ((negativeEH k n i).tensor M).HochschildTotal Finset.univ) :=
  LinearMap.prod
    (liftHom ι (unitInclusionHom i M) ∘ₗ LinearMap.fst k _ _ +
      liftHom ι (posInclusionHom i M) ∘ₗ LinearMap.snd k _ _)
    (liftHom ι (negInclusionHom i M) ∘ₗ LinearMap.fst k _ _)

/-- The homotopy `(v, w) ↦ (-hs w, 0)`. -/
abbrev coneHtpy : Module.End k
    ((MvPolynomial ι k ⊗[k] ((positiveEH k n i).tensor M).HochschildTotal Finset.univ) ×
      (MvPolynomial ι k ⊗[k] ((negativeEH k n i).tensor M).HochschildTotal Finset.univ)) :=
  LinearMap.prod (-(liftHom ι (backHom i M) ∘ₗ LinearMap.snd k _ _)) 0

theorem coneProj_coneD :
    resolutionDifferential (hochschildX M Finset.univ) (T.hochschildXi Finset.univ) (lo n i)
        (hi n i) lab (M.hochschildDifferential Finset.univ) ∘ₗ coneProj i (M := M) =
      coneProj i (M := M) ∘ₗ coneD i T lab := by
  obtain ⟨-, -, hc, hr, hm, -⟩ := lift_identities i (M := M) (ι := ι)
  refine LinearMap.ext fun z => Prod.ext ?_ ?_
  · have h1 := LinearMap.congr_fun (liftHom_negContract_comp_d i T lab) z.2
    have h2 := LinearMap.congr_fun hc z.1
    have h3 := LinearMap.congr_fun hr z.1
    have h4 := LinearMap.congr_fun (stepY_comp_liftHom i lab (negContractHom i M))
      (liftHom ι (raiseHom i M) z.1)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply] at h1 h2 h3 h4
    rw [h3] at h4
    simp only [resolutionDifferential, coneD, coneProj, coneEnd_apply, coneMap,
      LinearMap.comp_apply, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.neg_apply,
      map_add, map_sub, map_neg, h1, h2, ← h4]
    abel
  · have h1 := LinearMap.congr_fun (liftHom_posContract_comp_d i T lab) z.1
    have h2 := LinearMap.congr_fun (liftHom_mulContract_comp_d i T lab) z.2
    have h3 := LinearMap.congr_fun hm z.1
    have h4 := LinearMap.congr_fun (stepY_comp_liftHom i lab (mulContractHom i M))
      (liftHom ι (raiseHom i M) z.1)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      LinearMap.add_apply] at h1 h2 h3 h4
    rw [h3, map_zero, map_zero] at h4
    simp only [resolutionDifferential, coneD, coneProj, coneEnd_apply, coneMap,
      LinearMap.comp_apply, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.neg_apply,
      map_add, map_sub, map_neg, h1, h2, ← h4]
    abel

theorem coneD_coneIncl :
    coneD i T lab ∘ₗ coneIncl i (M := M) =
      coneIncl i (M := M) ∘ₗ resolutionDifferential (hochschildX M Finset.univ)
        (T.hochschildXi Finset.univ) (lo n i) (hi n i) lab
        (M.hochschildDifferential Finset.univ) := by
  refine LinearMap.ext fun z => Prod.ext ?_ ?_
  · have h1 := LinearMap.congr_fun (d_comp_unitInclusion_lift i T lab) z.1
    have h2 := LinearMap.congr_fun (d_comp_posInclusion_lift i T lab) z.2
    have h3 := LinearMap.congr_fun (stepY_comp_liftHom i lab (unitInclusionHom i M)) z.2
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at h1 h2 h3
    simp only [resolutionDifferential, coneD, coneIncl, coneEnd_apply,
      LinearMap.comp_apply, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      map_add, map_sub, h1, h2, h3]
    abel
  · have h1 := LinearMap.congr_fun (coneMap_comp_unitInclusion i (M := M) lab) z.1
    have h2 := LinearMap.congr_fun (coneMap_comp_posInclusion i (M := M) lab) z.2
    have h3 := LinearMap.congr_fun (d_comp_negInclusion_lift i T lab) z.1
    have h4 := LinearMap.congr_fun (stepY_comp_liftHom i lab (negInclusionHom i M)) z.2
    simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h1 h2 h3 h4
    simp only [resolutionDifferential, coneD, coneIncl, coneEnd_apply,
      LinearMap.comp_apply, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.neg_apply,
      map_add, map_sub, h1, h2, h3, h4]
    abel

theorem coneProj_coneIncl :
    coneProj i (M := M) (ι := ι) ∘ₗ coneIncl i (M := M) = LinearMap.id := by
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ := lift_inclusion_identities i (M := M) (ι := ι)
  refine LinearMap.ext fun z => Prod.ext ?_ ?_
  · exact LinearMap.congr_fun h3 z.1
  · have e1 := LinearMap.congr_fun h1 z.2
    have e2 := LinearMap.congr_fun h2 z.1
    have e4 := LinearMap.congr_fun h4 z.1
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at e1 e2 e4
    simp only [coneProj, coneIncl, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      map_add, e1, e2, e4, LinearMap.id_apply, zero_add, sub_zero]

theorem coneIncl_coneProj :
    coneIncl i (M := M) ∘ₗ coneProj i (M := M) - LinearMap.id =
      coneD i T lab ∘ₗ coneHtpy i (M := M) + coneHtpy i (M := M) ∘ₗ coneD i T lab := by
  refine LinearMap.ext fun z => Prod.ext ?_ ?_
  · have h1 := LinearMap.congr_fun (d_comp_back_lift i T lab) z.2
    have h2 := LinearMap.congr_fun (lift_decompositions i (M := M) (ι := ι)).1 z.1
    have h3 := LinearMap.congr_fun (lift_identities i (M := M) (ι := ι)).2.1 z.1
    have h4 := LinearMap.congr_fun (stepY_comp_liftHom i lab (backHom i M))
      (liftHom ι (raiseHom i M) z.1)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearMap.zero_apply] at h1 h2 h3 h4
    rw [h3, map_zero] at h4
    simp only [coneD, coneIncl, coneProj, coneHtpy, coneEnd_apply, coneMap, LinearMap.comp_apply,
      LinearMap.prod_apply, Function.prod, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.neg_apply, LinearMap.id_apply,
      Prod.fst_add, Prod.fst_sub, map_add, map_sub, map_neg, h1, ← h4]
    nth_rewrite 2 [← h2]
    abel
  · have h1 := LinearMap.congr_fun (coneMap_comp_back i (M := M) lab) z.2
    have h2 := LinearMap.congr_fun (lift_decompositions i (M := M) (ι := ι)).2.1 z.2
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at h1 h2
    simp only [coneD, coneIncl, coneProj, coneHtpy, coneEnd_apply, LinearMap.comp_apply,
      LinearMap.prod_apply, Function.prod, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.neg_apply, LinearMap.id_apply,
      LinearMap.zero_apply, Prod.snd_add, Prod.snd_sub, map_zero, add_zero, map_neg, h1]
    nth_rewrite 2 [← h2]
    abel

variable [Fintype ι] (G : ι → Fin n → k) (A : Fin n → Fin n → k)

/-- The homotopy `H = iN L pR` between the tautological operators along `Φ`. -/
def coneClass :
    MvPolynomial ι k ⊗[k] ((positiveEH k n i).tensor M).HochschildTotal Finset.univ →ₗ[k]
      MvPolynomial ι k ⊗[k] ((negativeEH k n i).tensor M).HochschildTotal Finset.univ :=
  liftHom ι (negInclusionHom i M) ∘ₗ scalarEnd ι (crossPart i T A) ∘ₗ
    liftHom ι (posContractHom i M)

/-- The operator of the cone of `Φ`. -/
abbrev coneF : Module.End k
    ((MvPolynomial ι k ⊗[k] ((positiveEH k n i).tensor M).HochschildTotal Finset.univ) ×
      (MvPolynomial ι k ⊗[k] ((negativeEH k n i).tensor M).HochschildTotal Finset.univ)) :=
  coneEnd ((posAction i T).labelledClass G A) (coneClass i T A)
    ((negAction i T).labelledClass G A)

theorem coneProj_coneF :
    resolutionClass (hochschildX M Finset.univ) (T.hochschildXi Finset.univ) (lo n i) (hi n i)
        (T.hochschildU Finset.univ 2) G A ∘ₗ coneProj i (M := M) =
      coneProj i (M := M) ∘ₗ coneF i T G A := by
  obtain ⟨-, -, e3, e4, -, -, -⟩ := lift_inclusion_identities i (M := M) (ι := ι)
  refine LinearMap.ext fun z => Prod.ext ?_ ?_
  · have h1 := LinearMap.congr_fun (liftHom_negContract_comp_class i T G A) z.2
    have h3 := LinearMap.congr_fun e3
      (scalarEnd ι (crossPart i T A) (liftHom ι (posContractHom i M) z.1))
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h1 h3
    simp only [resolutionClass, coneF, coneProj, coneClass, coneEnd_apply, LinearMap.comp_apply,
      LinearMap.prod_apply, Function.prod, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_add, map_sub, h1, h3]
    abel
  · have h1 := LinearMap.congr_fun (liftHom_posContract_comp_class i T G A) z.1
    have h2 := LinearMap.congr_fun (liftHom_mulContract_comp_class i T G A) z.2
    have h4 := LinearMap.congr_fun e4
      (scalarEnd ι (crossPart i T A) (liftHom ι (posContractHom i M) z.1))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2 h4
    simp only [resolutionClass, coneF, coneProj, coneClass, coneEnd_apply, LinearMap.comp_apply,
      LinearMap.prod_apply, Function.prod, LinearMap.sub_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_add, map_sub, h1, h2, h4]
    abel

omit [Fintype ι] in
theorem step_crossPart [DecidableEq ι]
    (hA : IsClassDatum (τ * Braid.BraidGroup.adjSwap n i) lab G A) :
    swapD i T lab * scalarEnd ι (crossPart i T A) + scalarEnd ι (crossPart i T A) * swapD i T lab =
      scalarEnd ι (Fintype.linearCombination k (hochschildX M Finset.univ) (G (lab (lo n i))) -
        Fintype.linearCombination k (hochschildX M Finset.univ) (G (lab (hi n i)))) := by
  have hT := T.isTwistedAction_hochschild Finset.univ (r := lo n i) (Finset.erase_subset _ _)
  set η := T.hochschildXi Finset.univ
  set x := hochschildX M Finset.univ
  set s := Equiv.swap (lo n i) (hi n i)
  have hη : ∀ j, η j * crossPart i T A + crossPart i T A * η j = 0 := fun j => by
    simp only [crossPart, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_add_distrib, ← smul_add]
    exact Finset.sum_eq_zero fun b _ => by rw [hT.ξ_ξ j, neg_add_cancel, smul_zero]
  have hd : M.hochschildDifferential Finset.univ * crossPart i T A +
      crossPart i T A * M.hochschildDifferential Finset.univ =
        ∑ j, crossCoeff (lo n i) (hi n i) A j • (x (s j) - x (τ (s j))) := by
    simp only [crossPart, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_add_distrib, ← smul_add]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (hT.d_ξ (s b))
  have hL : ∀ j, Fintype.linearCombination k x (G (lab j)) = x j + x (τ (s j)) +
      ∑ a, (A a j - A j a) • (x a - x (τ (s a))) := fun j => by
    rw [← hA j]
    simp only [map_add, map_sum, map_smul, linearCombination_stepForm,
      Fintype.linearCombination_apply_single, one_smul]
    rfl
  have key : ∑ j, crossCoeff (lo n i) (hi n i) A j • (x (s j) - x (τ (s j))) =
      Fintype.linearCombination k x (G (lab (lo n i))) -
        Fintype.linearCombination k x (G (lab (hi n i))) := by
    have h0 : ∑ j, ((A (hi n i) j - A j (hi n i)) - (A (lo n i) j - A j (lo n i))) •
        (x (s j) - x j) = 0 := by
      rw [Finset.sum_eq_add (lo n i) (hi n i) (Crossing.lo_ne_hi n i) (fun c _ hc => by
        simp [s, Equiv.swap_apply_of_ne_of_ne hc.1 hc.2]) (by simp) (by simp)]
      simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right, sub_self, zero_sub, sub_zero,
        neg_sub, smul_sub]
      abel
    rw [hL, hL, ← sub_eq_zero, ← h0]
    simp only [crossCoeff, s, smul_sub, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Equiv.swap_apply_left, Equiv.swap_apply_right]
    abel
  have hy : ∀ j, coeffMulX _ (lab (s j)) * scalarEnd ι (η j) * scalarEnd ι (crossPart i T A) +
      scalarEnd ι (crossPart i T A) * (coeffMulX _ (lab (s j)) * scalarEnd ι (η j)) = 0 :=
      fun j => by
    rw [← mul_assoc (scalarEnd ι (crossPart i T A)), coeffMulX,
      ← (commute_coeffEnd_scalarEnd _ (crossPart i T A)).eq, mul_assoc, mul_assoc, ← mul_add,
      ← map_mul, ← map_mul, ← map_add, hη, map_zero, mul_zero]
  have hs := Finset.sum_eq_zero fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hy j
  rw [← key, ← hd, map_add, map_mul, map_mul, swapD, labelledD, extensionDifferential, add_mul,
    mul_add, add_add_add_comm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (congrArg _ hs).trans (add_zero _)

/-- The operator commutes with the differential of the cone. -/
theorem commute_cone [DecidableEq ι]
    (hA : IsClassDatum (τ * Braid.BraidGroup.adjSwap n i) lab G A) :
    Commute (coneD i T lab) (coneF i T G A) := by
  have hP := (posAction i T).commute_labelledD_labelledClass (lab := lab) hA
  have hQ := (negAction i T).commute_labelledD_labelledClass (lab := lab) hA
  rw [commute_iff_eq, coneEnd_mul, coneEnd_mul, hP.eq]
  refine congrArg₂ (fun b c => coneEnd _ b c) ?_ hQ.neg_left.eq
  suffices hZ : coneMap i (M := M) lab ∘ₗ (posAction i T).labelledClass G A -
      (negAction i T).labelledClass G A ∘ₗ coneMap i (M := M) lab =
        (negAction i T).labelledD lab ∘ₗ coneClass i T A +
          coneClass i T A ∘ₗ (posAction i T).labelledD lab by
    rw [sub_eq_iff_eq_add] at hZ
    rw [hZ, LinearMap.neg_comp]
    abel
  refine LinearMap.ext fun z => ?_
  obtain ⟨-, -, -, -, -, hpb⟩ := lift_identities i (M := M) (ι := ι)
  obtain ⟨e1, e2, e3, e4, -, -, -⟩ := lift_inclusion_identities i (M := M) (ι := ι)
  have hz := LinearMap.congr_fun (lift_decompositions i (M := M) (ι := ι)).1 z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hz
  set a := liftHom ι (posContractHom i M) z
  set w := liftHom ι (changeHom i M) z
  rw [← hz]
  simp only [map_add]
  congr 1
  · -- the component in `R(1) ⊗ M`
    have f1 := LinearMap.congr_fun (class_comp_posInclusion i T G A) a
    have f2 := LinearMap.congr_fun (coneMap_comp_posInclusion i (M := M) lab)
      (swapClass i T G A a)
    have f3 := LinearMap.congr_fun (coneMap_comp_unitInclusion i (M := M) lab)
      (scalarEnd ι (crossPart i T A) a)
    have f4 := LinearMap.congr_fun (coneMap_comp_posInclusion i (M := M) lab) a
    have f5 : ∀ t, (negAction i T).labelledClass G A (stepY i lab _ t) =
        stepY i lab _ ((negAction i T).labelledClass G A t) +
          scalarEnd ι (Fintype.linearCombination k
            (hochschildX ((negativeEH k n i).tensor M) Finset.univ)
            (G (lab (lo n i)) - G (lab (hi n i)))) t := fun t => by
      have u1 := LinearMap.congr_fun (classOperator_mul_coeffMulX
        (hochschildX ((negativeEH k n i).tensor M) Finset.univ)
        ((negAction i T).hochschildXi Finset.univ) ((negAction i T).hochschildU Finset.univ 2)
        G A (lab (lo n i))) t
      have u2 := LinearMap.congr_fun (classOperator_mul_coeffMulX
        (hochschildX ((negativeEH k n i).tensor M) Finset.univ)
        ((negAction i T).hochschildXi Finset.univ) ((negAction i T).hochschildU Finset.univ 2)
        G A (lab (hi n i))) t
      simp only [Module.End.mul_apply, LinearMap.add_apply] at u1 u2
      simp only [stepY, LinearMap.sub_apply, map_sub, u1, u2]
      abel
    have f6 := LinearMap.congr_fun (class_comp_negInclusion i T G A) a
    have f7 := LinearMap.congr_fun (d_comp_negInclusion_lift i T lab)
      (scalarEnd ι (crossPart i T A) a)
    have f8 := LinearMap.congr_fun (liftHom_posContract_comp_d i T lab)
      (liftHom ι (posInclusionHom i M) a)
    have f9 := LinearMap.congr_fun e1 a
    have f10 := LinearMap.congr_fun
      (lift_inclusion_identities i (M := M) (ι := ι)).2.2.2.2.1 a
    have f11 := LinearMap.congr_fun (step_crossPart i T lab G A hA) a
    have f12 : ∀ v, scalarEnd ι (Fintype.linearCombination k
            (hochschildX ((negativeEH k n i).tensor M) Finset.univ)
            (G (lab (lo n i)) - G (lab (hi n i)))) (liftHom ι (negInclusionHom i M) v) =
        liftHom ι (negInclusionHom i M) (scalarEnd ι
          (Fintype.linearCombination k (hochschildX M Finset.univ) (G (lab (lo n i))) -
            Fintype.linearCombination k (hochschildX M Finset.univ) (G (lab (hi n i)))) v) := by
      intro v
      rw [← map_sub]
      exact LinearMap.congr_fun (scalarEnd_linearCombination_comp_liftHom ι _ _) v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Module.End.mul_apply, LinearMap.id_apply, LinearMap.zero_apply]
      at f1 f2 f3 f4 f6 f7 f8 f9 f10 f11
    rw [f10, map_zero, zero_sub, f9] at f8
    simp only [stepY, LinearMap.sub_apply] at f5
    simp only [coneClass, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      map_add, map_neg, f1, f2, f3, f4, f5, f6, f7, f8, f9, f12, ← f11]
    abel
  · -- the component in `B ⊗ M`
    have g1 := LinearMap.congr_fun (class_comp_back i T G A) w
    have g2 := LinearMap.congr_fun (coneMap_comp_back i (M := M) lab)
      ((negAction i T).labelledClass G A w)
    have g3 := LinearMap.congr_fun (coneMap_comp_back i (M := M) lab) w
    have g4 : ∀ t, liftHom ι (changeHom i M) (liftHom ι (backHom i M) t) =
        t - liftHom ι (negInclusionHom i M) (liftHom ι (negContractHom i M) t) := fun t =>
      eq_sub_of_add_eq' (LinearMap.congr_fun (lift_decompositions i (M := M) (ι := ι)).2.1 t)
    have g5 := LinearMap.congr_fun (liftHom_negContract_comp_class i T G A) w
    have g6 := LinearMap.congr_fun (class_comp_negInclusion i T G A)
      (liftHom ι (negContractHom i M) w)
    have g7 := LinearMap.congr_fun hpb w
    have g8 := LinearMap.congr_fun (liftHom_posContract_comp_d i T lab)
      (liftHom ι (backHom i M) w)
    have g9 := LinearMap.congr_fun e4 (liftHom ι (negContractHom i M) w)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.zero_apply] at g1 g2 g3 g5 g6 g7 g8 g9
    rw [g7, map_zero, sub_zero, g4, map_sub, g9, sub_zero] at g8
    simp only [coneClass, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      map_sub, map_zero, g1, g2, g3, g4, g5, g6, g7, g8]
    abel

/-- The pieces of the cone: those of the source lowered by one and those of the target. -/
abbrev conePiece (a j b : ℤ) : Submodule k
    ((MvPolynomial ι k ⊗[k] ((positiveEH k n i).tensor M).HochschildTotal Finset.univ) ×
      (MvPolynomial ι k ⊗[k] ((negativeEH k n i).tensor M).HochschildTotal Finset.univ)) :=
  (extensionPiece (fun a b => ((positiveEH k n i).tensor M).hochschildPiece Finset.univ a j b)
      a (b + 1)).prod
    (extensionPiece (fun a b => ((negativeEH k n i).tensor M).hochschildPiece Finset.univ a j b)
      a b)

omit [Fintype ι] in
theorem coneProj_mem {a j b : ℤ} {z} (hz : z ∈ conePiece i (M := M) (ι := ι) a j b) :
    coneProj i z ∈ resolutionPiece (fun a j b => M.hochschildPiece Finset.univ a j b) a j b := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, sub_mem ?_ ?_⟩
  · have := liftHom_mem_extensionPiece ι (isBimodHom_negContract i M) h2
    rwa [← sub_eq_add_neg] at this
  · have := liftHom_mem_extensionPiece ι (isBimodHom_posContract i M) h1
    rwa [show b + 1 + -1 = b by ring] at this
  · have := liftHom_mem_extensionPiece ι (isBimodHom_mulContract i M) h2
    rwa [add_zero] at this

omit [Fintype ι] in
theorem coneIncl_mem {a j b : ℤ} {z}
    (hz : z ∈ resolutionPiece (ι := ι) (fun a j b => M.hochschildPiece Finset.univ a j b) a j b) :
    coneIncl i z ∈ conePiece i (M := M) a j b := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨add_mem ?_ ?_, ?_⟩
  · have := liftHom_mem_extensionPiece ι (isBimodHom_unitInclusion i M) h1
    rwa [sub_add_cancel, add_zero] at this
  · have := liftHom_mem_extensionPiece ι (isBimodHom_posInclusion i M) h2
    rwa [show a + 1 + -1 = a by ring] at this
  · have := liftHom_mem_extensionPiece ι (isBimodHom_negInclusion i M) h1
    rwa [sub_add_cancel, show b + 1 + -1 = b by ring] at this

/-- The homology of the cone is that of the resolution, with its operator and its tridegrees. -/
theorem exists_resolutionEquiv [DecidableEq ι]
    (hA : IsClassDatum (τ * Braid.BraidGroup.adjSwap n i) lab G A)
    (hc : Commute
      (resolutionDifferential (hochschildX M Finset.univ) (T.hochschildXi Finset.univ) (lo n i)
        (hi n i) lab (M.hochschildDifferential Finset.univ))
      (resolutionClass (hochschildX M Finset.univ) (T.hochschildXi Finset.univ) (lo n i) (hi n i)
        (T.hochschildU Finset.univ 2) G A)) :
    ∃ e : OperatorHomology (coneD i T lab) ≃ₗ[k]
        OperatorHomology (resolutionDifferential (hochschildX M Finset.univ)
          (T.hochschildXi Finset.univ) (lo n i) (hi n i) lab
          (M.hochschildDifferential Finset.univ)),
      e.toLinearMap ∘ₗ OperatorHomology.act _ (commute_cone i T lab G A hA) =
          OperatorHomology.act _ hc ∘ₗ e.toLinearMap ∧
        ∀ a j b : ℤ,
          (OperatorHomology.piece (coneD i T lab) (conePiece i) a j b).map e.toLinearMap =
          OperatorHomology.piece
            (resolutionDifferential (hochschildX M Finset.univ) (T.hochschildXi Finset.univ)
              (lo n i) (hi n i) lab (M.hochschildDifferential Finset.univ))
            (resolutionPiece fun a j b => M.hochschildPiece Finset.univ a j b) a j b := by
  let e := OperatorHomology.mapEquiv (coneProj i (M := M)) (coneIncl i (M := M))
    (coneProj_coneD i T lab) (coneD_coneIncl i T lab) (coneHtpy i) (coneHtpy i)
    (coneIncl_coneProj i T lab) 0 0 (by rw [coneProj_coneIncl, sub_self]; simp)
  refine ⟨e, (OperatorHomology.map_comp_act _ (coneProj_coneD i T lab) _ hc
    (coneProj_coneF i T G A)).symm, fun a j b => le_antisymm ?_ fun z hz => ?_⟩
  · exact OperatorHomology.map_mem_piece (coneProj_coneD i T lab) fun v hv => coneProj_mem i hv
  · exact ⟨e.symm z, OperatorHomology.map_mem_piece (coneD_coneIncl i T lab)
      (fun v hv => coneIncl_mem i hv) ⟨z, hz, rfl⟩, e.apply_symm_apply z⟩

omit [Fintype ι] in
/-- The lift of the crossing change has tridegree `(0, 0, 0)`. -/
theorem coneMap_mem {a j b : ℤ} {z}
    (hz : z ∈ extensionPiece (ι := ι)
      (fun a b => ((positiveEH k n i).tensor M).hochschildPiece Finset.univ a j b) a b) :
    coneMap i lab z ∈ extensionPiece
      (fun a b => ((negativeEH k n i).tensor M).hochschildPiece Finset.univ a j b) a b := by
  rw [coneMap, LinearMap.add_apply, LinearMap.comp_apply]
  refine add_mem ?_ ?_
  · have := liftHom_mem_extensionPiece ι (isBimodHom_changeMap i M) hz
    rwa [add_zero, add_zero] at this
  · have h := liftHom_mem_extensionPiece ι (isBimodHom_raiseMap i M) hz
    have e := fun c : ι => coeffMulX_mem_extensionPiece c h
    simp only [stepY, LinearMap.sub_apply]
    rw [show a + 2 - 2 = a by ring, show b + -2 + 2 = b by ring] at e
    exact sub_mem (e _) (e _)

omit [Fintype ι] in
/-- The homotopy between the operators has tridegree `(4, 0, -3)`. -/
theorem coneClass_mem {a j b : ℤ} {z}
    (hz : z ∈ extensionPiece (ι := ι)
      (fun a b => ((positiveEH k n i).tensor M).hochschildPiece Finset.univ a j b) a b) :
    coneClass i T A z ∈ extensionPiece
      (fun a b => ((negativeEH k n i).tensor M).hochschildPiece Finset.univ a j b)
        (a + 4) (b - 3) := by
  have hL : ∀ a' b' v, v ∈ M.hochschildPiece Finset.univ a' j b' →
      crossPart i T A v ∈ M.hochschildPiece Finset.univ (a' + 2) j (b' + -1) := fun a' b' v hv => by
    simp only [crossPart, LinearMap.sum_apply, LinearMap.smul_apply]
    exact sum_mem fun l _ => Submodule.smul_mem _ _
      (hochschildEnd_mem_hochschildPiece Finset.univ (T.hasBidegree_ξ _) hv)
  have h := liftHom_mem_extensionPiece ι (isBimodHom_negInclusion i M)
    (scalarEnd_mem_extensionPiece (P := fun a b => M.hochschildPiece Finset.univ a j b) hL
      (liftHom_mem_extensionPiece ι (isBimodHom_posContract i M) hz))
  rw [show a + 1 + 2 + 1 = a + 4 by ring, show b + -1 + -1 + -1 = b - 3 by ring] at h
  exact h

end Cone

end CrossingMaps

end Soergel
