import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.IntegralForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Kernel
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Transport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalComparison
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Labelling
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.SkewStable

/-!
# Integrality of the symmetries on `f`

For any Cartan datum an element of `f` is integral as soon as its image in the quantum group lies
in the form over `ℤ[q, q⁻¹]`: that form stabilises `_A f v_λ` in every `V(λ)`, and the global
elements of any finite set of labels stay independent in `V(λ)` for `λ` large. As the symmetries
preserve that form, they respect the integral form of `f`.

## Main statements

* `Canon.NegativeHalf.toQuantumGroup_mem_integerForm_iff`: integrality is read in the quantum
  group.
* `Canon.NegativeHalf.IsBraidImage.mem_integralForm_iff`: `T_i` respects integrality.
-/

noncomputable section

open Finsupp (single linearCombination)

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace NegativeHalf

/-- Bar preserves `ℤ[q, q⁻¹]`. -/
lemma barQ_mem_integralLaurent {c : RatFunc ℚ} (hc : c ∈ integralLaurent) :
    barQ c ∈ integralLaurent := by
  obtain ⟨p, rfl⟩ := hc
  induction p using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | C_mul_T m a =>
    simp only [map_mul, eq_intCast, map_intCast, integralLaurentHom_T, barQ_qVar_zpow]
    exact mul_mem (intCast_mem _ a) (qVar_zpow_mem_integralLaurent _)

/-- The operators of the `K γ` preserve the integral form. -/
lemma opK_mem_integralForm (m : I → ℤ) (γ : I →₀ ℤ) {x : NegativeHalf D}
    (hx : x ∈ integralForm D) : VermaModule.opK D m γ x ∈ integralForm D := by
  simp only [VermaModule.opK, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  refine smul_mem_integralForm (qVar_zpow_mem_integralLaurent _) ?_
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨⟨l, k⟩, rfl⟩ := hy
    simp only [dividedPower, map_smul, map_pow, rescale_theta, smul_pow]
    rw [smul_comm]
    exact smul_mem_integralForm (pow_mem (qVar_zpow_mem_integralLaurent _) _)
      (dividedPower_mem_integralForm l k)
  | algebraMap p =>
    rw [algebraMap_laurent, AlgHom.commutes, ← algebraMap_laurent]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

end NegativeHalf

namespace QuantumGroup

variable {n : I → ℕ}

/-- The image of the integral form of `f` in `V(λ)`. -/
def integralImage (D : CartanDatum I) (n : I → ℕ) : Set (HighestWeightModule D n) :=
  projHighestWeight D n '' (NegativeHalf.integralForm D : Set (NegativeHalf D))

/-- An element of the form over `ℤ[q, q⁻¹]` sends `_A f v_λ` to itself. -/
lemma smul_mem_integralImage {u : GenericQuantumGroup D} (hu : u ∈ integerForm D) :
    ∀ v ∈ integralImage D n, u • v ∈ integralImage D n := by
  induction hu using Subring.closure_induction with
  | mem u hu =>
    rintro _ ⟨x, hx, rfl⟩
    rcases hu with ((⟨⟨l, m⟩, rfl⟩ | ⟨⟨l, m⟩, rfl⟩) | ⟨γ, rfl⟩) | ⟨a, rfl⟩
    · refine Submodule.iSup_induction (motive := fun y =>
        (dividedE l m : GenericQuantumGroup D) • projHighestWeight D n y ∈ integralImage D n)
        _ (NegativeHalf.mem_iSup_integralPart hx) (fun ν y hy => ?_)
        ⟨0, zero_mem _, by simp⟩ fun a b ha hb => ?_
      · obtain ⟨h₁, h₂⟩ := NegativeHalf.mem_integralPart.1 hy
        obtain ⟨z, hz, -, e⟩ := mem_integralDegreePart.1 (dividedE_smul_mem_integralDegreePart l
          (mem_integralDegreePart.2 ⟨y, h₁, h₂, rfl⟩) m).1
        exact ⟨z, hz, e⟩
      · obtain ⟨a', ha', ea⟩ := ha
        obtain ⟨b', hb', eb⟩ := hb
        exact ⟨a' + b', add_mem ha' hb', by rw [map_add, map_add, smul_add, ea, eb]⟩
    · exact ⟨_, mul_mem (NegativeHalf.dividedPower_mem_integralForm l m) hx,
        projHighestWeight_dividedPower_mul l m x⟩
    · refine ⟨VermaModule.opK D (fun l => (n l : ℤ)) γ x, ?_, projHighestWeight_opK γ x⟩
      exact NegativeHalf.opK_mem_integralForm _ γ hx
    · refine ⟨((qVar ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x,
        NegativeHalf.smul_mem_integralForm (qVar_zpow_mem_integralLaurent a) hx, ?_⟩
      rw [map_smul, smul_assoc, one_smul]
  | zero => exact fun v _ => ⟨0, zero_mem _, by simp⟩
  | one => exact fun v hv => by rwa [one_smul]
  | add a b _ _ ha hb =>
    intro v hv
    obtain ⟨a', ha', ea⟩ := ha v hv
    obtain ⟨b', hb', eb⟩ := hb v hv
    exact ⟨a' + b', add_mem ha' hb', by rw [map_add, add_smul, ea, eb]⟩
  | neg a _ ha =>
    intro v hv
    obtain ⟨a', ha', ea⟩ := ha v hv
    exact ⟨-a', neg_mem ha', by rw [map_neg, neg_smul, ea]⟩
  | mul a b _ _ ha hb => exact fun v hv => by rw [mul_smul]; exact ha _ (hb v hv)

/-- `P ↦ P v_λ` is injective on a degree bounded by `λ`. -/
lemma eq_zero_of_projHighestWeight_eq_zero {η : I →₀ ℕ} (hη : ∀ j, η j ≤ n j)
    {x : NegativeHalf D} (hx : x ∈ NegativeHalf.weightSpace η)
    (h : projHighestWeight D n x = 0) : x = 0 := by
  classical
  rw [projHighestWeight_eq_zero_iff] at h
  suffices (NegativeHalf.gradeHom D x).coeff η = 0 by
    simpa [NegativeHalf.gradeHom_of_mem hx] using this
  refine Submodule.iSup_induction (motive := fun y => (NegativeHalf.gradeHom D y).coeff η = 0)
    _ h (fun j y hy => ?_) (by simp) fun a b ha hb => by simp [ha, hb]
  obtain ⟨z, rfl⟩ := hy
  have hp : NegativeHalf.theta (D := D) j ^ (n j + 1) ∈
      NegativeHalf.weightSpace (Finsupp.single j (n j + 1)) := by
    rw [NegativeHalf.theta_pow_eq]
    exact Submodule.smul_mem _ _ (NegativeHalf.dividedPower_mem_weightSpace j _)
  rw [LinearMap.mulRight_apply, map_mul, NegativeHalf.gradeHom_of_mem hp]
  refine AddMonoidAlgebra.coeff_mul_single_of_forall_add_ne _ _ fun d hd => ?_
  have := DFunLike.congr_fun hd j
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
  have := hη j
  omega

end QuantumGroup

namespace NegativeHalf

open QuantumGroup CrystalLattice

/-- An element of `f` that each `V(λ)` sends into the image of the integral form is integral. -/
theorem mem_integralForm_of_forall_projHighestWeight {x : NegativeHalf D}
    (h : ∀ n, projHighestWeight D n x ∈ integralImage D n) : x ∈ integralForm D := by
  classical
  set C := crystalLabelling D
  have H := crystalLabelling_isCompatible D
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (show x ∈ Submodule.span (RatFunc ℚ) (Set.range (C.globalVec H)) by
      rw [C.span_globalVec_eq_top H]; trivial)
  set n : I → ℕ := fun j => c.support.sup fun b => C.deg b j
  obtain ⟨x', hx', e⟩ := h n
  obtain ⟨c', rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (C.mem_span_globalVec H hx')
  refine sum_mem fun b hb => smul_mem_integralForm ?_ (C.isGlobal_globalVec H b).mem_integralForm
  have hsurv : b ∈ C.surviving n := by_contra fun hb' =>
    (C.isNearlyOrthonormal_globalVec H).linearIndependent.ne_zero b
      (eq_zero_of_projHighestWeight_eq_zero
        (fun j => Finset.le_sup (f := fun b => C.deg b j) hb)
        (C.isGlobal_globalVec H b).mem_weightSpace (C.projHighestWeight_globalVec H hb'))
  have hsum : linearCombination (RatFunc ℚ) (projHighestWeight D n ∘ C.globalVec H)
      (c - c'.mapRange (fun a : integralLaurent => (a : RatFunc ℚ)) rfl) = 0 := by
    rw [map_sub, sub_eq_zero, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by simp)]
    simp only [Function.comp_apply, ← map_smul, Finsupp.sum, ← map_sum]
    exact e.symm
  have hli := (C.isNearlyOrthonormal_projHighestWeight_globalVec H n).linearIndependent
  have h0 : Finsupp.subtypeDomain (fun b => b ∈ C.surviving n)
      (c - c'.mapRange (fun a : integralLaurent => (a : RatFunc ℚ)) rfl) = 0 := by
    refine (linearIndependent_iff.1 hli) _ ?_
    rw [← hsum, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.support_subtypeDomain]
    simp only [Finsupp.subtypeDomain_apply, Function.comp_apply]
    exact (Finset.sum_subtype_eq_sum_filter (p := fun b => b ∈ C.surviving n)
      (fun a => (c - c'.mapRange (fun a : integralLaurent => (a : RatFunc ℚ)) rfl) a •
        projHighestWeight D n (C.globalVec H a))).trans
      (Finset.sum_subset (Finset.filter_subset _ _) fun b hb hb' => by
        simp only [Finset.mem_filter, hb, true_and] at hb'
        simp [C.projHighestWeight_globalVec H hb'])
  have := DFunLike.congr_fun h0 ⟨b, hsurv⟩
  simp only [Finsupp.subtypeDomain_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.mapRange_apply, sub_eq_zero] at this
  rw [this]
  exact (c' b).2

/-- An element of `f` is integral exactly when its image in `U⁻` lies in the form over
`ℤ[q, q⁻¹]`. -/
theorem toQuantumGroup_mem_integerForm_iff {x : NegativeHalf D} :
    toQuantumGroup D.rootLattice x ∈ integerForm D ↔ x ∈ integralForm D := by
  refine ⟨fun h => mem_integralForm_of_forall_projHighestWeight fun n => ?_, fun hx => ?_⟩
  · rw [projHighestWeight_apply]
    exact smul_mem_integralImage h _ ⟨1, one_mem _, projHighestWeight_one⟩
  · induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨⟨l, m⟩, rfl⟩ := hy
      convert dividedF_mem_integerForm (D := D) l m using 1
      simp [dividedPower, dividedF]
    | algebraMap p =>
      rw [algebraMap_laurent, AlgHom.commutes]
      induction p using LaurentPolynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
      | C_mul_T m a =>
        simp only [map_mul, eq_intCast, map_intCast, integralLaurentHom_T,
          Algebra.algebraMap_eq_smul_one]
        exact mul_mem (intCast_mem _ a) (qVar_zpow_smul_mem_integerForm m (one_mem _))
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- Bar preserves the integral form. -/
lemma bar_mem_integralForm_iff {x : NegativeHalf D} :
    bar x ∈ integralForm D ↔ x ∈ integralForm D := by
  suffices ∀ y ∈ integralForm D, bar y ∈ integralForm D from
    ⟨fun h => bar_bar x ▸ this _ h, this x⟩
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨l, m⟩, rfl⟩ := hz
    rw [bar_dividedPower]
    exact dividedPower_mem_integralForm l m
  | algebraMap p =>
    rw [algebraMap_laurent, bar_algebraMap, Algebra.algebraMap_eq_smul_one]
    exact smul_mem_integralForm (barQ_mem_integralLaurent ⟨p, rfl⟩) (one_mem _)
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- An element of `f` is integral exactly when its image in `U⁺` is. -/
theorem barEmbedding_mem_integerForm_iff {x : NegativeHalf D} :
    barEmbedding D x ∈ integerForm D ↔ x ∈ integralForm D := by
  have e : barEmbedding D x = flipHom D.rootLattice qVar (toQuantumGroup D.rootLattice (bar x)) :=
    AlgHom.congr_fun (φ₁ := lift (D := D) (A := QuantumGroup D.rootLattice qVar) QuantumGroup.E
      fun _ _ h => QuantumGroup.quantumSerre_E h)
      (φ₂ := (flipHom D.rootLattice qVar).comp (toQuantumGroup D.rootLattice))
      (algHom_ext fun i => by simp) (bar x)
  rw [← bar_mem_integralForm_iff, ← toQuantumGroup_mem_integerForm_iff, e]
  exact ⟨fun h => flipHom_flipHom (toQuantumGroup D.rootLattice (bar x)) ▸
    flipHom_mem_integerForm h, flipHom_mem_integerForm⟩

/-- The reversal of the quantum group preserves the form over `ℤ[q, q⁻¹]`. -/
lemma revMap_mem_integerForm {u : GenericQuantumGroup D} (hu : u ∈ integerForm D) :
    revMap D.rootLattice qVar u ∈ integerForm D := by
  induction hu using Subring.closure_induction with
  | mem u hu =>
    rcases hu with ((⟨⟨l, m⟩, rfl⟩ | ⟨⟨l, m⟩, rfl⟩) | ⟨γ, rfl⟩) | ⟨a, rfl⟩
    · convert dividedE_mem_integerForm (D := D) l m using 1
      simp only [dividedE, map_smul, revMap_pow, revMap_E]
    · convert dividedF_mem_integerForm (D := D) l m using 1
      simp only [dividedF, map_smul, revMap_pow, revMap_F]
    · rw [revMap_K]; exact K_mem_integerForm _
    · rw [map_smul, revMap_one]; exact qVar_zpow_smul_mem_integerForm _ (one_mem _)
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [revMap_one]; exact one_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact neg_mem ha
  | mul a b _ _ ha hb => rw [revMap_mul]; exact mul_mem hb ha

/-- `T_i` respects the integral form of `f` in both directions. -/
theorem IsBraidImage.mem_integralForm_iff {i : I} {a A : NegativeHalf D}
    (h : IsBraidImage D i a A) : A ∈ integralForm D ↔ a ∈ integralForm D := by
  rw [← barEmbedding_mem_integerForm_iff, ← barEmbedding_mem_integerForm_iff,
    show barEmbedding D A = _ from h.symm]
  refine ⟨fun hA => ?_, braidEquiv_mem_integerForm i⟩
  rw [← (braidEquiv D qVar_pow_ne_one i).symm_apply_apply (barEmbedding D a),
    braidEquiv_symm_apply]
  exact revMap_mem_integerForm (braidEquiv_mem_integerForm i (revMap_mem_integerForm hA))

end NegativeHalf

end Canon

end
