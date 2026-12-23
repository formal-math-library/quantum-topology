import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Polarisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Words
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralFormWords
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.DividedPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightSpace

/-!
# Degrees in `f` and in `V(λ)`

The generators and their derivations move degrees by one, the parts of different degrees are
orthogonal, there are finitely many words in each degree, and the parts of the degrees of `V(λ)`
are independent and lie in weight spaces.

## Main statements

* `Canon.NegativeHalf.form_eq_zero_of_ne`, `Canon.QuantumGroup.polarisation_eq_zero_of_ne`
* `Canon.QuantumGroup.iSupIndep_degreeSpace`
* `Canon.QuantumGroup.degreeSpace_le_weightSpace`
-/

noncomputable section

open Finsupp (single)

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace NegativeHalf

lemma theta_mul_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hx : x ∈ weightSpace ν) : theta i * x ∈ weightSpace (single i 1 + ν) :=
  mul_mem_weightSpace (theta_mem_weightSpace i) hx

lemma dividedPower_mul_mem_weightSpace (i : I) (m : ℕ) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hx : x ∈ weightSpace ν) : dividedPower i m * x ∈ weightSpace (single i m + ν) :=
  mul_mem_weightSpace (dividedPower_mem_weightSpace i m) hx

/-- `e'_i` lowers the degree by `α_i`. -/
lemma skewDerivation_mem_iSup (i : I) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hx : x ∈ weightSpace ν) :
    skewDerivation i x ∈ ⨆ (μ : I →₀ ℕ) (_ : single i 1 + μ = ν), weightSpace μ := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, skewDerivation_mul, twist_theta, skewDerivation_theta,
        smul_mul_assoc]
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · split_ifs with h
        · subst h
          rw [one_mul]
          exact Submodule.mem_iSup_of_mem (wordWeight w)
            (Submodule.mem_iSup_of_mem (wordWeight_cons l w).symm (prod_mem_weightSpace w))
        · simp
      · refine (Submodule.iSup_induction' _ (motive := fun y _ => theta l * y ∈
          ⨆ (μ : I →₀ ℕ) (_ : single i 1 + μ = wordWeight (l :: w)), weightSpace μ)
          (fun μ y hy => ?_) (by simp) (fun a b _ _ ha hb => by rw [mul_add]; exact add_mem ha hb)
          ih)
        by_cases hμ : single i 1 + μ = wordWeight w
        · rw [iSup_pos hμ] at hy
          exact Submodule.mem_iSup_of_mem (single l 1 + μ) (Submodule.mem_iSup_of_mem
            (by rw [wordWeight_cons, ← hμ, add_left_comm]) (theta_mul_mem_weightSpace l hy))
        · rw [iSup_neg hμ, Submodule.mem_bot] at hy
          simp [hy]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

lemma skewDerivation_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hx : x ∈ weightSpace (single i 1 + ν)) : skewDerivation i x ∈ weightSpace ν := by
  exact SetLike.le_def.1 (iSup₂_le fun μ hμ => (add_left_cancel hμ ▸ le_rfl))
    (skewDerivation_mem_iSup i hx)

lemma skewDerivation_eq_zero_of_apply_eq_zero (i : I) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hν : ν i = 0) (hx : x ∈ weightSpace ν) : skewDerivation i x = 0 := by
  have h := skewDerivation_mem_iSup i hx
  rwa [iSup_eq_bot.2 fun μ => iSup_neg fun hμ => by simp [← hμ] at hν, Submodule.mem_bot] at h

/-- Parts of different degrees are orthogonal. -/
lemma form_eq_zero_of_ne {μ ν : I →₀ ℕ} (h : μ ≠ ν) {x y : NegativeHalf D}
    (hx : x ∈ weightSpace μ) (hy : y ∈ weightSpace ν) : form D x y = 0 := by
  induction hx using Submodule.span_induction generalizing ν y with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w generalizing ν y with
    | nil =>
      rw [List.map_nil, List.prod_nil, form_one_left]
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, rfl, rfl⟩ := hy
        cases v with
        | nil => simp at h
        | cons i v => simp
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [map_smul, ha, smul_zero]
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, form_theta_mul]
      refine mul_eq_zero_of_right _ ?_
      by_cases hl : ν l = 0
      · rw [skewDerivation_eq_zero_of_apply_eq_zero l hl hy, map_zero]
      · refine ih (ν := ν - single l 1) (skewDerivation_mem_weightSpace l ?_) (fun e => h ?_)
        · rwa [add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (by omega))]
        · rw [wordWeight_cons, e, add_tsub_cancel_of_le]
          exact Finsupp.single_le_iff.2 (by omega)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha h hy, hb h hy, add_zero]
  | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha h hy, smul_zero]

lemma iSup_weightSpace : ⨆ ν, weightSpace (D := D) ν = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using induction_left with
  | one => exact Submodule.mem_iSup_of_mem 0 one_mem_weightSpace
  | theta l x ih =>
    refine Submodule.iSup_induction _ (motive := fun y => theta l * y ∈ ⨆ ν, weightSpace ν)
      (ih Submodule.mem_top) (fun μ y hy => ?_) (by simp)
      fun a b ha hb => by rw [mul_add]; exact add_mem ha hb
    exact Submodule.mem_iSup_of_mem (single l 1 + μ) (theta_mul_mem_weightSpace l hy)
  | add a b ha hb => exact add_mem (ha Submodule.mem_top) (hb Submodule.mem_top)
  | smul c a ha => exact Submodule.smul_mem _ c (ha Submodule.mem_top)

end NegativeHalf

namespace QuantumGroup

open NegativeHalf (theta wordWeight)

variable {n : I → ℕ}

lemma F_smul_mem_degreeSpace (i : I) {ν : I →₀ ℕ} {v : HighestWeightModule D n}
    (hv : v ∈ degreeSpace D n ν) :
    (F i : QuantumGroup D.rootLattice qVar) • v ∈ degreeSpace D n (single i 1 + ν) := by
  obtain ⟨x, hx, rfl⟩ := hv
  exact ⟨theta i * x, NegativeHalf.theta_mul_mem_weightSpace i hx,
    projHighestWeight_theta_mul i x⟩

lemma dividedF_smul_mem_degreeSpace (i : I) (m : ℕ) {ν : I →₀ ℕ}
    {v : HighestWeightModule D n}
    (hv : v ∈ degreeSpace D n ν) :
    (dividedF i m : QuantumGroup D.rootLattice qVar) • v ∈
      degreeSpace D n (single i m + ν) := by
  rw [dividedF, smul_assoc]
  refine Submodule.smul_mem _ _ ?_
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    rw [pow_succ', mul_smul, add_comm m 1, Finsupp.single_add, add_assoc]
    exact F_smul_mem_degreeSpace i ih

lemma highestWeightVector_mem_degreeSpace : highestWeightVector D n ∈ degreeSpace D n 0 :=
  ⟨1, NegativeHalf.one_mem_weightSpace, projHighestWeight_one⟩

variable (D n)

@[simp] lemma degreeWeight_zero (j : I) : degreeWeight D n 0 j = n j := by simp [degreeWeight]

lemma degreeWeight_single_add (l : I) (m : ℕ) (ν : I →₀ ℕ) (j : I) :
    degreeWeight D n (single l m + ν) j = degreeWeight D n ν j - m * D.a j l := by
  classical
  rw [degreeWeight, degreeWeight, Finsupp.sum_add_index (by simp) (by intros; push_cast; ring),
    Finsupp.sum_single_index (by simp)]
  ring

lemma degreeWeight_single_add_self (i : I) (m : ℕ) (ν : I →₀ ℕ) :
    degreeWeight D n (single i m + ν) i = degreeWeight D n ν i - 2 * m := by
  rw [degreeWeight_single_add, D.a_self]
  ring

/-- The part of degree `ν` has the weight `λ - ν`. -/
lemma degreeSpace_le_weightSpace (ν : I →₀ ℕ) : degreeSpace D n ν ≤
    weightSpace D qVar (HighestWeightModule D n) (degreeWeight D n ν) := by
  rw [degreeSpace, Submodule.map_le_iff_le_comap, NegativeHalf.weightSpace, Submodule.span_le]
  rintro _ ⟨w, rfl, rfl⟩
  induction w with
  | nil =>
    rw [SetLike.mem_coe, Submodule.mem_comap, List.map_nil, List.prod_nil, projHighestWeight_one,
      mem_weightSpace]
    intro j
    rw [wordWeight, List.map_nil, List.sum_nil, degreeWeight_zero]
    exact Ki_smul_highestWeightVector j
  | cons l w ih =>
    rw [SetLike.mem_coe, Submodule.mem_comap] at ih ⊢
    rw [List.map_cons, List.prod_cons, projHighestWeight_theta_mul]
    convert F_smul_mem_weightSpace ih l using 2
    funext j
    rw [NegativeHalf.wordWeight_cons, degreeWeight_single_add]
    simp [CartanDatum.weightLattice]

lemma degreeSpace_le_weightLine (i : I) (ν : I →₀ ℕ) : degreeSpace D n ν ≤
    weightLine D (HighestWeightModule D n) i (degreeWeight D n ν i) :=
  (degreeSpace_le_weightSpace D n ν).trans (weightSpace_le_weightLine i _)

variable {D n}

/-- `E i` lowers the degree by `α_i`. -/
lemma E_smul_mem_iSup (i : I) {ν : I →₀ ℕ} {v : HighestWeightModule D n}
    (hv : v ∈ degreeSpace D n ν) : (E i : QuantumGroup D.rootLattice qVar) • v ∈
      ⨆ (μ : I →₀ ℕ) (_ : single i 1 + μ = ν), degreeSpace D n μ := by
  obtain ⟨x, hx, rfl⟩ := hv
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp
    | cons l w ih =>
      set y := projHighestWeight D n (w.map theta).prod with hy
      have hmem : y ∈ degreeSpace D n (wordWeight w) :=
        ⟨_, NegativeHalf.prod_mem_weightSpace w, rfl⟩
      have hF : (F l : QuantumGroup D.rootLattice qVar) •
          (E i : QuantumGroup D.rootLattice qVar) • y ∈
          ⨆ (μ : I →₀ ℕ) (_ : single i 1 + μ = wordWeight (l :: w)), degreeSpace D n μ := by
        refine (Submodule.iSup_induction' _ (motive := fun z _ =>
          (F l : QuantumGroup D.rootLattice qVar) • z ∈
            ⨆ (μ : I →₀ ℕ) (_ : single i 1 + μ = wordWeight (l :: w)), degreeSpace D n μ)
          (fun μ z hz => ?_) (by simp) (fun a b _ _ ha hb => by rw [smul_add]; exact add_mem ha hb)
          ih)
        by_cases hμ : single i 1 + μ = wordWeight w
        · rw [iSup_pos hμ] at hz
          exact Submodule.mem_iSup_of_mem (single l 1 + μ) (Submodule.mem_iSup_of_mem
            (by rw [NegativeHalf.wordWeight_cons, ← hμ, add_left_comm])
            (F_smul_mem_degreeSpace l hz))
        · rw [iSup_neg hμ, Submodule.mem_bot] at hz
          simp [hz]
      rw [List.map_cons, List.prod_cons, projHighestWeight_theta_mul, ← hy]
      rcases eq_or_ne i l with rfl | h
      · have := E_F_weightLine i _ (degreeSpace_le_weightLine D n i _ hmem)
        rw [show (E i : QuantumGroup D.rootLattice qVar) • (F i : QuantumGroup D.rootLattice qVar) •
          y = _ from this]
        exact add_mem hF (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (wordWeight w)
          (Submodule.mem_iSup_of_mem (NegativeHalf.wordWeight_cons i w).symm hmem)))
      · rwa [← mul_smul, E_mul_F_of_ne (R := D.rootLattice) (q := qVar) h, mul_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, smul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul, smul_comm]; exact Submodule.smul_mem _ c ha

lemma E_smul_mem_degreeSpace (i : I) {ν : I →₀ ℕ} {v : HighestWeightModule D n}
    (hv : v ∈ degreeSpace D n (single i 1 + ν)) :
    (E i : QuantumGroup D.rootLattice qVar) • v ∈ degreeSpace D n ν := by
  exact SetLike.le_def.1 (iSup₂_le fun μ hμ => (add_left_cancel hμ ▸ le_rfl))
    (E_smul_mem_iSup i hv)

lemma E_smul_eq_zero_of_apply_eq_zero (i : I) {ν : I →₀ ℕ} {v : HighestWeightModule D n}
    (hν : ν i = 0) (hv : v ∈ degreeSpace D n ν) :
    (E i : QuantumGroup D.rootLattice qVar) • v = 0 := by
  have h := E_smul_mem_iSup i hv
  rwa [iSup_eq_bot.2 fun μ => iSup_neg fun hμ => by simp [← hμ] at hν, Submodule.mem_bot] at h

lemma adjointF_smul_eq (i : I) {k : ℤ} {v : HighestWeightModule D n}
    (hv : v ∈ weightLine D (HighestWeightModule D n) i k) :
    adjointF D i • v = (((qVar ^ D.d i) ^ (1 + k) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (E i : QuantumGroup D.rootLattice qVar) • v := by
  rw [adjointF, smul_assoc, mul_smul, (mem_weightLine i).1 hv, smul_comm (E i : QuantumGroup _ _),
    smul_smul, ← Units.val_mul]
  congr 2
  rw [zpow_one_add]

/-- Parts of different degrees are orthogonal for the polarisation. -/
lemma polarisation_eq_zero_of_ne {μ ν : I →₀ ℕ} (h : μ ≠ ν)
    {v w : HighestWeightModule D n}
    (hv : v ∈ degreeSpace D n μ) (hw : w ∈ degreeSpace D n ν) : polarisation D n v w = 0 := by
  obtain ⟨x, hx, rfl⟩ := hv
  induction hx using Submodule.span_induction generalizing ν w with
  | mem x hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    induction u generalizing ν w with
    | nil =>
      obtain ⟨y, hy, rfl⟩ := hw
      rw [List.map_nil, List.prod_nil, polarisation_proj, polarisationPullback_one_left]
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, rfl, rfl⟩ := hy
        cases v with
        | nil => simp at h
        | cons i v => simp [negativeHalfCounit]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [map_smul, ha, smul_zero]
    | cons l u ih =>
      rw [List.map_cons, List.prod_cons, projHighestWeight_theta_mul, polarisation_F_smul,
        adjointF_smul_eq l (degreeSpace_le_weightLine D n l ν hw), map_smul, smul_eq_mul]
      refine mul_eq_zero_of_right _ ?_
      by_cases hl : ν l = 0
      · rw [E_smul_eq_zero_of_apply_eq_zero l hl hw, map_zero]
      · refine ih (ν := ν - single l 1) (E_smul_mem_degreeSpace l ?_) (fun e => h ?_)
        · rwa [add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (by omega))]
        · rw [NegativeHalf.wordWeight_cons, e, add_tsub_cancel_of_le]
          exact Finsupp.single_le_iff.2 (by omega)
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, ha h hw, hb h hw, add_zero]
  | smul c a _ ha => rw [map_smul, map_smul, LinearMap.smul_apply, ha h hw, smul_zero]

variable (D n)

lemma iSup_degreeSpace : ⨆ ν, degreeSpace D n ν = ⊤ := by
  simp only [degreeSpace]
  rw [← Submodule.map_iSup, NegativeHalf.iSup_weightSpace, Submodule.map_top,
    LinearMap.range_eq_top]
  exact projHighestWeight_surjective

/-- The projection of `f` on its part of degree `ν`. -/
private def homogeneousPart (ν : I →₀ ℕ) : NegativeHalf D →ₗ[RatFunc ℚ] NegativeHalf D where
  toFun x := (NegativeHalf.gradeHom D x).coeff ν
  map_add' x y := by simp
  map_smul' c x := by simp

private lemma homogeneousPart_of_mem [DecidableEq I] (ν : I →₀ ℕ) {μ : I →₀ ℕ}
    {x : NegativeHalf D} (hx : x ∈ NegativeHalf.weightSpace μ) :
    homogeneousPart D ν x = if μ = ν then x else 0 := by
  change (NegativeHalf.gradeHom D x).coeff ν = _
  rw [NegativeHalf.gradeHom_of_mem hx]
  simp [Finsupp.single_apply]

private lemma homogeneousPart_mem_dominantKernel (ν : I →₀ ℕ) {x : NegativeHalf D}
    (hx : x ∈ dominantKernel D n) : homogeneousPart D ν x ∈ dominantKernel D n := by
  classical
  refine Submodule.iSup_induction _ (motive := fun y =>
    homogeneousPart D ν y ∈ dominantKernel D n) hx (fun i y hy => ?_) (by simp)
    fun a b ha hb => by rw [map_add]; exact add_mem ha hb
  obtain ⟨z, rfl⟩ := hy
  refine Submodule.iSup_induction _ (motive := fun z => homogeneousPart D ν
    (LinearMap.mulRight (RatFunc ℚ) (theta i ^ (n i + 1)) z) ∈ dominantKernel D n)
    (x := z) (by rw [NegativeHalf.iSup_weightSpace]; trivial) (fun μ w hw => ?_) (by simp)
    fun a b ha hb => by rw [map_add, map_add]; exact add_mem ha hb
  have hp : theta i ^ (n i + 1) ∈ NegativeHalf.weightSpace (D := D) (single i (n i + 1)) := by
    rw [NegativeHalf.theta_pow_eq]
    exact Submodule.smul_mem _ _ (NegativeHalf.dividedPower_mem_weightSpace i _)
  rw [LinearMap.mulRight_apply,
    homogeneousPart_of_mem D ν (NegativeHalf.mul_mem_weightSpace hw hp)]
  split_ifs
  · exact Submodule.mem_iSup_of_mem i ⟨w, rfl⟩
  · exact zero_mem _

/-- The parts of the degrees of `V(λ)` are independent. -/
theorem iSupIndep_degreeSpace : iSupIndep (degreeSpace D n) := by
  classical
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv hsum ν hν => ?_
  choose! x hx hxv using hv
  have hker : ∑ μ ∈ s, x μ ∈ dominantKernel D n := by
    rw [← projHighestWeight_eq_zero_iff, map_sum, ← hsum]
    exact Finset.sum_congr rfl hxv
  have h := homogeneousPart_mem_dominantKernel D n ν hker
  rw [map_sum, Finset.sum_congr rfl fun μ hμ => homogeneousPart_of_mem D ν (hx μ hμ),
    Finset.sum_ite_eq', if_pos hν, ← projHighestWeight_eq_zero_iff, hxv ν hν] at h
  exact h

end QuantumGroup

end Canon

end
