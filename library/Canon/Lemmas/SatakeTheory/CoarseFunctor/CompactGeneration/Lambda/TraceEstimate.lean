/-
Estimates for the trace of an endomorphism of a vector bundle on a curve on the cohomology.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Existence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Trace

/-!
# Estimates for traces on the cohomology

The degrees of the pieces of a filtration of a vector bundle on a curve by subbundles are bounded
from below by the degrees of vectors that span them.  This gives bounds for the trace on the
cohomology of an endomorphism that acts on the pieces by integers.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.mul_le_bundleDegree_sub`: the degree of a quotient.
* `SatakeTheory.CoarseFunctor.Lambda.exists_eulerTrace_eq_and_abs_le`: an upper bound for the trace.
* `SatakeTheory.CoarseFunctor.Lambda.exists_eulerTrace_eq_and_le`: a lower bound for the trace.
* `SatakeTheory.CoarseFunctor.Lambda.eulerTrace_twist`: the trace for the twists of the bundle.
-/

open AlgebraicSet CurveField Module

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V]
  {L : Place k K → Submodule k V}

/-- **The degree of a quotient** of two subbundles that is spanned by vectors of degree at least
`m`. -/
theorem mul_le_bundleDegree_sub (hL : IsLatticeFamily L) {U U' : Submodule K V} (h : U' ≤ U) {m : ℤ}
    (hm : U ≤ U' ⊔ Submodule.span K {v | v ∈ U ∧ DegreeGE L m v}) :
    m * (finrank K U - finrank K U') ≤
      bundleDegree (restrict L U) - bundleDegree (restrict L U') := by
  induction hn : finrank K U - finrank K U' generalizing U' with
  | zero =>
    obtain rfl := Submodule.eq_of_le_of_finrank_le h (Nat.sub_eq_zero_iff_le.1 hn)
    simp
  | succ n ih =>
    obtain ⟨v, ⟨hvU, hv⟩, hvU'⟩ : ∃ v, (v ∈ U ∧ DegreeGE L m v) ∧ v ∉ U' := by
      by_contra! h'
      have := Submodule.finrank_mono
        (hm.trans (sup_le le_rfl (Submodule.span_le.2 fun v hv => h' v hv)))
      omega
    have hv0 : v ≠ 0 := fun h => hvU' (h ▸ zero_mem U')
    have h1 : U' ⊔ K ∙ v ≤ U := sup_le h ((Submodule.span_singleton_le_iff_mem _ _).2 hvU)
    have h2 : U' ⊓ K ∙ v = ⊥ := disjoint_iff.1 ((Submodule.disjoint_span_singleton' hv0).2 hvU')
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq U' (K ∙ v)
    rw [h2, finrank_bot, finrank_span_singleton hv0, add_zero] at h3
    have h4 := ih h1 (hm.trans (sup_le_sup_right le_sup_left _)) (by omega)
    have h5 := bundleDegree_add_le hL U' (K ∙ v)
    rw [h2, bundleDegree_restrict_bot, zero_add] at h5
    obtain ⟨D, hD, hDv⟩ := hv
    have h6 := hD.trans (degree_le_of_smul_mem hL hv0 hDv)
    rw [h3] at h4
    push_cast at h4
    linarith

/-- A bound for a sum with weights of absolute value at most `P`. -/
theorem abs_sum_Ico_mul_sub_le {x : ℤ → ℤ} {B : ℤ} (hx : ∀ u, |x u| ≤ B) {P : ℕ}
    (h0 : x (P + 1) = 0) :
    |∑ u ∈ Finset.Ico (-P : ℤ) (P + 1), u * (x u - x (u + 1))| ≤ 3 * P * B := by
  have h1 : ∀ u : ℤ, u * (x u - x (u + 1)) = u * x u - (u + 1) * x (u + 1) + x (u + 1) :=
    fun u => by ring
  have h2 : |∑ u ∈ Finset.Ico (-P : ℤ) P, x (u + 1)| ≤ 2 * P * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ B fun u _ => hx _).trans_eq ?_)
    rw [Int.card_Ico, nsmul_eq_mul, show (P - -P : ℤ).toNat = 2 * P by omega]
    push_cast
    ring
  have h3 : |(-P : ℤ) * x (-P)| ≤ P * B := by
    rw [abs_mul, abs_neg, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hx _) (Nat.cast_nonneg P)
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_add_distrib,
    sum_Ico_sub (fun u => u * x u) (by omega), h0, mul_zero, sub_zero,
    ← Finset.insert_Ico_right_eq_Ico_add_one (by omega), Finset.sum_insert Finset.right_notMem_Ico,
    h0, zero_add]
  refine (abs_add_le _ _).trans ((add_le_add h3 h2).trans_eq (by ring))

/-- **An upper bound for the trace** of an endomorphism that acts on the pieces of a filtration by
integers of absolute value at most `P`, if the subbundles are spanned by vectors of degree at least
`-m`. -/
theorem exists_eulerTrace_eq_and_abs_le [CharZero k] (hL : IsLatticeFamily L)
    (hdeg : bundleDegree L = 0) (h : endomorphisms L) {F : ℤ → Submodule K V} (hF : Antitone F)
    (hh : ∀ u, ∀ v ∈ F u, h.1 v - u • v ∈ F (u + 1)) {P : ℕ} (hP : F (-P) = ⊤)
    (hP' : F (P + 1) = ⊥) {m : ℕ}
    (hm : ∀ u, F u ≤ Submodule.span K {v | v ∈ F u ∧ DegreeGE L (-m) v}) :
    ∃ ρ : ℤ, eulerTrace L h = ρ ∧ |ρ| ≤ 3 * P * (finrank K V * (m + genus k K + 1)) := by
  have h1 : ∀ u, |chi (restrict L (F u))| ≤ finrank K V * (m + genus k K + 1) := fun u => by
    have h1 := mul_le_bundleDegree_sub hL (bot_le : ⊥ ≤ F u) (by rw [bot_sup_eq]; exact hm u)
    have h2 := mul_le_bundleDegree_sub hL (le_top : F u ≤ ⊤) (m := -m) <| by
      have := hm (-P)
      rw [hP] at this
      exact this.trans le_sup_right
    have h3 : (finrank K (F u) : ℤ) ≤ finrank K V := mod_cast (F u).finrank_le
    rw [finrank_bot, bundleDegree_restrict_bot] at h1
    rw [bundleDegree, chi_restrict_top hL, finrank_top, ← bundleDegree, hdeg] at h2
    rw [bundleDegree] at h1 h2
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℤ) m)
    have h5 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℤ) (genus k K))
    have h6 : (0 : ℤ) ≤ finrank K (F u) * m := by positivity
    have h7 : (0 : ℤ) ≤ finrank K (F u) * genus k K := by positivity
    rw [abs_le]
    push_cast at h1
    constructor <;> linarith
  refine ⟨_, eulerTrace_eq_sum hL h hF hh (by omega) hP hP', abs_sum_Ico_mul_sub_le h1 ?_⟩
  have h2 := bundleDegree_restrict_bot L
  rw [bundleDegree, finrank_bot, Nat.cast_zero, zero_mul, sub_zero] at h2
  rw [hP', h2]

section Basis

variable {ι : Type*} [Fintype ι] {b : Basis ι K V} {p : ι → ℤ}

omit [Module k V] [IsScalarTower k K V] [IsAlgClosed k] [IsCurveField k K]
  [FiniteDimensional K V] in
/-- A level is spanned by members of the basis. -/
theorem level_le {u : ℤ} {U : Submodule K V} (h : ∀ i, u ≤ p i → b i ∈ U) : level b p u ≤ U :=
  fun v hv => by
    rw [← b.sum_repr v]
    refine U.sum_mem fun i _ => ?_
    by_cases hi : b.repr v i = 0
    · rw [hi, zero_smul]
      exact U.zero_mem
    · exact U.smul_mem _ (h i (hv i hi))

omit [Module k V] [IsScalarTower k K V] [IsAlgClosed k] [IsCurveField k K]
  [FiniteDimensional K V] in
/-- The dimension of a level. -/
theorem finrank_level (b : Basis ι K V) (p : ι → ℤ) (u : ℤ) :
    (finrank K (level b p u) : ℤ) = ∑ i, if u ≤ p i then 1 else 0 := by
  have h1 : level b p u = Submodule.span K (Set.range (b ∘ ((↑) : {i // u ≤ p i} → ι))) := by
    refine le_antisymm (level_le fun i hi => Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩) ?_
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact basis_mem_level _ i.2
  rw [h1, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective),
    Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

omit [Module k V] [IsScalarTower k K V] [IsAlgClosed k] [IsCurveField k K]
  [FiniteDimensional K V] in
/-- A sum over the levels, with the dimensions of the pieces as weights, is a sum over the basis. -/
theorem sum_mul_finrank_level_sub {R : Type*} [CommRing R] (b : Basis ι K V) {P : ℕ}
    (hP : ∀ i, |p i| ≤ P) (f : ℤ → R) :
    ∑ u ∈ Finset.Ico (-P : ℤ) (P + 1),
      f u * (finrank K (level b p u) - finrank K (level b p (u + 1)) : ℤ) = ∑ i, f (p i) := by
  classical
  have h1 : ∀ u : ℤ, (finrank K (level b p u) : ℤ) - finrank K (level b p (u + 1)) =
      ∑ i, if p i = u then 1 else 0 := fun u => by
    rw [finrank_level, finrank_level, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
  simp only [h1, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := abs_le.1 (hP i)
  rw [Finset.sum_eq_single_of_mem (p i) (Finset.mem_Ico.2 ⟨hi.1, by omega⟩)
    fun u _ hu => by rw [if_neg hu.symm, Int.cast_zero, mul_zero], if_pos rfl, Int.cast_one,
    mul_one]

omit [Module k V] [IsScalarTower k K V] [IsAlgClosed k] [IsCurveField k K]
  [FiniteDimensional K V] [Fintype ι] in
/-- The largest level. -/
theorem level_neg_eq_top {P : ℕ} (hP : ∀ i, |p i| ≤ P) : level b p (-P) = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_level_of_forall_le fun i => (abs_le.1 (hP i)).1

omit [Module k V] [IsScalarTower k K V] [IsAlgClosed k] [IsCurveField k K]
  [FiniteDimensional K V] [Fintype ι] in
/-- The smallest level. -/
theorem level_add_one_eq_bot {P : ℕ} (hP : ∀ i, |p i| ≤ P) : level b p (P + 1) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ =>
    eq_zero_of_mem_level fun i => Int.lt_add_one_iff.2 (abs_le.1 (hP i)).2

/-- **A lower bound for the trace** of an endomorphism that acts on the pieces by the weights `p i`
of a basis whose members have degree at least `(p i - e) * s`. -/
theorem exists_eulerTrace_eq_and_le [CharZero k] (hL : IsLatticeFamily L)
    (hdeg : bundleDegree L = 0) (h : endomorphisms L) (hh : h.1 - weightMap b p ∈ orderGE b p 1)
    {P : ℕ} (hP : ∀ i, |p i| ≤ P) (hp : ∑ i, p i = 0) {s e : ℚ}
    (hd : ∀ i, ∃ d : ℤ, (p i - e) * s ≤ d ∧ DegreeGE L d (b i)) :
    ∃ τ : ℤ, eulerTrace L h = τ ∧ s * (∑ i, (p i : ℚ) ^ 2 - e * P * Fintype.card ι) ≤ τ := by
  have htop := level_neg_eq_top (b := b) hP
  have hbot := level_add_one_eq_bot (b := b) hP
  have hsum := fun f : ℤ → ℚ => sum_mul_finrank_level_sub b hP f
  have hpiece : ∀ u : ℤ, (u - e) * s *
      (finrank K (level b p u) - finrank K (level b p (u + 1)) : ℤ) ≤
        (bundleDegree (restrict L (level b p u)) - bundleDegree (restrict L (level b p (u + 1))) :
          ℤ) := fun u => by
    have h1 : (0 : ℤ) ≤ finrank K (level b p u) - finrank K (level b p (u + 1)) :=
      sub_nonneg.2 (mod_cast Submodule.finrank_mono (level_anti (by omega)))
    refine (mul_le_mul_of_nonneg_right (Int.le_ceil _) (Int.cast_nonneg h1)).trans ?_
    rw [← Int.cast_mul, Int.cast_le]
    refine mul_le_bundleDegree_sub hL (level_anti (by omega)) (level_le fun i hi => ?_)
    rcases hi.lt_or_eq with hi | rfl
    · exact Submodule.mem_sup_left (basis_mem_level i hi)
    · obtain ⟨d, hd, hi⟩ := hd i
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨basis_mem_level i le_rfl, hi.mono (Int.ceil_le.2 hd)⟩)
  refine ⟨_, eulerTrace_eq_sum hL h (fun u w => level_anti) (fun u v => apply_sub_mem_level hh)
    (by omega) htop hbot, ?_⟩
  have hp' : ∑ i, (p i : ℚ) = 0 := by
    rw [← Int.cast_sum, hp, Int.cast_zero]
  have h1 : ∑ u ∈ Finset.Ico (-P : ℤ) (P + 1),
      (bundleDegree (restrict L (level b p u)) - bundleDegree (restrict L (level b p (u + 1)))) =
        0 := by
    rw [sum_Ico_sub (fun u => bundleDegree (restrict L (level b p u))) (by omega), htop, hbot,
      bundleDegree_restrict_bot, bundleDegree, chi_restrict_top hL, finrank_top, ← bundleDegree,
      hdeg, sub_zero]
  have h2 : ∀ u : ℤ, u * (chi (restrict L (level b p u)) - chi (restrict L (level b p (u + 1)))) =
      (u + P) * (bundleDegree (restrict L (level b p u)) -
        bundleDegree (restrict L (level b p (u + 1)))) -
      P * (bundleDegree (restrict L (level b p u)) -
        bundleDegree (restrict L (level b p (u + 1)))) +
      (1 - genus k K) * (u * (finrank K (level b p u) - finrank K (level b p (u + 1)))) :=
    fun u => by
      rw [bundleDegree, bundleDegree]
      ring
  have h3 : ∑ u ∈ Finset.Ico (-P : ℤ) (P + 1),
      u * ((finrank K (level b p u) : ℤ) - finrank K (level b p (u + 1))) = 0 := by
    have := hsum (fun u => u)
    rw [hp'] at this
    exact_mod_cast this
  rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h1, h3, mul_zero, mul_zero, sub_zero, add_zero]
  have h4 : s * (∑ i, (p i : ℚ) ^ 2 - e * P * Fintype.card ι) =
      ∑ i, ((p i : ℚ) + P) * ((p i - e) * s) := by
    have : ∀ i, ((p i : ℚ) + P) * ((p i - e) * s) =
        s * (p i : ℚ) ^ 2 + s * (P - e) * p i - s * (e * P) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hp', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [h4, ← hsum (fun u => (u + P) * ((u - e) * s)), Int.cast_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [mul_assoc, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  refine mul_le_mul_of_nonneg_left (hpiece u) ?_
  have := (Finset.mem_Ico.1 hu).1
  exact_mod_cast (by omega : (0 : ℤ) ≤ u + P)

omit [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] in
/-- The endomorphisms of a bundle are those of its twists. -/
theorem endomorphisms_le_endomorphisms_twist (E : Place k K →₀ ℤ) :
    endomorphisms L ≤ endomorphisms (twist L E) := fun h hh x v hv f hf => by
  rw [← map_smul]
  exact hh x _ (hv f hf)

/-- **The trace on the cohomology of the twists** is the same for an endomorphism of trace zero. -/
theorem eulerTrace_twist [CharZero k] (hL : IsLatticeFamily L) (h : endomorphisms L)
    (hh : h.1 - weightMap b p ∈ orderGE b p 1) (hp : ∑ i, p i = 0) (E : Place k K →₀ ℤ) :
    eulerTrace (twist L E) ⟨h.1, endomorphisms_le_endomorphisms_twist E h.2⟩ = eulerTrace L h := by
  have hP : ∀ i, |p i| ≤ (∑ i, (p i).natAbs : ℕ) := fun i => by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun i => (p i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have htop := level_neg_eq_top (b := b) hP
  have hbot := level_add_one_eq_bot (b := b) hP
  have hF := fun u w => level_anti (b := b) (p := p) (u := u) (w := w)
  have h1 := sum_mul_finrank_level_sub b hP fun u => u * degree E
  rw [← Finset.sum_mul, hp, zero_mul] at h1
  rw [eulerTrace_eq_sum hL h hF (fun u v => apply_sub_mem_level hh) (by omega) htop hbot,
    eulerTrace_eq_sum (hL.twist E) _ hF (fun u v => apply_sub_mem_level hh) (by omega) htop hbot]
  congr 1
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h1]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← twist_restrict, ← twist_restrict, chi_twist_eq (hL.restrict _),
    chi_twist_eq (hL.restrict _), Int.cast_id]
  ring

end Basis

end SatakeTheory.CoarseFunctor.Lambda
