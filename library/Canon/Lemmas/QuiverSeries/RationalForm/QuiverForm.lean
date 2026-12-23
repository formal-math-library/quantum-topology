import Canon.Lemmas.QuiverSeries.RationalForm.Pochhammer
import Canon.Lemmas.QuiverSeries.RationalForm.QuadMonomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Families in quiver form

A family indexed by `g : σ → ℕ` is in quiver form when it is a sum over exponent vectors
`d : ι → ℕ`, each vertex `i` counted in the class `w i : σ`, of a monomial with linear and
quadratic exponents divided by `∏ (q²; q²)_{d_i}`. Such families are closed under multiplication
by monomials, under merging classes, and under splitting a class along the coefficients of a
q-Pochhammer symbol.
-/

open Finset

namespace QuiverSeries

variable {ι κ σ τ : Type*}

/-- The total of `d` in each class of `w`. -/
def classSum [Fintype ι] [DecidableEq σ] (w : ι → σ) (d : ι → ℕ) (s : σ) : ℕ :=
  ∑ i with w i = s, d i

/-- The vectors with prescribed totals in the classes of `w`. -/
def classFiber [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] (w : ι → σ) (g : σ → ℕ) :
    Finset (ι → ℕ) :=
  (Fintype.piFinset fun i => range (g (w i) + 1)).filter fun d => classSum w d = g

/-- Membership in a fibre of `classSum`. -/
theorem mem_classFiber [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {w : ι → σ}
    {g : σ → ℕ} {d : ι → ℕ} : d ∈ classFiber w g ↔ classSum w d = g := by
  simp only [classFiber, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨fun i => ?_, h⟩⟩
  rw [← h]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)

/-- Each class total is a linear form. -/
theorem isLinForm_classSum [Fintype ι] [DecidableEq σ] (w : ι → σ) (s : σ) :
    IsLinForm fun d : ι → ℕ => (classSum w d s : ℤ) := by
  simp only [classSum, Nat.cast_sum]
  exact IsLinForm.sum _ fun i _ => IsLinForm.coord i

/-- The class totals of a composite are the class totals of the class totals. -/
theorem classSum_comp [Fintype ι] [Fintype σ] [DecidableEq σ] [DecidableEq τ] (w : ι → σ)
    (φ : σ → τ) (d : ι → ℕ) : classSum φ (classSum w d) = classSum (fun i => φ (w i)) d := by
  funext t
  simp only [classSum, Finset.sum_filter]
  rw [← Finset.sum_fiberwise univ w (fun i => if φ (w i) = t then d i else 0)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_filter]
  by_cases hs : φ s = t
  · rw [if_pos hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = s <;> simp [hi, hs]
  · rw [if_neg hs]
    exact (Finset.sum_eq_zero fun i _ => by by_cases hi : w i = s <;> simp [hi, hs]).symm

/-- Summing over the fibre of a composite, fibre by fibre. -/
theorem sum_classFiber_comp [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] {M : Type*} [AddCommMonoid M] (w : ι → σ) (φ : σ → τ) (h : τ → ℕ)
    (F : (ι → ℕ) → M) : ∑ g ∈ classFiber φ h, ∑ d ∈ classFiber w g, F d =
      ∑ d ∈ classFiber (fun i => φ (w i)) h, F d := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr (Finset.ext fun d => ?_) fun _ _ => rfl
    simp [mem_classFiber, classSum_comp]
  · intro g _ g' _ hne
    exact Finset.disjoint_left.2 fun d hd hd' =>
      hne ((mem_classFiber.1 hd).symm.trans (mem_classFiber.1 hd'))

/-- The class map that merges the extra class `none` into the class `s₀`. -/
def mergeInto (s₀ : σ) : Option σ → σ := fun o => o.getD s₀

/-- The grade obtained from `g` by moving `u` out of the class `s₀` into the extra class. -/
def moveOut [DecidableEq σ] (s₀ : σ) (g : σ → ℕ) (u : ℕ) : Option σ → ℕ :=
  fun o => o.elim u (Function.update g s₀ (g s₀ - u))

/-- The totals after merging the extra class into `s₀`. -/
theorem classSum_mergeInto [Fintype σ] [DecidableEq σ] (s₀ : σ) (g' : Option σ → ℕ) (s : σ) :
    classSum (mergeInto s₀) g' s = g' (some s) + if s = s₀ then g' none else 0 := by
  rw [classSum, Finset.sum_filter, Fintype.sum_option, add_comm]
  congr 1
  · exact (Finset.sum_eq_single_of_mem s (Finset.mem_univ s)
      fun i _ hi => if_neg (show ¬mergeInto s₀ (some i) = s from hi)).trans (if_pos rfl)
  · exact if_congr ⟨Eq.symm, Eq.symm⟩ rfl rfl

/-- Summing over the ways to move part of one class into an extra class. -/
theorem sum_classFiber_mergeInto [Fintype σ] [DecidableEq σ] {M : Type*} [AddCommMonoid M]
    (s₀ : σ) (g : σ → ℕ) (F : (Option σ → ℕ) → M) :
    ∑ g' ∈ classFiber (mergeInto s₀) g, F g' = ∑ u ∈ range (g s₀ + 1), F (moveOut s₀ g u) := by
  refine Finset.sum_nbij' (fun g' => g' none) (moveOut s₀ g) (fun g' hg' => ?_) (fun u hu => ?_)
    (fun g' hg' => ?_) (fun u _ => rfl) (fun g' hg' => ?_)
  · have h := congrFun (mem_classFiber.1 hg') s₀
    rw [classSum_mergeInto, if_pos rfl] at h
    simp only [mem_range]; omega
  · refine mem_coe.2 (mem_classFiber.2 (funext fun s => ?_))
    have := mem_range.1 hu
    rw [classSum_mergeInto]
    by_cases hs : s = s₀
    · subst hs
      simp [moveOut]
      omega
    · simp [moveOut, hs]
  all_goals
    have h := mem_classFiber.1 hg'
    have e : moveOut s₀ g (g' none) = g' := by
      funext o
      rcases o with _ | s
      · rfl
      · have := congrFun h s
        rw [classSum_mergeInto] at this
        by_cases hs : s = s₀
        · subst hs
          simp [moveOut] at this ⊢
          omega
        · simp [moveOut, hs] at this ⊢
          omega
  · exact e
  · rw [e]

variable {K : Type*} [Field K]

/-- `∏ (q²; q²)_{d_i}⁻¹`. -/
noncomputable def quiverWeight [Fintype ι] (q : K) (d : ι → ℕ) : K :=
  ∏ i, (qPochhammerSelf (q ^ 2) (d i))⁻¹

/-- A family in quiver form, indexed by the totals of the summation indices in each class. -/
def IsQuiverFamily [Fintype σ] [DecidableEq σ] (q a : K) (F : (σ → ℕ) → K) : Prop :=
  ∃ (m : ℕ) (w : Fin m → σ) (μ : (Fin m → ℕ) → K), IsQuadMonomial q a μ ∧
    ∀ g, F g = ∑ d ∈ classFiber w g, μ d * quiverWeight q d

variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {q a : K}

/-- A sum over any finite type of vertices is in quiver form. -/
theorem IsQuiverFamily.of_fintype [Fintype ι] [DecidableEq ι] {F : (σ → ℕ) → K} (w : ι → σ)
    {μ : (ι → ℕ) → K} (hμ : IsQuadMonomial q a μ)
    (h : ∀ g, F g = ∑ d ∈ classFiber w g, μ d * quiverWeight q d) : IsQuiverFamily q a F := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => w (e.symm k), fun d => μ fun i => d (e i),
    hμ.comp fun i => IsLinForm.coord (e i), fun g => ?_⟩
  have key : ∀ d : ι → ℕ, classSum (fun k => w (e.symm k)) (fun k => d (e.symm k)) =
      classSum w d := fun d => funext fun s => by
    simp only [classSum, Finset.sum_filter]
    exact Equiv.sum_comp e.symm fun i => if w i = s then d i else 0
  rw [h]
  refine Finset.sum_nbij' (fun d k => d (e.symm k)) (fun d i => d (e i)) (fun d hd => ?_)
    (fun d hd => ?_) (fun d _ => by simp) (fun d _ => by simp) (fun d _ => ?_)
  · exact mem_coe.2 (mem_classFiber.2 ((key d).trans (mem_classFiber.1 hd)))
  · refine mem_coe.2 (mem_classFiber.2 ((key _).symm.trans ?_))
    simpa using mem_classFiber.1 hd
  · simp only [Equiv.symm_apply_apply, quiverWeight]
    congr 1
    exact (Equiv.prod_comp e.symm fun i => (qPochhammerSelf (q ^ 2) (d i))⁻¹).symm

/-- Quiver families survive multiplication by a monomial in the class totals. -/
theorem IsQuiverFamily.monomial_mul (hq : q ≠ 0) (ha : a ≠ 0) {F : (σ → ℕ) → K} {ν : (σ → ℕ) → K}
    (hF : IsQuiverFamily q a F) (hν : IsQuadMonomial q a ν) :
    IsQuiverFamily q a fun g => ν g * F g := by
  obtain ⟨m, w, μ, hμ, h⟩ := hF
  refine ⟨m, w, _, (hν.comp (isLinForm_classSum w)).mul hq ha hμ, fun g => ?_⟩
  simp only [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mem_classFiber.1 hd, mul_assoc]

/-- Quiver families survive merging classes. -/
theorem IsQuiverFamily.push {F : (σ → ℕ) → K} (φ : σ → τ) (hF : IsQuiverFamily q a F) :
    IsQuiverFamily q a fun g => ∑ g' ∈ classFiber φ g, F g' := by
  obtain ⟨m, w, μ, hμ, h⟩ := hF
  refine ⟨m, fun i => φ (w i), μ, hμ, fun g => ?_⟩
  simp only [h]
  exact sum_classFiber_comp w φ g _

/-- An integer power with a sum as exponent is a product of powers. -/
theorem zpow_sum {α : Type*} {t : Finset α} {b : K} (hb : b ≠ 0) (e : α → ℤ) :
    b ^ ∑ x ∈ t, e x = ∏ x ∈ t, b ^ e x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [sum_insert hx, prod_insert hx, zpow_add₀ hb, ih]

/-- The classes after a copy of every vertex of the class `s₀` is put into an extra class. -/
def copyClass (w : ι → σ) (s₀ : σ) : ι ⊕ {i // w i = s₀} → Option σ :=
  Sum.elim (fun i => some (w i)) fun _ => none

/-- Splitting one class: a sum over the vectors with given class totals, times the Gaussian binomial
coefficient that splits the total of the class `s₀`, is a sum over vectors with a copy of every
vertex of `s₀` in an extra class. -/
theorem sum_classFiber_mul_gauss (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) {m : ℕ}
    (w : Fin m → σ) (s₀ : σ) (μ : (Fin m → ℕ) → K) (g' : Option σ → ℕ) :
    (∑ d ∈ classFiber w (classSum (mergeInto s₀) g'), μ d * quiverWeight q d) *
        (qPochhammerSelf (q ^ 2) (g' none + g' (some s₀)) /
          (qPochhammerSelf (q ^ 2) (g' none) * qPochhammerSelf (q ^ 2) (g' (some s₀)))) =
      ∑ D ∈ classFiber (copyClass w s₀) g', μ (classSum (Sum.elim id (↑)) D) *
        q ^ (2 * ∑ x : {i // w i = s₀},
          D (.inr x) * ∑ l with l < (x : Fin m) ∧ w l = s₀, D (.inl l)) * quiverWeight q D := by
  classical
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by
    rw [← pow_mul]; exact hq _ (by omega)
  set g := classSum (mergeInto s₀) g' with hg
  have hgs : g' none + g' (some s₀) = g s₀ := by
    rw [hg, classSum_mergeInto, if_pos rfl, add_comm]
  set tot : (Fin m ⊕ {i : Fin m // w i = s₀} → ℕ) → Fin m → ℕ := classSum (Sum.elim id (↑))
    with htot
  have htot' : ∀ (D : Fin m ⊕ {i : Fin m // w i = s₀} → ℕ) i, tot D i =
      D (.inl i) + ∑ x : {i : Fin m // w i = s₀}, if (x : Fin m) = i then D (.inr x) else 0 :=
    fun D i => by
      rw [htot, classSum, Finset.sum_filter, Fintype.sum_sum_type]
      exact congrArg (· + _) ((Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        fun j _ hj => if_neg hj).trans (if_pos rfl))
  have hrest : ∀ (D : Fin m ⊕ {i : Fin m // w i = s₀} → ℕ) (x : {i : Fin m // w i = s₀}),
      tot D x = D (.inl x) + D (.inr x) := fun D x => by
    simp [htot', ← Subtype.ext_iff]
  have hout : ∀ (D : Fin m ⊕ {i : Fin m // w i = s₀} → ℕ) (i : Fin m), w i ≠ s₀ →
      tot D i = D (.inl i) := fun D i hi => by
    rw [htot', Nat.add_eq_left]
    exact Finset.sum_eq_zero fun x _ => if_neg fun hx : (x : Fin m) = i => hi (hx ▸ x.2)
  have hD : ∀ (D : Fin m ⊕ {i : Fin m // w i = s₀} → ℕ) s,
      classSum (copyClass w s₀) D (some s) = classSum w (fun i => D (.inl i)) s := fun D s => by
    rw [classSum, classSum, Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter]
    simp [copyClass]
  have hN : ∀ (D : Fin m ⊕ {i : Fin m // w i = s₀} → ℕ),
      classSum (copyClass w s₀) D none = ∑ x, D (.inr x) := fun D => by
    rw [classSum, Finset.sum_filter, Fintype.sum_sum_type]
    simp [copyClass]
  have hsub : ∀ f : Fin m → ℕ,
      ∑ x : {i : Fin m // w i = s₀}, f x = ∑ i with w i = s₀, f i := fun f =>
    (Finset.sum_subtype _ (by simp) f).symm
  have hsplit : ∀ d ∈ classFiber w g, μ d * quiverWeight q d *
      (qPochhammerSelf (q ^ 2) (g' none + g' (some s₀)) /
          (qPochhammerSelf (q ^ 2) (g' none) * qPochhammerSelf (q ^ 2) (g' (some s₀)))) =
      ∑ c ∈ (Fintype.piFinset fun i => range ((if w i = s₀ then d i else 0) + 1)).filter
        (fun c => ∑ i, c i = g' none), μ d * quiverWeight q d *
          ∏ i, qPochhammerSelf (q ^ 2) (if w i = s₀ then d i else 0) /
            (qPochhammerSelf (q ^ 2) (c i) *
              qPochhammerSelf (q ^ 2) ((if w i = s₀ then d i else 0) - c i)) *
          (q ^ 2) ^ (c i * ∑ l with l < i, ((if w l = s₀ then d l else 0) - c l)) :=
    fun d hd => by
      rw [qPochhammerSelf_div_sum hp (pow_ne_zero 2 hq0) (fun i => if w i = s₀ then d i else 0)
        (by rw [hgs, ← Finset.sum_filter, ← mem_classFiber.1 hd]; rfl), Finset.mul_sum]
  rw [Finset.sum_mul, Finset.sum_congr rfl hsplit, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : (_ : Fin m → ℕ) × (Fin m → ℕ) =>
      Sum.elim (fun i => p.1 i - p.2 i) fun x : {i : Fin m // w i = s₀} => p.2 x)
    (fun D => ⟨tot D, fun i => if hi : w i = s₀ then D (.inr ⟨i, hi⟩) else 0⟩)
    (fun p hp' => ?_) (fun D hD' => ?_) (fun p hp' => ?_) (fun D _ => ?_) (fun p hp' => ?_)
  · simp only [mem_sigma, mem_classFiber, mem_filter, Fintype.mem_piFinset, mem_range,
      Nat.lt_succ_iff] at hp' ⊢
    obtain ⟨hd, hc, hu⟩ := hp'
    have hc0 : ∀ i, w i ≠ s₀ → p.2 i = 0 := fun i hi => by simpa [hi] using hc i
    have hu' : ∑ i with w i = s₀, p.2 i = g' none := by
      rw [← hu, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases hi : w i = s₀ <;> simp [hi, hc0 i]
    funext o
    rcases o with _ | s
    · rw [hN]; simpa [hsub] using hu'
    · have hs := congrFun hd s
      rw [hg, classSum_mergeInto] at hs
      rw [hD]
      simp only [classSum, Sum.elim_inl] at hs ⊢
      have hadd : (∑ i with w i = s, (p.1 i - p.2 i)) + ∑ i with w i = s, p.2 i =
          ∑ i with w i = s, p.1 i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel ?_
        by_cases hi : w i = s₀
        · simpa [hi] using hc i
        · simp [hc0 i hi]
      by_cases hss : s = s₀
      · subst hss
        rw [if_pos rfl] at hs
        omega
      · rw [if_neg hss] at hs
        have : ∑ i with w i = s, p.2 i = 0 := Finset.sum_eq_zero fun i hi =>
          hc0 i (by rw [(mem_filter.1 hi).2]; exact hss)
        omega
  · simp only [mem_sigma, mem_classFiber, mem_filter, Fintype.mem_piFinset, mem_range,
      Nat.lt_succ_iff] at hD' ⊢
    refine ⟨funext fun s => ?_, fun i => ?_, ?_⟩
    · rw [hg, classSum_mergeInto, ← congrFun hD' (some s), ← congrFun hD' none, hD, hN]
      simp only [classSum]
      by_cases hss : s = s₀
      · subst hss
        rw [if_pos rfl, ← hsub fun i => tot D i, ← hsub fun i => D (.inl i),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => hrest D x
      · rw [if_neg hss, add_zero]
        exact Finset.sum_congr rfl fun i hi => hout D i (by rw [(mem_filter.1 hi).2]; exact hss)
    · by_cases hi : w i = s₀
      · rw [dif_pos hi, if_pos hi, hrest D ⟨i, hi⟩]; omega
      · simp [hi]
    · rw [← congrFun hD' none, hN]
      refine Eq.trans ?_ ((hsub fun i => if hi : w i = s₀ then D (.inr ⟨i, hi⟩) else 0).symm.trans
        (Finset.sum_congr rfl fun x _ => by simp [x.2]))
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by by_cases hi : w i = s₀ <;> simp [hi]
  · simp only [mem_sigma, mem_classFiber, mem_filter, Fintype.mem_piFinset, mem_range,
      Nat.lt_succ_iff] at hp'
    obtain ⟨-, hc, -⟩ := hp'
    obtain ⟨d, c⟩ := p
    refine Sigma.ext (funext fun i => ?_) (heq_of_eq (funext fun i => ?_))
    · dsimp only
      by_cases hi : w i = s₀
      · rw [hrest _ ⟨i, hi⟩]
        have := hc i
        simp [hi] at this ⊢
        omega
      · rw [hout _ i hi]
        have := hc i
        simp [hi] at this ⊢
        omega
    · by_cases hi : w i = s₀
      · simp [hi]
      · have := hc i
        simp [hi] at this ⊢
        omega
  · funext x
    rcases x with i | x
    · by_cases hi : w i = s₀
      · simp [hi, hrest D ⟨i, hi⟩]
      · simp [hi, hout D i hi]
    · simp [x.2]
  · simp only [mem_sigma, mem_classFiber, mem_filter, Fintype.mem_piFinset, mem_range,
      Nat.lt_succ_iff] at hp'
    obtain ⟨-, hc, -⟩ := hp'
    obtain ⟨d, c⟩ := p
    have hc0 : ∀ i, w i ≠ s₀ → c i = 0 := fun i hi => by simpa [hi] using hc i
    have hle : ∀ i, c i ≤ d i := fun i => by
      by_cases hi : w i = s₀
      · simpa [hi] using hc i
      · simp [hc0 i hi]
    set D : Fin m ⊕ {i : Fin m // w i = s₀} → ℕ :=
      Sum.elim (fun i => d i - c i) fun x : {i : Fin m // w i = s₀} => c x with hDdef
    have htd : tot D = d := funext fun i => by
      by_cases hi : w i = s₀
      · rw [hrest D ⟨i, hi⟩]; simp [hDdef]; exact Nat.sub_add_cancel (hle i)
      · rw [hout D i hi]; simp [hDdef, hc0 i hi]
    simp only [htd]
    have hprod : ∀ G : Fin m → K, (∀ i, w i ≠ s₀ → G i = 1) →
        ∏ i, G i = ∏ x : {i : Fin m // w i = s₀}, G x := fun G hG => by
      rw [← Finset.prod_subtype (univ.filter fun i => w i = s₀) (by simp) G]
      exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => hG i (by simpa using hi)).symm
    have hne := qPochhammerSelf_ne_zero hp
    have hW : quiverWeight q D = quiverWeight q d * ∏ x : {i : Fin m // w i = s₀},
        qPochhammerSelf (q ^ 2) (d x) / (qPochhammerSelf (q ^ 2) (c x) *
          qPochhammerSelf (q ^ 2) (d x - c x)) := by
      simp only [quiverWeight, hDdef, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [← hprod (fun i => qPochhammerSelf (q ^ 2) (d i) / (qPochhammerSelf (q ^ 2) (c i) *
          qPochhammerSelf (q ^ 2) (d i - c i))) fun i hi => by simp [hc0 i hi, hne],
        ← hprod (fun i => (qPochhammerSelf (q ^ 2) (c i))⁻¹) fun i hi => by simp [hc0 i hi],
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := hne (d i)
      field_simp
    rw [hprod _ fun i hi => by simp [hi, hc0 i hi], hW, Finset.mul_sum,
      ← Finset.prod_pow_eq_pow_sum, mul_assoc, mul_assoc]
    congr 1
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [if_pos x.2, mul_comm, ← pow_mul]
    congr 3
    rw [← Finset.filter_filter, Finset.sum_filter (fun l => w l = s₀)]
    exact congrArg (c x * ·) (Finset.sum_congr rfl fun l _ => by
      by_cases hl : w l = s₀ <;> simp [hl, hDdef, hc0 l])

/-- The coefficients of `(z; q²)_n` as Gaussian binomial coefficients. -/
theorem pochCoeff_add (q : K) (u v : ℕ) : pochCoeff (q ^ 2) (u + v) u =
    (-1) ^ (u : ℤ) * q ^ ((u : ℤ) * u - u) * (qPochhammerSelf (q ^ 2) (u + v) /
      (qPochhammerSelf (q ^ 2) u * qPochhammerSelf (q ^ 2) v)) := by
  have he : 2 * u.choose 2 + u = u * u := by
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith [ih]
  have he' : ((u : ℤ) * u - u) = ((2 * u.choose 2 : ℕ) : ℤ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) he; push_cast at this ⊢; omega
  rw [pochCoeff, if_pos (Nat.le_add_right u v), he', zpow_natCast, zpow_natCast, ← pow_mul,
    Nat.add_sub_cancel_left, mul_div_assoc]

/-- The coefficients of `(z; q²)_n` over `(q²; q²)_n`. -/
theorem pochCoeff_div (hq : ∀ n, 0 < n → q ^ n ≠ 1) {n u : ℕ} (h : u ≤ n) :
    pochCoeff (q ^ 2) n u * (qPochhammerSelf (q ^ 2) n)⁻¹ =
      (-1) ^ (u : ℤ) * q ^ ((u : ℤ) * u - u) *
        ((qPochhammerSelf (q ^ 2) u)⁻¹ * (qPochhammerSelf (q ^ 2) (n - u))⁻¹) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by
    rw [← pow_mul]
    exact hq _ (by omega)
  have := qPochhammerSelf_ne_zero hp (u + v)
  rw [pochCoeff_add, Nat.add_sub_cancel_left]
  field_simp

/-- Splitting one class: a quiver family times the coefficients of `(z; q²)_n`, for the total `n`
of the class, is a quiver family with one more class. -/
theorem IsQuiverFamily.split (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    {F : (σ → ℕ) → K} (hF : IsQuiverFamily q a F) (s₀ : σ) :
    IsQuiverFamily q a fun g' : Option σ → ℕ =>
      F (classSum (mergeInto s₀) g') *
        pochCoeff (q ^ 2) (g' none + g' (some s₀)) (g' none) := by
  obtain ⟨m, w, μ, hμ, h⟩ := hF
  have hE : IsQuadMonomial q a fun D : Fin m ⊕ {i // w i = s₀} → ℕ =>
      q ^ (2 * ∑ x : {i // w i = s₀},
        D (.inr x) * ∑ l with l < (x : Fin m) ∧ w l = s₀, D (.inl l)) := by
    refine .mk .zero .zero (IsQuadExp.sum univ fun (x : {i // w i = s₀}) _ =>
      .twoMul (.coord (Sum.inr x)) (IsLinForm.sum (univ.filter fun l => l < (x : Fin m) ∧ w l = s₀)
        fun l _ => .coord (Sum.inl l))) fun D => ?_
    rw [← zpow_natCast]
    push_cast
    simp only [zpow_zero, one_mul, Finset.mul_sum]
  have hG := IsQuiverFamily.of_fintype (copyClass w s₀)
    ((hμ.comp (isLinForm_classSum (Sum.elim id (↑)))).mul hq0 ha hE) fun g' => by
      exact sum_classFiber_mul_gauss hq hq0 w s₀ μ g'
  have hu := IsLinForm.coord (none : Option σ)
  convert hG.monomial_mul hq0 ha (.mk hu .zero ((IsQuadExp.sq hu).sub (.lin hu)) fun _ => rfl)
    using 2 with g'
  rw [h, pochCoeff_add, zpow_zero, mul_one, mul_left_comm]

end QuiverSeries
