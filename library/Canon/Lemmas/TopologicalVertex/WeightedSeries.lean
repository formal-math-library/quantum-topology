/-
Generating series of weighted types and their coefficientwise limits.
-/
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Generating series of weighted types

A weight `u : α → ℤ` is admissible when there are finitely many elements below every bound.  Its
generating series is then the Laurent series `∑ a, t ^ u a` over `ℚ`.  Products of types go to
products of series, and the series of an exhausting sequence of subtypes converge coefficientwise.

## Main results

* `TopologicalVertex.series_prod`: the series of a product.
* `TopologicalVertex.IsLimit.mul`: limits of sequences bounded below multiply.
* `TopologicalVertex.isLimit_series_subtype`: exhaustion by subtypes.
-/

noncomputable section

open Filter HahnSeries

namespace TopologicalVertex

variable {α β : Type*} {u : α → ℤ} {v : β → ℤ}

/-- A weight with finitely many elements below each bound. -/
def Admissible (u : α → ℤ) : Prop :=
  ∀ n, {a | u a ≤ n}.Finite

/-- An admissible weight is bounded below. -/
theorem Admissible.exists_lower_bound (hu : Admissible u) : ∃ m, ∀ a, m ≤ u a := by
  obtain ⟨m, hm⟩ := ((hu 0).image u).bddBelow
  refine ⟨min m 0, fun a => ?_⟩
  rcases le_total (u a) 0 with h | h
  · exact (min_le_left _ _).trans (hm ⟨a, h, rfl⟩)
  · exact (min_le_right _ _).trans h

/-- Every weight on a finite type is admissible. -/
theorem admissible_of_finite [Finite α] (u : α → ℤ) : Admissible u := fun _ => Set.toFinite _

/-- The weight of a pair, the sum of two admissible weights, is admissible. -/
theorem Admissible.prod (hu : Admissible u) (hv : Admissible v) :
    Admissible fun p : α × β => u p.1 + v p.2 := fun n => by
  obtain ⟨a, ha⟩ := hu.exists_lower_bound
  obtain ⟨b, hb⟩ := hv.exists_lower_bound
  refine ((hu (n - b)).prod (hv (n - a))).subset fun p hp => ?_
  simp only [Set.mem_ofPred_eq] at hp
  have := ha p.1
  have := hb p.2
  exact ⟨show u p.1 ≤ n - b by omega, show v p.2 ≤ n - a by omega⟩

/-- A weight pulled back along an injection stays admissible. -/
theorem Admissible.comp (hu : Admissible u) {f : β → α} (hf : Function.Injective f) :
    Admissible fun b => u (f b) :=
  fun n => Set.Finite.preimage (f := f) hf.injOn (hu n)

/-- A shifted weight stays admissible. -/
theorem Admissible.add_const (hu : Admissible u) (c : ℤ) : Admissible fun a => u a + c :=
  fun n => (hu (n - c)).subset fun a ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    omega

/-- The family of the monomials `t ^ u a`. -/
def monomialFamily (u : α → ℤ) (hu : Admissible u) : SummableFamily ℤ ℚ α where
  toFun a := single (u a) 1
  isPWO_iUnion_support' := by
    obtain ⟨m, hm⟩ := hu.exists_lower_bound
    refine BddBelow.isWF ⟨m, ?_⟩ |>.isPWO
    rintro g ⟨_, ⟨a, rfl⟩, hg⟩
    simpa [support_single_of_ne one_ne_zero] using (support_single_subset hg) ▸ hm a
  finite_co_support' g := (hu g).subset fun a ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    by_contra h
    exact ha (coeff_single_of_ne fun e => h e.ge)

/-- The monomials of a family. -/
@[simp]
theorem monomialFamily_apply (hu : Admissible u) (a : α) :
    monomialFamily u hu a = single (u a) 1 := rfl

open Classical in
/-- The series `∑ a, t ^ u a`; it is `0` if `u` is not admissible. -/
def series (u : α → ℤ) : LaurentSeries ℚ :=
  if hu : Admissible u then (monomialFamily u hu).hsum else 0

/-- The series of an admissible weight as a sum of monomials. -/
theorem series_eq_hsum (hu : Admissible u) : series u = (monomialFamily u hu).hsum :=
  dif_pos hu

/-- The coefficients count the elements of the weight. -/
theorem coeff_series (hu : Admissible u) (n : ℤ) :
    (series u).coeff n = (Nat.card {a // u a = n} : ℚ) := by
  classical
  have hf : {a | u a = n}.Finite := (hu n).subset fun a ha => le_of_eq ha
  rw [series_eq_hsum hu, SummableFamily.coeff_hsum_eq_sum_of_subset (t := hf.toFinset)]
  · rw [Finset.sum_congr rfl fun a ha => ?_, Finset.sum_const, nsmul_one,
      ← Nat.card_eq_card_finite_toFinset hf]
    · rfl
    · rw [monomialFamily_apply, (hf.mem_toFinset.1 ha : u a = n), coeff_single_same]
  · intro a ha
    simp only [monomialFamily_apply] at ha
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra h
    exact ha (coeff_single_of_ne fun e => h e.symm)

/-- Weight-preserving bijections keep the series. -/
theorem series_congr (e : α ≃ β) (h : ∀ a, v (e a) = u a) (hu : Admissible u) :
    Admissible v ∧ series v = series u := by
  have hv : Admissible v := by
    have := hu.comp e.symm.injective
    simpa [← h] using this
  refine ⟨hv, ?_⟩
  rw [series_eq_hsum hv, series_eq_hsum hu, ← SummableFamily.hsum_equiv e (monomialFamily u hu)]
  congr 1
  ext b : 1
  change single (v b) 1 = monomialFamily u hu (e.symm b)
  rw [monomialFamily_apply, ← h, e.apply_symm_apply]

/-- The series of a finite type. -/
theorem series_eq_sum [Fintype α] (u : α → ℤ) : series u = ∑ a, single (u a) (1 : ℚ) := by
  classical
  ext n
  rw [coeff_series (admissible_of_finite u), HahnSeries.coeff_sum, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp only [coeff_single, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> first | rfl | omega

/-- The series of a product is the product of the series. -/
theorem series_prod (hu : Admissible u) (hv : Admissible v) :
    series (fun p : α × β => u p.1 + v p.2) = series u * series v := by
  rw [series_eq_hsum hu, series_eq_hsum hv, series_eq_hsum (hu.prod hv),
    ← SummableFamily.hsum_mul]
  congr 1
  ext p : 1
  change single (u p.1 + v p.2) 1 = single (u p.1) (1 : ℚ) * single (v p.2) 1
  rw [single_mul_single, one_mul]

/-- Shifting the weight multiplies by a monomial. -/
theorem series_add_const (hu : Admissible u) (c : ℤ) :
    series (fun a => u a + c) = series u * single c 1 := by
  have h := series_prod hu (admissible_of_finite fun _ : Unit => c)
  rw [series_eq_sum (fun _ : Unit => c), Fintype.sum_unique] at h
  rw [← h]
  exact (series_congr (Equiv.prodPUnit α) (fun _ => rfl) (hu.prod (admissible_of_finite fun _ : Unit => c))).2

/-- A finite union of admissible weights is admissible. -/
theorem Admissible.sigma {ι : Type*} [Finite ι] {γ : ι → Type*} {w : ∀ i, γ i → ℤ}
    (hw : ∀ i, Admissible (w i)) : Admissible fun p : Σ i, γ i => w p.1 p.2 := fun n => by
  refine (Set.finite_iUnion fun i => (hw i n).image (Sigma.mk i)).subset ?_
  rintro ⟨i, a⟩ h
  exact Set.mem_iUnion.2 ⟨i, a, h, rfl⟩

/-- The series of a finite union is the sum of the series. -/
theorem series_sigma {ι : Type*} [Fintype ι] {γ : ι → Type*} {w : ∀ i, γ i → ℤ}
    (hw : ∀ i, Admissible (w i)) :
    series (fun p : Σ i, γ i => w p.1 p.2) = ∑ i, series (w i) := by
  ext n
  have : ∀ i, Finite {a // w i a = n} := fun i =>
    ((hw i n).subset fun a ha => le_of_eq ha).to_subtype
  rw [coeff_series (Admissible.sigma hw), HahnSeries.coeff_sum,
    Finset.sum_congr rfl fun i _ => coeff_series (hw i) n, ← Nat.cast_sum, ← Nat.card_sigma]
  exact congrArg _ (Nat.card_congr
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩ })

/-! ### Coefficientwise limits -/

/-- The sequence `f` converges coefficientwise to `g`. -/
def IsLimit (f : ℕ → LaurentSeries ℚ) (g : LaurentSeries ℚ) : Prop :=
  ∀ n, ∀ᶠ N in atTop, (f N).coeff n = g.coeff n

/-- The sequence `f` has no coefficient below a fixed degree. -/
def BoundedBelow (f : ℕ → LaurentSeries ℚ) : Prop :=
  ∃ m, ∀ N, ∀ n < m, (f N).coeff n = 0

/-- Limits are unique. -/
theorem IsLimit.unique {f : ℕ → LaurentSeries ℚ} {g g' : LaurentSeries ℚ} (h : IsLimit f g)
    (h' : IsLimit f g') : g = g' := by
  ext n
  obtain ⟨N, hN, hN'⟩ := ((h n).and (h' n)).exists
  rw [← hN, hN']

/-- A constant sequence converges. -/
theorem isLimit_const (g : LaurentSeries ℚ) : IsLimit (fun _ => g) g :=
  fun _ => Eventually.of_forall fun _ => rfl

/-- A constant sequence is bounded below. -/
theorem boundedBelow_const (g : LaurentSeries ℚ) : BoundedBelow fun _ => g :=
  ⟨g.order, fun _ _ hn => coeff_eq_zero_of_lt_order hn⟩

/-- A sequence that agrees with a convergent one eventually converges to the same limit. -/
theorem IsLimit.congr' {f f' : ℕ → LaurentSeries ℚ} {g : LaurentSeries ℚ} (h : IsLimit f g)
    (he : ∀ᶠ N in atTop, f N = f' N) : IsLimit f' g := fun n => by
  filter_upwards [h n, he] with N hN hN'
  rwa [← hN']

/-- Limits add. -/
theorem IsLimit.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → LaurentSeries ℚ}
    {g : ι → LaurentSeries ℚ} (h : ∀ i ∈ s, IsLimit (f i) (g i)) :
    IsLimit (fun N => ∑ i ∈ s, f i N) (∑ i ∈ s, g i) := fun n => by
  filter_upwards [(eventually_all_finset s).2 fun i hi => h i hi n] with N hN
  rw [HahnSeries.coeff_sum, HahnSeries.coeff_sum, Finset.sum_congr rfl hN]

/-- A coefficient of a product of series bounded below, as a sum over an interval. -/
theorem coeff_mul_eq_sum_Icc {a b : LaurentSeries ℚ} {m m' : ℤ} (ha : ∀ n < m, a.coeff n = 0)
    (hb : ∀ n < m', b.coeff n = 0) (n : ℤ) :
    (a * b).coeff n = ∑ i ∈ Finset.Icc m (n - m'), a.coeff i * b.coeff (n - i) := by
  classical
  rw [HahnSeries.coeff_mul]
  refine (Finset.sum_of_injOn Prod.fst ?_ ?_ ?_ ?_)
  · intro p hp q hq h
    simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hp hq
    exact Prod.ext h (by omega)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_antidiagonal, HahnSeries.mem_support] at hp
    have h1 : m ≤ p.1 := not_lt.1 fun h => hp.1 (ha _ h)
    have h2 : m' ≤ p.2 := not_lt.1 fun h => hp.2.1 (hb _ h)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  · intro i _ hi
    by_contra h
    refine hi ⟨(i, n - i), ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_antidiagonal, HahnSeries.mem_support]
    exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, by omega⟩
  · intro p hp
    simp only [Finset.mem_antidiagonal] at hp
    rw [show n - p.1 = p.2 by omega]

/-- Limits of sequences bounded below multiply. -/
theorem IsLimit.mul {f f' : ℕ → LaurentSeries ℚ} {g g' : LaurentSeries ℚ} (h : IsLimit f g)
    (h' : IsLimit f' g') (hb : BoundedBelow f) (hb' : BoundedBelow f') :
    IsLimit (fun N => f N * f' N) (g * g') := fun n => by
  obtain ⟨m, hm⟩ := hb
  obtain ⟨m', hm'⟩ := hb'
  have hg : ∀ k < m, g.coeff k = 0 := fun k hk => by
    obtain ⟨N, hN⟩ := (h k).exists
    rw [← hN, hm N k hk]
  have hg' : ∀ k < m', g'.coeff k = 0 := fun k hk => by
    obtain ⟨N, hN⟩ := (h' k).exists
    rw [← hN, hm' N k hk]
  filter_upwards [(eventually_all_finset (Finset.Icc m (n - m'))).2
    fun i _ => (h i).and (h' (n - i))] with N hN
  rw [coeff_mul_eq_sum_Icc (hm N) (hm' N), coeff_mul_eq_sum_Icc hg hg']
  exact Finset.sum_congr rfl fun i hi => by rw [(hN i hi).1, (hN i hi).2]

/-- A product of sequences bounded below is bounded below. -/
theorem BoundedBelow.mul {f f' : ℕ → LaurentSeries ℚ} (hb : BoundedBelow f)
    (hb' : BoundedBelow f') : BoundedBelow fun N => f N * f' N := by
  obtain ⟨m, hm⟩ := hb
  obtain ⟨m', hm'⟩ := hb'
  refine ⟨m + m', fun N n hn => ?_⟩
  rw [coeff_mul_eq_sum_Icc (hm N) (hm' N), Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- A finite sum of sequences bounded below is bounded below. -/
theorem BoundedBelow.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → LaurentSeries ℚ}
    (h : ∀ i ∈ s, BoundedBelow (f i)) : BoundedBelow fun N => ∑ i ∈ s, f i N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun N n _ => by simp⟩
  | insert a s ha ih =>
    obtain ⟨m, hm⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨m', hm'⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min m m', fun N n hn => ?_⟩
    dsimp only at hm' ⊢
    rw [Finset.sum_insert ha, HahnSeries.coeff_add, hm N n (lt_of_lt_of_le hn (min_le_left _ _)),
      hm' N n (lt_of_lt_of_le hn (min_le_right _ _)), add_zero]

/-- The series of an exhausting sequence of subtypes converge to the series of the type. -/
theorem isLimit_series_subtype (hu : Admissible u) (p : ℕ → α → Prop)
    (hp : ∀ a, ∀ᶠ N in atTop, p N a) :
    IsLimit (fun N => series fun a : {a // p N a} => u a.1) (series u) := fun n => by
  have hf : {a | u a = n}.Finite := (hu n).subset fun a ha => le_of_eq ha
  filter_upwards [(eventually_all_finset hf.toFinset).2 fun a _ => hp a] with N hN
  rw [coeff_series (hu.comp Subtype.val_injective), coeff_series hu]
  exact congrArg _ (Nat.card_congr
    { toFun := fun a => ⟨a.1.1, a.2⟩
      invFun := fun a => ⟨⟨a.1, hN a.1 (hf.mem_toFinset.2 a.2)⟩, a.2⟩ })

/-- The series of the subtypes of an admissible type are uniformly bounded below. -/
theorem boundedBelow_series_subtype (hu : Admissible u) (p : ℕ → α → Prop) :
    BoundedBelow fun N => series fun a : {a // p N a} => u a.1 := by
  obtain ⟨m, hm⟩ := hu.exists_lower_bound
  refine ⟨m, fun N n hn => ?_⟩
  rw [coeff_series (hu.comp Subtype.val_injective)]
  have : IsEmpty {a : {a // p N a} // u a.1 = n} := ⟨fun a => by
    have h1 := hm a.1.1
    have h2 := a.2
    omega⟩
  simp

end TopologicalVertex
