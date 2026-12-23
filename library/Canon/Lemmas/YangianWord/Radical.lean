/-
The simple quotient of the free lowering module and its universal property.
-/
import Canon.Lemmas.YangianWord.Triangular
import Mathlib.Data.Multiset.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The simple module of a highest weight

The radical of the free lowering module consists of the vectors all of whose strings of raising
operators have zero component in the empty word.  The quotient by it is simple, and it is the only
simple module over the triangular relations with the given highest weight, provided that a
combination of the zero modes of the Cartan operators counts the letters.

## Main declarations

* `YangianWord.value B δ rs`: the empty-word component after applying a string of raising modes.
* `YangianWord.radical B δ`: the radical.
* `YangianWord.Irreducible B δ`: the quotient, with operators `qraise`, `qlower`, `qcartan`.
* `YangianWord.lift`: the map to a module with a vector of highest weight.
* `YangianWord.ker_lift`: for a simple module it has kernel the radical.
-/

noncomputable section

open PowerSeries (coeff)
open Finset (antidiagonal)

namespace YangianWord

variable {K : Type*} [CommRing K] {ι : Type*} (B : ι → ι → K) (δ : ι → ℕ → K)

/-- The vectors supported on words with a given multiset of colours. -/
def graded (K : Type*) [CommRing K] {ι : Type*} (μ : Multiset ι) : Submodule K (Word K ι) :=
  Finsupp.supported K K {w | (↑(w.map Prod.fst) : Multiset ι) = μ}

/-- A basis word lies in the part of its colours. -/
theorem single_mem_graded (w : List (ι × ℕ)) (c : K) :
    Finsupp.single w c ∈ graded K (↑(w.map Prod.fst) : Multiset ι) :=
  Finsupp.single_mem_supported K c rfl

/-- An induction principle on a graded part. -/
theorem graded_induction {μ : Multiset ι} {P : Word K ι → Prop} {y : Word K ι}
    (hy : y ∈ graded K μ) (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (single : ∀ w : List (ι × ℕ), (↑(w.map Prod.fst) : Multiset ι) = μ → ∀ c,
      P (Finsupp.single w c)) : P y := by
  classical
  rw [← Finsupp.sum_single y, Finsupp.sum]
  refine Finset.sum_induction _ P add zero fun w hw => single w ?_ _
  exact (Finsupp.mem_supported K y).1 hy hw

/-- A lowering operator adds its colour. -/
theorem lower_mem_graded (j : ι) (s : ℕ) {μ : Multiset ι} {y : Word K ι} (hy : y ∈ graded K μ) :
    lower (j, s) y ∈ graded K (j ::ₘ μ) := by
  refine graded_induction (P := fun z => lower (j, s) z ∈ graded K (j ::ₘ μ)) hy (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) fun w hw c => ?_
  rw [lower_single, ← hw]
  exact single_mem_graded ((j, s) :: w) c

/-- A polynomial lowering operator adds its colour. -/
theorem lowerPoly_mem_graded (j : ι) (q : Polynomial K) {μ : Multiset ι} {y : Word K ι}
    (hy : y ∈ graded K μ) : lowerPoly j q y ∈ graded K (j ::ₘ μ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact add_mem hp hq
  | monomial a c =>
    rw [lowerPoly_monomial]; exact Submodule.smul_mem _ c (lower_mem_graded j a hy)

/-- A Cartan operator preserves the colours. -/
theorem cartan_mem_graded (i : ι) (n : ℕ) {μ : Multiset ι} {y : Word K ι} (hy : y ∈ graded K μ) :
    cartan B δ i n y ∈ graded K μ := by
  have h : ∀ w n, cartanWord B δ i w n ∈ graded K (↑(w.map Prod.fst) : Multiset ι) := by
    intro w
    induction w with
    | nil => intro n; exact single_mem_graded [] _
    | cons a w ih => intro n; exact sum_mem fun p _ => lowerPoly_mem_graded a.1 _ (ih p.2)
  refine graded_induction (P := fun z => cartan B δ i n z ∈ graded K μ) hy (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) fun w hw c => ?_
  rw [← Finsupp.smul_single_one, map_smul, cartan_single, ← hw]
  exact Submodule.smul_mem _ c (h w n)

/-- The component in the empty word of a lowered vector vanishes. -/
theorem lowerPoly_apply_nil (j : ι) (q : Polynomial K) (y : Word K ι) :
    lowerPoly j q y [] = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, Finsupp.add_apply, hp, hq, add_zero]
  | monomial a c =>
    rw [lowerPoly_monomial, LinearMap.smul_apply, Finsupp.smul_apply, lower,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range, smul_zero]
    simp

/-- The empty-word component of a Cartan operator. -/
theorem cartan_apply_nil (i : ι) (n : ℕ) (y : Word K ι) :
    cartan B δ i n y [] = coeff n (series δ i) * y [] := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb, mul_add]
  | single w c =>
    rw [← Finsupp.smul_single_one, map_smul, cartan_single, Finsupp.smul_apply]
    cases w with
    | nil => simp [cartanWord, mul_comm]
    | cons a w => simp [cartanWord, Finsupp.finsetSum_apply, lowerPoly_apply_nil]

variable [DecidableEq ι]

/-- A raising operator removes its colour, and kills the parts without it. -/
theorem raise_mem_graded (i : ι) (r : ℕ) {μ : Multiset ι} {y : Word K ι} (hy : y ∈ graded K μ) :
    raise B δ i r y ∈ graded K (μ.erase i) ∧ (i ∉ μ → raise B δ i r y = 0) := by
  refine graded_induction
    (P := fun z => raise B δ i r z ∈ graded K (μ.erase i) ∧ (i ∉ μ → raise B δ i r z = 0)) hy
    (by simp) (fun a b ha hb => ⟨by rw [map_add]; exact add_mem ha.1 hb.1,
      fun h => by rw [map_add, ha.2 h, hb.2 h, add_zero]⟩) fun w hw c => ?_
  suffices raise B δ i r (Finsupp.single w 1) ∈ graded K (μ.erase i) ∧
      (i ∉ μ → raise B δ i r (Finsupp.single w 1) = 0) by
    rw [← Finsupp.smul_single_one, map_smul]
    exact ⟨Submodule.smul_mem _ c this.1, fun h => by rw [this.2 h, smul_zero]⟩
  subst hw
  clear hy
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨j, s⟩ := a
    simp only [List.map_cons, ← Multiset.cons_coe]
    rw [← lower_single, raise_lower]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, Multiset.erase_cons_head]
      refine ⟨add_mem ?_ (cartan_mem_graded B δ i _ (single_mem_graded w 1)),
        fun hi => absurd (Multiset.mem_cons_self _ _) hi⟩
      by_cases hm : i ∈ (↑(w.map Prod.fst) : Multiset ι)
      · rw [← Multiset.cons_erase hm]; exact lower_mem_graded i s ih.1
      · rw [ih.2 hm, map_zero]; exact zero_mem _
    · rw [if_neg h, add_zero, Multiset.erase_cons_tail _ (Ne.symm h)]
      exact ⟨lower_mem_graded j s ih.1, fun hi => by
        rw [ih.2 (fun hm => hi (Multiset.mem_cons_of_mem hm)), map_zero]⟩

/-- The empty-word component after applying the raising modes of `rs`, the first one first. -/
def value : List (ι × ℕ) → Word K ι →ₗ[K] K
  | [] => Finsupp.lapply []
  | a :: rs => value rs ∘ₗ raise B δ a.1 a.2

@[simp] theorem value_nil (y : Word K ι) : value B δ [] y = y [] := rfl

@[simp] theorem value_cons (a : ι × ℕ) (rs : List (ι × ℕ)) (y : Word K ι) :
    value B δ (a :: rs) y = value B δ rs (raise B δ a.1 a.2 y) := rfl

/-- A value vanishes unless the colours agree. -/
theorem value_eq_zero_of_ne (rs : List (ι × ℕ)) {μ : Multiset ι} {y : Word K ι}
    (hy : y ∈ graded K μ) (h : (↑(rs.map Prod.fst) : Multiset ι) ≠ μ) :
    value B δ rs y = 0 := by
  induction rs generalizing μ y with
  | nil =>
    rw [value_nil]
    by_contra hne
    exact h ((Finsupp.mem_supported K y).1 hy (Finsupp.mem_support_iff.2 hne))
  | cons a rs ih =>
    obtain ⟨i, r⟩ := a
    by_cases hi : i ∈ μ
    · refine ih (raise_mem_graded B δ i r hy).1 fun he => h ?_
      simp only [List.map_cons, ← Multiset.cons_coe]
      rw [he, Multiset.cons_erase hi]
    · rw [value_cons, (raise_mem_graded B δ i r hy).2 hi, map_zero]

/-- The radical of the free lowering module. -/
def radical : Submodule K (Word K ι) :=
  ⨅ rs : List (ι × ℕ), LinearMap.ker (value B δ rs)

/-- The radical is cut out by the values. -/
theorem mem_radical {y : Word K ι} : y ∈ radical B δ ↔ ∀ rs, value B δ rs y = 0 := by
  simp [radical, LinearMap.mem_ker]

/-- A vector lies in the radical when its empty component vanishes and all raisings do. -/
theorem mem_radical_of_raise {y : Word K ι} (h0 : y [] = 0)
    (h : ∀ i r, raise B δ i r y ∈ radical B δ) : y ∈ radical B δ := by
  rw [mem_radical]
  rintro (_ | ⟨⟨i, r⟩, rs⟩)
  · exact h0
  · exact (mem_radical B δ).1 (h i r) rs

/-- The empty word is not in the radical. -/
theorem single_nil_notMem_radical [Nontrivial K] :
    Finsupp.single [] (1 : K) ∉ radical B δ := fun h => by
  simpa using (mem_radical B δ).1 h []

/-- Raising preserves the radical. -/
theorem raise_mem_radical (i : ι) (r : ℕ) {y : Word K ι} (hy : y ∈ radical B δ) :
    raise B δ i r y ∈ radical B δ :=
  (mem_radical B δ).2 fun rs => (mem_radical B δ).1 hy ((i, r) :: rs)

/-- The Cartan operators preserve the radical. -/
theorem cartan_mem_radical (i : ι) (n : ℕ) {y : Word K ι} (hy : y ∈ radical B δ) :
    cartan B δ i n y ∈ radical B δ := by
  rw [mem_radical]
  intro rs
  induction rs generalizing n y with
  | nil => rw [value_nil, cartan_apply_nil, ← value_nil B δ y, (mem_radical B δ).1 hy [], mul_zero]
  | cons a rs ih =>
    obtain ⟨j, s⟩ := a
    rw [value_cons]
    dsimp only
    induction n generalizing s y with
    | zero =>
      rw [cartan_zero, Module.End.one_apply]
      exact (mem_radical B δ).1 (raise_mem_radical B δ j s hy) rs
    | succ n ihn =>
      have h := cartan_raise_shift B δ i j n s y
      have h' := congrArg (value B δ rs) h
      simp only [map_add, map_sub, map_smul, ih _ (raise_mem_radical B δ j _ hy), ihn hy,
        sub_zero, smul_zero, add_zero] at h'
      exact h'.symm

/-- Lowering preserves the radical. -/
theorem lower_mem_radical (j : ι) (s : ℕ) {y : Word K ι} (hy : y ∈ radical B δ) :
    lower (j, s) y ∈ radical B δ := by
  rw [mem_radical]
  intro rs
  induction rs generalizing j s y with
  | nil =>
    have := lowerPoly_apply_nil j (Polynomial.X ^ s) y
    rwa [lowerPoly_X_pow] at this
  | cons a rs ih =>
    obtain ⟨i, r⟩ := a
    rw [value_cons]
    dsimp only
    rw [raise_lower, map_add, ih j s (raise_mem_radical B δ i r hy)]
    split_ifs
    · rw [zero_add]; exact (mem_radical B δ).1 (cartan_mem_radical B δ i _ hy) rs
    · simp

/-- The quotient by the radical: the simple module of highest weight `δ`. -/
abbrev Irreducible : Type _ := Word K ι ⧸ radical B δ

/-- The class of a vector. -/
def mk : Word K ι →ₗ[K] Irreducible B δ := (radical B δ).mkQ

/-- Every element is a class. -/
theorem mk_surjective : Function.Surjective (mk B δ) := Submodule.mkQ_surjective _

/-- A class vanishes exactly on the radical. -/
theorem mk_eq_zero {y : Word K ι} : mk B δ y = 0 ↔ y ∈ radical B δ :=
  Submodule.Quotient.mk_eq_zero _

/-- Two vectors have the same class when their difference is in the radical. -/
theorem mk_eq_mk {x y : Word K ι} : mk B δ x = mk B δ y ↔ x - y ∈ radical B δ :=
  Submodule.Quotient.eq _

/-- The highest vector of the simple module. -/
def highest : Irreducible B δ := mk B δ (Finsupp.single [] 1)

/-- The raising operator on the quotient. -/
def qraise (i : ι) (r : ℕ) : Module.End K (Irreducible B δ) :=
  (radical B δ).mapQ _ (raise B δ i r) fun _ h => raise_mem_radical B δ i r h

/-- The lowering operator on the quotient. -/
def qlower (j : ι) (s : ℕ) : Module.End K (Irreducible B δ) :=
  (radical B δ).mapQ _ (lower (j, s)) fun _ h => lower_mem_radical B δ j s h

/-- The Cartan operator `h i r` on the quotient. -/
def qcartan (i : ι) (r : ℕ) : Module.End K (Irreducible B δ) :=
  (radical B δ).mapQ _ (cartan B δ i (r + 1)) fun _ h => cartan_mem_radical B δ i _ h

@[simp] theorem qraise_mk (i : ι) (r : ℕ) (y : Word K ι) :
    qraise B δ i r (mk B δ y) = mk B δ (raise B δ i r y) := rfl

@[simp] theorem qlower_mk (j : ι) (s : ℕ) (y : Word K ι) :
    qlower B δ j s (mk B δ y) = mk B δ (lower (j, s) y) := rfl

@[simp] theorem qcartan_mk (i : ι) (r : ℕ) (y : Word K ι) :
    qcartan B δ i r (mk B δ y) = mk B δ (cartan B δ i (r + 1) y) := rfl

/-- The triangular relations hold on the quotient. -/
theorem isTriangular_irreducible :
    IsTriangular B (qraise B δ) (qlower B δ) (qcartan B δ) := by
  have hG : ∀ i n y, cartanTerm (qcartan B δ) i n (mk B δ y) = mk B δ (cartan B δ i n y) := by
    rintro i (_ | n) y <;> simp
  refine ⟨fun i r j s => ?_, fun i j n s => ?_, fun i j n s => ?_, fun i j r s => ?_⟩
  · refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := mk_surjective B δ x
    have h := LinearMap.congr_fun (cartan_commute B δ i j (r + 1) (s + 1)).eq y
    rw [Module.End.mul_apply, Module.End.mul_apply] at h
    rw [Module.End.mul_apply, Module.End.mul_apply, qcartan_mk, qcartan_mk, qcartan_mk, qcartan_mk,
      h]
  · refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := mk_surjective B δ x
    have h := congrArg (mk B δ) (cartan_raise_shift B δ i j n s y)
    simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.mul_apply, qraise_mk, hG, map_add, map_sub, map_smul] using h
  · refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := mk_surjective B δ x
    have h := congrArg (mk B δ) (cartan_lower_shift B δ i j n s y)
    simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.mul_apply, qlower_mk, hG, map_add, map_sub, map_smul] using h
  · refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := mk_surjective B δ x
    have h := congrArg (mk B δ) (raise_lower B δ i j r s y)
    split_ifs with hij <;> simpa [hij] using h

/-- The highest vector is killed by raising. -/
theorem qraise_highest (i : ι) (r : ℕ) : qraise B δ i r (highest B δ) = 0 := by
  simp [highest]

/-- The highest vector has weight `δ`. -/
theorem qcartan_highest (i : ι) (r : ℕ) :
    qcartan B δ i r (highest B δ) = δ i r • highest B δ := by
  simp only [highest, qcartan_mk, cartan_single, cartanWord, coeff_succ_series, ← map_smul,
    Finsupp.smul_single_one]

section Field

variable {K : Type*} [Field K] {B : ι → ι → K} {δ : ι → ℕ → K}

/-- A vector outside the radical reaches the empty word by a string of raising modes, up to the
radical. -/
theorem exists_string_eq {y : Word K ι} (hy : y ∉ radical B δ)
    (S : Submodule K (Word K ι)) (hS : ∀ i r, ∀ z ∈ S, raise B δ i r z ∈ S) (hyS : y ∈ S) :
    ∃ z ∈ S, ∃ c : K, c ≠ 0 ∧ z - Finsupp.single [] c ∈ radical B δ := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ w ∈ y.support, w.length ≤ M :=
    ⟨y.support.sup List.length, fun w hw => Finset.le_sup hw⟩
  suffices H : ∀ (k : ℕ) (z : Word K ι), z ∈ S → (∀ rs, k ≤ rs.length → value B δ rs z = 0) →
      (∃ rs, value B δ rs z ≠ 0) →
      ∃ z' ∈ S, ∃ c : K, c ≠ 0 ∧ z' - Finsupp.single [] c ∈ radical B δ by
    refine H (M + 1) y hyS (fun rs hrs => ?_) (by simpa [mem_radical] using hy)
    rw [← Finsupp.sum_single y, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun w hw => value_eq_zero_of_ne B δ rs (single_mem_graded w _) ?_
    intro h
    have := congrArg Multiset.card h
    simp only [Multiset.coe_card, List.length_map] at this
    have := hM w hw
    omega
  intro k
  induction k with
  | zero => exact fun z _ hz ⟨rs, hrs⟩ => absurd (hz rs (Nat.zero_le _)) hrs
  | succ k ih =>
    intro z hzS hz hne
    by_cases h : ∃ i r, ∃ rs, value B δ rs (raise B δ i r z) ≠ 0
    · obtain ⟨i, r, hrs⟩ := h
      exact ih _ (hS i r z hzS) (fun rs hl => hz ((i, r) :: rs) (by simp; omega)) hrs
    · push Not at h
      refine ⟨z, hzS, z [], fun h0 => ?_, mem_radical_of_raise B δ (by simp) fun i r => ?_⟩
      · obtain ⟨rs, hrs⟩ := hne
        rcases rs with _ | ⟨⟨i, r⟩, rs⟩
        · exact hrs h0
        · exact hrs (h i r rs)
      · rw [map_sub, raise_single_nil, sub_zero]
        exact (mem_radical B δ).2 (h i r)

/-- A nonzero invariant subspace of the quotient is everything. -/
theorem eq_top_of_invariant (P : Submodule K (Irreducible B δ)) (hP : P ≠ ⊥)
    (he : ∀ i r, ∀ x ∈ P, qraise B δ i r x ∈ P) (hf : ∀ j s, ∀ x ∈ P, qlower B δ j s x ∈ P) :
    P = ⊤ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  obtain ⟨y, rfl⟩ := mk_surjective B δ x
  obtain ⟨z, hz, c, hc, hzc⟩ := exists_string_eq
    (y := y) (fun h => hx0 ((mk_eq_zero B δ).2 h)) (P.comap (mk B δ))
    (fun i r z hz => by simpa using he i r _ hz) hx
  have htop : highest B δ ∈ P := by
    have h : mk B δ z = c • highest B δ := by
      rw [highest, ← map_smul, Finsupp.smul_single_one]
      exact (mk_eq_mk B δ).2 hzc
    exact (Submodule.smul_mem_iff _ hc).1 (h ▸ hz)
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective B δ x
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single w d =>
    rw [← Finsupp.smul_single_one, map_smul]
    refine Submodule.smul_mem _ d ?_
    induction w with
    | nil => exact htop
    | cons a w ih => rw [← lower_single]; exact hf a.1 a.2 _ ih

variable {V : Type*} [AddCommGroup V] [Module K V] {e f h : ι → ℕ → Module.End K V}

/-- The map from the free lowering module determined by a vector. -/
def lift (f : ι → ℕ → Module.End K V) (v : V) : Word K ι →ₗ[K] V :=
  Finsupp.linearCombination K fun w => w.foldr (fun a x => f a.1 a.2 x) v

omit [DecidableEq ι] in
@[simp] theorem lift_single (f : ι → ℕ → Module.End K V) (v : V) (w : List (ι × ℕ)) (c : K) :
    lift f v (Finsupp.single w c) = c • w.foldr (fun a x => f a.1 a.2 x) v := by
  simp [lift]

omit [DecidableEq ι] in
/-- The map intertwines lowering. -/
theorem lift_lower (f : ι → ℕ → Module.End K V) (v : V) (a : ι × ℕ) (y : Word K ι) :
    lift f v (lower a y) = f a.1 a.2 (lift f v y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single w c => simp [map_smul]

/-- The map intertwines the Cartan operators. -/
theorem lift_cartan (hT : IsTriangular B e f h) {v : V} (hv : ∀ i r, h i r v = δ i r • v)
    (i : ι) (n : ℕ) (y : Word K ι) :
    lift f v (cartan B δ i n y) = cartanTerm h i n (lift f v y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single w c =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul]
    congr 1
    induction w generalizing n with
    | nil =>
      cases n with
      | zero => simp
      | succ n => simp [cartanWord, hv]
    | cons a w ih =>
      obtain ⟨j, s⟩ := a
      rw [← lower_single, lift_lower]
      induction n generalizing s with
      | zero => simp
      | succ n ihn =>
        have h1 := congrArg (lift f v) (cartan_lower_shift B δ i j n s (Finsupp.single w 1))
        have h2 := LinearMap.congr_fun (hT.lower_shift i j n s) (lift f v (Finsupp.single w 1))
        simp only [map_add, map_sub, map_smul, lift_lower, ih, ihn] at h1
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          Module.End.mul_apply] at h2
        linear_combination (norm := module) h1 - h2

/-- The map intertwines raising. -/
theorem lift_raise (hT : IsTriangular B e f h) {v : V} (he : ∀ i r, e i r v = 0)
    (hv : ∀ i r, h i r v = δ i r • v) (i : ι) (r : ℕ) (y : Word K ι) :
    lift f v (raise B δ i r y) = e i r (lift f v y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single w c =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul]
    congr 1
    induction w with
    | nil => simp [he]
    | cons a w ih =>
      obtain ⟨j, s⟩ := a
      have h2 := LinearMap.congr_fun (hT.raise_lower i j r s) (lift f v (Finsupp.single w 1))
      rw [← lower_single, raise_lower, map_add, lift_lower, ih, lift_lower]
      simp only [LinearMap.add_apply, Module.End.mul_apply] at h2
      rw [h2]
      split_ifs
      · rw [lift_cartan hT hv, cartanTerm_succ]
      · simp

/-- If a combination of the operators `h i 0` counts the letters, a vector of the kernel has
vanishing empty component after projection. -/
theorem single_nil_mem_of_mem [CharZero K] [Fintype ι] {z : ι → K}
    (hz : ∀ j, ∑ i, z i * (2 * B i j) = 1) (S : Submodule K (Word K ι))
    (hS : ∀ i n, ∀ y ∈ S, cartan B δ i n y ∈ S) {y : Word K ι} (hy : y ∈ S) :
    Finsupp.single [] (y []) ∈ S := by
  classical
  let κ : Module.End K (Word K ι) :=
    (∑ i, z i • cartan B δ i 1) - (∑ i, z i * δ i 0) • 1
  have hκ : ∀ (w : List (ι × ℕ)) (c : K),
      κ (Finsupp.single w c) = -(w.length : K) • Finsupp.single w c := by
    intro w c
    have h1 : ∀ i, cartan B δ i 1 (Finsupp.single w c)
        = (δ i 0 - (w.map fun a => 2 * B i a.1).sum) • Finsupp.single w c := by
      intro i
      rw [← Finsupp.smul_single_one, map_smul, smul_comm (_ : K) c]
      congr 1
      induction w with
      | nil => simp [cartanWord]
      | cons a w ih =>
        obtain ⟨j, s⟩ := a
        have h := cartan_lower_shift B δ i j 0 s (Finsupp.single w 1)
        simp only [cartan_zero, Module.End.one_apply, zero_add, ih, map_smul, lower_single] at h
        simp only [List.map_cons, List.sum_cons]
        linear_combination (norm := module) h
    simp only [κ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h1,
      Module.End.one_apply, smul_smul, ← Finset.sum_smul, ← sub_smul]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib, sub_sub_cancel_left, neg_inj]
    clear h1
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, hz a.1, ih,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
  have hκS : ∀ x ∈ S, κ x ∈ S := fun x hx => by
    simp only [κ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.End.one_apply]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (hS i 1 x hx))
      (Submodule.smul_mem _ _ hx)
  suffices H : ∀ k, ∀ x ∈ S, (∀ w ∈ x.support, w.length ≤ k) → Finsupp.single [] (x []) ∈ S from
    H (y.support.sup List.length) y hy fun w hw => Finset.le_sup hw
  intro k
  induction k with
  | zero =>
    intro x hx hlen
    convert hx
    ext w
    rcases w with _ | ⟨a, w⟩
    · simp
    · have : (a :: w) ∉ x.support := fun h => by simpa using hlen _ h
      simp [Finsupp.notMem_support_iff.1 this]
  | succ k ih =>
    intro x hx hlen
    let x' := κ x + ((k + 1 : ℕ) : K) • x
    have hx' : ∀ w, x' w = ((k + 1 : ℕ) - (w.length : K)) * x w := by
      intro w
      have : κ x w = -(w.length : K) * x w := by
        conv_lhs => rw [← Finsupp.sum_single x]
        rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply,
          Finset.sum_congr rfl fun u _ => by rw [hκ u (x u), Finsupp.smul_apply,
            Finsupp.single_apply]]
        simp [Finset.sum_ite_eq', Finsupp.mem_support_iff]
        by_cases hw : x w = 0 <;> simp [hw]
      simp only [x', Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, this]
      ring
    have hmem := ih x' (add_mem (hκS x hx) (Submodule.smul_mem _ _ hx)) fun w hw => by
      rw [Finsupp.mem_support_iff, hx'] at hw
      have h1 := hlen w (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hw))
      have h2 : w.length ≠ k + 1 := fun h => left_ne_zero_of_mul hw (by rw [h, sub_self])
      omega
    rw [hx', List.length_nil, Nat.cast_zero, sub_zero] at hmem
    have := Submodule.smul_mem S ((k + 1 : ℕ) : K)⁻¹ hmem
    rwa [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel_left₀
      (Nat.cast_ne_zero.2 k.succ_ne_zero)] at this

/-- The kernel of the map determined by a vector of highest weight lies in the radical. -/
theorem ker_lift_le [CharZero K] [Fintype ι] {z : ι → K} (hz : ∀ j, ∑ i, z i * (2 * B i j) = 1)
    (hT : IsTriangular B e f h) {v : V} (hv0 : v ≠ 0) (he : ∀ i r, e i r v = 0)
    (hv : ∀ i r, h i r v = δ i r • v) : LinearMap.ker (lift f v) ≤ radical B δ := by
  intro y hy
  by_contra hrad
  obtain ⟨x, hx, c, hc, hxc⟩ := exists_string_eq hrad (LinearMap.ker (lift f v))
    (fun i r w hw => by
      rw [LinearMap.mem_ker] at hw ⊢
      rw [lift_raise hT he hv, hw, map_zero]) hy
  have hx0 : x [] = c := by
    have := (mem_radical B δ).1 hxc []
    simpa [sub_eq_zero] using this
  have := single_nil_mem_of_mem hz (LinearMap.ker (lift f v))
    (fun i n w hw => by
      rw [LinearMap.mem_ker] at hw ⊢
      rw [lift_cartan hT hv, hw, map_zero]) hx
  rw [hx0, LinearMap.mem_ker, lift_single] at this
  exact hv0 ((smul_eq_zero.1 this).resolve_left hc)

/-- For a simple module generated by a vector of highest weight the kernel of the map is the
radical, and the map is onto. -/
theorem ker_lift [CharZero K] [Fintype ι] {z : ι → K} (hz : ∀ j, ∑ i, z i * (2 * B i j) = 1)
    (hT : IsTriangular B e f h) {v : V} (hv0 : v ≠ 0) (he : ∀ i r, e i r v = 0)
    (hv : ∀ i r, h i r v = δ i r • v)
    (hsimple : ∀ P : Submodule K V, P ≠ ⊥ → (∀ i r, ∀ x ∈ P, e i r x ∈ P) →
      (∀ i r, ∀ x ∈ P, f i r x ∈ P) → (∀ i r, ∀ x ∈ P, h i r x ∈ P) → P = ⊤) :
    LinearMap.ker (lift f v) = radical B δ ∧ Function.Surjective (lift f v) := by
  have hcart : ∀ i r x, lift f v (cartan B δ i (r + 1) x) = h i r (lift f v x) := fun i r x => by
    rw [lift_cartan hT hv, cartanTerm_succ]
  have hinv : ∀ S : Submodule K (Word K ι), (∀ i r, ∀ y ∈ S, raise B δ i r y ∈ S) →
      (∀ i r, ∀ y ∈ S, lower (i, r) y ∈ S) → (∀ i n, ∀ y ∈ S, cartan B δ i n y ∈ S) →
      S.map (lift f v) ≠ ⊥ → S.map (lift f v) = ⊤ := by
    intro S h1 h2 h3 hne
    refine hsimple _ hne ?_ ?_ ?_ <;> rintro i r x ⟨y, hy, rfl⟩
    · exact ⟨_, h1 i r y hy, lift_raise hT he hv i r y⟩
    · exact ⟨_, h2 i r y hy, lift_lower f v (i, r) y⟩
    · exact ⟨_, h3 i (r + 1) y hy, hcart i r y⟩
  have hle := ker_lift_le hz hT hv0 he hv
  refine ⟨le_antisymm hle fun y hy => ?_, ?_⟩
  · by_contra hne
    have hmap : (radical B δ).map (lift f v) = ⊤ := hinv _
      (fun i r x hx => raise_mem_radical B δ i r hx) (fun i r x hx => lower_mem_radical B δ i r hx)
      (fun i n x hx => cartan_mem_radical B δ i n hx)
      fun h => hne (LinearMap.mem_ker.2 ((Submodule.mem_bot K).1 (h ▸ ⟨y, hy, rfl⟩)))
    obtain ⟨x, hx, hxv⟩ := (hmap.symm ▸ Submodule.mem_top : v ∈ (radical B δ).map (lift f v))
    have : Finsupp.single [] (1 : K) - x ∈ LinearMap.ker (lift f v) := by
      simp [LinearMap.mem_ker, hxv]
    exact single_nil_notMem_radical B δ (by simpa using add_mem (hle this) hx)
  · rw [← LinearMap.range_eq_top, ← Submodule.map_top]
    refine hinv ⊤ (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      fun h => hv0 ?_
    have : lift f v (Finsupp.single [] 1) = 0 := (Submodule.mem_bot K).1 (h ▸ ⟨_, trivial, rfl⟩)
    simpa using this

end Field

end YangianWord
