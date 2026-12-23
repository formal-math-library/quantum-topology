/-
The master equation for two vertices with two contracted pairs.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairSums

/-!
# Two pairs and the master equation

With the first pair fixed, its `A`-field at the first vertex and its `B`-field at the second, the
master equation at the words with the letters of the second pair in front says that the sum over
all distributions of that pair vanishes.

## Main definitions

* `QuantisationTheory.BVBFV.pairWord`: the letters of a numbering.

## Main results

* `QuantisationTheory.BVBFV.sum_wedgeValue_append_eq_zero`: a linear relation of products persists
  when further factors are appended.
* `QuantisationTheory.BVBFV.pairSum_prefix_eq_zero`: the relation of the master equation.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV Manifold.WedgeAlgebra

/-- A linear relation of products persists when further factors are appended. -/
theorem sum_wedgeValue_append_eq_zero {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Finset J) (c : J → ℝ) (A : J → List (HomForm V))
    (h : ∀ (d : ℕ) (v : Fin d → V), ∑ a ∈ S, c a * wedgeValue (A a) v = 0)
    (L : List (HomForm V)) {N : ℕ} (z : Fin N → V) :
    ∑ a ∈ S, c a * wedgeValue (A a ++ L) z = 0 := by
  by_cases hN : degreeSum L ≤ N
  swap
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [wedgeValue_of_degreeSum_ne (by rw [degreeSum_append]; omega), mul_zero]
  obtain ⟨d, rfl⟩ : ∃ d, N = d + degreeSum L := ⟨N - degreeSum L, by omega⟩
  have hF : ∑ a ∈ S, c a • wedgeForm d (A a) = 0 :=
    ContinuousAlternatingMap.ext fun v => by
      simpa [wedgeForm_apply] using h d v
  have hterm : ∀ a, wedgeValue (A a ++ L) z =
      Manifold.wedgeAt (wedgeForm d (A a)) (wedgeForm (degreeSum L) L) z := by
    intro a
    by_cases hd : degreeSum (A a) = d
    · rw [← wedgeForm_apply, wedgeForm_append (A a) L hd rfl]
    · have h0 : wedgeForm d (A a) = 0 := ContinuousAlternatingMap.ext fun v => by
        rw [wedgeForm_apply, wedgeValue_of_degreeSum_ne hd]; rfl
      have h1 := wedgeAt_smul_left (0 : ℝ) (wedgeForm d (A a)) (wedgeForm (degreeSum L) L)
      rw [h0, smul_zero, zero_smul] at h1
      rw [h0, h1, wedgeValue_of_degreeSum_ne (by rw [degreeSum_append]; omega)]
      rfl
  have hsum : ∀ T : Finset J,
      ∑ a ∈ T, c a * Manifold.wedgeAt (wedgeForm d (A a)) (wedgeForm (degreeSum L) L) z =
        Manifold.wedgeAt (∑ a ∈ T, c a • wedgeForm d (A a)) (wedgeForm (degreeSum L) L) z := by
    intro T
    classical
    induction T using Finset.induction with
    | empty =>
      have h1 := wedgeAt_smul_left (0 : ℝ) (0 : V [⋀^Fin d]→L[ℝ] ℝ) (wedgeForm (degreeSum L) L)
      rw [smul_zero, zero_smul] at h1
      simp [h1]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, wedgeAt_add_left, wedgeAt_smul_left]
      rfl
  simp only [hterm, hsum S, hF]
  have h1 := wedgeAt_smul_left (0 : ℝ) (0 : V [⋀^Fin d]→L[ℝ] ℝ) (wedgeForm (degreeSum L) L)
  rw [smul_zero, zero_smul] at h1
  rw [h1]
  rfl

/-- A sum with at most one summand. -/
theorem sum_sum_ite_unique {I J : Type*} [Fintype I] [Fintype J] {P : I → J → Prop}
    [∀ i j, Decidable (P i j)] [Decidable (∃ i j, P i j)]
    (h : ∀ i j i' j', P i j → P i' j' → i = i' ∧ j = j') (T : ℝ) :
    (∑ i, ∑ j, if P i j then T else 0) = if ∃ i j, P i j then T else 0 := by
  by_cases he : ∃ i j, P i j
  · obtain ⟨i, j, hij⟩ := he
    rw [if_pos ⟨i, j, hij⟩, Finset.sum_eq_single i, Finset.sum_eq_single j, if_pos hij]
    · exact fun j' _ hne => if_neg fun hj => hne (h i j' i j hj hij).2
    · simp
    · exact fun i' _ hne => Finset.sum_eq_zero fun j' _ =>
        if_neg fun hj => hne (h i' j' i j hj hij).1
    · simp
  · rw [if_neg he]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      if_neg fun hj => he ⟨i, j, hj⟩

variable {n r : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

/-- The letters of a numbering whose pairs carry the components `i` and `c`. -/
def pairWord (i c : ι) (w : Fin r → ι ⊕ ι) : Fin (4 + r) → ι ⊕ ι :=
  Fin.append ![Sum.inl i, Sum.inr i, Sum.inl c, Sum.inr c] w

/-- A numbering is one of pairs exactly if its fields are such letters. -/
theorem isPairNumbering_iff {w : Fin r → ι ⊕ ι} {τ : Fin (0 + 2) → V.Monomial}
    {π : PairSlot V G τ ≃ Fin (4 + r)} :
    IsPairNumbering w π ↔ ∃ i c, ∀ h, h.field = pairWord i c w (π h) := by
  constructor
  · rintro ⟨⟨i, h0, h1⟩, ⟨c, h2, h3⟩, hw⟩
    refine ⟨i, c, fun h => ?_⟩
    obtain ⟨k, rfl⟩ := π.symm.surjective h
    rw [Equiv.apply_symm_apply]
    induction k using Fin.addCases with
    | left k => fin_cases k <;> simp [pairWord] <;> assumption
    | right k => simp [pairWord, hw k]
  · rintro ⟨i, c, h⟩
    refine ⟨⟨i, ?_, ?_⟩, ⟨c, ?_, ?_⟩, fun k => ?_⟩ <;>
      rw [h, Equiv.apply_symm_apply] <;> simp [pairWord]

section Split

variable (G) in
/-- The fields of the first and of the second vertex. -/
def slotSplit (τ : Fin (0 + 2) → V.Monomial) :
    Fin (V.arity (τ 0)) ⊕ Fin (V.arity (τ 1)) ≃ PairSlot V G τ :=
  Equiv.ofBijective (Sum.elim (fun p => Sum.inl ⟨0, p⟩) fun p => Sum.inl ⟨1, p⟩) (by
    refine ⟨Function.Injective.sumElim (fun p q h => by simpa using h)
      (fun p q h => by simpa using h) fun p q h => ?_, fun h => ?_⟩
    · exact Fin.zero_ne_one (congrArg Sigma.fst (Sum.inl.inj h))
    · rcases h with ⟨d, p⟩ | g
      · obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
        · exact ⟨Sum.inl p, rfl⟩
        · exact ⟨Sum.inr p, rfl⟩
      · exact g.1.elim0)

theorem slotSplit_symm_zero {τ : Fin (0 + 2) → V.Monomial} (p : Fin (V.arity (τ 0))) :
    (slotSplit G τ).symm (Sum.inl ⟨0, p⟩) = Sum.inl p :=
  (slotSplit G τ).symm_apply_apply (Sum.inl p)

theorem slotSplit_symm_one {τ : Fin (0 + 2) → V.Monomial} (p : Fin (V.arity (τ 1))) :
    (slotSplit G τ).symm (Sum.inl ⟨1, p⟩) = Sum.inr p :=
  (slotSplit G τ).symm_apply_apply (Sum.inr p)

/-- A statement about the fields at two vertices. -/
theorem forall_pairSlot {τ : Fin (0 + 2) → V.Monomial} {C : PairSlot V G τ → Prop}
    (h0 : ∀ p, C (Sum.inl ⟨0, p⟩)) (h1 : ∀ p, C (Sum.inl ⟨1, p⟩)) : ∀ h, C h := by
  intro h
  obtain ⟨p | p, rfl⟩ := (slotSplit G τ).surjective h
  · exact h0 p
  · exact h1 p

end Split

variable {τ : Fin (0 + 2) → V.Monomial}

/-- The number of a field for two derivatives and places of the other fields. -/
def bracketNumber (a : Fin (V.arity (τ 0))) (b : Fin (V.arity (τ 1)))
    (σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin (r + 1 + 1)) : PairSlot V G τ → Fin (4 + r) :=
  fun h => Sum.elim
    (fun p => if hp : p = a then ⟨0, by omega⟩ else
      ⟨2 + (σ (Sum.inl ⟨p, hp⟩)).1, by have := (σ (Sum.inl ⟨p, hp⟩)).2; omega⟩)
    (fun p => if hp : p = b then ⟨1, by omega⟩ else
      ⟨2 + (σ (Sum.inr ⟨p, hp⟩)).1, by have := (σ (Sum.inr ⟨p, hp⟩)).2; omega⟩)
    ((slotSplit G τ).symm h)

theorem bracketNumber_bijective {a : Fin (V.arity (τ 0))} {b : Fin (V.arity (τ 1))}
    {σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin (r + 1 + 1)} (hσ : Function.Bijective σ) :
    Function.Bijective (bracketNumber (G := G) a b σ) := by
  refine Function.Bijective.comp ⟨?_, fun k => ?_⟩ (slotSplit G τ).symm.bijective
  · refine Function.Injective.sumElim (fun p p' h => ?_) (fun p p' h => ?_) fun p p' h => ?_
    all_goals split_ifs at h with hp hp'
    all_goals simp only [Fin.mk.injEq] at h
    · exact hp.trans hp'.symm
    · omega
    · omega
    · exact congrArg Subtype.val
        (Sum.inl.inj (hσ.1 (Fin.ext (Nat.add_left_cancel h))))
    · exact hp.trans hp'.symm
    · omega
    · omega
    · exact congrArg Subtype.val
        (Sum.inr.inj (hσ.1 (Fin.ext (Nat.add_left_cancel h))))
    · omega
    · omega
    · omega
    · exact absurd (hσ.1 (Fin.ext (Nat.add_left_cancel h))) Sum.inl_ne_inr
  · rcases lt_trichotomy k.1 1 with hk | hk | hk
    · exact ⟨Sum.inl a, by simp [Fin.ext_iff]; omega⟩
    · exact ⟨Sum.inr b, by simp [Fin.ext_iff]; omega⟩
    · obtain ⟨y | y, hy⟩ := hσ.2 ⟨k.1 - 2, by have := k.2; omega⟩
      · exact ⟨Sum.inl y.1, by
          simp only [Sum.elim_inl, dif_neg y.2, Subtype.coe_eta, hy]
          exact Fin.ext (by simp; omega)⟩
      · exact ⟨Sum.inr y.1, by
          simp only [Sum.elim_inr, dif_neg y.2, Subtype.coe_eta, hy]
          exact Fin.ext (by simp; omega)⟩

theorem bracketNumber_zero {a : Fin (V.arity (τ 0))} {b : Fin (V.arity (τ 1))}
    {σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin (r + 1 + 1)} (p : Fin (V.arity (τ 0))) :
    (bracketNumber (G := G) a b σ (Sum.inl ⟨0, p⟩)).1 =
      if hp : p = a then 0 else 2 + (σ (Sum.inl ⟨p, hp⟩)).1 := by
  simp only [bracketNumber, slotSplit_symm_zero, Sum.elim_inl]
  split_ifs <;> rfl

theorem bracketNumber_one {a : Fin (V.arity (τ 0))} {b : Fin (V.arity (τ 1))}
    {σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin (r + 1 + 1)} (p : Fin (V.arity (τ 1))) :
    (bracketNumber (G := G) a b σ (Sum.inl ⟨1, p⟩)).1 =
      if hp : p = b then 1 else 2 + (σ (Sum.inr ⟨p, hp⟩)).1 := by
  simp only [bracketNumber, slotSplit_symm_one, Sum.elim_inr]
  split_ifs <;> rfl

/-- The letters after the first two. -/
theorem get_cons_cons (i c : ι) (w : List (ι ⊕ ι))
    (k : Fin (w.length + 1 + 1)) :
    (Sum.inl c :: Sum.inr c :: w).get k =
      pairWord i c w.get ⟨2 + k.1, by omega⟩ := by
  induction k using Fin.cases with
  | zero =>
    rw [show (⟨2 + (0 : Fin (w.length + 1 + 1)).1, _⟩ : Fin (4 + w.length)) =
      Fin.castAdd w.length (2 : Fin 4) from Fin.ext rfl]
    simp [pairWord]
  | succ k =>
    induction k using Fin.cases with
    | zero =>
      rw [show (⟨2 + (Fin.succ (0 : Fin (w.length + 1))).1, _⟩ : Fin (4 + w.length)) =
        Fin.castAdd w.length (3 : Fin 4) from Fin.ext rfl]
      simp [pairWord]
    | succ k =>
      rw [show (⟨2 + k.succ.succ.1, _⟩ : Fin (4 + w.length)) =
        Fin.natAdd 4 k from Fin.ext (by simp; omega)]
      simp [pairWord]

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- The distributions of the other pair, summed for two vertices with one pair fixed. -/
theorem pairSum_prefix_eq_zero (hcme : V.SatisfiesCME) (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    pairSum V G w.get x (fun a b => wedgeValue [a, b] v) (fun {_} π =>
      slotVertex (π.symm (Fin.castAdd _ 0)) = 0 ∧
        slotVertex (π.symm (Fin.castAdd _ 1)) = 1) = 0 := by
  set r := w.length with hr
  let cond : ∀ (s t : V.Monomial) (a : Fin (V.arity s)) (b : Fin (V.arity t)),
      ({p // p ≠ a} ⊕ {p // p ≠ b} → Fin (r + 1 + 1)) → ι → ι → Prop := fun s t a b σ c i =>
    V.field s a = Sum.inl i ∧ V.field t b = Sum.inr i ∧ Function.Bijective σ ∧
      (∀ p, (Sum.inl c :: Sum.inr c :: w).get (σ (Sum.inl p)) = V.field s p.1) ∧
      (∀ p, (Sum.inl c :: Sum.inr c :: w).get (σ (Sum.inr p)) = V.field t p.1)
  let term : ∀ (s t : V.Monomial) (a : Fin (V.arity s)) (b : Fin (V.arity t)),
      ({p // p ≠ a} ⊕ {p // p ≠ b} → Fin (r + 1 + 1)) → ℝ := fun s t a b σ =>
    bracketTerm V s t a b σ x v
  have hcme0 : ∑ c : ι, ∑ i : ι, ∑ s : V.Monomial, ∑ t : V.Monomial, ∑ a : Fin (V.arity s),
      ∑ b : Fin (V.arity t), ∑ σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin (r + 1 + 1),
        (if cond s t a b σ c i then term s t a b σ else 0) = 0 :=
    Finset.sum_eq_zero fun c _ => hcme (Sum.inl c :: Sum.inr c :: w) x q v
  have hcomm : ∀ {X : Type} [Fintype X] (f : ι → ι → X → ℝ),
      ∑ c, ∑ i, ∑ y, f c i y = ∑ y, ∑ c, ∑ i, f c i y := fun f =>
    (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans Finset.sum_comm
  rw [hcomm] at hcme0
  simp only [hcomm (X := V.Monomial)] at hcme0
  have hcme1 : ∑ s : V.Monomial, ∑ t : V.Monomial, ∑ a : Fin (V.arity s),
      ∑ b : Fin (V.arity t), ∑ σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin (r + 1 + 1),
        (if ∃ c i, cond s t a b σ c i then term s t a b σ else 0) = 0 := by
    refine Eq.trans ?_ hcme0
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hcomm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hcomm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hcomm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine (sum_sum_ite_unique (fun c i c' i' h h' => ⟨?_, ?_⟩) _).symm
    · obtain ⟨y, hy⟩ := h.2.2.1.2 0
      rcases y with y | y
      · have e := h.2.2.2.1 y
        have e' := h'.2.2.2.1 y
        rw [hy] at e e'
        simpa using e.trans e'.symm
      · have e := h.2.2.2.2 y
        have e' := h'.2.2.2.2 y
        rw [hy] at e e'
        simpa using e.trans e'.symm
    · exact Sum.inl.inj (h.1.symm.trans h'.1)
  have key : ∀ τ : Fin (0 + 2) → V.Monomial,
      (∑ π : PairSlot V G τ ≃ Fin (4 + r),
        if IsPairNumbering w.get π ∧ slotVertex (π.symm (Fin.castAdd _ 0)) = 0 ∧
            slotVertex (π.symm (Fin.castAdd _ 1)) = 1 then
          signValue (pairNumberingSign π) * wedgeValue [V.coeffAt (τ 0) x, V.coeffAt (τ 1) x] v
        else 0) =
      signValue ((n : ℤ) * q).negOnePow * ∑ a : Fin (V.arity (τ 0)), ∑ b : Fin (V.arity (τ 1)),
        ∑ σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin (r + 1 + 1),
          (if ∃ c i, cond (τ 0) (τ 1) a b σ c i then term (τ 0) (τ 1) a b σ else 0) := by
    intro τ
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_sigma']
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij
      (fun z hz => Equiv.ofBijective (bracketNumber z.1 z.2.1 z.2.2) (bracketNumber_bijective
        (by
          obtain ⟨c, i, h⟩ := (Finset.mem_filter.1 hz).2
          exact h.2.2.1))) (fun z hz => ?_) (fun z hz z' hz' he => ?_) (fun π hπ => ?_)
      fun z hz => ?_
    · obtain ⟨c, i, h⟩ := (Finset.mem_filter.1 hz).2
      obtain ⟨a, b, σ⟩ := z
      set π := Equiv.ofBijective (bracketNumber (G := G) a b σ) (bracketNumber_bijective h.2.2.1)
      have hv : ∀ k, (π k) = bracketNumber a b σ k := fun k => rfl
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, isPairNumbering_iff.2 ⟨i, c, ?_⟩, ?_, ?_⟩
      · refine forall_pairSlot (fun p => ?_) fun p => ?_ <;> rw [hv]
        · by_cases hp : p = a
          · rw [show bracketNumber a b σ (Sum.inl ⟨0, p⟩) = Fin.castAdd r (0 : Fin 4) from
              Fin.ext (by rw [bracketNumber_zero, dif_pos hp]; rfl)]
            subst hp
            exact h.1.trans (Fin.append_left (![Sum.inl i, Sum.inr i, Sum.inl c, Sum.inr c])
              w.get 0).symm
          · rw [show bracketNumber a b σ (Sum.inl ⟨0, p⟩) =
              ⟨2 + (σ (Sum.inl ⟨p, hp⟩)).1, by have := (σ (Sum.inl ⟨p, hp⟩)).2; omega⟩ from
              Fin.ext (by rw [bracketNumber_zero, dif_neg hp]), ← get_cons_cons]
            exact (h.2.2.2.1 ⟨p, hp⟩).symm
        · by_cases hp : p = b
          · rw [show bracketNumber a b σ (Sum.inl ⟨1, p⟩) = Fin.castAdd r (1 : Fin 4) from
              Fin.ext (by rw [bracketNumber_one, dif_pos hp]; rfl)]
            subst hp
            exact h.2.1.trans (Fin.append_left (![Sum.inl i, Sum.inr i, Sum.inl c, Sum.inr c])
              w.get 1).symm
          · rw [show bracketNumber a b σ (Sum.inl ⟨1, p⟩) =
              ⟨2 + (σ (Sum.inr ⟨p, hp⟩)).1, by have := (σ (Sum.inr ⟨p, hp⟩)).2; omega⟩ from
              Fin.ext (by rw [bracketNumber_one, dif_neg hp]), ← get_cons_cons]
            exact (h.2.2.2.2 ⟨p, hp⟩).symm
      · rw [show π.symm (Fin.castAdd r 0) = Sum.inl ⟨0, a⟩ from π.symm_apply_eq.2
          (Fin.ext (by rw [hv, bracketNumber_zero, dif_pos rfl]; rfl))]
        rfl
      · rw [show π.symm (Fin.castAdd r 1) = Sum.inl ⟨1, b⟩ from π.symm_apply_eq.2
          (Fin.ext (by rw [hv, bracketNumber_one, dif_pos rfl]; rfl))]
        rfl
    · obtain ⟨a, b, σ⟩ := z
      obtain ⟨a', b', σ'⟩ := z'
      have hf : ∀ h, (bracketNumber (G := G) a b σ h).1 = (bracketNumber a' b' σ' h).1 :=
        fun h => congrArg Fin.val (Equiv.congr_fun he h)
      have ha := hf (Sum.inl ⟨0, a⟩)
      rw [bracketNumber_zero, bracketNumber_zero, dif_pos rfl] at ha
      obtain rfl : a = a' := by
        by_contra hne
        rw [dif_neg hne] at ha
        omega
      have hb := hf (Sum.inl ⟨1, b⟩)
      rw [bracketNumber_one, bracketNumber_one, dif_pos rfl] at hb
      obtain rfl : b = b' := by
        by_contra hne
        rw [dif_neg hne] at hb
        omega
      obtain rfl : σ = σ' := by
        funext y
        rcases y with ⟨p, hp⟩ | ⟨p, hp⟩
        · have h := hf (Sum.inl ⟨0, p⟩)
          rw [bracketNumber_zero, bracketNumber_zero, dif_neg hp, dif_neg hp] at h
          exact Fin.ext (Nat.add_left_cancel h)
        · have h := hf (Sum.inl ⟨1, p⟩)
          rw [bracketNumber_one, bracketNumber_one, dif_neg hp, dif_neg hp] at h
          exact Fin.ext (Nat.add_left_cancel h)
      rfl
    · obtain ⟨hn, h0, h1⟩ := (Finset.mem_filter.1 hπ).2
      obtain ⟨i, c, hfld⟩ := isPairNumbering_iff.1 hn
      obtain ⟨a, ha⟩ : ∃ a, π (Sum.inl ⟨0, a⟩) = Fin.castAdd r 0 := by
        obtain ⟨p | p, hp⟩ := (slotSplit G τ).surjective (π.symm (Fin.castAdd r 0))
        · exact ⟨p, (π.symm_apply_eq.1 hp.symm).symm⟩
        · rw [← hp] at h0; exact absurd h0 Fin.zero_ne_one.symm
      obtain ⟨b, hb⟩ : ∃ b, π (Sum.inl ⟨1, b⟩) = Fin.castAdd r 1 := by
        obtain ⟨p | p, hp⟩ := (slotSplit G τ).surjective (π.symm (Fin.castAdd r 1))
        · rw [← hp] at h1; exact absurd h1 Fin.zero_ne_one
        · exact ⟨p, (π.symm_apply_eq.1 hp.symm).symm⟩
      have hge : ∀ y : {p // p ≠ a} ⊕ {p // p ≠ b}, 2 ≤
          (π (Sum.elim (fun p => Sum.inl ⟨0, p.1⟩) (fun p => Sum.inl ⟨1, p.1⟩) y)).1 := by
        intro y
        by_contra hlt
        set g : PairSlot V G τ := Sum.elim (fun p : {p // p ≠ a} => Sum.inl ⟨0, p.1⟩)
          (fun p : {p // p ≠ b} => Sum.inl ⟨1, p.1⟩) y with hg
        have hk : π g = Fin.castAdd r 0 ∨ π g = Fin.castAdd r 1 := by
          simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_zero, Fin.val_one]
          omega
        rcases hk with e | e
        · have := π.injective (e.trans ha.symm)
          rcases y with ⟨p, hp⟩ | ⟨p, hp⟩ <;> simp [g, hp] at this
        · have := π.injective (e.trans hb.symm)
          rcases y with ⟨p, hp⟩ | ⟨p, hp⟩ <;> simp [g, hp] at this
      let σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin (r + 1 + 1) := fun y =>
        ⟨(π (Sum.elim (fun p => Sum.inl ⟨0, p.1⟩) (fun p => Sum.inl ⟨1, p.1⟩) y)).1 - 2, by
          have := (π (Sum.elim (fun p => Sum.inl ⟨0, p.1⟩) (fun p => Sum.inl ⟨1, p.1⟩) y)).2
          omega⟩
      have hnum : ∀ h, bracketNumber a b σ h = π h := by
        refine forall_pairSlot (fun p => Fin.ext ?_) fun p => Fin.ext ?_
        · rw [bracketNumber_zero]
          split_ifs with hp
          · rw [hp, ha]; rfl
          · have := hge (Sum.inl ⟨p, hp⟩)
            simp only [σ, Sum.elim_inl] at this ⊢
            omega
        · rw [bracketNumber_one]
          split_ifs with hp
          · rw [hp, hb]; rfl
          · have := hge (Sum.inr ⟨p, hp⟩)
            simp only [σ, Sum.elim_inr] at this ⊢
            omega
      have hσ : Function.Bijective σ := by
        refine ⟨fun y y' h => ?_, fun k => ?_⟩
        · have e := π.injective (Fin.ext (by
            have := hge y
            have := hge y'
            have := congrArg Fin.val h
            simp only [σ] at this
            omega : (π (Sum.elim (fun p => Sum.inl ⟨0, p.1⟩) (fun p => Sum.inl ⟨1, p.1⟩) y)).1 =
              (π (Sum.elim (fun p => Sum.inl ⟨0, p.1⟩) (fun p => Sum.inl ⟨1, p.1⟩) y')).1))
          rcases y with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases y' with ⟨p', hp'⟩ | ⟨p', hp'⟩ <;>
            simp at e ⊢ <;> exact e
        · obtain ⟨h, hh⟩ := π.surjective ⟨2 + k.1, by omega⟩
          obtain ⟨p | p, rfl⟩ := (slotSplit G τ).surjective h
          · have hp : p ≠ a := by
              rintro rfl
              exact absurd (congrArg Fin.val (ha.symm.trans hh)) (by simp; omega)
            exact ⟨Sum.inl ⟨p, hp⟩, Fin.ext (by
              show (π (Sum.inl ⟨0, p⟩)).1 - 2 = k.1
              rw [show π (Sum.inl ⟨0, p⟩) = _ from hh]; simp)⟩
          · have hp : p ≠ b := by
              rintro rfl
              exact absurd (congrArg Fin.val (hb.symm.trans hh)) (by simp; omega)
            exact ⟨Sum.inr ⟨p, hp⟩, Fin.ext (by
              show (π (Sum.inl ⟨1, p⟩)).1 - 2 = k.1
              rw [show π (Sum.inl ⟨1, p⟩) = _ from hh]; simp)⟩
      refine ⟨⟨a, b, σ⟩, Finset.mem_filter.2 ⟨by simp, c, i, ?_, ?_, hσ, ?_, ?_⟩,
        Equiv.ext hnum⟩
      · have := hfld (Sum.inl ⟨0, a⟩)
        rw [ha] at this
        exact this.trans (Fin.append_left _ w.get 0)
      · have := hfld (Sum.inl ⟨1, b⟩)
        rw [hb] at this
        exact this.trans (Fin.append_left _ w.get 1)
      · intro p
        rw [get_cons_cons i]
        refine Eq.trans (congrArg _ (Fin.ext ?_)) (hfld (Sum.inl ⟨0, p.1⟩)).symm
        have := hge (Sum.inl p)
        simp only [σ, Sum.elim_inl] at this ⊢
        omega
      · intro p
        rw [get_cons_cons i]
        refine Eq.trans (congrArg _ (Fin.ext ?_)) (hfld (Sum.inl ⟨1, p.1⟩)).symm
        have := hge (Sum.inr p)
        simp only [σ, Sum.elim_inr] at this ⊢
        omega
    · obtain ⟨c, i, h⟩ := (Finset.mem_filter.1 hz).2
      obtain ⟨a, b, σ⟩ := z
      simp only [term, bracketTerm, Interaction.termList]
      rw [pairNumberingSign, actionOrder_two, sortingSign_singleEdge
        (fun p => fieldDegree n (V.field (τ 0) p)) (fun p => fieldDegree n (V.field (τ 1) p))
        _ _ a b σ Nat.zero_lt_two Nat.one_lt_two (A := 2) (B := 4) le_rfl (by omega)
        (by simp [bracketNumber_zero]) (by simp [bracketNumber_one])
        (fun p hp => by simp [bracketNumber_zero, hp]; omega)
        (fun p hp => by simp [bracketNumber_one, hp]; omega)]
      by_cases hq : V.coeffDegree (τ 0) + V.coeffDegree (τ 1) = q
      · have hpar : ((fieldDegree n (V.field (τ 0) a) + fieldDegree n (V.field (τ 1) b)) *
              ((V.coeffDegree (τ 0) : ℤ) + V.coeffDegree (τ 1)) +
            fieldDegree n (V.field (τ 1) b) * ((V.coeffDegree (τ 0) : ℤ) +
              ((List.finRange (V.arity (τ 0))).map fun p => fieldDegree n (V.field (τ 0) p)).sum -
                fieldDegree n (V.field (τ 0) a)) +
            if 1 < 0 then (V.coeffDegree (τ 0) : ℤ) * V.coeffDegree (τ 1) else 0).negOnePow =
            ((n : ℤ) * q).negOnePow := by
          rw [coeffDegree_add_sum_fieldDegree, h.1, h.2.1, if_neg (by omega), ← hq,
            ← negOnePow_add_mul_pred ((n : ℤ) * _) n]
          congr 1
          simp only [fieldDegree]
          push_cast
          ring
        rw [hpar]
        simp only [signValue, Units.val_mul, Int.cast_mul]
        ring
      · rw [show wedgeValue [V.coeffAt (τ 0) x, V.coeffAt (τ 1) x] v = 0 from
          wedgeValue_of_degreeSum_ne (by simpa [degreeSum, Interaction.coeffAt] using hq) v]
        simp
  rw [pairSum]
  have hall := (Finset.sum_congr rfl fun τ (_ : τ ∈ Finset.univ) => key τ)
  rw [← Finset.mul_sum] at hall
  refine Eq.trans ?_ (hall.trans ?_)
  · convert rfl
  refine mul_eq_zero_of_right _ (Eq.trans ?_ hcme1)
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (finTwoArrowEquiv V.Monomial).symm _ _ fun z => rfl).symm

end QuantisationTheory.BVBFV
