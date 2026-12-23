import Canon.Other.Proofs.DiagramAlgebra.KLR.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of a KLR algebra

The defining relations are homogeneous when a dot on a strand of colour `i` has degree `i · i`
and a crossing of colours `i`, `j` has degree `-(i · j)`. The grading is packaged as an algebra
map to Laurent polynomials over the algebra that multiplies each monomial by `T` to its degree.
-/

noncomputable section

namespace Canon.KLR

universe u v

variable {I : Type u} (D : CartanDatum I)

/-- The degree `i · i` of a dot in position `a` of a sequence with colour `i` there. -/
def dotDegree (l : List I) (a : ℕ) : ℤ :=
  match l[a]? with
  | some i => D.dot i i
  | none => 0

/-- The degree `-(i · j)` of a crossing in position `a` of a sequence with colours `i`, `j` at
positions `a`, `a + 1`. -/
def crossingDegree (l : List I) (a : ℕ) : ℤ :=
  match l[a]?, l[a + 1]? with
  | some i, some j => -D.dot i j
  | _, _ => 0

lemma swapAt_getElem? (l : List I) {a b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) :
    (swapAt l a)[b]? = l[b]? := by
  induction l generalizing a b with
  | nil => cases a <;> rfl
  | cons i l ih =>
    cases a with
    | zero =>
      cases l with
      | nil => rfl
      | cons j l =>
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
        simp [swapAt]
    | succ a =>
      cases b with
      | zero => simp [swapAt]
      | succ b => simpa [swapAt] using ih (by omega : b ≠ a) (by omega)

variable {D}

lemma Seq.swap_val_append {ν : I →₀ ℕ} {s : Seq ν} {l₁ l₂ : List I} {i j : I} {a : ℕ}
    (hs : s.1 = l₁ ++ i :: j :: l₂) (ha : a = l₁.length) :
    (s.swap a).1 = l₁ ++ j :: i :: l₂ := by
  subst ha
  show swapAt s.1 l₁.length = _
  rw [hs, swapAt_append]

variable {k : Type v} [CommRing k] (P : KLRParameters D k) {ν : I →₀ ℕ}

open AddMonoidAlgebra (single)

/-- The element `∑ s, (g * e s) T ^ d s` attached to a degree function `d` on sequences. -/
def weighted (d : Seq ν → ℤ) (g : KLRAlgebra P ν) : AddMonoidAlgebra (KLRAlgebra P ν) ℤ :=
  ∑ s : Seq ν, single (d s) (g * e P s)

variable {P}

lemma weighted_mul_single (d : Seq ν → ℤ) (g : KLRAlgebra P ν) {t : Seq ν}
    {r : KLRAlgebra P ν} (hr : e P t * r = r) (n : ℤ) :
    weighted P d g * single n r = single (d t + n) (g * r) := by
  rw [weighted, Finset.sum_mul, Finset.sum_eq_single t]
  · rw [AddMonoidAlgebra.single_mul_single, mul_assoc, hr]
  · intro s _ hst
    rw [AddMonoidAlgebra.single_mul_single, mul_assoc, ← hr, ← mul_assoc (e P s),
      e_mul_of_ne P hst]
    simp
  · simp

lemma single_finsetSum {ι : Type*} (S : Finset ι) (n : ℤ) (f : ι → KLRAlgebra P ν) :
    single n (∑ b ∈ S, f b) = ∑ b ∈ S, single n (f b) :=
  map_sum (AddMonoidAlgebra.singleAddHom n) f S

lemma weighted_zero (d : Seq ν → ℤ) : weighted P d 0 = 0 := by simp [weighted]

lemma sum_single_e : ∑ s : Seq ν, single (0 : ℤ) (e P s) = 1 := by
  rw [AddMonoidAlgebra.one_def, ← sum_e P]
  exact (map_sum (AddMonoidAlgebra.singleAddHom (0 : ℤ)) _ _).symm

lemma ext_right {X Y : AddMonoidAlgebra (KLRAlgebra P ν) ℤ}
    (h : ∀ s : Seq ν, X * single 0 (e P s) = Y * single 0 (e P s)) : X = Y := by
  rw [← mul_one X, ← mul_one Y, ← sum_single_e, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => h s

variable (P ν) in
/-- The values of `KLR.degreeMap` on the generators. -/
def degreeGen : Gen ν → AddMonoidAlgebra (KLRAlgebra P ν) ℤ
  | .e s => single 0 (e P s)
  | .x a => weighted P (fun s => dotDegree D s.1 a) (x P ν a)
  | .tau a => weighted P (fun s => crossingDegree D s.1 a) (tau P ν a)

lemma e_mul_x_mul_e (a : ℕ) (s : Seq ν) : e P s * (x P ν a * e P s) = x P ν a * e P s := by
  rw [← mul_assoc, ← x_mul_e, mul_assoc, e_mul_self]

lemma e_mul_tau_mul_e (a : ℕ) (s : Seq ν) :
    e P (s.swap a) * (tau P ν a * e P s) = tau P ν a * e P s := by
  rw [← mul_assoc, ← tau_mul_e, mul_assoc, e_mul_self]

lemma degreeGen_x_mul (a : ℕ) {t : Seq ν} {r : KLRAlgebra P ν} (hr : e P t * r = r) (n : ℤ) :
    (degreeGen P ν (Gen.x a)) * single n r = single (dotDegree D t.1 a + n) (x P ν a * r) :=
  weighted_mul_single _ _ hr n

lemma degreeGen_tau_mul (a : ℕ) {t : Seq ν} {r : KLRAlgebra P ν} (hr : e P t * r = r) (n : ℤ) :
    (degreeGen P ν (Gen.tau a)) * single n r =
        single (crossingDegree D t.1 a + n) (tau P ν a * r) :=
  weighted_mul_single _ _ hr n

lemma e_mul_x_mul (a : ℕ) {t : Seq ν} {r : KLRAlgebra P ν} (hr : e P t * r = r) :
    e P t * (x P ν a * r) = x P ν a * r := by
  rw [← hr, ← mul_assoc (x P ν a), ← mul_assoc (e P t), e_mul_x_mul_e]

lemma e_mul_tau_mul (a : ℕ) {t : Seq ν} {r : KLRAlgebra P ν} (hr : e P t * r = r) :
    e P (t.swap a) * (tau P ν a * r) = tau P ν a * r := by
  rw [← hr, ← mul_assoc (tau P ν a), ← mul_assoc (e P (t.swap a)), e_mul_tau_mul_e]

lemma degreeGen_x_pow_mul (a : ℕ) {t : Seq ν} (m : ℕ) :
    ∀ {r : KLRAlgebra P ν}, e P t * r = r → ∀ n : ℤ,
      e P t * (x P ν a ^ m * r) = x P ν a ^ m * r ∧
        (degreeGen P ν (Gen.x a)) ^ m * single n r =
            single ((m : ℤ) * dotDegree D t.1 a + n) (x P ν a ^ m * r) := by
  induction m with
  | zero => intro r hr n; simp [hr]
  | succ m ih =>
    intro r hr n
    have h := ih hr n
    refine ⟨?_, ?_⟩
    · rw [pow_succ', mul_assoc, e_mul_x_mul _ h.1]
    · rw [pow_succ', pow_succ', mul_assoc, h.2, degreeGen_x_mul _ h.1, mul_assoc]
      congr 1
      push_cast
      ring

lemma degreeGen_evalPair_mul (p : MvPolynomial (Fin 2) k) (a b : ℕ) {t : Seq ν} {N : ℤ}
    (hN : ∀ m ∈ p.support, (m 0 : ℤ) * dotDegree D t.1 a + m 1 * dotDegree D t.1 b = N) :
    evalPair p (degreeGen P ν (Gen.x a)) (degreeGen P ν (Gen.x b)) * single 0 (e P t) =
      single N (evalPair p (x P ν a) (x P ν b) * e P t) := by
  rw [evalPair, evalPair, Finset.sum_mul, Finset.sum_mul, single_finsetSum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hb := degreeGen_x_pow_mul b (t := t) (m 1) (e_mul_self P t) 0
  have ha := degreeGen_x_pow_mul a (t := t) (m 0) hb.1 ((m 1 : ℤ) * dotDegree D t.1 b + 0)
  rw [smul_mul_assoc, smul_mul_assoc, mul_assoc, hb.2, ha.2, AddMonoidAlgebra.smul_single,
    mul_assoc, add_zero, hN m hm]

lemma degreeGen_dividedDiff_mul (p : MvPolynomial (Fin 2) k) (a b c : ℕ) {t : Seq ν} {N : ℤ}
    (hac : dotDegree D t.1 c = dotDegree D t.1 a)
    (hN : ∀ m ∈ p.support,
      ((m 0 : ℤ) - 1) * dotDegree D t.1 a + m 1 * dotDegree D t.1 b = N) :
    dividedDiff p (degreeGen P ν (Gen.x a)) (degreeGen P ν (Gen.x b)) (degreeGen P ν (Gen.x c)) *
        single 0 (e P t) =
      single N (dividedDiff p (x P ν a) (x P ν b) (x P ν c) * e P t) := by
  rw [dividedDiff, dividedDiff, Finset.sum_mul, Finset.sum_mul, single_finsetSum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hb := degreeGen_x_pow_mul b (t := t) (m 1) (e_mul_self P t) 0
  rw [smul_mul_assoc, smul_mul_assoc, ← AddMonoidAlgebra.smul_single]
  congr 1
  rw [mul_assoc, hb.2, mul_assoc, Finset.sum_mul, Finset.sum_mul,
    single_finsetSum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hc := degreeGen_x_pow_mul c (t := t) (m 0 - 1 - l) hb.1
    ((m 1 : ℤ) * dotDegree D t.1 b + 0)
  have ha := degreeGen_x_pow_mul a (t := t) l hc.1
    (((m 0 - 1 - l : ℕ) : ℤ) * dotDegree D t.1 c + ((m 1 : ℤ) * dotDegree D t.1 b + 0))
  rw [mul_assoc, hc.2, ha.2, mul_assoc]
  congr 1
  rw [Finset.mem_range] at hl
  rw [hac, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ← hN m hm]
  push_cast
  ring

lemma weight_of_mem_support {i j : I} {m : Fin 2 →₀ ℕ} (hm : m ∈ (P.Q i j).support) :
    (m 0 : ℤ) * D.dot i i + m 1 * D.dot j j = -2 * D.dot i j := by
  have hij : i ≠ j := by
    rintro rfl
    simp [P.Q_self] at hm
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
    P.isWeightedHomogeneous hij (MvPolynomial.mem_support_iff.1 hm)

lemma dotDegree_swap (s : Seq ν) {a b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) :
    dotDegree D (s.swap a).1 b = dotDegree D s.1 b := by
  rw [dotDegree, dotDegree, Seq.swap, swapAt_getElem? _ h h']

lemma crossingDegree_swap (s : Seq ν) {a b : ℕ} (h : a + 1 < b ∨ b + 1 < a) :
    crossingDegree D (s.swap a).1 b = crossingDegree D s.1 b := by
  rw [crossingDegree, crossingDegree, Seq.swap, swapAt_getElem? _ (by omega) (by omega),
    swapAt_getElem? _ (by omega) (by omega)]

lemma degreeGen_rel {p q : FreeAlgebra k (Gen ν)} (h : Rel P ν p q) :
    FreeAlgebra.lift k (degreeGen P ν) p = FreeAlgebra.lift k (degreeGen P ν) q := by
  have h0 (s : Seq ν) : e P s * e P s = e P s := e_mul_self P s
  cases h with
  | e_mul_e s t =>
    split_ifs with hst <;>
      simp [degreeGen, AddMonoidAlgebra.single_mul_single, e_mul_e, hst]
  | sum_e => simp [degreeGen, sum_single_e]
  | x_out a h => simp [degreeGen, x_out P h, weighted_zero]
  | tau_out a h => simp [degreeGen, tau_out P h, weighted_zero]
  | x_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [degreeGen.eq_1, degreeGen_x_mul a (h0 s)]
    rw [degreeGen, weighted, Finset.mul_sum, Finset.sum_eq_single s]
    · rw [AddMonoidAlgebra.single_mul_single, e_mul_x_mul_e, zero_add, add_zero]
    · intro t _ hts
      rw [AddMonoidAlgebra.single_mul_single, ← mul_assoc, ← x_mul_e, mul_assoc,
        e_mul_of_ne P hts.symm]
      simp
    · simp
  | tau_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [degreeGen.eq_1, degreeGen.eq_1, degreeGen_tau_mul a (h0 s)]
    rw [degreeGen, weighted, Finset.mul_sum, Finset.sum_eq_single s]
    · rw [AddMonoidAlgebra.single_mul_single, e_mul_tau_mul_e, zero_add, add_zero]
    · intro t _ hts
      rw [AddMonoidAlgebra.single_mul_single, ← mul_assoc, ← tau_mul_e, mul_assoc,
        e_mul_of_ne P hts.symm]
      simp
    · simp
  | x_mul_x a b =>
    refine ext_right fun s => ?_
    simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_assoc]
    rw [degreeGen_x_mul b (h0 s), degreeGen_x_mul a (e_mul_x_mul b (h0 s)),
      degreeGen_x_mul a (h0 s), degreeGen_x_mul b (e_mul_x_mul a (h0 s)), ← mul_assoc,
      x_mul_x P a b, mul_assoc]
    congr 1
    ring
  | tau_mul_tau a b h =>
    refine ext_right fun s => ?_
    simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_assoc]
    rw [degreeGen_tau_mul b (h0 s), degreeGen_tau_mul a (e_mul_tau_mul b (h0 s)),
      degreeGen_tau_mul a (h0 s), degreeGen_tau_mul b (e_mul_tau_mul a (h0 s)),
      crossingDegree_swap s (Or.inr h), crossingDegree_swap s (Or.inl h), ← mul_assoc,
      tau_mul_tau P h, mul_assoc]
    congr 1
    ring
  | tau_mul_x a b h h' =>
    refine ext_right fun s => ?_
    simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_assoc]
    rw [degreeGen_x_mul b (h0 s), degreeGen_tau_mul a (e_mul_x_mul b (h0 s)),
      degreeGen_tau_mul a (h0 s), degreeGen_x_mul b (e_mul_tau_mul a (h0 s)),
      dotDegree_swap s h h', ← mul_assoc, tau_mul_x P h h', mul_assoc]
    congr 1
    ring
  | tau_mul_x_left s l₁ l₂ i j hs =>
    have hw := Seq.swap_val_append hs rfl
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, apply_ite, map_zero]
    rw [degreeGen.eq_1, sub_mul, mul_assoc, mul_assoc, degreeGen_x_mul _ (h0 s),
      degreeGen_tau_mul _ (e_mul_x_mul _ (h0 s)), degreeGen_tau_mul _ (h0 s),
      degreeGen_x_mul _ (e_mul_tau_mul _ (h0 s))]
    have hr := tau_mul_x_left P hs rfl
    simp only [sub_mul, mul_assoc] at hr
    simp only [dotDegree, crossingDegree, hw, hs, List.getElem?_append_right, le_refl,
      Nat.le_add_right, Nat.sub_self, Nat.add_sub_cancel_left, List.getElem?_cons_zero,
      List.getElem?_cons_succ, add_zero]
    rw [add_comm (-D.dot i j), ← AddMonoidAlgebra.single_sub, hr]
    split_ifs with hij
    · subst hij; simp
    · simp
  | x_mul_tau_left s l₁ l₂ i j hs =>
    have hw := Seq.swap_val_append hs rfl
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, apply_ite, map_zero]
    rw [degreeGen.eq_1, sub_mul, mul_assoc, mul_assoc, degreeGen_x_mul _ (h0 s),
      degreeGen_tau_mul _ (e_mul_x_mul _ (h0 s)), degreeGen_tau_mul _ (h0 s),
      degreeGen_x_mul _ (e_mul_tau_mul _ (h0 s))]
    have hr := x_mul_tau_left P hs rfl
    simp only [sub_mul, mul_assoc] at hr
    simp only [dotDegree, crossingDegree, hw, hs, List.getElem?_append_right, le_refl,
      Nat.le_add_right, Nat.sub_self, Nat.add_sub_cancel_left, List.getElem?_cons_zero,
      List.getElem?_cons_succ, add_zero]
    rw [add_comm (-D.dot i j), ← AddMonoidAlgebra.single_sub, hr]
    split_ifs with hij
    · subst hij; simp
    · simp
  | tau_sq s l₁ l₂ i j hs =>
    have hw := Seq.swap_val_append hs rfl
    simp only [map_mul, map_evalPair, FreeAlgebra.lift_ι_apply]
    rw [degreeGen.eq_1, mul_assoc, degreeGen_tau_mul _ (h0 s),
      degreeGen_tau_mul _ (e_mul_tau_mul _ (h0 s)),
      degreeGen_evalPair_mul (P.Q i j) _ _ (N := -2 * D.dot i j), ← mul_assoc, tau_sq P hs rfl]
    · congr 1
      simp [crossingDegree, hw, hs, D.dot_comm j i]
      ring
    · intro m hm
      simpa [dotDegree, hs, List.getElem?_append_right] using weight_of_mem_support hm
  | braid s l₁ l₂ i j l hs =>
    have hw₁ := Seq.swap_val_append (l₂ := l :: l₂) hs rfl
    have hs' : s.1 = (l₁ ++ [i]) ++ j :: l :: l₂ := by simp [hs]
    have hw₂ := Seq.swap_val_append hs' (a := l₁.length + 1) (by simp)
    have hw₁' : (s.swap l₁.length).1 = (l₁ ++ [j]) ++ i :: l :: l₂ := by simp [hw₁]
    have hw₁₂ := Seq.swap_val_append hw₁' (a := l₁.length + 1) (by simp)
    have hw₂' : (s.swap (l₁.length + 1)).1 = l₁ ++ i :: l :: j :: l₂ := by simp [hw₂]
    have hw₂₁ := Seq.swap_val_append hw₂' rfl
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, apply_ite, map_zero, map_dividedDiff]
    rw [degreeGen.eq_1, sub_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
      degreeGen_tau_mul _ (h0 s), degreeGen_tau_mul _ (e_mul_tau_mul _ (h0 s)),
      degreeGen_tau_mul _ (e_mul_tau_mul _ (e_mul_tau_mul _ (h0 s))),
      degreeGen_tau_mul _ (h0 s), degreeGen_tau_mul _ (e_mul_tau_mul _ (h0 s)),
      degreeGen_tau_mul _ (e_mul_tau_mul _ (e_mul_tau_mul _ (h0 s)))]
    have hr := braid P hs rfl
    simp only [sub_mul, mul_assoc] at hr
    simp [crossingDegree, hw₁, hw₂, hw₁₂, hw₂₁, hs, Nat.add_assoc]
    rw [show -D.dot j l + (-D.dot i l + -D.dot i j) = -D.dot i j + (-D.dot i l + -D.dot j l) by
      ring, ← AddMonoidAlgebra.single_sub, hr]
    split_ifs with hil
    · subst hil
      rw [degreeGen_dividedDiff_mul (N := -2 * D.dot i j - D.dot i i)]
      · rw [D.dot_comm j i]; congr 1; ring
      · simp [dotDegree, hs, -CartanDatum.dot_self]
      · intro m hm
        have := weight_of_mem_support hm
        simp [dotDegree, hs, -CartanDatum.dot_self]
        linarith
    · simp

variable (P ν)

/-- The algebra map to Laurent polynomials over `R(ν)` that multiplies every product of generators
by `T` to the power of its degree. -/
def degreeMap : KLRAlgebra P ν →ₐ[k] AddMonoidAlgebra (KLRAlgebra P ν) ℤ :=
  lift (degreeGen P ν) fun _ _ => degreeGen_rel

/-- The homogeneous part of degree `n` of `R(ν)`, where `e s` has degree `0`, a dot on a strand
of colour `i` degree `i · i` and a crossing of colours `i`, `j` degree `-(i · j)`: the elements
that the map `KLR.degreeMap` multiplies by `T ^ n`.


-/
def degreePiece (n : ℤ) : Submodule k (KLRAlgebra P ν) :=
  LinearMap.eqLocus (degreeMap P ν).toLinearMap (AddMonoidAlgebra.lsingle n)

lemma mem_degreePiece {n : ℤ} {r : KLRAlgebra P ν} :
    r ∈ degreePiece P ν n ↔ degreeMap P ν r = single n r := Iff.rfl

instance : SetLike.GradedMonoid (degreePiece P ν) where
  one_mem := (mem_degreePiece P ν).2 (by rw [map_one]; rfl)
  mul_mem i j a b ha hb := by
    rw [mem_degreePiece] at *
    rw [map_mul, ha, hb, AddMonoidAlgebra.single_mul_single]

variable {ν}

lemma e_mem_degreePiece (s : Seq ν) : e P s ∈ degreePiece P ν 0 :=
  (mem_degreePiece P ν).2 (lift_mk _ _ _)

lemma x_mul_e_mem_degreePiece (a : ℕ) (s : Seq ν) :
    x P ν a * e P s ∈ degreePiece P ν (dotDegree D s.1 a) := by
  rw [mem_degreePiece, map_mul, x, e, degreeMap, lift_mk, lift_mk]
  exact (degreeGen_x_mul a (e_mul_self P s) 0).trans (by rw [add_zero]; rfl)

lemma tau_mul_e_mem_degreePiece (a : ℕ) (s : Seq ν) :
    tau P ν a * e P s ∈ degreePiece P ν (crossingDegree D s.1 a) := by
  rw [mem_degreePiece, map_mul, tau, e, degreeMap, lift_mk, lift_mk]
  exact (degreeGen_tau_mul a (e_mul_self P s) 0).trans (by rw [add_zero]; rfl)

lemma iSup_degreePiece : ⨆ n, degreePiece P ν n = ⊤ := by
  rw [eq_top_iff]
  intro r _
  induction r using KLR.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem 0 (SetLike.GradedOne.one_mem (A := degreePiece P ν)))
  | e s => exact Submodule.mem_iSup_of_mem 0 (e_mem_degreePiece P s)
  | x a =>
    rw [← mul_one (x P ν a), ← sum_e P, Finset.mul_sum]
    exact sum_mem fun s _ => Submodule.mem_iSup_of_mem _ (x_mul_e_mem_degreePiece P a s)
  | tau a =>
    rw [← mul_one (tau P ν a), ← sum_e P, Finset.mul_sum]
    exact sum_mem fun s _ => Submodule.mem_iSup_of_mem _ (tau_mul_e_mem_degreePiece P a s)
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | mul a b ha hb =>
    refine Submodule.iSup_induction _ (motive := (· * b ∈ ⨆ n, degreePiece P ν n)) (ha trivial)
      (fun i a' ha' => ?_) (by simp) (fun y z hy hz => by simpa [add_mul] using add_mem hy hz)
    refine Submodule.iSup_induction _ (motive := (a' * · ∈ ⨆ n, degreePiece P ν n)) (hb trivial)
      (fun j b' hb' => Submodule.mem_iSup_of_mem _ (SetLike.GradedMul.mul_mem ha' hb'))
      (by simp) fun y z hy hz => by simpa [mul_add] using add_mem hy hz

variable (ν)

lemma isInternal_degreePiece : DirectSum.IsInternal (degreePiece P ν) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨fun n => ?_, iSup_degreePiece P⟩
  rw [Submodule.disjoint_def]
  intro r hr hr'
  let c : KLRAlgebra P ν →ₗ[k] KLRAlgebra P ν :=
    { toFun := fun y => (degreeMap P ν y).coeff n
      map_add' := fun y z => by simp
      map_smul' := fun a y => by simp }
  have hc : r = c r := by
    show r = (degreeMap P ν r).coeff n
    rw [(mem_degreePiece P ν).1 hr]
    simp
  have : (⨆ j, ⨆ (_ : j ≠ n), degreePiece P ν j) ≤ LinearMap.ker c := by
    refine iSup₂_le fun j hj y hy => ?_
    show (degreeMap P ν y).coeff n = 0
    rw [(mem_degreePiece P ν).1 hy]
    simp [hj.symm]
  rw [hc]
  exact LinearMap.mem_ker.1 (this hr')

end Canon.KLR
