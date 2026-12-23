import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.Coefficient
import Mathlib.Algebra.Group.AddChar

/-!
# The phase of a sum of products of cells

If every cell that does not vanish is a positive number times a character of a degree, then so is
every coefficient of a half turn all of whose terms have one degree. A finite set of degrees is
followed along the walks.

## Main definitions

* `FarTopology.Subfactor.HasDegrees`: what a set of degrees says of a number.
* `FarTopology.Subfactor.doubleDegrees`, `FarTopology.Subfactor.singleDegrees`: the degrees of the
  coefficients.

## Main results

* `FarTopology.Subfactor.hasDegrees_doubleCoef`, `FarTopology.Subfactor.hasDegrees_singleCoef`.
* `FarTopology.Subfactor.sq_eq_one_of_hasDegrees`: the phase of a real number.
-/

open scoped ComplexConjugate Pointwise

noncomputable section

namespace FarTopology.Subfactor

open SmallIndexSubfactors

section Calculus

variable {D : Type} [AddCommGroup D] (χ : AddChar D Circle)

/-- The number vanishes if there is no degree, and is a positive number times the character of
`g` if `g` is the only degree. -/
def HasDegrees (x : ℂ) (s : Finset D) : Prop :=
  (s = ∅ → x = 0) ∧ ∀ g, s = {g} → ∃ t : ℝ, 0 < t ∧ x = t * χ g

variable {χ}

/-- Zero has no degree. -/
theorem hasDegrees_zero : HasDegrees χ 0 ∅ :=
  ⟨fun _ => rfl, fun g h => absurd h.symm (Finset.singleton_ne_empty g)⟩

/-- A positive number times a character has that degree. -/
theorem hasDegrees_smul_char {t : ℝ} (ht : 0 < t) (g : D) : HasDegrees χ (t * χ g) {g} :=
  ⟨fun h => absurd h (Finset.singleton_ne_empty g), fun g' h => by
    rw [Finset.singleton_inj] at h
    exact ⟨t, ht, by rw [h]⟩⟩

/-- One has degree zero. -/
theorem hasDegrees_one : HasDegrees χ 1 {0} := by
  simpa using hasDegrees_smul_char (χ := χ) one_pos (0 : D)

/-- A positive factor keeps the degrees. -/
theorem HasDegrees.ofReal_mul {x : ℂ} {s : Finset D} {c : ℝ} (hc : 0 < c)
    (h : HasDegrees χ x s) : HasDegrees χ ((c : ℂ) * x) s := by
  refine ⟨fun hs => by rw [h.1 hs, mul_zero], fun g hg => ?_⟩
  obtain ⟨t, ht, rfl⟩ := h.2 g hg
  exact ⟨c * t, mul_pos hc ht, by push_cast; ring⟩

variable [DecidableEq D]

/-- The conjugate has the opposite degrees. -/
theorem HasDegrees.conj {x : ℂ} {s : Finset D} (h : HasDegrees χ x s) :
    HasDegrees χ (conj x) (-s) := by
  refine ⟨fun hs => by rw [h.1 (by simpa using hs), map_zero], fun g hg => ?_⟩
  obtain ⟨t, ht, rfl⟩ := h.2 (-g) (by rw [← neg_neg s, hg, Finset.neg_singleton])
  exact ⟨t, ht, by rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
    AddChar.map_neg_eq_inv, inv_inv]⟩

/-- The degrees of a product are the sums. -/
theorem HasDegrees.mul {x y : ℂ} {s t : Finset D} (h : HasDegrees χ x s) (h' : HasDegrees χ y t) :
    HasDegrees χ (x * y) (s + t) := by
  refine ⟨fun hst => ?_, fun g hg => ?_⟩
  · rcases Finset.add_eq_empty.1 hst with hs | ht
    · rw [h.1 hs, zero_mul]
    · rw [h'.1 ht, mul_zero]
  obtain ⟨⟨e, he⟩, f, hf⟩ : s.Nonempty ∧ t.Nonempty :=
    Finset.add_nonempty.1 (hg ▸ Finset.singleton_nonempty g)
  have key : ∀ a ∈ s, ∀ b ∈ t, a + b = g := fun a ha b hb =>
    Finset.mem_singleton.1 (hg ▸ Finset.add_mem_add ha hb)
  obtain ⟨a, ha, rfl⟩ := h.2 e (Finset.eq_singleton_iff_unique_mem.2 ⟨he, fun a ha =>
    add_right_cancel ((key a ha f hf).trans (key e he f hf).symm)⟩)
  obtain ⟨b, hb, rfl⟩ := h'.2 f (Finset.eq_singleton_iff_unique_mem.2 ⟨hf, fun b hb =>
    add_left_cancel ((key e he b hb).trans (key e he f hf).symm)⟩)
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  rw [← key e he f hf, AddChar.map_add_eq_mul, Circle.coe_mul]
  push_cast
  ring

/-- The degrees of a sum are those of the terms. -/
theorem HasDegrees.sum {ι : Type*} {I : Finset ι} {x : ι → ℂ} {s : ι → Finset D}
    (h : ∀ i ∈ I, HasDegrees χ (x i) (s i)) : HasDegrees χ (∑ i ∈ I, x i) (I.biUnion s) := by
  refine ⟨fun hs => Finset.sum_eq_zero fun i hi =>
    (h i hi).1 (Finset.not_nonempty_iff_eq_empty.1 fun ⟨e, he⟩ =>
      Finset.notMem_empty e (hs ▸ Finset.mem_biUnion.2 ⟨i, hi, he⟩)), fun g hg => ?_⟩
  have hsub : ∀ i ∈ I, ∀ e ∈ s i, e = g := fun i hi e he =>
    Finset.mem_singleton.1 (hg ▸ Finset.mem_biUnion.2 ⟨i, hi, he⟩)
  have hex : ∀ i ∈ I, ∃ t : ℝ, 0 ≤ t ∧ x i = t * χ g ∧ ((s i).Nonempty → 0 < t) := by
    intro i hi
    rcases (s i).eq_empty_or_nonempty with he | ⟨e, he⟩
    · exact ⟨0, le_rfl, by simp [(h i hi).1 he], fun hn => absurd he hn.ne_empty⟩
    · obtain ⟨t, ht, hx⟩ := (h i hi).2 g (Finset.eq_singleton_iff_unique_mem.2
        ⟨hsub i hi e he ▸ he, hsub i hi⟩)
      exact ⟨t, ht.le, hx, fun _ => ht⟩
  choose! t ht0 htx htp using hex
  obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.1 (hg ▸ Finset.mem_singleton_self g :
    g ∈ I.biUnion s)
  refine ⟨∑ i ∈ I, t i, Finset.sum_pos' ht0 ⟨i, hi, htp i hi ⟨g, hei⟩⟩, ?_⟩
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl htx

omit [DecidableEq D] in
/-- A real number of one degree makes the character of twice the degree one. -/
theorem sq_eq_one_of_hasDegrees {x : ℂ} {g : D} (h : HasDegrees χ x {g})
    (hx : conj x = x) : χ g ^ 2 = 1 := by
  obtain ⟨t, ht, rfl⟩ := h.2 g rfl
  rw [map_mul, Complex.conj_ofReal] at hx
  have h' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne') hx
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inj] at h'
  rw [sq, ← inv_mul_cancel (χ g), h']

end Calculus

section Walks

variable {P Q : Type} [Fintype Q] [DecidableEq Q] {D : Type} [AddCommGroup D] [DecidableEq D]
  (nz : P → P → Q → Q → Bool) (deg : P → P → Q → Q → D)

/-- The degrees of an overlap. -/
def overlapDegrees (o : Q) : List P → List P → Q → Finset D
  | [_, _], [_, _], d => if d = o then {0} else ∅
  | b :: a :: c :: r, b' :: a' :: c' :: r', d =>
      (Finset.univ.filter fun k => nz a b k d ∧ nz a' b' k d).biUnion fun k =>
        {deg a b k d - deg a' b' k d} + overlapDegrees o (a :: c :: r) (a' :: c' :: r') k
  | _, _, _ => ∅

/-- The degrees of the product of the conjugate cells between two walks. -/
def ampDegrees : List Q → List P → Finset D
  | [_], [_, _] => {0}
  | d :: k :: t, b :: a :: c :: r =>
      if nz a b k d then ampDegrees (k :: t) (a :: c :: r) + {-deg a b k d} else ∅
  | _, _ => ∅

variable {nz deg} {cl : P → P → Q → Q → ℂ} {χ : AddChar D Circle}
  (hnz : ∀ a b c d, nz a b c d = false → cl a b c d = 0)
  (hdeg : ∀ a b c d, nz a b c d = true → ∃ t : ℝ, 0 < t ∧ cl a b c d = t * χ (deg a b c d))

include hnz hdeg

omit [Fintype Q] [DecidableEq Q] [DecidableEq D] in
/-- A cell has the degree of the table. -/
theorem hasDegrees_cell (a b : P) (c d : Q) :
    HasDegrees χ (cl a b c d) (if nz a b c d then {deg a b c d} else ∅) := by
  split_ifs with h
  · obtain ⟨t, ht, h'⟩ := hdeg a b c d h
    rw [h']
    exact hasDegrees_smul_char ht _
  · rw [hnz a b c d (Bool.eq_false_iff.2 h)]
    exact hasDegrees_zero

/-- An overlap has its degrees. -/
theorem hasDegrees_overlap (o : Q) : ∀ (A B : List P) (d : Q),
    HasDegrees χ (overlap cl o A B d) (overlapDegrees nz deg o A B d)
  | [_, _], [_, _], d => by
    simp only [overlap, overlapDegrees]
    split_ifs <;> first | exact hasDegrees_one | exact hasDegrees_zero
  | b :: a :: c :: r, b' :: a' :: c' :: r', d => by
    simp only [overlap, overlapDegrees]
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun k => nz a b k d ∧ nz a' b' k d)) fun k _ hk => ?_]
    · refine HasDegrees.sum fun k hk => ?_
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hk).2
      have h := ((hasDegrees_cell hnz hdeg a b k d).mul
        (hasDegrees_cell hnz hdeg a' b' k d).conj).mul
        (hasDegrees_overlap o (a :: c :: r) (a' :: c' :: r') k)
      rwa [if_pos h1, if_pos h2, Finset.neg_singleton, Finset.singleton_add_singleton,
        ← sub_eq_add_neg] at h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hk
      by_cases h1 : nz a b k d = true
      · rw [hnz a' b' k d (Bool.eq_false_iff.2 (hk h1)), map_zero, mul_zero, zero_mul]
      · rw [hnz a b k d (Bool.eq_false_iff.2 h1), zero_mul, zero_mul]
  | [], _, _ => by simpa [overlap, overlapDegrees] using hasDegrees_zero
  | [_], _, _ => by simpa [overlap, overlapDegrees] using hasDegrees_zero
  | [_, _], [], _ => by simpa [overlap, overlapDegrees] using hasDegrees_zero
  | [_, _], [_], _ => by simpa [overlap, overlapDegrees] using hasDegrees_zero
  | [_, _], _ :: _ :: _ :: _, _ => by simpa [overlap, overlapDegrees] using hasDegrees_zero
  | _ :: _ :: _ :: _, [], _ => by simpa [overlap, overlapDegrees] using hasDegrees_zero
  | _ :: _ :: _ :: _, [_], _ => by simpa [overlap, overlapDegrees] using hasDegrees_zero
  | _ :: _ :: _ :: _, [_, _], _ => by simpa [overlap, overlapDegrees] using hasDegrees_zero

omit [Fintype Q] [DecidableEq Q] in
/-- The product between two walks has its degrees. -/
theorem hasDegrees_pathAmp : ∀ (t : List Q) (A : List P),
    HasDegrees χ (pathAmp cl t A) (ampDegrees nz deg t A)
  | [_], [_, _] => by simpa [pathAmp, ampDegrees] using hasDegrees_one
  | d :: k :: t, b :: a :: c :: r => by
    simp only [pathAmp, ampDegrees]
    have h := (hasDegrees_pathAmp (k :: t) (a :: c :: r)).mul
      (hasDegrees_cell hnz hdeg a b k d).conj
    split_ifs with h1
    · rwa [if_pos h1, Finset.neg_singleton] at h
    · rwa [if_neg h1, Finset.neg_empty, Finset.add_empty] at h
  | [], _ => by simpa [pathAmp, ampDegrees] using hasDegrees_zero
  | [_], [] => by simpa [pathAmp, ampDegrees] using hasDegrees_zero
  | [_], [_] => by simpa [pathAmp, ampDegrees] using hasDegrees_zero
  | [_], _ :: _ :: _ :: _ => by simpa [pathAmp, ampDegrees] using hasDegrees_zero
  | _ :: _ :: _, [] => by simpa [pathAmp, ampDegrees] using hasDegrees_zero
  | _ :: _ :: _, [_] => by simpa [pathAmp, ampDegrees] using hasDegrees_zero
  | _ :: _ :: _, [_, _] => by simpa [pathAmp, ampDegrees] using hasDegrees_zero

end Walks

section Coefficients

variable {G H : GradedShape} (S : VertShape G H) {D : Type} [AddCommGroup D] [DecidableEq D]
  (nz : G.V → G.V → H.V → H.V → Bool) (deg : G.V → G.V → H.V → H.V → D) (y₀ : G.V)

/-- The degrees of the coefficient of one click. -/
def singleDegrees (t : List H.V) (p q : List G.V) : Finset D :=
  if S.vadj (pen p) (t.headD H.base) then
    ampDegrees nz deg t (lift y₀ p) + -ampDegrees nz deg t (pen p :: q)
  else ∅

/-- The degrees of the coefficient of two clicks. -/
def doubleDegrees (P p q : List G.V) : Finset D :=
  (Finset.univ.filter fun d => S.vadj (pen p) d ∧ S.vadj (pen P) d).biUnion fun d =>
    overlapDegrees nz deg H.base (pen P :: P) (lift y₀ p) d +
      overlapDegrees nz deg H.base (pen p :: q) (lift y₀ P) d

variable {nz deg} {cl : G.V → G.V → H.V → H.V → ℂ} {χ : AddChar D Circle}
  (hnz : ∀ a b c d, nz a b c d = false → cl a b c d = 0)
  (hdeg : ∀ a b c d, nz a b c d = true → ∃ t : ℝ, 0 < t ∧ cl a b c d = t * χ (deg a b c d))

include hnz hdeg

/-- The coefficient of one click has its degrees. -/
theorem hasDegrees_singleCoef {m : ℝ} (hm : 0 < m) (n : ℕ) (t : List H.V) (p q : List G.V) :
    HasDegrees χ (singleCoef S m y₀ cl n t p q) (singleDegrees S nz deg y₀ t p q) := by
  simp only [singleCoef, singleDegrees]
  split_ifs
  · exact HasDegrees.ofReal_mul (singleWeight_pos m y₀ hm n p)
      ((hasDegrees_pathAmp hnz hdeg _ _).mul (hasDegrees_pathAmp hnz hdeg _ _).conj)
  · exact hasDegrees_zero

/-- The coefficient of two clicks has its degrees. -/
theorem hasDegrees_doubleCoef {m : ℝ} (hm : 0 < m) (n : ℕ) (P p q : List G.V) :
    HasDegrees χ (doubleCoef S m y₀ cl n P p q) (doubleDegrees S nz deg y₀ P p q) := by
  simp only [doubleCoef, doubleDegrees]
  rw [← Finset.sum_filter]
  exact HasDegrees.sum fun d _ => HasDegrees.ofReal_mul (doubleWeight_pos m y₀ hm n P p d)
    ((hasDegrees_overlap hnz hdeg _ _ _ d).mul (hasDegrees_overlap hnz hdeg _ _ _ d))

/-- The two clicks of the projection of a vertex have the degrees of all its walks. -/
theorem hasDegrees_vertexCoef {m : ℝ} (hm : 0 < m) (n : ℕ) (v : G.V) (p q : List G.V) :
    HasDegrees χ (vertexCoef S m y₀ cl n v p q)
      ((walks G n v).biUnion fun P => doubleDegrees S nz deg y₀ P p q) :=
  HasDegrees.sum fun P _ => hasDegrees_doubleCoef S y₀ hnz hdeg hm n P p q

end Coefficients

end FarTopology.Subfactor

end
