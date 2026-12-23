import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.WalkSums
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.FrameMoves
import Canon.Lemmas.SmallIndexSubfactors.Duality.Click

/-!
# The clicks read on walks through the cells

Under a base with one neighbour a word of the row `0` one level up splits over the ends of the row
`1`: its components are read off by the cells, and two components have an overlap that follows the
two walks cell by cell. An ascending word lifts a walk by two steps. So the two clicks, and their
composite on the unit of one walk, pair with the units of walks by products of cells.

## Main definitions

* `FarTopology.Subfactor.overlap`, `FarTopology.Subfactor.pathAmp`: the products of cells.
* `FarTopology.Subfactor.singleCoef`, `FarTopology.Subfactor.doubleCoef`: the coefficients of one
  click and of two.

## Main results

* `FarTopology.Subfactor.tr_click_mul_word`: one click of a walk of the row `1`.
* `FarTopology.Subfactor.tr_doubleClick_mul_word`: two clicks of a walk of the row `0`.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

section Cells

variable {P Q : Type} [Fintype Q] [DecidableEq Q]

/-- The overlap of two walks of the upper row, one step longer, over an end of the lower row. -/
def overlap (cl : P → P → Q → Q → ℂ) (o : Q) : List P → List P → Q → ℂ
  | [_, _], [_, _], d => if d = o then 1 else 0
  | b :: a :: c :: r, b' :: a' :: c' :: r', d =>
      ∑ k, cl a b k d * conj (cl a' b' k d) * overlap cl o (a :: c :: r) (a' :: c' :: r') k
  | _, _, _ => 0

/-- The product of the conjugate cells between a walk of the lower row and one of the upper. -/
def pathAmp (cl : P → P → Q → Q → ℂ) : List Q → List P → ℂ
  | [_], [_, _] => 1
  | d :: k :: t, b :: a :: c :: r => pathAmp cl (k :: t) (a :: c :: r) * conj (cl a b k d)
  | _, _ => 0

end Cells

section Graph

variable {G H : GradedShape} (S : VertShape G H) (m : ℝ) (y₀ : G.V)

/-- The walk lifted by an ascending word. -/
def lift (p : List G.V) : List G.V := p.tail ++ [y₀, G.base]

/-- The vertex before the end of a walk. -/
def pen (p : List G.V) : G.V := p.tail.headD G.base

/-- The positive factor by which an ascending word lifts a walk. -/
def liftFactor : List G.V → ℝ
  | b :: a :: c :: r => liftFactor (a :: c :: r) /
      (√(m * G.weight a / G.weight c) * √(m * G.weight a / G.weight b))
  | [b, a] => 1 / (√(m * G.weight a / G.weight b) * √(m * G.weight a / G.weight y₀))
  | _ => 1

/-- The lift factor is positive. -/
theorem liftFactor_pos (hm : 0 < m) : ∀ p : List G.V, 0 < liftFactor m y₀ p
  | [] => one_pos
  | [_] => one_pos
  | [b, a] => by
    have := G.weight_pos a
    have := G.weight_pos b
    have := G.weight_pos y₀
    simp only [liftFactor]
    positivity
  | b :: a :: c :: r => by
    have := G.weight_pos a
    have := G.weight_pos b
    have := G.weight_pos c
    have := liftFactor_pos hm (a :: c :: r)
    simp only [liftFactor]
    positivity

/-- The factor of a term of one click. -/
def singleWeight (n : ℕ) (p : List G.V) : ℝ :=
  m ^ 2 * liftFactor m y₀ p * (G.weight (pen p) / (m * m ^ n))

/-- The factor of a term of two clicks. -/
def doubleWeight (n : ℕ) (P p : List G.V) (d : H.V) : ℝ :=
  m ^ 2 * m ^ 2 * liftFactor m y₀ p * liftFactor m y₀ P *
    (G.weight (pen p) * G.weight (pen P) / (m * m * H.weight d * m ^ n))

/-- The factor of one click is positive. -/
theorem singleWeight_pos (hm : 0 < m) (n : ℕ) (p : List G.V) :
    0 < singleWeight m y₀ n p := by
  have := liftFactor_pos m y₀ hm p
  have := G.weight_pos (pen p)
  simp only [singleWeight]
  positivity

/-- The factor of two clicks is positive. -/
theorem doubleWeight_pos (hm : 0 < m) (n : ℕ) (P p : List G.V) (d : H.V) :
    0 < doubleWeight (H := H) m y₀ n P p d := by
  have := liftFactor_pos m y₀ hm p
  have := liftFactor_pos m y₀ hm P
  have := G.weight_pos (pen p)
  have := G.weight_pos (pen P)
  have := H.weight_pos d
  simp only [doubleWeight]
  positivity

/-- The coefficient of the click of the unit of a walk of the row `1`. -/
def singleCoef (cl : G.V → G.V → H.V → H.V → ℂ) (n : ℕ) (t : List H.V) (p q : List G.V) : ℂ :=
  if S.vadj (pen p) (t.headD H.base) then
    (singleWeight m y₀ n p : ℂ) *
      (pathAmp cl t (lift y₀ p) * conj (pathAmp cl t (pen p :: q)))
  else 0

/-- The coefficient of two clicks of the unit of a walk of the row `0`. -/
def doubleCoef (cl : G.V → G.V → H.V → H.V → ℂ) (n : ℕ) (P p q : List G.V) : ℂ :=
  ∑ d, if S.vadj (pen p) d ∧ S.vadj (pen P) d then
    (doubleWeight m y₀ n P p d : ℂ) * (overlap cl H.base (pen P :: P) (lift y₀ p) d *
      overlap cl H.base (pen p :: q) (lift y₀ P) d)
  else 0

end Graph

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {G H : GradedShape} {F : RowFrame L 0 G} {E : RowFrame L 1 H}
  {S : VertShape G H} (V : VertFrame F E S)

/-- The component of a word of the row `0` over an end of the row `1`. -/
def component : List G.V → H.V → 𝔄
  | [_, _], d => if d = H.base then 1 else 0
  | b :: a :: c :: r, d =>
      ∑ k, conj (V.cell a b k d) • (component (a :: c :: r) k * E.hop k d r.length)
  | _, _ => 0

/-- A cell that is not zero lies on a square of edges. -/
theorem isSquare_of_cell_ne_zero {a b : G.V} {c d : H.V} (h : V.cell a b c d ≠ 0) :
    S.IsSquare a b c d := by
  by_contra hs
  exact h (if_neg hs)

/-- A component lies in the level of the row `1` under it and absorbs the projection at its
end. -/
theorem component_spec {n : ℕ} {e : G.V} {A : List G.V} (hA : A ∈ walks G (n + 1) e) (d : H.V) :
    component V A d ∈ L.alg 1 (1 + n) ∧ component V A d * E.proj d n = component V A d ∧
      (component V A d ≠ 0 → H.At d n) := by
  induction n generalizing e A d with
  | zero =>
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks hA
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hr
    simp only [component]
    split_ifs with h
    · subst h
      exact ⟨one_mem _, by rw [E.proj_base, mul_one], fun _ => GradedShape.at_base⟩
    · exact ⟨zero_mem _, zero_mul _, fun h => absurd rfl h⟩
  | succ n ih =>
    simp only [walks, Finset.mem_biUnion, Finset.mem_univ, true_and] at hA
    obtain ⟨a, ha⟩ := hA
    split_ifs at ha with hab
    swap
    · simp at ha
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks (n := n + 1) hA
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hr
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    simp only [component, hr]
    have key : ∀ k, conj (V.cell a e k d) • (component V (a :: c :: r) k * E.hop k d n) ≠ 0 →
        H.adj k d ∧ H.At k n := by
      intro k hk
      have h1 : component V (a :: c :: r) k ≠ 0 := fun h => hk (by rw [h, zero_mul, smul_zero])
      have h2 : V.cell a e k d ≠ 0 := fun h => hk (by rw [h, map_zero, zero_smul])
      exact ⟨(isSquare_of_cell_ne_zero V h2).2.1, (ih hA k).2.2 h1⟩
    refine ⟨sum_mem fun k _ => ?_, ?_, ?_⟩
    · by_cases hk : conj (V.cell a e k d) • (component V (a :: c :: r) k * E.hop k d n) = 0
      · rw [hk]; exact zero_mem _
      · exact (L.alg 1 (1 + (n + 1))).smul_mem (mul_mem
          (mem_row_of_le (Nat.le_succ n) (ih hA k).1)
          (E.hop_mem k d n (key k hk).1 (key k hk).2)) _
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : conj (V.cell a e k d) • (component V (a :: c :: r) k * E.hop k d n) = 0
      · rw [hk, zero_mul]
      · rw [smul_mul_assoc, mul_assoc, E.hop_mul_proj (key k hk).1 (key k hk).2]
    · intro h
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact (key k hk).2.succ (key k hk).1

/-- The adjoint of a component absorbs the projection at its end. -/
theorem proj_mul_star_component {n : ℕ} {e : G.V} {A : List G.V} (hA : A ∈ walks G (n + 1) e)
    (d : H.V) : E.proj d n * star (component V A d) = star (component V A d) := by
  obtain ⟨-, h, hat⟩ := component_spec V hA d
  rcases eq_or_ne (component V A d) 0 with h0 | h0
  · rw [h0, star_zero, mul_zero]
  · conv_rhs => rw [← h, star_mul, E.star_proj (hat h0)]

/-- **Components are orthogonal over different ends, and overlap along the cells.** -/
theorem star_component_mul_component {n : ℕ} {e f : G.V} {A B : List G.V}
    (hA : A ∈ walks G (n + 1) e) (hB : B ∈ walks G (n + 1) f) (d d' : H.V) :
    star (component V A d) * component V B d' =
        (if d = d' then overlap V.cell H.base A B d else 0) • E.proj d n ∧
      (overlap V.cell H.base A B d ≠ 0 → H.At d n) := by
  induction n generalizing e f A B d d' with
  | zero =>
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks hA
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hr
    obtain ⟨r', rfl, hr', -, -⟩ := exists_tail_of_mem_walks hB
    obtain ⟨a', rfl⟩ := List.length_eq_one_iff.1 hr'
    simp only [component, overlap]
    refine ⟨?_, fun h => ?_⟩
    · by_cases h : d = H.base
      · subst h
        rcases eq_or_ne H.base d' with rfl | h'
        · simp [E.proj_base]
        · simp [h', h'.symm]
      · simp [h]
    · obtain rfl : d = H.base := by simpa using h
      exact GradedShape.at_base
  | succ n ih =>
    simp only [walks, Finset.mem_biUnion, Finset.mem_univ, true_and] at hA hB
    obtain ⟨a, ha⟩ := hA
    obtain ⟨a', ha'⟩ := hB
    split_ifs at ha with hab
    swap
    · simp at ha
    split_ifs at ha' with hab'
    swap
    · simp at ha'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks (n := n + 1) hA
    obtain ⟨r', rfl, hr', -, -⟩ := exists_tail_of_mem_walks (n := n + 1) hB
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hr
    obtain ⟨c', r', rfl⟩ := List.exists_cons_of_length_eq_add_one hr'
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr hr'
    simp only [component, overlap, hr, hr']
    have key : ∀ k, V.cell a e k d ≠ 0 →
        overlap V.cell H.base (a :: c :: r) (a' :: c' :: r') k ≠ 0 → H.adj k d ∧ H.At k n :=
      fun k h1 h2 => ⟨(isSquare_of_cell_ne_zero V h1).2.1, (ih hA hB k k).2 h2⟩
    refine ⟨?_, fun h => ?_⟩
    · rw [star_sum, Finset.sum_mul]
      have inner : ∀ k, star (conj (V.cell a e k d) •
          (component V (a :: c :: r) k * E.hop k d n)) * (∑ k', conj (V.cell a' f k' d') •
            (component V (a' :: c' :: r') k' * E.hop k' d' n)) =
          (if d = d' then V.cell a e k d * conj (V.cell a' f k d) *
            overlap V.cell H.base (a :: c :: r) (a' :: c' :: r') k else 0) •
              E.proj d (n + 1) := by
        intro k
        rw [Finset.mul_sum, Finset.sum_eq_single k]
        · rw [star_smul, star_mul, Complex.star_def, Complex.conj_conj, smul_mul_smul_comm,
            mul_assoc (star (E.hop k d n)), ← mul_assoc (star (component V _ k)),
            (ih hA hB k k).1, if_pos rfl, smul_mul_assoc, mul_smul_comm, smul_smul]
          by_cases hz : V.cell a e k d * conj (V.cell a' f k d') *
              overlap V.cell H.base (a :: c :: r) (a' :: c' :: r') k = 0
          · rw [hz, zero_smul]
            rcases eq_or_ne d d' with rfl | hd
            · rw [if_pos rfl, hz, zero_smul]
            · rw [if_neg hd, zero_smul]
          · have h1 : V.cell a e k d ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
            have h2 : V.cell a' f k d' ≠ 0 := fun h =>
              hz (by rw [h, map_zero, mul_zero, zero_mul])
            obtain ⟨hkd, hk⟩ := key k h1 (right_ne_zero_of_mul hz)
            have hkd' := (isSquare_of_cell_ne_zero V h2).2.1
            rw [E.proj_mul_hop k d' n hkd' hk]
            rcases eq_or_ne d d' with rfl | hd
            · rw [if_pos rfl, E.star_hop_mul_hop k d n hkd hk]
            · rw [if_neg hd, E.star_hop_mul_hop_ne hkd hkd' hd hk, zero_smul, smul_zero]
        · intro k' _ hk'
          rw [star_smul, star_mul, smul_mul_smul_comm, mul_assoc (star (E.hop k d n)),
            ← mul_assoc (star (component V _ k)), (ih hA hB k k').1, if_neg hk'.symm, zero_smul,
            zero_mul, mul_zero, smul_zero]
        · exact fun h => absurd (Finset.mem_univ k) h
      rw [Finset.sum_congr rfl fun k _ => inner k, ← Finset.sum_smul]
      split_ifs with hd
      · rfl
      · rw [Finset.sum_const_zero]
    · obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := key k (left_ne_zero_of_mul (left_ne_zero_of_mul hk))
        (right_ne_zero_of_mul hk)
      exact h2.succ h1

/-- A walk of the row `1` meets the components along the cells. -/
theorem star_word_mul_component {n : ℕ} {c : H.V} {e : G.V} {t : List H.V} {A : List G.V}
    (ht : t ∈ walks H n c) (hA : A ∈ walks G (n + 1) e) (d : H.V) :
    star (word E t) * component V A d =
      (if d = c then pathAmp V.cell t A else 0) • E.proj c n := by
  induction n generalizing c e t A d with
  | zero =>
    simp only [walks] at ht
    split_ifs at ht with hc
    swap
    · simp at ht
    rw [Finset.mem_singleton] at ht
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks hA
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hr
    subst ht hc
    simp only [word, star_one, one_mul, component, pathAmp]
    split_ifs <;> simp [E.proj_base]
  | succ n ih =>
    simp only [walks, Finset.mem_biUnion, Finset.mem_univ, true_and] at ht hA
    obtain ⟨k, hk⟩ := ht
    obtain ⟨a, ha⟩ := hA
    split_ifs at hk with hkc
    swap
    · simp at hk
    split_ifs at ha with hab
    swap
    · simp at ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨s, rfl, hs, -, -⟩ := exists_tail_of_mem_walks ht
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks (n := n + 1) hA
    obtain ⟨b, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hr
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    simp only [word, component, pathAmp, hr, hs]
    rw [Finset.mul_sum, Finset.sum_eq_single k (fun k' _ hk' => by
      rw [mul_smul_comm, star_mul, mul_assoc (star (E.hop k c n)), ← mul_assoc (star (word E _)),
        ih ht hA k', if_neg hk', zero_smul, zero_mul, mul_zero, smul_zero])
      (fun h => absurd (Finset.mem_univ k) h)]
    rw [mul_smul_comm, star_mul, mul_assoc (star (E.hop k c n)), ← mul_assoc (star (word E _)),
      ih ht hA k, if_pos rfl, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (conj _)]
    by_cases hz : V.cell a e k d = 0
    · rw [hz, map_zero, mul_zero, zero_smul]
      rcases eq_or_ne d c with rfl | hd
      · rw [if_pos rfl, hz, map_zero, mul_zero, zero_smul]
      · rw [if_neg hd, zero_smul]
    · have hkd := (isSquare_of_cell_ne_zero V hz).2.1
      rw [E.proj_mul_hop k d n hkd hkc.2]
      rcases eq_or_ne d c with rfl | hd
      · rw [if_pos rfl, E.star_hop_mul_hop k d n hkc.1 hkc.2]
      · rw [if_neg hd, E.star_hop_mul_hop_ne hkc.1 hkd hd.symm hkc.2, zero_smul, smul_zero]

variable {y₀ : G.V} (hy : ∀ b, G.adj G.base b ↔ b = y₀) (hv : S.vadj y₀ H.base) {t : Circle}
  (ht : V.vert y₀ H.base 0 = (t : ℂ) • F.hop G.base y₀ 0)

include hy hv ht in
/-- **A word one level up splits into its components.** -/
theorem word_eq_sum_component {n : ℕ} {e : G.V} {A : List G.V} (hA : A ∈ walks G (n + 1) e) :
    word F A = conj (t : ℂ) •
      ∑ d, if S.vadj e d then component V A d * V.vert e d n else 0 := by
  induction n generalizing e A with
  | zero =>
    simp only [walks, Finset.mem_biUnion, Finset.mem_univ, true_and] at hA
    obtain ⟨a, ha⟩ := hA
    split_ifs at ha with hab hbase
    swap
    · simp at ha
    swap
    · simp at ha
    simp only [Finset.image_singleton, Finset.mem_singleton] at ha
    subst hbase ha
    obtain rfl := (hy e).1 hab.1
    rw [Finset.sum_eq_single H.base (fun d _ hd => by simp [component, hd]) (by simp), if_pos hv]
    simp only [word, component, if_pos, one_mul, ht, List.length_nil, smul_smul,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
  | succ n ih =>
    simp only [walks, Finset.mem_biUnion, Finset.mem_univ, true_and] at hA
    obtain ⟨a, ha⟩ := hA
    split_ifs at ha with hae
    swap
    · simp at ha
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨r, rfl, hr, -, -⟩ := exists_tail_of_mem_walks (n := n + 1) hA
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hr
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    rw [show word F (e :: a :: c :: r) = word F (a :: c :: r) * F.hop a e (n + 1) by
      rw [← hr]; rfl, ih hA, smul_mul_assoc, Finset.sum_mul]
    congr 1
    simp only [component, hr, Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_congr rfl fun (d : H.V) _ => show (if S.vadj e d then ∑ k,
        conj (V.cell a e k d) • (component V (a :: c :: r) k * E.hop k d n * V.vert e d (n + 1))
          else 0) = ∑ k, if S.vadj e d then conj (V.cell a e k d) •
        (component V (a :: c :: r) k * E.hop k d n * V.vert e d (n + 1)) else 0 by
      split_ifs <;> simp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : component V (a :: c :: r) k = 0
    · simp [hk]
    have hkat := (component_spec V hA k).2.2 hk
    by_cases hak : S.vadj a k
    · rw [if_pos hak, mul_assoc, V.vert_mul_hop_eq_sum hkat hak hae.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hed : S.vadj e d
      · by_cases hkd : H.adj k d
        · rw [if_pos ⟨hkd, hed⟩, if_pos hed, V.cellAt_eq_cell ⟨hae.1, hkd, hak, hed⟩ hkat,
            mul_smul_comm, mul_assoc]
        · rw [if_neg fun h => hkd h.1, if_pos hed, mul_zero,
            show V.cell a e k d = 0 from if_neg fun h => hkd h.2.1, map_zero, zero_smul]
      · rw [if_neg fun h => hed h.2, if_neg hed, mul_zero]
    · rw [if_neg hak, zero_mul]
      refine (Finset.sum_eq_zero fun d _ => ?_).symm
      rw [show V.cell a e k d = 0 from if_neg fun h => hak h.2.2.1, map_zero, zero_smul, ite_self]

include hy hv ht in
/-- The pairing of the row `1` with the unit of two words one level up. -/
theorem tr_mul_word_word {n : ℕ} {e : G.V} {A B : List G.V} {y : 𝔄}
    (hy' : y ∈ L.alg 1 (1 + n)) (hA : A ∈ walks G (n + 1) e) (hB : B ∈ walks G (n + 1) e) :
    L.tr (y * (word F A * star (word F B))) = ∑ d, if S.vadj e d then
      ((G.weight e / (L.modulus * H.weight d) : ℝ) : ℂ) *
        L.tr (y * (component V A d * star (component V B d))) else 0 := by
  obtain ⟨-, -, -, hat, -⟩ := exists_tail_of_mem_walks hA
  have hc : conj (t : ℂ) * star (conj (t : ℂ)) = 1 := by
    rw [Complex.star_def, Complex.conj_conj, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one]
  rw [word_eq_sum_component V hy hv ht hA, word_eq_sum_component V hy hv ht hB, star_smul,
    smul_mul_smul_comm, hc, one_smul, Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : S.vadj e d
  swap
  · rw [if_neg hd, zero_mul, mul_zero, map_zero, if_neg hd]
  rw [if_pos hd, if_pos hd, star_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
  by_cases hA0 : component V A d = 0
  · simp [hA0]
  have hdat := (component_spec V hA d).2.2 hA0
  have hterm : ∀ d', S.vadj e d' →
      L.tr (y * (component V A d * V.vert e d n * star (component V B d' * V.vert e d' n))) =
        L.tr (star (V.vert e d' n) *
          (star (component V B d') * y * component V A d) * V.vert e d n) := by
    intro d' _
    rw [star_mul, show y * (component V A d * V.vert e d n * (star (V.vert e d' n) *
      star (component V B d'))) = y * (component V A d * V.vert e d n * star (V.vert e d' n)) *
        star (component V B d') by simp only [mul_assoc], L.tr_mul_comm,
      show star (component V B d') * (y * (component V A d * V.vert e d n *
        star (V.vert e d' n))) = star (component V B d') * y * component V A d * V.vert e d n *
          star (V.vert e d' n) by simp only [mul_assoc], L.tr_mul_comm]
    simp only [mul_assoc]
  have hm : ∀ d', star (component V B d') * y * component V A d ∈ L.alg 1 (1 + n) := fun d' =>
    mul_mem (mul_mem (star_mem (component_spec V hB d').1) hy') (component_spec V hA d).1
  have hl : ∀ d', E.proj d' n * (star (component V B d') * y * component V A d) =
      star (component V B d') * y * component V A d := fun d' => by
    rw [← mul_assoc, ← mul_assoc, proj_mul_star_component V hB]
  have hr : ∀ d', star (component V B d') * y * component V A d * E.proj d n =
      star (component V B d') * y * component V A d := fun d' => by
    rw [mul_assoc, (component_spec V hA d).2.1]
  rw [Finset.sum_eq_single d]
  · rw [if_pos hd, hterm d hd, E.eq_smul_proj hdat (hm d) (hl d) (hr d), mul_smul_comm,
      smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc (star (V.vert e d n)),
      V.proj_mul_vert e d n hd hdat, V.star_vert_mul_vert e d n hd hdat,
      F.tr_proj e (n + 1) hat, E.tr_proj d n hdat,
      mul_assoc (star (component V B d)) y, L.tr_mul_comm _ (y * component V A d), mul_assoc y]
    push_cast
    have := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
    have := Complex.ofReal_ne_zero.2 (H.weight_pos d).ne'
    field_simp
    ring
  · intro d' _ hd'
    by_cases hed' : S.vadj e d'
    swap
    · rw [if_neg hed', star_zero, mul_zero, mul_zero, map_zero]
    by_cases hB0 : component V B d' = 0
    · simp [hB0]
    rw [if_pos hed', hterm d' hed', E.eq_zero_of_ne hd' ((component_spec V hB d').2.2 hB0) hdat
      (hm d') (hl d') (hr d'), mul_zero, zero_mul, map_zero]
  · exact fun h => absurd (Finset.mem_univ d) h

include hy in
/-- **An ascending word lifts a walk.** -/
theorem asc_mul_word : ∀ {n : ℕ} {v e : G.V} {r : List G.V}, v :: e :: r ∈ walks G n v →
    L.asc 0 n * word F (v :: e :: r) = (liftFactor L.modulus y₀ (v :: e :: r) : ℂ) •
        (word F (lift y₀ (v :: e :: r)) * star (F.hop v e n)) ∧
      lift y₀ (v :: e :: r) ∈ walks G (n + 1) e
  | 0, v, e, r, h => by
    obtain ⟨s, hs, hl, -, -⟩ := exists_tail_of_mem_walks h
    simp only [List.cons.injEq, true_and] at hs
    rw [← hs, List.length_cons] at hl
    omega
  | 1, v, e, r, h => by
    obtain ⟨s, hs, hl, -, hw⟩ := exists_tail_of_mem_walks h
    simp only [List.cons.injEq, true_and] at hs
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    simp only [List.cons.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨hev, rfl⟩ := hw
    obtain rfl := (hy v).1 hev
    have h0 := GradedShape.at_base (G := G)
    have he : L.e 1 = (G.foldRatio L.modulus G.base v)⁻¹ •
        (F.hop G.base v 0 * F.hop v G.base 1) := by
      have h := F.proj_succ_succ_eq_sum h0
      rw [F.proj_succ_succ G.base 0 h0, F.proj_base, one_mul, Finset.sum_eq_single v
        (fun b _ hb => if_neg fun hab => hb ((hy b).1 hab)) (by simp), if_pos hev] at h
      exact h
    have hdown : star (F.hop v G.base 1) =
        G.foldRatio L.modulus G.base v • (L.e 1 * F.hop G.base v 0) := by
      rw [F.hop_down G.base v 0 hev h0, star_smul, GradedShape.star_foldRatio, star_mul,
        star_star, (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq]
    refine ⟨?_, mem_walks_of_isWalk (by simp [isWalk, hev, G.adj_symm hev]) rfl⟩
    simp only [word, List.tail_cons, lift, List.cons_append, List.nil_append, List.length_nil,
      List.length_singleton, one_mul, liftFactor]
    rw [show L.asc 0 1 = L.e 1 by simp [asc_succ],
      show L.e 1 * F.hop G.base v 0 = L.e 1 * (L.e 1 * F.hop G.base v 0) by
        rw [← mul_assoc, (L.e_isStarProjection 1 le_rfl).isIdempotentElem.eq], hdown]
    nth_rw 1 [he]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    congr 1
    have := GradedShape.foldRatio_ne_zero (G := G) L.modulus_pos G.base v
    simp only [GradedShape.foldRatio] at this ⊢
    push_cast
    field_simp
  | n + 2, v, e, r, h => by
    obtain ⟨s, hs, hl, -, hw⟩ := exists_tail_of_mem_walks h
    simp only [List.cons.injEq, true_and] at hs
    subst hs
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hp : e :: c :: r ∈ walks G (n + 1) e :=
      mem_walks_of_isWalk (by simpa [isWalk] using hw.2) (by simpa using hl)
    obtain ⟨-, -, -, hat, -⟩ := exists_tail_of_mem_walks hp
    obtain ⟨ih, hlift⟩ := asc_mul_word hp
    obtain ⟨-, -, -, hcat, hwl⟩ := exists_tail_of_mem_walks hlift
    refine ⟨?_, mem_walks_of_isWalk (v := e) ?_ (by simpa [lift] using hl)⟩
    swap
    · simp only [lift, List.tail_cons, List.cons_append] at hwl
      change isWalk G (e :: c :: (r ++ [y₀, G.base])) = true
      simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hw.2.1, hwl⟩
    set k := n + 1 with hk
    simp only [List.length_cons] at hl
    have hlen : (r ++ [y₀, G.base]).length = k + 1 := by simp; omega
    have hw1 := (word_mem F hp).1
    rw [Nat.zero_add] at hw1
    have hee := (L.e_isStarProjection (k + 1) (by omega)).isIdempotentElem.eq
    have hse := (L.e_isStarProjection (k + 1) (by omega)).isSelfAdjoint.star_eq
    have hce := G.adj_symm hw.2.1
    have d1 : star (F.hop e c k) * L.e (k + 1) =
        (G.foldRatio L.modulus e c)⁻¹ • F.hop c e (k + 1) := by
      rw [F.hop_down e c k hce hat, smul_smul,
        inv_mul_cancel₀ (GradedShape.foldRatio_ne_zero L.modulus_pos e c), one_smul, Nat.zero_add]
    have d2 : L.e (k + 1) * F.hop e v k =
        (G.foldRatio L.modulus e v)⁻¹ • star (F.hop v e (k + 1)) := by
      rw [F.hop_down e v k hw.1 hat, star_smul, GradedShape.star_foldRatio, smul_smul,
        inv_mul_cancel₀ (GradedShape.foldRatio_ne_zero L.modulus_pos e v), one_smul, star_mul,
        star_star, Nat.zero_add, hse]
    simp only [lift, List.tail_cons] at ih
    simp only [lift, List.tail_cons, List.cons_append]
    rw [show word F (v :: e :: c :: r) = word F (e :: c :: r) * F.hop e v k by
        simp only [word, List.length_cons]; rw [show r.length + 1 = k by omega],
      show L.asc 0 (k + 1) = L.asc 0 k * L.e (k + 1) by rw [asc_succ, Nat.zero_add],
      show word F (e :: c :: (r ++ [y₀, G.base])) =
          word F (c :: (r ++ [y₀, G.base])) * F.hop c e (k + 1) by rw [← hlen]; rfl,
      show L.asc 0 k * L.e (k + 1) * (word F (e :: c :: r) * F.hop e v k) =
          L.asc 0 k * word F (e :: c :: r) * ((L.e (k + 1) * L.e (k + 1)) * F.hop e v k) by
        rw [hee, ← mul_assoc, mul_assoc (L.asc 0 k), L.e_mul_comm_of_mem le_rfl hw1]
        simp only [mul_assoc],
      ih, smul_mul_assoc, mul_assoc (L.e (k + 1)), mul_assoc (word F _) (star _),
      ← mul_assoc (star (F.hop e c k)), d1, d2, smul_mul_smul_comm, mul_smul_comm, smul_smul,
      List.cons_append, mul_assoc (word F _) (F.hop c e _)]
    congr 1
    simp only [liftFactor, GradedShape.foldRatio]
    push_cast
    field_simp

include hy hv ht in
/-- The click of an element of the row `1` on the unit of two walks. -/
theorem tr_click_mul_word_word {n : ℕ} {v e : G.V} {r q : List G.V} {y : 𝔄}
    (hy' : y ∈ L.alg 1 (1 + n)) (hp : v :: e :: r ∈ walks G n v) (hq : q ∈ walks G n v) :
    L.tr (click L 0 n y * (word F (v :: e :: r) * star (word F q))) =
      (L.modulus : ℂ) ^ 2 * (liftFactor L.modulus y₀ (v :: e :: r) : ℂ) *
        ∑ d, if S.vadj e d then ((G.weight e / (L.modulus * H.weight d) : ℝ) : ℂ) *
          L.tr (y * (component V (lift y₀ (v :: e :: r)) d * star (component V (e :: q) d)))
        else 0 := by
  obtain ⟨h1, h2⟩ := asc_mul_word (F := F) hy hp
  obtain ⟨s, hs, -, -, hw⟩ := exists_tail_of_mem_walks hp
  simp only [List.cons.injEq, true_and] at hs
  subst hs
  simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨s, rfl, hsl, -, hqw⟩ := exists_tail_of_mem_walks hq
  have hq' : e :: v :: s ∈ walks G (n + 1) e :=
    mem_walks_of_isWalk (by simp [isWalk, G.adj_symm hw.1, hqw]) (by simp [hsl])
  have hX : word F (v :: e :: r) * star (word F (v :: s)) ∈ L.alg 0 (0 + n) :=
    mul_mem (word_mem F hp).1 (star_mem (word_mem F hq).1)
  rw [tr_click_mul _ hX, mul_assoc y, ← mul_assoc (L.asc 0 n), h1, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul, mul_assoc (word F (lift y₀ _)),
    show star (F.hop v e n) * star (word F (v :: s)) = star (word F (e :: v :: s)) by
      simp only [word, hsl, star_mul],
    tr_mul_word_word V hy hv ht hy' h2 hq']
  ring

/-- A walk of positive length has a vertex before its end. -/
theorem exists_pen_of_mem_walks {n : ℕ} (hn : 1 ≤ n) {v : G.V} {p : List G.V}
    (hp : p ∈ walks G n v) : ∃ r, p = v :: pen p :: r := by
  obtain ⟨s, rfl, hl, -, -⟩ := exists_tail_of_mem_walks hp
  obtain ⟨e, r, rfl⟩ : ∃ e r, s = e :: r := List.exists_cons_of_length_pos (by omega)
  exact ⟨r, rfl⟩

include hy hv ht in
/-- **One click of the unit of a walk of the row `1`.** -/
theorem tr_click_mul_word {n : ℕ} (hn : 1 ≤ n) {v : G.V} {c : H.V} {s : List H.V}
    {p q : List G.V} (hs : s ∈ walks H n c) (hp : p ∈ walks G n v) (hq : q ∈ walks G n v) :
    L.tr (click L 0 n (word E s * star (word E s)) * (word F p * star (word F q))) =
      singleCoef S L.modulus y₀ V.cell n s p q := by
  obtain ⟨r, hr⟩ := exists_pen_of_mem_walks hn hp
  obtain ⟨s', hs', -, hcat, -⟩ := exists_tail_of_mem_walks hs
  set e := pen p with he
  rw [hr] at hp
  obtain ⟨-, hl⟩ := asc_mul_word (F := F) hy hp
  obtain ⟨x, hx, -, -, hw⟩ := exists_tail_of_mem_walks hp
  simp only [List.cons.injEq, true_and] at hx
  subst hx
  simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨q', rfl, hql, -, hqw⟩ := exists_tail_of_mem_walks hq
  have hq' : e :: v :: q' ∈ walks G (n + 1) e :=
    mem_walks_of_isWalk (by simp [isWalk, G.adj_symm hw.1, hqw]) (by simp [hql])
  have hy' : word E s * star (word E s) ∈ L.alg 1 (1 + n) :=
    mul_mem (word_mem E hs).1 (star_mem (word_mem E hs).1)
  rw [hr, tr_click_mul_word_word V hy hv ht hy' hp hq, Finset.sum_eq_single c]
  · rw [singleCoef, show pen (v :: e :: r) = e from rfl, hs', List.headD_cons]
    by_cases hec : S.vadj e c
    swap
    · rw [if_neg hec, if_neg hec, mul_zero]
    rw [if_pos hec, if_pos hec, ← hs']
    rw [show word E s * star (word E s) * (component V (lift y₀ (v :: e :: r)) c *
        star (component V (e :: v :: q') c)) = word E s *
          (star (word E s) * component V (lift y₀ (v :: e :: r)) c *
            star (component V (e :: v :: q') c)) by simp only [mul_assoc],
      star_word_mul_component V hs hl c, if_pos rfl, L.tr_mul_comm,
      mul_assoc (_ • E.proj c n),
      show star (component V (e :: v :: q') c) * word E s =
          star (star (word E s) * component V (e :: v :: q') c) by rw [star_mul, star_star],
      star_word_mul_component V hs hq' c, if_pos rfl, star_smul, E.star_proj hcat,
      smul_mul_smul_comm, E.proj_mul_proj hcat, map_smul, smul_eq_mul, E.tr_proj c n hcat,
      Complex.star_def, singleWeight, show pen (v :: e :: r) = e from rfl]
    push_cast
    have := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
    have := Complex.ofReal_ne_zero.2 (H.weight_pos c).ne'
    field_simp
  · intro d _ hd
    rw [show word E s * star (word E s) * (component V (lift y₀ (v :: e :: r)) d *
        star (component V (e :: v :: q') d)) = word E s *
          (star (word E s) * component V (lift y₀ (v :: e :: r)) d *
            star (component V (e :: v :: q') d)) by simp only [mul_assoc],
      star_word_mul_component V hs hl d, if_neg hd, zero_smul, zero_mul, mul_zero, map_zero,
      mul_zero, ite_self]
  · exact fun h => absurd (Finset.mem_univ c) h

include hy hv ht in
/-- **Two clicks of the unit of a walk of the row `0`.** -/
theorem tr_doubleClick_mul_word {n : ℕ} (hn : 1 ≤ n) {v w : G.V} {P p q : List G.V}
    (hP : P ∈ walks G n w) (hp : p ∈ walks G n v) (hq : q ∈ walks G n v) :
    L.tr (click L 0 n (click L 1 n (L.shift (word F P * star (word F P)))) *
        (word F p * star (word F q))) = doubleCoef S L.modulus y₀ V.cell n P p q := by
  obtain ⟨r, hr⟩ := exists_pen_of_mem_walks hn hp
  obtain ⟨R, hR⟩ := exists_pen_of_mem_walks hn hP
  set e := pen p with he
  set f := pen P with hf
  rw [hr] at hp
  rw [hR] at hP
  obtain ⟨-, hl⟩ := asc_mul_word (F := F) hy hp
  obtain ⟨-, hL⟩ := asc_mul_word (F := F) hy hP
  obtain ⟨x, hx, -, -, hw⟩ := exists_tail_of_mem_walks hp
  simp only [List.cons.injEq, true_and] at hx
  subst hx
  obtain ⟨X, hX, hXl, -, hW⟩ := exists_tail_of_mem_walks hP
  simp only [List.cons.injEq, true_and] at hX
  subst hX
  simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq] at hw hW
  obtain ⟨q', rfl, hql, -, hqw⟩ := exists_tail_of_mem_walks hq
  have hq' : e :: v :: q' ∈ walks G (n + 1) e :=
    mem_walks_of_isWalk (by simp [isWalk, G.adj_symm hw.1, hqw]) (by simp [hql])
  have hP' : f :: w :: f :: R ∈ walks G (n + 1) f :=
    mem_walks_of_isWalk (by simp [isWalk, G.adj_symm hW.1, hW.1, hW.2]) (by simp at hXl ⊢; omega)
  have hG : click L 1 n (L.shift (word F P * star (word F P))) ∈ L.alg 1 (1 + n) :=
    click_mem 1 n _
  have hWm : word F P * star (word F P) ∈ L.alg 0 n := by
    have := (word_mem F hP).1
    rw [Nat.zero_add, ← hR] at this
    exact mul_mem this (star_mem this)
  rw [hr, tr_click_mul_word_word V hy hv ht hG hp hq, doubleCoef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show pen (v :: e :: r) = e from rfl, ← hf]
  by_cases hed : S.vadj e d
  swap
  · rw [if_neg hed, mul_zero, if_neg fun h => hed h.1]
  rw [if_pos hed]
  set A := component V (lift y₀ (v :: e :: r)) d
  set B := component V (e :: v :: q') d
  have hZ : A * star B ∈ L.alg 1 (1 + n) :=
    mul_mem (component_spec V hl d).1 (star_mem (component_spec V hq' d).1)
  rw [show L.tr (click L 1 n (L.shift (word F P * star (word F P))) * (A * star B)) =
      L.tr (click L 0 n (A * star B) * (word F P * star (word F P))) from
        tr_click_shift_mul hWm (L.alg_mono _ _ _ _ le_rfl (by omega) hZ)]
  rw [hR, tr_click_mul_word_word V hy hv ht hZ hP hP, Finset.sum_eq_single d]
  · by_cases hfd : S.vadj f d
    swap
    · rw [if_neg hfd, if_neg fun h => hfd h.2]
      ring
    rw [if_pos hfd, if_pos ⟨hed, hfd⟩]
    rw [show A * star B * (component V (lift y₀ (w :: f :: R)) d *
        star (component V (f :: w :: f :: R) d)) =
          A * (star B * component V (lift y₀ (w :: f :: R)) d) *
            star (component V (f :: w :: f :: R) d) by simp only [mul_assoc]]
    rw [(star_component_mul_component V hq' hL d d).1, if_pos rfl, mul_smul_comm, smul_mul_assoc,
      map_smul, smul_eq_mul, (component_spec V hl d).2.1, L.tr_mul_comm,
      (star_component_mul_component V hP' hl d d).1, if_pos rfl, map_smul, smul_eq_mul]
    by_cases hz : overlap V.cell H.base (f :: w :: f :: R) (lift y₀ (v :: e :: r)) d = 0
    · rw [hz]
      ring
    rw [E.tr_proj d n ((star_component_mul_component V hP' hl d d).2 hz), doubleWeight,
      show pen (v :: e :: r) = e from rfl, show pen (w :: f :: R) = f from rfl]
    push_cast
    have := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
    have := Complex.ofReal_ne_zero.2 (H.weight_pos d).ne'
    field_simp
  · intro d' _ hd'
    rw [show A * star B * (component V (lift y₀ (w :: f :: R)) d' *
        star (component V (f :: w :: f :: R) d')) =
          A * (star B * component V (lift y₀ (w :: f :: R)) d') *
            star (component V (f :: w :: f :: R) d') by simp only [mul_assoc],
      (star_component_mul_component V hq' hL d d').1, if_neg hd'.symm, zero_smul, mul_zero,
      zero_mul, map_zero, mul_zero, ite_self]
  · exact fun h => absurd (Finset.mem_univ d) h

end FarTopology.Subfactor

end
