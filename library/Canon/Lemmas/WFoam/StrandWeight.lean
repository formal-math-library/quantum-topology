import Canon.Lemmas.WFoam.StrandDiagram
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# A weight system on arrow diagrams on strands

The Lie algebra of the Euclidean motions of three-space acts on the four-dimensional space
spanned by a vacuum vector and three coordinates: the translations `P₁, P₂, P₃` send the
vacuum to the coordinates, the rotations `J₁, J₂, J₃` act on the coordinates by the cross
product. Colour the arrows of a diagram on strands by `1, 2, 3`, replace every tail by the
translation and every head by the rotation of the colour of its arrow, multiply along the
strands and sum a product of matrix entries over all colourings: the integer obtained does
not depend on the numbering of the arrows, is unchanged by TC and RI and vanishes on the
signed sum of the four diagrams of every 4T relation, because translations commute, `Jₐ`
commutes with `Pₐ`, and `[Jₐ, P_b] = ∑ ε_{abc} P_c`, `[Jₐ, J_b] = ∑ ε_{abc} J_c`.
-/

namespace WFoamB

namespace StrandWeight

variable {n : ℕ}

/-- The structure constants of the cross product: `ε c d e` is `1` when `(c, d, e)` is a
cyclic rotation of `(0, 1, 2)`, `-1` when it is a rotation of `(0, 2, 1)`, else `0`. -/
def eps (c d e : Fin 3) : ℤ :=
  if (c.1 + 1) % 3 = d.1 ∧ (d.1 + 1) % 3 = e.1 then 1
  else if (c.1 + 2) % 3 = d.1 ∧ (d.1 + 2) % 3 = e.1 then -1 else 0

/-- The translation `P_c`: it sends the vacuum vector, with index `0`, to the coordinate
vector with index `c + 1`, and the coordinate vectors to zero. -/
def transl (c : Fin 3) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => if i = c.succ ∧ j = 0 then 1 else 0

/-- The rotation `J_c`: it sends the coordinate vector `d` to `∑ₑ ε c d e` times the
coordinate vector `e`, the cross product with the `c`-th vector, and the vacuum to zero. -/
def rot (c : Fin 3) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => ∑ d : Fin 3, ∑ e : Fin 3, if i = e.succ ∧ j = d.succ then eps c d e else 0

/-- The structure constants are antisymmetric in their last two indices. -/
theorem eps_swap (c d e : Fin 3) : eps c e d = -eps c d e := by
  revert c d e
  decide

/-- Translations commute. -/
theorem transl_comm (c d : Fin 3) : transl c * transl d = transl d * transl c := by
  ext i j
  revert c d i j
  decide

/-- A rotation commutes with the translation along its axis. -/
theorem rot_transl_self (c : Fin 3) : rot c * transl c = transl c * rot c := by
  ext i j
  revert c i j
  decide

/-- The commutator of a rotation and a translation is a combination of translations. -/
theorem rot_transl (c d : Fin 3) :
    rot c * transl d - transl d * rot c = ∑ e, eps c d e • transl e := by
  ext i j
  rw [Matrix.sub_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply]
  revert c d i j
  decide

/-- The commutator of two rotations is a combination of rotations, with the same
coefficients. -/
theorem rot_rot (c d : Fin 3) :
    rot c * rot d - rot d * rot c = ∑ e, eps c d e • rot e := by
  ext i j
  rw [Matrix.sub_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply]
  revert c d i j
  decide

/-- The matrix of an arrow end under a colouring of the arrows `0, …, d - 1`: the
translation of the colour of the arrow for a tail, the rotation for a head. -/
def letterMat (d : ℕ) (α : Fin d → Fin 3) : ℕ ⊕ ℕ → Matrix (Fin 4) (Fin 4) ℤ
  | Sum.inl a => if h : a < d then transl (α ⟨a, h⟩) else 1
  | Sum.inr a => if h : a < d then rot (α ⟨a, h⟩) else 1

/-- The weight of a family of words for given matrices of the letters: the product over the
strands of the entry in row `r s` and column `c s` of the product of the matrices along the
word of the strand `s`. -/
def famWeight (r c : Fin n → Fin 4) (f : ℕ ⊕ ℕ → Matrix (Fin 4) (Fin 4) ℤ)
    (w : Fin n → List (ℕ ⊕ ℕ)) : ℤ :=
  ∏ s, ((w s).map f).prod (r s) (c s)

/-- The weight of an arrow diagram on strands: the sum over the colourings of its arrows of
the weights of its words, with translations at the tails and rotations at the heads. -/
def weight (r c : Fin n → Fin 4) (D : StrandDiagram n) : ℤ :=
  ∑ α : Fin D.degree → Fin 3, famWeight r c (letterMat D.degree α) D.1

variable (r c : Fin n → Fin 4)

/-- The weight of a diagram with `d` arrows as a sum over the colourings of `d` arrows. -/
theorem weight_eq (D : StrandDiagram n) {d : ℕ} (h : D.degree = d) :
    weight r c D = ∑ α : Fin d → Fin 3, famWeight r c (letterMat d α) D.1 := by
  subst h
  rfl

/-- The weight of a family of words only depends on the matrices of its letters. -/
theorem famWeight_congr {f g : ℕ ⊕ ℕ → Matrix (Fin 4) (Fin 4) ℤ} {w : Fin n → List (ℕ ⊕ ℕ)}
    (h : ∀ s, ∀ x ∈ w s, f x = g x) : famWeight r c f w = famWeight r c g w := by
  unfold famWeight
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [List.map_congr_left (h s)]

/-- The product of the matrices along a word in which every letter is replaced by a word is
the product along the word of the products of the replacements. -/
theorem prod_map_flatMap (f : ℕ ⊕ ℕ → Matrix (Fin 4) (Fin 4) ℤ) (g : ℕ ⊕ ℕ → List (ℕ ⊕ ℕ))
    (l : List (ℕ ⊕ ℕ)) :
    ((l.flatMap g).map f).prod = (l.map fun e => ((g e).map f).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]

/-- Moving the letter `m` next to the letter `m'` in a family of words gives the weight of
the family in which `m` has the unit matrix and `m'` the product of the two matrices, in
the order in which the two letters stand after the move. -/
theorem famWeight_move (f : ℕ ⊕ ℕ → Matrix (Fin 4) (Fin 4) ℤ) (w : Fin n → List (ℕ ⊕ ℕ))
    {m m' : ℕ ⊕ ℕ} (hne : m ≠ m') (below : Bool) :
    famWeight r c f (fun i => (w i).flatMap (ArrowWord.move m m' below)) =
      famWeight r c (Function.update (Function.update f m 1) m'
        (if below then f m * f m' else f m' * f m)) w := by
  unfold famWeight
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [prod_map_flatMap]
  suffices h : ∀ e, ((ArrowWord.move m m' below e).map f).prod =
      Function.update (Function.update f m 1) m' (if below then f m * f m' else f m' * f m) e by
    rw [List.map_congr_left fun e _ => h e]
  intro e
  unfold ArrowWord.move
  by_cases h1 : e = m
  · subst h1
    rw [if_pos rfl, Function.update_of_ne hne, Function.update_self]
    rfl
  · by_cases h2 : e = m'
    · subst h2
      rw [if_neg h1, if_pos rfl, Function.update_self]
      cases below <;> simp
    · rw [if_neg h1, if_neg h2, Function.update_of_ne h2, Function.update_of_ne h1]
      simp

/-- The weight of a diagram in which an end is moved next to another end, as a sum over the
colourings of the arrows of the diagram. -/
theorem weight_reattach (W : StrandDiagram n) {m m' : ℕ ⊕ ℕ} (hm : m ∈ ArrowWord.ends W.1)
    (hm' : m' ∈ ArrowWord.ends W.1) (hne : m ≠ m') (below : Bool) :
    weight r c (W.reattach m m' below) =
      ∑ α : Fin W.degree → Fin 3,
        famWeight r c (Function.update (Function.update (letterMat W.degree α) m 1) m'
          (if below then letterMat W.degree α m * letterMat W.degree α m'
            else letterMat W.degree α m' * letterMat W.degree α m)) W.1 := by
  rw [weight_eq r c _ (StrandDiagram.degree_reattach_eq W hm hm' hne below),
    StrandDiagram.reattach_val W hm hm' hne below]
  exact Finset.sum_congr rfl fun α _ => famWeight_move r c _ _ hne below

/-- The weight takes the same value on the two diagrams of a TC relation. -/
theorem weight_tc (W : StrandDiagram n) (a b : ℕ) (ha : a < W.degree) (hb : b < W.degree)
    (hab : a ≠ b) :
    weight r c (W.reattach (Sum.inl a) (Sum.inl b) true) =
      weight r c (W.reattach (Sum.inl a) (Sum.inl b) false) := by
  have hma := (ArrowWord.IsValid.mem_ends W.2 (Sum.inl a)).2 ha
  have hmb := (ArrowWord.IsValid.mem_ends W.2 (Sum.inl b)).2 hb
  have hne : (Sum.inl a : ℕ ⊕ ℕ) ≠ Sum.inl b := fun h => hab (Sum.inl.inj h)
  rw [weight_reattach r c W hma hmb hne, weight_reattach r c W hma hmb hne]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h : letterMat W.degree α (Sum.inl a) * letterMat W.degree α (Sum.inl b) =
      letterMat W.degree α (Sum.inl b) * letterMat W.degree α (Sum.inl a) := by
    simp only [letterMat, dif_pos ha, dif_pos hb]
    exact transl_comm _ _
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [h]

/-- The weight takes the same value on the two diagrams of an RI relation. -/
theorem weight_ri (W : StrandDiagram n) (a : ℕ) (ha : a < W.degree) :
    weight r c (W.reattach (Sum.inr a) (Sum.inl a) true) =
      weight r c (W.reattach (Sum.inr a) (Sum.inl a) false) := by
  have hma := (ArrowWord.IsValid.mem_ends W.2 (Sum.inr a)).2 ha
  have hmb := (ArrowWord.IsValid.mem_ends W.2 (Sum.inl a)).2 ha
  have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl a := Sum.inr_ne_inl
  rw [weight_reattach r c W hma hmb hne, weight_reattach r c W hma hmb hne]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h : letterMat W.degree α (Sum.inr a) * letterMat W.degree α (Sum.inl a) =
      letterMat W.degree α (Sum.inl a) * letterMat W.degree α (Sum.inr a) := by
    simp only [letterMat, dif_pos ha]
    exact rot_transl_self _
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [h]

/-- The weight of a family of words without repeated letters is a linear function of the
matrix of each of its letters. -/
theorem exists_linear (w : Fin n → List (ℕ ⊕ ℕ)) (hnd : (ArrowWord.ends w).Nodup)
    {x : ℕ ⊕ ℕ} (hx : x ∈ ArrowWord.ends w) (f : ℕ ⊕ ℕ → Matrix (Fin 4) (Fin 4) ℤ) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℤ →ₗ[ℤ] ℤ,
      ∀ A, famWeight r c (Function.update f x A) w = L A := by
  unfold ArrowWord.ends at hnd hx
  obtain ⟨s₀, -, hx₀⟩ := List.mem_flatMap.1 hx
  rw [List.nodup_flatMap] at hnd
  obtain ⟨u, v, huv⟩ := List.append_of_mem hx₀
  have hnd₀ := hnd.1 s₀ (List.mem_finRange s₀)
  rw [huv] at hnd₀
  have hnd₁ := List.nodup_append.1 hnd₀
  have hxu : x ∉ u := fun h => hnd₁.2.2 x h x List.mem_cons_self rfl
  have hxv : x ∉ v := (List.nodup_cons.1 hnd₁.2.1).1
  have hother : ∀ s, s ≠ s₀ → x ∉ w s := by
    intro s hs hxs
    have : Std.Symm (Function.onFun List.Disjoint w) := ⟨fun a b h => h.symm⟩
    exact hnd.2.forall (List.mem_finRange s) (List.mem_finRange s₀) hs hxs hx₀
  refine ⟨{ toFun := fun A => ((u.map f).prod * A * (v.map f).prod) (r s₀) (c s₀) *
              ∏ s ∈ ({s₀}ᶜ : Finset (Fin n)), ((w s).map f).prod (r s) (c s)
            map_add' := ?_
            map_smul' := ?_ }, fun A => ?_⟩
  · intro A B
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, add_mul]
  · intro k A
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  · unfold famWeight
    rw [Fintype.prod_eq_mul_prod_compl s₀]
    congr 1
    · rw [huv, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        Function.update_self,
        List.map_congr_left (fun e he => Function.update_of_ne (ne_of_mem_of_not_mem he hxu) _ _),
        List.map_congr_left (fun e he => Function.update_of_ne (ne_of_mem_of_not_mem he hxv) _ _),
        mul_assoc]
    · refine Finset.prod_congr rfl fun s hs => ?_
      have hs' : s ≠ s₀ := by simpa using hs
      rw [List.map_congr_left
        (fun e he => Function.update_of_ne (ne_of_mem_of_not_mem he (hother s hs')) _ _)]

/-- The matrices of the letters in the terms of a 4T relation: the head of the arrow `a` has
the unit matrix, the tail of the arrow `b` the translation `p` and its head the rotation
`q`; the other letters keep the matrices of the colouring. -/
def fourTMat (d : ℕ) (α : Fin d → Fin 3) (a b : ℕ) (p q : Fin 3) :
    ℕ ⊕ ℕ → Matrix (Fin 4) (Fin 4) ℤ :=
  Function.update (Function.update (Function.update (letterMat d α) (Sum.inr a) 1)
    (Sum.inl b) (transl p)) (Sum.inr b) (rot q)

/-- The matrices of the terms of a 4T relation do not depend on the colour of the arrow
`b`. -/
theorem fourTMat_update (d : ℕ) (α : Fin d → Fin 3) (a : ℕ) (b : Fin d) (z p q : Fin 3) :
    fourTMat d (Function.update α b z) a b.1 p q = fourTMat d α a b.1 p q := by
  funext x
  unfold fourTMat
  by_cases hx1 : x = Sum.inr b.1
  · rw [hx1, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hx1, Function.update_of_ne hx1]
    by_cases hx2 : x = Sum.inl b.1
    · rw [hx2, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hx2, Function.update_of_ne hx2]
      by_cases hx3 : x = Sum.inr a
      · rw [hx3, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hx3, Function.update_of_ne hx3]
        rcases x with k | k
        · by_cases h : k < d
          · have hk : (⟨k, h⟩ : Fin d) ≠ b := fun hk => hx2 (by rw [← hk])
            simp only [letterMat, dif_pos h, Function.update_of_ne hk]
          · simp only [letterMat, dif_neg h]
        · by_cases h : k < d
          · have hk : (⟨k, h⟩ : Fin d) ≠ b := fun hk => hx1 (by rw [← hk])
            simp only [letterMat, dif_pos h, Function.update_of_ne hk]
          · simp only [letterMat, dif_neg h]

/-- The difference of the weights of the first two diagrams of a 4T relation, for one
colouring: the commutator of a rotation and a translation is a combination of
translations. -/
theorem famWeight_fourT_tail (W : StrandDiagram n) (a b : ℕ) (ha : a < W.degree)
    (hb : b < W.degree) (hab : a ≠ b) (α : Fin W.degree → Fin 3) :
    famWeight r c (Function.update (Function.update (letterMat W.degree α) (Sum.inr a) 1)
          (Sum.inl b) (letterMat W.degree α (Sum.inr a) * letterMat W.degree α (Sum.inl b)))
          W.1 -
        famWeight r c (Function.update (Function.update (letterMat W.degree α) (Sum.inr a) 1)
          (Sum.inl b) (letterMat W.degree α (Sum.inl b) * letterMat W.degree α (Sum.inr a)))
          W.1 =
      ∑ e, eps (α ⟨a, ha⟩) (α ⟨b, hb⟩) e *
        famWeight r c (fourTMat W.degree α a b e (α ⟨b, hb⟩)) W.1 := by
  have hmb := (ArrowWord.IsValid.mem_ends W.2 (Sum.inl b)).2 hb
  obtain ⟨L, hL⟩ := exists_linear r c W.1 W.2.nodup hmb
    (Function.update (letterMat W.degree α) (Sum.inr a) 1)
  have h1 : letterMat W.degree α (Sum.inr a) = rot (α ⟨a, ha⟩) := by
    simp only [letterMat, dif_pos ha]
  have h2 : letterMat W.degree α (Sum.inl b) = transl (α ⟨b, hb⟩) := by
    simp only [letterMat, dif_pos hb]
  have h3 : letterMat W.degree α (Sum.inr b) = rot (α ⟨b, hb⟩) := by
    simp only [letterMat, dif_pos hb]
  rw [hL, hL, ← map_sub, h1, h2, rot_transl, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, smul_eq_mul, ← hL]
  congr 1
  unfold fourTMat
  have hval : Function.update (Function.update (letterMat W.degree α) (Sum.inr a) 1)
      (Sum.inl b) (transl e) (Sum.inr b) = rot (α ⟨b, hb⟩) := by
    rw [Function.update_of_ne Sum.inr_ne_inl,
      Function.update_of_ne (fun h => hab (Sum.inr.inj h).symm), h3]
  rw [← hval, Function.update_eq_self]

/-- The difference of the weights of the last two diagrams of a 4T relation, for one
colouring: the commutator of two rotations is a combination of rotations. -/
theorem famWeight_fourT_head (W : StrandDiagram n) (a b : ℕ) (ha : a < W.degree)
    (hb : b < W.degree) (α : Fin W.degree → Fin 3) :
    famWeight r c (Function.update (Function.update (letterMat W.degree α) (Sum.inr a) 1)
          (Sum.inr b) (letterMat W.degree α (Sum.inr a) * letterMat W.degree α (Sum.inr b)))
          W.1 -
        famWeight r c (Function.update (Function.update (letterMat W.degree α) (Sum.inr a) 1)
          (Sum.inr b) (letterMat W.degree α (Sum.inr b) * letterMat W.degree α (Sum.inr a)))
          W.1 =
      ∑ e, eps (α ⟨a, ha⟩) (α ⟨b, hb⟩) e *
        famWeight r c (fourTMat W.degree α a b (α ⟨b, hb⟩) e) W.1 := by
  have hmb := (ArrowWord.IsValid.mem_ends W.2 (Sum.inr b)).2 hb
  obtain ⟨L, hL⟩ := exists_linear r c W.1 W.2.nodup hmb
    (Function.update (letterMat W.degree α) (Sum.inr a) 1)
  have h1 : letterMat W.degree α (Sum.inr a) = rot (α ⟨a, ha⟩) := by
    simp only [letterMat, dif_pos ha]
  have h2 : letterMat W.degree α (Sum.inl b) = transl (α ⟨b, hb⟩) := by
    simp only [letterMat, dif_pos hb]
  have h3 : letterMat W.degree α (Sum.inr b) = rot (α ⟨b, hb⟩) := by
    simp only [letterMat, dif_pos hb]
  rw [hL, hL, ← map_sub, h1, h3, rot_rot, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, smul_eq_mul, ← hL]
  congr 1
  unfold fourTMat
  have hval : Function.update (letterMat W.degree α) (Sum.inr a) 1 (Sum.inl b) =
      transl (α ⟨b, hb⟩) := by
    rw [Function.update_of_ne Sum.inl_ne_inr, h2]
  rw [← hval, Function.update_eq_self]

/-- The weight vanishes on the signed sum of the four diagrams of a 4T relation. -/
theorem weight_fourT (W : StrandDiagram n) (a b : ℕ) (ha : a < W.degree) (hb : b < W.degree)
    (hab : a ≠ b) :
    weight r c (W.reattach (Sum.inr a) (Sum.inl b) true) -
        weight r c (W.reattach (Sum.inr a) (Sum.inl b) false) +
        (weight r c (W.reattach (Sum.inr a) (Sum.inr b) true) -
          weight r c (W.reattach (Sum.inr a) (Sum.inr b) false)) = 0 := by
  have hma := (ArrowWord.IsValid.mem_ends W.2 (Sum.inr a)).2 ha
  have hmb := (ArrowWord.IsValid.mem_ends W.2 (Sum.inl b)).2 hb
  have hmb' := (ArrowWord.IsValid.mem_ends W.2 (Sum.inr b)).2 hb
  have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl b := Sum.inr_ne_inl
  have hne' : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
  rw [weight_reattach r c W hma hmb hne, weight_reattach r c W hma hmb hne,
    weight_reattach r c W hma hmb' hne', weight_reattach r c W hma hmb' hne',
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_congr rfl fun α _ => by
    rw [famWeight_fourT_tail r c W a b ha hb hab α, famWeight_fourT_head r c W a b ha hb α],
    Finset.sum_add_distrib, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hab' : (⟨a, ha⟩ : Fin W.degree) ≠ ⟨b, hb⟩ := fun h => hab (Fin.mk.inj h)
  let ι : (Fin W.degree → Fin 3) × Fin 3 ≃ (Fin W.degree → Fin 3) × Fin 3 :=
    Function.Involutive.toPerm (fun x => (Function.update x.1 ⟨b, hb⟩ x.2, x.1 ⟨b, hb⟩))
      (fun x => by
        refine Prod.ext ?_ ?_
        · change Function.update (Function.update x.1 ⟨b, hb⟩ x.2) ⟨b, hb⟩ (x.1 ⟨b, hb⟩) = x.1
          rw [Function.update_idem, Function.update_eq_self]
        · change Function.update x.1 ⟨b, hb⟩ x.2 ⟨b, hb⟩ = x.2
          rw [Function.update_self])
  rw [← Equiv.sum_comp ι, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  change eps (Function.update x.1 ⟨b, hb⟩ x.2 ⟨a, ha⟩) (Function.update x.1 ⟨b, hb⟩ x.2 ⟨b, hb⟩)
      (x.1 ⟨b, hb⟩) * famWeight r c (fourTMat W.degree (Function.update x.1 ⟨b, hb⟩ x.2) a b
        (x.1 ⟨b, hb⟩) (Function.update x.1 ⟨b, hb⟩ x.2 ⟨b, hb⟩)) W.1 + _ = 0
  rw [Function.update_of_ne hab', Function.update_self,
    fourTMat_update W.degree x.1 a ⟨b, hb⟩ x.2, eps_swap]
  ring

/-- The letters of a renamed family of words. -/
theorem ends_rename (σ : ℕ → ℕ) (w : Fin n → List (ℕ ⊕ ℕ)) :
    ArrowWord.ends (ArrowWord.rename σ w) = (ArrowWord.ends w).map (Sum.map σ σ) := by
  unfold ArrowWord.ends ArrowWord.rename
  rw [List.map_flatMap]

/-- The weight does not depend on the numbering of the arrows. -/
theorem weight_rename (D D' : StrandDiagram n) (σ : ℕ → ℕ)
    (h : D'.1 = ArrowWord.rename σ D.1) : weight r c D = weight r c D' := by
  have hd : D'.degree = D.degree := by
    unfold StrandDiagram.degree
    rw [h, ArrowWord.degree_rename]
  have hE : ArrowWord.ends D'.1 = (ArrowWord.ends D.1).map (Sum.map σ σ) := by
    rw [h, ends_rename]
  have hlt : ∀ a, a < D.degree → σ a < D.degree := by
    intro a ha
    have h1 : (Sum.inl (σ a) : ℕ ⊕ ℕ) ∈ ArrowWord.ends D'.1 := by
      rw [hE]
      exact List.mem_map.2 ⟨Sum.inl a, (ArrowWord.IsValid.mem_ends D.2 _).2 ha, rfl⟩
    have h2 := (ArrowWord.IsValid.mem_ends D'.2 _).1 h1
    rw [← hd]
    exact h2
  have hinj : Function.Injective fun a : Fin D.degree => (⟨σ a.1, hlt a.1 a.2⟩ : Fin D.degree) := by
    intro a a' haa
    have hnd : ((ArrowWord.ends D.1).map (Sum.map σ σ)).Nodup := hE ▸ D'.2.nodup
    have h1 := List.inj_on_of_nodup_map hnd
      ((ArrowWord.IsValid.mem_ends D.2 (Sum.inl a.1)).2 a.2)
      ((ArrowWord.IsValid.mem_ends D.2 (Sum.inl a'.1)).2 a'.2)
      (by
        change (Sum.inl (σ a.1) : ℕ ⊕ ℕ) = Sum.inl (σ a'.1)
        rw [Fin.mk.inj haa])
    exact Fin.ext (Sum.inl.inj h1)
  let e : Fin D.degree ≃ Fin D.degree :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  rw [weight_eq r c D' hd, ← Equiv.sum_comp (e.arrowCongr (Equiv.refl (Fin 3)))]
  unfold weight
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [h]
  unfold famWeight ArrowWord.rename
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [List.map_map]
  have key : ∀ x ∈ D.1 s, letterMat D.degree α x =
      (letterMat D.degree ((e.arrowCongr (Equiv.refl (Fin 3))) α) ∘ Sum.map σ σ) x := by
    intro x hx
    have hx' : Sum.elim id id x < D.degree := ArrowWord.IsValid.lt D.2 hx
    have hα : ∀ k (hk : k < D.degree),
        (e.arrowCongr (Equiv.refl (Fin 3))) α ⟨σ k, hlt k hk⟩ = α ⟨k, hk⟩ := by
      intro k hk
      have h1 : e.symm ⟨σ k, hlt k hk⟩ = ⟨k, hk⟩ := e.symm_apply_eq.2 rfl
      change α (e.symm ⟨σ k, hlt k hk⟩) = α ⟨k, hk⟩
      rw [h1]
    rcases x with k | k
    · have hk : k < D.degree := hx'
      simp only [Function.comp_apply, Sum.map_inl, letterMat, dif_pos hk, dif_pos (hlt k hk),
        hα k hk]
    · have hk : k < D.degree := hx'
      simp only [Function.comp_apply, Sum.map_inr, letterMat, dif_pos hk, dif_pos (hlt k hk),
        hα k hk]
  rw [List.map_congr_left key]

/-- A sum over the colourings of three arrows is a triple sum over the colours. -/
theorem sum_colourings_three (F : (Fin 3 → Fin 3) → ℤ) :
    ∑ α, F α = ∑ x, ∑ y, ∑ z, F ![x, y, z] := by
  let e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun α => (α 0, α 1, α 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun α => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun p => rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- The weight of a diagram with three arrows as a triple sum over the colours of its
arrows. -/
theorem weight_three (D : StrandDiagram n) (h : D.degree = 3) :
    weight r c D = ∑ x, ∑ y, ∑ z, famWeight r c (letterMat 3 ![x, y, z]) D.1 := by
  rw [weight_eq r c D h, sum_colourings_three]

end StrandWeight

end WFoamB
