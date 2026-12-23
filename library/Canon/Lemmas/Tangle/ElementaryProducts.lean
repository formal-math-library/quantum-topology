import Canon.Lemmas.Tangle.EndRays
import Canon.Lemmas.Tangle.FramedRelations
import Canon.Lemmas.Tangle.BraidRelation
import Canon.Lemmas.Tangle.CapSlide
import Canon.Lemmas.Tangle.Flip
import Canon.Lemmas.Tangle.Mirror

/-!
# Products of the elementary tangles, for all directions of the strands

The relations between the elementary tangles (the cancellation of opposite crossings, the braid
relation, the passage of a strand across a cap or a cup, the curls) compare products of levels,
each level a crossing, a cap or a cup with a vertical strand beside it. This file shows that
these products exist for all directions of the strands, and that they have the expected numbers
of arcs and no closed curve.

The levels have straight ends on the points of their words (`TangleB.IsWordPiece`), so they can
be put on top of each other. The numbers of components of a product are read off from its
image, which is the image of the product for one choice of the directions, where they are
known.

## Main results

* `TangleB.exists_isProduct_crossing_crossing`: a crossing on top of the opposite crossing.
* `TangleB.exists_isProduct_braid_left`, `TangleB.exists_isProduct_braid_right`: the two sides of
  the braid relation.
* `TangleB.exists_isProduct_capSlide_left`, `TangleB.exists_isProduct_capSlide_right`,
  `TangleB.exists_isProduct_cupSlide_left`, `TangleB.exists_isProduct_cupSlide_right`: a cap or a
  cup on a crossing, on either side.
* `TangleB.exists_isProduct_rightCurl`, `TangleB.exists_isProduct_leftCurl`: the curls.
-/

open Set

namespace TangleB

variable {a c a' c' a'' c'' a₁ c₁ a₂ c₂ b₁ d₁ b₂ d₂ : ℕ}

/-! ### Tangles with the same box and image -/

/-- Tensor products of tangles with the same boxes and images have the same box and image. -/
theorem IsTensor.image_congr {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂} {S : TangleB a c}
    {T₁ : TangleB b₁ d₁} {T₂ : TangleB b₂ d₂} {T : TangleB a' c'} (h : IsTensor S₁ S₂ S)
    (h' : IsTensor T₁ T₂ T)
    (h₁ : S₁.width = T₁.width ∧ S₁.height = T₁.height ∧ S₁.carrier = T₁.carrier)
    (h₂ : S₂.width = T₂.width ∧ S₂.height = T₂.height ∧ S₂.carrier = T₂.carrier) :
    S.width = T.width ∧ S.height = T.height ∧ S.carrier = T.carrier :=
  ⟨by rw [h.width_eq, h'.width_eq, h₁.1, h₂.1], by rw [h.height_left, h'.height_left, h₁.2.1],
    h.carrier_congr h' h₁.2.2 h₁.1 h₂.2.2⟩

/-- Products of tangles with the same boxes and images have the same box and image. -/
theorem IsProduct.image_congr {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂} {S : TangleB a c}
    {T₁ : TangleB b₁ d₁} {T₂ : TangleB b₂ d₂} {T : TangleB a' c'} (h : IsProduct S₁ S₂ S)
    (h' : IsProduct T₁ T₂ T)
    (h₁ : S₁.width = T₁.width ∧ S₁.height = T₁.height ∧ S₁.carrier = T₁.carrier)
    (h₂ : S₂.width = T₂.width ∧ S₂.height = T₂.height ∧ S₂.carrier = T₂.carrier) :
    S.width = T.width ∧ S.height = T.height ∧ S.carrier = T.carrier :=
  ⟨by rw [h.width_right, h'.width_right, h₂.1],
    by rw [h.height_eq, h'.height_eq, h₁.2.1, h₂.2.1], h.carrier_congr h' h₁.2.2 h₂.2.2 h₂.2.1⟩

/-- The box and the image of a crossing do not depend on the directions of its strands. -/
theorem crossing_image_eq (p s t s' t' : Bool) :
    (crossing p s t).width = (crossing p s' t').width ∧
      (crossing p s t).height = (crossing p s' t').height ∧
      (crossing p s t).carrier = (crossing p s' t').carrier :=
  ⟨rfl, rfl, (crossing_carrier p s t).trans (crossing_carrier p s' t').symm⟩

/-- The box and the image of one vertical strand do not depend on its direction. -/
theorem strands_singleton_image_eq (s s' : Bool) :
    (strands [s]).width = (strands [s']).width ∧ (strands [s]).height = (strands [s']).height ∧
      (strands [s]).carrier = (strands [s']).carrier :=
  ⟨(strands_singleton_width s).trans (strands_singleton_width s').symm, rfl,
    (carrier_strands_singleton s).trans (carrier_strands_singleton s').symm⟩

/-- The box and the image of a cap do not depend on its direction. -/
theorem cap_image_eq (r r' : Bool) :
    (cap r).width = (cap r').width ∧ (cap r).height = (cap r').height ∧
      (cap r).carrier = (cap r').carrier :=
  ⟨rfl, rfl, (carrier_cap r).trans (carrier_cap r').symm⟩

/-- The box and the image of a cup do not depend on its direction. -/
theorem cup_image_eq (r r' : Bool) :
    (cup r).width = (cup r').width ∧ (cup r).height = (cup r').height ∧
      (cup r).carrier = (cup r').carrier :=
  ⟨rfl, rfl, (carrier_cup r).trans (carrier_cup r').symm⟩

/-! ### The levels are pieces -/

/-- A piece can be put on top of a second piece when the two are given up to their boxes and
oriented images: tangles in the boxes of two pieces that match, with the oriented images of
these pieces, have a product, which is a piece. -/
theorem IsWordPiece.exists_isProduct_of_eq {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {S₁ : TangleB b₁ d₁} {S₂ : TangleB b₂ d₂} {d e d₂' : ℝ} {v w₁ v₂ : List Bool}
    (h₁ : T₁.IsWordPiece d v e w₁) (h₂ : T₂.IsWordPiece d₂' v₂ d v) (hw : T₁.width = T₂.width)
    (e₁ : S₁.width = T₁.width ∧ S₁.height = T₁.height ∧
      S₁.orientedCarrier = T₁.orientedCarrier)
    (e₂ : S₂.width = T₂.width ∧ S₂.height = T₂.height ∧
      S₂.orientedCarrier = T₂.orientedCarrier) :
    ∃ (m n : ℕ) (T : TangleB m n), IsProduct S₁ S₂ T ∧ T.IsWordPiece d₂' v₂ e w₁ := by
  obtain ⟨m, n, T, hT, pT⟩ := h₁.exists_isProduct h₂ hw
  exact ⟨m, n, T, (isProduct_iff_of_eq e₁.1 e₁.2.1 e₁.2.2 e₂.1 e₂.2.1 e₂.2.2 rfl rfl rfl).2 hT,
    pT⟩

/-- A crossing of strands with the letters `s` and `t` is a piece from `[s, t]` to `[t, s]`. -/
theorem isWordPiece_crossing_not (p s t : Bool) :
    (crossing p (!s) (!t)).IsWordPiece 0 [s, t] 0 [t, s] := by
  simpa using isWordPiece_crossing p (!s) (!t)

/-- A crossing with a strand to its right is a piece. -/
theorem isWordPiece_tensor_crossing_strands (p s t x : Bool) :
    (tensor (crossing p (!s) (!t)) (strands [x]) rfl).IsWordPiece 0 [s, t, x] 0 [t, s, x] :=
  (isWordPiece_crossing_not p s t).tensor (isWordPiece_strands [x]) rfl
    (by show (0 : ℝ) + 2 = 0 + ((2 : ℕ) : ℝ); norm_num)
    (by show (0 : ℝ) + 2 = 0 + ((2 : ℕ) : ℝ); norm_num)

/-- A strand with a crossing to its right is a piece. -/
theorem isWordPiece_tensor_strands_crossing (x p s t : Bool) :
    (tensor (strands [x]) (crossing p (!s) (!t)) rfl).IsWordPiece 0 [x, s, t] 0 [x, t, s] :=
  (isWordPiece_strands [x]).tensor (isWordPiece_crossing_not p s t) rfl
    (by rw [strands_singleton_width]; show (0 : ℝ) + 1 = 0 + ((1 : ℕ) : ℝ); norm_num)
    (by rw [strands_singleton_width]; show (0 : ℝ) + 1 = 0 + ((1 : ℕ) : ℝ); norm_num)

/-- A strand with a cup to its right is a piece. -/
theorem isWordPiece_tensor_strands_cup (x s : Bool) :
    (tensor (strands [x]) (cup s) rfl).IsWordPiece 0 [x] 0 [x, s, !s] :=
  (isWordPiece_strands [x]).tensor (isWordPiece_cup s 0) rfl
    (by rw [strands_singleton_width]; show (0 : ℝ) + 1 = 0 + ((1 : ℕ) : ℝ); norm_num)
    (by rw [strands_singleton_width]; show (0 : ℝ) + 1 = 0 + ((1 : ℕ) : ℝ); norm_num)

/-- A strand with a cap to its right is a piece. -/
theorem isWordPiece_tensor_strands_cap (x s : Bool) :
    (tensor (strands [x]) (cap s) rfl).IsWordPiece 0 [x, !s, s] 0 [x] :=
  (isWordPiece_strands [x]).tensor (isWordPiece_cap s 0) rfl
    (by rw [strands_singleton_width]; show (0 : ℝ) + 1 = 0 + ((1 : ℕ) : ℝ); norm_num)
    (by rw [strands_singleton_width]; show (0 : ℝ) + 1 = 0 + ((1 : ℕ) : ℝ); norm_num)

/-- A cap with a strand to its right is a piece; the strand stands at `5/2`. -/
theorem isWordPiece_tensor_cap_strands (s x : Bool) :
    (tensor (cap s) (strands [x]) rfl).IsWordPiece 0 [!s, s, x] 2 [x] :=
  (isWordPiece_cap s 2).tensor (isWordPiece_strands [x]) rfl
    (by show (0 : ℝ) + 2 = 0 + ((2 : ℕ) : ℝ); norm_num)
    (by show (0 : ℝ) + 2 = 2 + ((0 : ℕ) : ℝ); norm_num)

/-- The width of a tangle of width `2` with one vertical strand to its right. -/
theorem IsTensor.width_of_two_strand {T₁ : TangleB a₁ c₁} {T : TangleB a c} {x : Bool}
    (h : IsTensor T₁ (strands [x]) T) (h₁ : T₁.width = 2) : T.width = 3 := by
  rw [h.width_eq, strands_singleton_width, h₁]
  norm_num

/-- The width of one vertical strand with a tangle of width `2` to its right. -/
theorem IsTensor.width_of_strand_two {T₂ : TangleB a₂ c₂} {T : TangleB a c} {x : Bool}
    (h : IsTensor (strands [x]) T₂ T) (h₂ : T₂.width = 2) : T.width = 3 := by
  rw [h.width_eq, strands_singleton_width, h₂]
  norm_num

/-! ### Opposite crossings -/

/-- A crossing can be put on top of the opposite crossing, for all letters of the two strands:
the product has two arcs and no closed curve. -/
theorem exists_isProduct_crossing_crossing (p s t : Bool) :
    ∃ U : TangleB 2 0, (crossing (!p) (!t) (!s)).IsProduct (crossing p (!s) (!t)) U := by
  obtain ⟨m, n, U, hU, -⟩ :=
    (isWordPiece_crossing_not (!p) t s).exists_isProduct (isWordPiece_crossing_not p s t) rfl
  have hP₀ := isProduct_doubleCrossing (!p)
  rw [Bool.not_not] at hP₀
  have hi := hU.image_congr hP₀ (crossing_image_eq _ _ _ _ _)
    (crossing_image_eq _ _ _ _ _)
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq hi.1 hi.2.1 hi.2.2
  exact ⟨U, hU⟩

/-! ### The braid relation -/

/-- The left side of the braid relation exists for all directions of the three strands: for
strands with the letters `s`, `t`, `u`, the three levels `X₊ ⊗ id`, `id ⊗ X₊`, `X₊ ⊗ id`, from the
bottom, have a product, with three arcs and no closed curve. -/
theorem exists_isProduct_braid_left (s t u : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ : ℕ} {A₁ : TangleB a₁ c₁}
    {A₂ : TangleB a₂ c₂} {A₃ : TangleB a₃ c₃}
    (hA₁ : (crossing true (!s) (!t)).IsTensor (strands [u]) A₁)
    (hA₂ : (strands [t]).IsTensor (crossing true (!s) (!u)) A₂)
    (hA₃ : (crossing true (!t) (!u)).IsTensor (strands [s]) A₃) :
    ∃ (m n : ℕ) (P : TangleB m n) (U : TangleB 3 0), A₃.IsProduct A₂ P ∧ P.IsProduct A₁ U := by
  have t₁ := isTensor_tensor (crossing true (!s) (!t)) (strands [u]) rfl
  have t₂ := isTensor_tensor (strands [t]) (crossing true (!s) (!u)) rfl
  have t₃ := isTensor_tensor (crossing true (!t) (!u)) (strands [s]) rfl
  obtain ⟨m, n, P, hP, pP⟩ :=
    (isWordPiece_tensor_crossing_strands true t u s).exists_isProduct_of_eq
      (isWordPiece_tensor_strands_crossing t true s u)
      ((t₃.width_of_two_strand rfl).trans (t₂.width_of_strand_two rfl).symm) (hA₃.unique t₃)
      (hA₂.unique t₂)
  obtain ⟨m', n', U, hU, -⟩ := pP.exists_isProduct_of_eq
    (isWordPiece_tensor_crossing_strands true s t u)
    (hP.width_right.trans ((hA₂.width_of_strand_two rfl).trans (t₁.width_of_two_strand rfl).symm))
    ⟨rfl, rfl, rfl⟩ (hA₁.unique t₁)
  obtain ⟨A, hA⟩ := exists_isTensor (crossing true true true) (strands [false]) rfl
  obtain ⟨B, hB⟩ := exists_isTensor (strands [false]) (crossing true true true) rfl
  obtain ⟨P₀, hP₀, hQ₀⟩ := exists_isProduct_braidLeft true hA hB
  have hi := hU.image_congr hQ₀
    (hP.image_congr hP₀
      (hA₃.image_congr hA (crossing_image_eq _ _ _ _ _) (strands_singleton_image_eq _ _))
      (hA₂.image_congr hB (strands_singleton_image_eq _ _) (crossing_image_eq _ _ _ _ _)))
    (hA₁.image_congr hA (crossing_image_eq _ _ _ _ _) (strands_singleton_image_eq _ _))
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq hi.1 hi.2.1 hi.2.2
  exact ⟨m, n, P, U, hP, hU⟩

/-- The right side of the braid relation exists for all directions of the three strands: for
strands with the letters `s`, `t`, `u`, the three levels `id ⊗ X₊`, `X₊ ⊗ id`, `id ⊗ X₊`, from the
bottom, have a product, with three arcs and no closed curve. -/
theorem exists_isProduct_braid_right (s t u : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ : ℕ} {B₁ : TangleB a₁ c₁}
    {B₂ : TangleB a₂ c₂} {B₃ : TangleB a₃ c₃}
    (hB₁ : (strands [s]).IsTensor (crossing true (!t) (!u)) B₁)
    (hB₂ : (crossing true (!s) (!u)).IsTensor (strands [t]) B₂)
    (hB₃ : (strands [u]).IsTensor (crossing true (!s) (!t)) B₃) :
    ∃ (m n : ℕ) (P : TangleB m n) (U : TangleB 3 0), B₃.IsProduct B₂ P ∧ P.IsProduct B₁ U := by
  have t₁ := isTensor_tensor (strands [s]) (crossing true (!t) (!u)) rfl
  have t₂ := isTensor_tensor (crossing true (!s) (!u)) (strands [t]) rfl
  have t₃ := isTensor_tensor (strands [u]) (crossing true (!s) (!t)) rfl
  obtain ⟨m, n, P, hP, pP⟩ :=
    (isWordPiece_tensor_strands_crossing u true s t).exists_isProduct_of_eq
      (isWordPiece_tensor_crossing_strands true s u t)
      ((t₃.width_of_strand_two rfl).trans (t₂.width_of_two_strand rfl).symm) (hB₃.unique t₃)
      (hB₂.unique t₂)
  obtain ⟨m', n', U, hU, -⟩ := pP.exists_isProduct_of_eq
    (isWordPiece_tensor_strands_crossing s true t u)
    (hP.width_right.trans ((hB₂.width_of_two_strand rfl).trans (t₁.width_of_strand_two rfl).symm))
    ⟨rfl, rfl, rfl⟩ (hB₁.unique t₁)
  obtain ⟨A, hA⟩ := exists_isTensor (crossing true true true) (strands [false]) rfl
  obtain ⟨B, hB⟩ := exists_isTensor (strands [false]) (crossing true true true) rfl
  obtain ⟨P₀, hP₀, hQ₀⟩ := exists_isProduct_braidRight true hA hB
  have hi := hU.image_congr hQ₀
    (hP.image_congr hP₀
      (hB₃.image_congr hB (strands_singleton_image_eq _ _) (crossing_image_eq _ _ _ _ _))
      (hB₂.image_congr hA (crossing_image_eq _ _ _ _ _) (strands_singleton_image_eq _ _)))
    (hB₁.image_congr hB (strands_singleton_image_eq _ _) (crossing_image_eq _ _ _ _ _))
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq hi.1 hi.2.1 hi.2.2
  exact ⟨m, n, P, U, hP, hU⟩

/-! ### A cap or a cup on a crossing -/

/-- A strand with a cap to its right can be put on top of a crossing with a strand to its
right, for all directions: the product has two arcs and no closed curve. The strand of the
letter `t` passes under or over the left leg of the cap of sign `s`. -/
theorem exists_isProduct_capSlide_left (p s t : Bool) {A : TangleB a₁ c₁} {B : TangleB a₂ c₂}
    (hA : (strands [t]).IsTensor (cap s) A)
    (hB : (crossing p s (!t)).IsTensor (strands [s]) B) : ∃ U : TangleB 2 0, A.IsProduct B U := by
  have tA := isTensor_tensor (strands [t]) (cap s) rfl
  have tB := isTensor_tensor (crossing p s (!t)) (strands [s]) rfl
  have pB : (tensor (crossing p s (!t)) (strands [s]) rfl).IsWordPiece 0 [!s, t, s] 0
      [t, !s, s] := by
    simpa using isWordPiece_tensor_crossing_strands p (!s) t s
  obtain ⟨m, n, U, hU, -⟩ := (isWordPiece_tensor_strands_cap t s).exists_isProduct_of_eq pB
    ((tA.width_of_strand_two rfl).trans (tB.width_of_two_strand rfl).symm) (hA.unique tA)
    (hB.unique tB)
  obtain ⟨A₀, hA₀⟩ := exists_isTensor (strands [false]) (cap true) rfl
  obtain ⟨B₀, hB₀⟩ := exists_isTensor (crossing p true true) (strands [true]) rfl
  have hi := hU.image_congr (isProduct_capSlide_zero p hA₀ hB₀)
    (hA.image_congr hA₀ (strands_singleton_image_eq _ _) (cap_image_eq _ _))
    (hB.image_congr hB₀ (crossing_image_eq _ _ _ _ _) (strands_singleton_image_eq _ _))
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq hi.1 hi.2.1 hi.2.2
  exact ⟨U, hU⟩

/-- A cap with a strand to its right can be put on top of a strand with a crossing to its
right, for all directions: the product has two arcs and no closed curve. The strand of the
letter `t` passes under or over the right leg of the cap of sign `s`. -/
theorem exists_isProduct_capSlide_right (p s t : Bool) {A : TangleB a₁ c₁} {B : TangleB a₂ c₂}
    (hA : (cap s).IsTensor (strands [t]) A)
    (hB : (strands [!s]).IsTensor (crossing (!p) (!t) (!s)) B) :
    ∃ V : TangleB 2 0, A.IsProduct B V := by
  have tA := isTensor_tensor (cap s) (strands [t]) rfl
  have tB := isTensor_tensor (strands [!s]) (crossing (!p) (!t) (!s)) rfl
  obtain ⟨m, n, V, hV, -⟩ := (isWordPiece_tensor_cap_strands s t).exists_isProduct_of_eq
    (isWordPiece_tensor_strands_crossing (!s) (!p) t s)
    ((tA.width_of_two_strand rfl).trans (tB.width_of_strand_two rfl).symm) (hA.unique tA)
    (hB.unique tB)
  obtain ⟨A₀, hA₀⟩ := exists_isTensor (cap true) (strands [false]) rfl
  obtain ⟨B₀, hB₀⟩ := exists_isTensor (strands [false]) (crossing (!p) true false) rfl
  have hi := hV.image_congr (isProduct_capSlide_one p hA₀ hB₀)
    (hA.image_congr hA₀ (cap_image_eq _ _) (strands_singleton_image_eq _ _))
    (hB.image_congr hB₀ (strands_singleton_image_eq _ _) (crossing_image_eq _ _ _ _ _))
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq hi.1 hi.2.1 hi.2.2
  exact ⟨V, hV⟩

/-- A crossing with a strand to its right can be put on top of a strand with a cup to its
right, for all directions: the product has two arcs and no closed curve. -/
theorem exists_isProduct_cupSlide_left (q s t : Bool) {A : TangleB a₁ c₁} {B : TangleB a₂ c₂}
    (hA : (strands [t]).IsTensor (cup s) A)
    (hB : (crossing q (!t) (!s)).IsTensor (strands [!s]) B) :
    ∃ U : TangleB 2 0, B.IsProduct A U := by
  have hA₁ := hA.flip_false true
  have hB₁ := (hB.flip_false true).of_isReparam
    (flip_false_true_crossing_isReparam q (!t) (!s)) (IsReparam.refl _) (IsReparam.refl _)
  rw [flip_true_strands_singleton, flip_true_cup] at hA₁
  rw [flip_true_strands_singleton] at hB₁
  obtain ⟨W, hW⟩ : ∃ W : TangleB 2 0, (A.flip false true).IsProduct (B.flip false true) W := by
    cases q <;> cases s <;> cases t <;> exact exists_isProduct_capSlide_left _ _ _ hA₁ hB₁
  have h := hW.flip_true false
  rw [flip_flip, flip_flip] at h
  exact ⟨_, h⟩

/-- A strand with a crossing to its right can be put on top of a cup with a strand to its
right, for all directions: the product has two arcs and no closed curve. -/
theorem exists_isProduct_cupSlide_right (q s t : Bool) {A : TangleB a₁ c₁} {B : TangleB a₂ c₂}
    (hA : (cup s).IsTensor (strands [t]) A)
    (hB : (strands [s]).IsTensor (crossing (!q) s (!t)) B) :
    ∃ V : TangleB 2 0, B.IsProduct A V := by
  have hA₁ := hA.flip_false true
  have hB₁ := (hB.flip_false true).of_isReparam (IsReparam.refl _)
    (flip_false_true_crossing_isReparam (!q) s (!t)) (IsReparam.refl _)
  rw [flip_true_cup, flip_true_strands_singleton] at hA₁
  rw [flip_true_strands_singleton] at hB₁
  obtain ⟨W, hW⟩ : ∃ W : TangleB 2 0, (A.flip false true).IsProduct (B.flip false true) W := by
    cases q <;> cases s <;> cases t <;> exact exists_isProduct_capSlide_right _ _ _ hA₁ hB₁
  have h := hW.flip_true false
  rw [flip_flip, flip_flip] at h
  exact ⟨_, h⟩

/-! ### The curls -/

/-- The three levels of a curl to the right of a strand of the letter `s` (a strand with a cup
beside it, a crossing with a strand beside it, a strand with a cap beside it) have products, in
both orders of taking them, for both crossings and both directions: the product of the three
has one arc and no closed curve. -/
theorem exists_isProduct_rightCurl (p s : Bool) {a₃ c₃ : ℕ} {A : TangleB a₁ c₁}
    {B : TangleB a₂ c₂} {C : TangleB a₃ c₃} (hA : (strands [s]).IsTensor (cap (!s)) A)
    (hB : (crossing p (!s) (!s)).IsTensor (strands [!s]) B)
    (hC : (strands [s]).IsTensor (cup s) C) :
    ∃ (m n m' n' : ℕ) (P : TangleB m n) (P' : TangleB m' n') (U : TangleB 1 0),
      B.IsProduct C P ∧ A.IsProduct P U ∧ A.IsProduct B P' ∧ P'.IsProduct C U := by
  have tA := isTensor_tensor (strands [s]) (cap (!s)) rfl
  have tB := isTensor_tensor (crossing p (!s) (!s)) (strands [!s]) rfl
  have tC := isTensor_tensor (strands [s]) (cup s) rfl
  have pA : (tensor (strands [s]) (cap (!s)) rfl).IsWordPiece 0 [s, s, !s] 0 [s] := by
    simpa using isWordPiece_tensor_strands_cap s (!s)
  have pB := isWordPiece_tensor_crossing_strands p s s (!s)
  have wA := tA.width_of_strand_two rfl
  have wB := tB.width_of_two_strand rfl
  obtain ⟨m, n, P, hP, pP⟩ := pB.exists_isProduct_of_eq (isWordPiece_tensor_strands_cup s s)
    (wB.trans (tC.width_of_strand_two rfl).symm) (hB.unique tB) (hC.unique tC)
  obtain ⟨m₁, n₁, U, hU, -⟩ := pA.exists_isProduct_of_eq pP
    (wA.trans (hP.width_right.trans (hC.width_of_strand_two rfl)).symm) (hA.unique tA)
    ⟨rfl, rfl, rfl⟩
  obtain ⟨m', n', P', hP', -⟩ := pA.exists_isProduct_of_eq pB (wA.trans wB.symm) (hA.unique tA)
    (hB.unique tB)
  obtain ⟨A₀, hA₀⟩ := exists_isTensor (strands [true]) (cap false) rfl
  obtain ⟨B₀, hB₀⟩ := exists_isTensor (crossing p false false) (strands [false]) rfl
  obtain ⟨C₀, hC₀⟩ := exists_isTensor (strands [true]) (cup true) rfl
  have sA := hA.image_congr hA₀ (strands_singleton_image_eq _ _) (cap_image_eq _ _)
  have sB := hB.image_congr hB₀ (crossing_image_eq _ _ _ _ _) (strands_singleton_image_eq _ _)
  have sC := hC.image_congr hC₀ (strands_singleton_image_eq _ _) (cup_image_eq _ _)
  have hmn : m₁ = 1 ∧ n₁ = 0 := by
    cases p
    · have hi := hU.image_congr (isProduct_mirror_posCurl hA₀) sA
        (hP.image_congr (isProduct_mirror_posCurlBase hB₀ hC₀) sB sC)
      exact eq_and_eq_of_carrier_eq hi.1 hi.2.1 hi.2.2
    · have hi := hU.image_congr (isProduct_posCurl hA₀) sA
        (hP.image_congr (isProduct_posCurlBase hB₀ hC₀) sB sC)
      exact eq_and_eq_of_carrier_eq hi.1 hi.2.1 hi.2.2
  obtain ⟨rfl, rfl⟩ := hmn
  exact ⟨m, n, m', n', P, P', U, hP, hU, hP', (hP'.assoc hP).2 hU⟩

/-- The three levels of a curl to the left of a strand of the letter `s` (a cup with a strand
beside it, a strand with a crossing beside it, a cap with a strand beside it) have products, in
both orders of taking them, for both crossings and both directions: the product of the three
has one arc and no closed curve. -/
theorem exists_isProduct_leftCurl (p s : Bool) {a₃ c₃ : ℕ} {A : TangleB a₁ c₁}
    {B : TangleB a₂ c₂} {C : TangleB a₃ c₃} (hA : (cap s).IsTensor (strands [s]) A)
    (hB : (strands [!s]).IsTensor (crossing p (!s) (!s)) B)
    (hC : (cup (!s)).IsTensor (strands [s]) C) :
    ∃ (m n m' n' : ℕ) (P : TangleB m n) (P' : TangleB m' n') (U : TangleB 1 0),
      B.IsProduct C P ∧ A.IsProduct P U ∧ A.IsProduct B P' ∧ P'.IsProduct C U := by
  have hA₁ := hA.flip_true true
  have hB₁ := hB.flip_true true
  have hC₁ := hC.flip_true true
  rw [flip_true_strands_singleton, flip_true_cap] at hA₁
  rw [flip_true_true_crossing, flip_true_strands_singleton] at hB₁
  rw [flip_true_strands_singleton, flip_true_cup] at hC₁
  obtain ⟨m, n, m', n', P₁, P₁', U₁, hP₁, hU₁, hP₁', hU₁'⟩ :
      ∃ (m n m' n' : ℕ) (P₁ : TangleB m n) (P₁' : TangleB m' n') (U₁ : TangleB 1 0),
        (B.flip true true).IsProduct (A.flip true true) P₁ ∧
        (C.flip true true).IsProduct P₁ U₁ ∧
        (C.flip true true).IsProduct (B.flip true true) P₁' ∧
        P₁'.IsProduct (A.flip true true) U₁ := by
    cases s <;> exact exists_isProduct_rightCurl p _ hC₁ hB₁ hA₁
  have h1 := hP₁.flip_true true
  have h2 := hU₁.flip_true true
  have h3 := hP₁'.flip_true true
  have h4 := hU₁'.flip_true true
  rw [flip_flip, flip_flip] at h1 h3
  rw [flip_flip] at h2 h4
  exact ⟨_, _, _, _, P₁'.flip true true, P₁.flip true true, U₁.flip true true, h3, h4, h1, h2⟩

end TangleB
