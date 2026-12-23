/-
Values of framed tangles in a box which are cut into slabs.
-/
import Canon.Lemmas.Skein.BigonBoxReverse
import Canon.Lemmas.Tangle.DiagramChain
import Canon.Lemmas.Tangle.FramedReverse
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.Ribbon.StackingComp

/-!
# Values of framed tangles which are cut into slabs

The value `Skein.Bigon.boxValue` of a framed tangle in a box is computed slab by slab: the value
of a product is the sum, over the states on the cut, of the products of the values of the two
parts.  A part enters only through its set of framed points, not through the directions of its
components, and a part with the blackboard framing whose diagram reads a word enters through the
biangle invariant of the picture of the word.

## Main definitions

* `Skein.Bigon.SameFraming B B'`: the same box and the same points with the same framing
  vectors.
* `Skein.Bigon.IsPictureOf b M X`: the framed tangle `M` is a picture of the word `X` of slices.
* `Skein.Bigon.IsMidInsertion b U L X B`, `Skein.Bigon.IsTopInsertion b L X B`,
  `Skein.Bigon.IsBotInsertion b U X B`: the framed tangle `B` is a picture of `X` between `L`
  and `U`, on top of `L`, below `U`.

## Main statements

* `Skein.Bigon.boxValue_of_isProduct`: the value of a product.
* `Skein.Bigon.SameFraming.boxValue_eq`: the value does not depend on the directions of the
  components.
* `Skein.Bigon.IsPictureOf.boxValue_eq`: the value of a picture of a word.
* `Skein.Bigon.IsMidInsertion.boxValue_eq`, `Skein.Bigon.IsTopInsertion.boxValue_eq`,
  `Skein.Bigon.IsBotInsertion.boxValue_eq`: the values of the three kinds of insertions.
-/

open Set Autonomous.WordCat TangleB

namespace TangleB

variable {a c a' c' : ℕ}

/-- Two tangles in boxes of the same height with the same image have the same number of
arcs. -/
theorem arcs_eq_of_carrier_eq {T : TangleB a c} {T' : TangleB a' c'} (hh : T.height = T'.height)
    (hc : T.carrier = T'.carrier) : a = a' := by
  have key : ∀ {n m : ℕ} (S : TangleB n m), (range S.endPoint).ncard = 2 * n := fun S => by
    rw [← image_univ, ncard_image_of_injective _ S.endPoint_injective, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have h := congrArg Set.ncard (range_endPoint_congr hh hc)
  rw [key T, key T'] at h
  omega

end TangleB

noncomputable section

namespace Skein.Bigon

open Skein.Biangle

variable {R : Type*} [CommRing R] {a c a' c' a₁ c₁ a₂ c₂ : ℕ}

/-! ### Definitions -/

/-- Two framed tangles are *the same up to the directions of their components*: they lie in
the same box and have the same points with the same framing vectors. -/
def SameFraming (B : FramedTangleB a c) (B' : FramedTangleB a' c') : Prop :=
  B.width = B'.width ∧ B.height = B'.height ∧ B.framing = B'.framing

/-- The framed tangle `M` is a *picture* of the word `X` of slices of the biangle: it has the
blackboard framing and vertical ends, and its diagram reads a word of slabs whose picture, with
the crossing convention `b`, is `X`. -/
def IsPictureOf (b : Bool) (M : FramedTangleB a c) (X : List Biangle.Slice) : Prop :=
  M.IsBlackboard ∧ M.toTangleB.HasVerticalEnds ∧
    ∃ W : List (Slab TangleB.RibbonCat.sig), M.toTangleB.IsMorseWord W ∧ Biangle.ofSlabs b W = X

/-- The framed tangle `B` is the tangle `L` below, the picture of `X` in the middle and the
tangle `U` above, up to the directions of the components of `L` and `U`. -/
def IsMidInsertion (b : Bool) {aU cU aL cL : ℕ} (U : FramedTangleB aU cU)
    (L : FramedTangleB aL cL) (X : List Biangle.Slice) (B : FramedTangleB a c) : Prop :=
  ∃ (n₁ m₁ n₂ m₂ n₃ m₃ n₄ m₄ : ℕ) (U' : FramedTangleB n₁ m₁) (M : FramedTangleB n₂ m₂)
    (L' : FramedTangleB n₃ m₃) (Y : FramedTangleB n₄ m₄),
    M.IsProduct L' Y ∧ U'.IsProduct Y B ∧ SameFraming U' U ∧ SameFraming L' L ∧
      IsPictureOf b M X

/-- The framed tangle `B` is the tangle `L` below and the picture of `X` on top of it, up to the
directions of the components of `L`. -/
def IsTopInsertion (b : Bool) {aL cL : ℕ} (L : FramedTangleB aL cL) (X : List Biangle.Slice)
    (B : FramedTangleB a c) : Prop :=
  ∃ (n₂ m₂ n₃ m₃ : ℕ) (M : FramedTangleB n₂ m₂) (L' : FramedTangleB n₃ m₃),
    M.IsProduct L' B ∧ SameFraming L' L ∧ IsPictureOf b M X

/-- The framed tangle `B` is the picture of `X` below and the tangle `U` on top of it, up to the
directions of the components of `U`. -/
def IsBotInsertion (b : Bool) {aU cU : ℕ} (U : FramedTangleB aU cU) (X : List Biangle.Slice)
    (B : FramedTangleB a c) : Prop :=
  ∃ (n₁ m₁ n₂ m₂ : ℕ) (U' : FramedTangleB n₁ m₁) (M : FramedTangleB n₂ m₂),
    U'.IsProduct M B ∧ SameFraming U' U ∧ IsPictureOf b M X

/-! ### The value vanishes off the lengths of the end words -/

/-- The value of a framed tangle vanishes unless the states have the lengths of its words on
the bottom and on the top line. -/
theorem length_eq_of_boxValue_ne_zero (w : Rˣ) (b : Bool) (B : FramedTangleB a c)
    (s t : List ℤˣ) (h : boxValue (R := R) w b B s t ≠ 0) :
    s.length = B.botWord.length ∧ t.length = B.topWord.length :=
  length_eq_of_classEval_ne_zero _ w b _ s t h

/-- For a given state on the bottom line, only finitely many states on the top line give a
nonzero value. -/
theorem finite_support_boxValue (w : Rˣ) (b : Bool) (B : FramedTangleB a c) (s : List ℤˣ) :
    (Function.support fun x => boxValue (R := R) w b B s x).Finite := by
  by_cases hs : s.length = B.botWord.length
  · have h : ∀ x, boxValue (R := R) w b B s x =
        op w (ofSlabs b (FramedHom.stacking.exists_wordClass_eq
          (FramedHom.mk B ⟨rfl, rfl⟩)).choose) (Finsupp.single s 1) x := fun x => if_pos hs
    refine (Finset.finite_toSet (op (R := R) w (ofSlabs b (FramedHom.stacking.exists_wordClass_eq
      (FramedHom.mk B ⟨rfl, rfl⟩)).choose) (Finsupp.single s 1)).support).subset fun x hx => ?_
    rw [Function.mem_support, h x] at hx
    exact Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hx)
  · have h : ∀ x, boxValue (R := R) w b B s x = 0 := fun x => if_neg hs
    simp [Function.support, h]

/-! ### Products -/

/-- **The value of a product** is the sum, over the states on the cut, of the products of the
values of the two parts. -/
theorem boxValue_of_isProduct (w : Rˣ) (b : Bool) {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} {T : FramedTangleB a c} (h : T₁.IsProduct T₂ T)
    (s t : List ℤˣ) :
    boxValue (R := R) w b T s t = ∑ᶠ x, boxValue w b T₂ s x * boxValue w b T₁ x t := by
  have h₂ : T₂.HasEnds T₂.botWord T₁.botWord := ⟨rfl, h.1.botWord_eq_topWord.symm⟩
  have h₁ : T₁.HasEnds T₁.botWord T₁.topWord := ⟨rfl, rfl⟩
  have hT : T.HasEnds T₂.botWord T₁.topWord := ⟨h.1.botWord_eq, h.1.topWord_eq⟩
  have e : FramedHom.stacking.comp (FramedHom.mk T₂ h₂) (FramedHom.mk T₁ h₁) =
      FramedHom.mk T hT := FramedHom.comp_mk h₂ h₁ h hT
  rw [boxValue_eq_classEval w b T hT, ← e, classEval_comp]
  refine finsum_congr fun x => ?_
  rw [boxValue_eq_classEval w b T₂ h₂, boxValue_eq_classEval w b T₁ h₁]

/-! ### The directions of the components -/

/-- **The value does not depend on the directions of the components.**  Framed tangles in one
box with the same points and the same framing vectors have the same value. -/
theorem SameFraming.boxValue_eq (w : Rˣ) (b : Bool) {B : FramedTangleB a c}
    {B' : FramedTangleB a' c'} (h : SameFraming B B') (s t : List ℤˣ) :
    boxValue (R := R) w b B s t = boxValue w b B' s t := by
  obtain ⟨hw, hh, hf⟩ := h
  have hc : B.carrier = B'.carrier := by
    rw [← B.image_fst_pairs, ← B'.image_fst_pairs]
    exact congrArg _ hf
  obtain rfl : a = a' := arcs_eq_of_carrier_eq hh hc
  obtain rfl : c = c' := eq_of_carrier_eq hc
  obtain ⟨ρ, ρ', hre⟩ := FramedTangleB.exists_isReparam_reverse_of_pairs_eq hw hh hf
  rw [← boxValue_eq_of_isReparam w b hre s t, boxValue_reverse]

/-! ### Pictures of words -/

/-- **The value of a picture of a word** of slices is the value of the word in the biangle
calculus. -/
theorem IsPictureOf.boxValue_eq (w : Rˣ) {b : Bool} {M : FramedTangleB a c}
    {X : List Biangle.Slice} (h : IsPictureOf b M X) (s t : List ℤˣ)
    (hs : s.length = M.botWord.length) :
    boxValue (R := R) w b M s t = Biangle.eval w X s t := by
  obtain ⟨hbb, hv, W, hW, rfl⟩ := h
  rw [boxValue_eq_classEval_of_isClassOf w b
    (FramedHom.stacking.isClassOf_wordClass_of_isBlackboard hbb hv hW) s t,
    classEval_wordClass _ w b W hW.isPath s t hs]

/-- A picture of a word changes the number of ends by the shift of the word. -/
theorem IsPictureOf.length_topWord {b : Bool} {M : FramedTangleB a c} {X : List Biangle.Slice}
    (h : IsPictureOf b M X) : (M.topWord.length : ℤ) = M.botWord.length + shift X := by
  obtain ⟨-, -, W, hW, rfl⟩ := h
  exact shift_ofSlabs b W hW.isPath

/-! ### Insertions -/

/-- The value of a part below a picture times the value of the picture: the part enters through
its framed points and the picture through the value of its word. -/
theorem mul_boxValue_of_isPictureOf (w : Rˣ) {b : Bool} {L' : FramedTangleB a₁ c₁}
    {L : FramedTangleB a₂ c₂} {M : FramedTangleB a c} {X : List Biangle.Slice}
    (hL : SameFraming L' L) (hM : IsPictureOf b M X) (hbot : M.botWord = L'.topWord)
    (s x y : List ℤˣ) :
    boxValue (R := R) w b L' s x * boxValue w b M x y =
      boxValue w b L s x * Biangle.eval w X x y := by
  by_cases h0 : boxValue (R := R) w b L' s x = 0
  · rw [← hL.boxValue_eq, h0, zero_mul, zero_mul]
  · rw [hL.boxValue_eq, hM.boxValue_eq w x y
      (hbot ▸ (length_eq_of_boxValue_ne_zero w b L' s x h0).2)]

/-- The value of a picture times the value of a part above it: the picture enters through the
value of its word and the part through its framed points. -/
theorem boxValue_mul_of_isPictureOf (w : Rˣ) {b : Bool} {U' : FramedTangleB a₁ c₁}
    {U : FramedTangleB a₂ c₂} {M : FramedTangleB a c} {X : List Biangle.Slice}
    (hU : SameFraming U' U) (hM : IsPictureOf b M X) (htop : U'.botWord = M.topWord)
    (s y t : List ℤˣ) :
    boxValue (R := R) w b M s y * boxValue w b U' y t =
      Biangle.eval w X s y * boxValue w b U y t := by
  rw [← hU.boxValue_eq]
  by_cases hs : s.length = M.botWord.length
  · rw [hM.boxValue_eq w s y hs]
  · have h1 : boxValue (R := R) w b M s y = 0 := by
      by_contra h0
      exact hs (length_eq_of_boxValue_ne_zero w b M s y h0).1
    rw [h1, zero_mul]
    by_contra h0
    have h2 := length_eq_of_eval_ne_zero w X s y (left_ne_zero_of_mul (Ne.symm h0))
    have h3 := (length_eq_of_boxValue_ne_zero w b U' y t (right_ne_zero_of_mul (Ne.symm h0))).1
    have h4 := hM.length_topWord
    rw [htop] at h3
    exact hs (by omega)

/-- **The value of a tangle with a picture on top**: the picture enters through the values of
its word only. -/
theorem IsTopInsertion.boxValue_eq (w : Rˣ) {b : Bool} {aL cL : ℕ}
    {L : FramedTangleB aL cL} {X : List Biangle.Slice} {B : FramedTangleB a c}
    (h : IsTopInsertion b L X B) (s t : List ℤˣ) :
    boxValue (R := R) w b B s t = ∑ᶠ x, boxValue w b L s x * Biangle.eval w X x t := by
  obtain ⟨n₂, m₂, n₃, m₃, M, L', hP, hL, hM⟩ := h
  rw [boxValue_of_isProduct w b hP]
  exact finsum_congr fun x => mul_boxValue_of_isPictureOf w hL hM hP.1.botWord_eq_topWord s x t

/-- **The value of a tangle with a picture at the bottom**: the picture enters through the
values of its word only. -/
theorem IsBotInsertion.boxValue_eq (w : Rˣ) {b : Bool} {aU cU : ℕ}
    {U : FramedTangleB aU cU} {X : List Biangle.Slice} {B : FramedTangleB a c}
    (h : IsBotInsertion b U X B) (s t : List ℤˣ) :
    boxValue (R := R) w b B s t = ∑ᶠ y, Biangle.eval w X s y * boxValue w b U y t := by
  obtain ⟨n₁, m₁, n₂, m₂, U', M, hP, hU, hM⟩ := h
  rw [boxValue_of_isProduct w b hP]
  exact finsum_congr fun y => boxValue_mul_of_isPictureOf w hU hM hP.1.botWord_eq_topWord s y t

/-- **The value of a tangle with a picture in the middle**: the picture enters through the
values of its word only. -/
theorem IsMidInsertion.boxValue_eq (w : Rˣ) {b : Bool} {aU cU aL cL : ℕ}
    {U : FramedTangleB aU cU} {L : FramedTangleB aL cL} {X : List Biangle.Slice}
    {B : FramedTangleB a c} (h : IsMidInsertion b U L X B) (s t : List ℤˣ) :
    boxValue (R := R) w b B s t =
      ∑ᶠ x, ∑ᶠ y, boxValue w b L s x * Biangle.eval w X x y * boxValue w b U y t := by
  obtain ⟨n₁, m₁, n₂, m₂, n₃, m₃, n₄, m₄, U', M, L', Y, hPY, hPB, hU, hL, hM⟩ := h
  -- the states on the lower cut with a nonzero value of the lower part
  set S : Finset (List ℤˣ) := (finite_support_boxValue (R := R) w b L s).toFinset with hS
  have hmem : ∀ x, boxValue (R := R) w b L s x ≠ 0 → x ∈ S := fun x hx =>
    (Set.Finite.mem_toFinset _).2 hx
  have hY : ∀ y, boxValue (R := R) w b Y s y =
      ∑ x ∈ S, boxValue w b L s x * Biangle.eval w X x y := fun y => by
    rw [boxValue_of_isProduct w b hPY]
    rw [finsum_congr fun x =>
      mul_boxValue_of_isPictureOf w hL hM hPY.1.botWord_eq_topWord s x y]
    exact finsum_eq_sum_of_support_subset _ fun x hx =>
      Finset.mem_coe.2 (hmem x (left_ne_zero_of_mul hx))
  rw [boxValue_of_isProduct w b hPB]
  rw [finsum_congr fun y => by rw [hY y, hU.boxValue_eq, Finset.sum_mul]]
  rw [finsum_sum_comm]
  · refine (finsum_eq_sum_of_support_subset _ fun x hx => Finset.mem_coe.2 (hmem x ?_)).symm
    intro h0
    refine hx (finsum_eq_zero_of_forall_eq_zero fun y => ?_)
    rw [h0, zero_mul, zero_mul]
  · intro x _
    refine (Finset.finite_toSet (op (R := R) w X (Finsupp.single x 1)).support).subset
      fun y hy => Finset.mem_coe.2 (Finsupp.mem_support_iff.2 ?_)
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hy)

end Skein.Bigon
