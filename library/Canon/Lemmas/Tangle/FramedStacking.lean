import Canon.Lemmas.Tangle.DiagramChain
import Canon.Lemmas.Tangle.FramedIdentity
import Canon.Lemmas.Tangle.FramedProductClass
import Canon.Lemmas.Tangle.ProductUnit
import Canon.Lemmas.Tangle.WordExamples

/-!
# Stacking framed tangles: associativity, interchange and units

The product of framed tangles, `FramedTangleB.IsProduct`, is a relation: only framed tangles
whose ends fit have a product.  This file collects what is needed to compute with products up
to isotopy.

* `FramedTangleB.IsProduct.assoc` and `FramedTangleB.IsProduct.interchange`: the product of
  framed tangles is associative, and it is compatible with the tensor product.
* `FramedTangleB.exists_isotopic_isProduct_upper`, `FramedTangleB.exists_isotopic_isProduct_lower`:
  a framed tangle can be put on top of, respectively under, a given framed tangle with straight
  vertical ends and the blackboard framing near them, after an isotopy of the first alone.
* `FramedTangleB.exists_isotopic_isProduct_strands`,
  `FramedTangleB.exists_isotopic_strands_isProduct`: the vertical strands are units of the
  product, up to isotopy.
* `FramedTangleB.exists_isotopic_isProduct_isProduct`: three framed tangles with matching words
  are isotopic to framed tangles that can be stacked in both orders.
-/

open Set

namespace TangleB

variable {a c a' c' a₁ c₁ a₂ c₂ : ℕ}

/-- The arcs of a tangle with vertical ends are vertical at their end points. -/
theorem HasVerticalEnds.deriv_ends {T : TangleB a c} (hv : T.HasVerticalEnds) (i : Fin a) :
    ((deriv (T.arc i) 0).1 = 0 ∧ (deriv (T.arc i) 0).2.1 = 0) ∧
      (deriv (T.arc i) 1).1 = 0 ∧ (deriv (T.arc i) 1).2.1 = 0 := by
  obtain ⟨ε, hε, hc⟩ := hv i
  exact ⟨hc 0 (Or.inl ⟨le_rfl, hε.le⟩), hc 1 (Or.inr ⟨by linarith, le_rfl⟩)⟩

/-- The arcs of the vertical strands are vertical. -/
theorem strands_hasVerticalEnds (w : List Bool) : (strands w).HasVerticalEnds := fun i =>
  ⟨1, one_pos, fun t _ => by rw [deriv_strands_arc]; exact ⟨rfl, rfl⟩⟩

/-- Two products of the same two tangles have the same numbers of arcs and of closed curves. -/
theorem IsProduct.components_eq {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}
    {T' : TangleB a' c'} (h : IsProduct T₁ T₂ T) (h' : IsProduct T₁ T₂ T') : a = a' ∧ c = c' := by
  have e := T.length_topWord_add_length_botWord
  have e' := T'.length_topWord_add_length_botWord
  rw [h.topWord_eq, h.botWord_eq] at e
  rw [h'.topWord_eq, h'.botWord_eq] at e'
  obtain rfl : a = a' := by omega
  have hcar : T.carrier = T'.carrier := by
    rw [← T.image_fst_orientedCarrier, ← T'.image_fst_orientedCarrier, (h.unique h').2.2]
  exact ⟨rfl, eq_of_carrier_eq hcar⟩

end TangleB

namespace FramedTangleB

variable {a c a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ : ℕ}

/-! ### The words of a product -/

/-- A framed tangle that is isotopic with free ends to a framed tangle from `v` to `w` goes from
`v` to `w`. -/
theorem FreeEndIsotopic.hasEnds {T T' : FramedTangleB a c} (i : T.FreeEndIsotopic T')
    {v w : List Bool} (h : T.HasEnds v w) : T'.HasEnds v w :=
  ⟨i.botWord_eq.symm.trans h.1, i.topWord_eq.symm.trans h.2⟩

/-- A product of a framed tangle from `v` to `w`, on top, and a framed tangle from `u` to `v`
goes from `u` to `w`. -/
theorem IsProduct.hasEnds {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂}
    {U : FramedTangleB a c} (hU : T.IsProduct S U) {u v w : List Bool} (hS : S.HasEnds u v)
    (hT : T.HasEnds v w) : U.HasEnds u w :=
  ⟨hU.1.botWord_eq.trans hS.1, hU.1.topWord_eq.trans hT.2⟩

/-! ### Associativity and interchange -/

/-- The product of framed tangles is associative: if `T₁₂` is a product of `T₁` and `T₂`, and
`T₂₃` one of `T₂` and `T₃`, then the products of `T₁₂` and `T₃` are the products of `T₁` and
`T₂₃`. -/
theorem IsProduct.assoc {a₁₂ c₁₂ a₂₃ c₂₃ : ℕ} {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T₃ : FramedTangleB a₃ c₃} {T₁₂ : FramedTangleB a₁₂ c₁₂} {T₂₃ : FramedTangleB a₂₃ c₂₃}
    {T : FramedTangleB a c} (h₁₂ : T₁.IsProduct T₂ T₁₂) (h₂₃ : T₂.IsProduct T₃ T₂₃) :
    T₁₂.IsProduct T₃ T ↔ T₁.IsProduct T₂₃ T := by
  have hfr : T₃.framing ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, T₃.height), q.2)) '' T₁₂.framing =
      T₂₃.framing ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, T₂₃.height), q.2)) '' T₁.framing := by
    rw [h₁₂.2, h₂₃.2, image_union, TangleB.image_add_image_add, union_assoc, h₂₃.1.height_eq]
    simp
  exact ⟨fun h => ⟨(h₁₂.1.assoc h₂₃.1).1 h.1, h.2.trans hfr⟩,
    fun h => ⟨(h₁₂.1.assoc h₂₃.1).2 h.1, h.2.trans hfr.symm⟩⟩

/-- The interchange law for framed tangles: for four framed tangles `T₁`, `T₂` (upper row) and
`T₃`, `T₄` (lower row), with `A` a tensor product of `T₁` and `T₂`, `B` one of `T₃` and `T₄`,
`C` a product of `T₁` and `T₃`, and `D` one of `T₂` and `T₄`, the products of `A` and `B` are
the tensor products of `C` and `D`. -/
theorem IsProduct.interchange {m₁ n₁ m₂ n₂ m₃ n₃ m₄ n₄ : ℕ} {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} {T₃ : FramedTangleB a₃ c₃} {T₄ : FramedTangleB a₄ c₄}
    {A : FramedTangleB m₁ n₁} {B : FramedTangleB m₂ n₂} {C : FramedTangleB m₃ n₃}
    {D : FramedTangleB m₄ n₄} {T : FramedTangleB a c} (hA : T₁.IsTensor T₂ A)
    (hB : T₃.IsTensor T₄ B) (hC : T₁.IsProduct T₃ C) (hD : T₂.IsProduct T₄ D) :
    A.IsProduct B T ↔ C.IsTensor D T := by
  have hfr : B.framing ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, B.height), q.2)) '' A.framing =
      C.framing ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (C.width, 0, 0), q.2)) '' D.framing := by
    rw [hA.2, hB.2, hC.2, hD.2, image_union, image_union, TangleB.image_add_image_add,
      TangleB.image_add_image_add, hB.1.height_left, hC.1.width_right, ← hB.1.height_eq,
      hC.1.width_eq, union_union_union_comm]
    simp
  exact ⟨fun h => ⟨(TangleB.IsProduct.interchange hA.1 hB.1 hC.1 hD.1).1 h.1, h.2.trans hfr⟩,
    fun h => ⟨(TangleB.IsProduct.interchange hA.1 hB.1 hC.1 hD.1).2 h.1, h.2.trans hfr.symm⟩⟩

/-! ### Framed tangles that can be stacked -/

/-- Every framed tangle is fixed-end isotopic to a framed tangle with straight ends, whose arcs
are vertical, and whose framing is `(0, -1, 0)`, near the end points of the arcs. -/
theorem exists_fixedEndIsotopic_straight (T : FramedTangleB a c) :
    ∃ S : FramedTangleB a c, T.FixedEndIsotopic S ∧ S.toTangleB.HasStraightEnds ∧
      S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds := by
  obtain ⟨N, i, hv, hb⟩ := T.exists_fixedEndIsotopic_normal
  obtain ⟨S, j, hs, hbS, -, hvert⟩ := exists_fixedEndIsotopic_hasStraightEnds hv hb
  exact ⟨S, i.trans j, hs, hs.hasVerticalEnds hvert, hbS⟩

/-- **Putting a framed tangle on top of a given one.**  Let `T₂` be a framed tangle with
straight vertical ends and with the framing `(0, -1, 0)` near the end points of its arcs.  If
the word of signs on the bottom line of a framed tangle `T₁` is the word on the top line of
`T₂`, then `T₁` is isotopic to a framed tangle `S₁` of the same height, with ends of the same
kind, that has a product with `T₂` itself; the product has straight ends, and its framing is
`(0, -1, 0)` near the end points of its arcs. -/
theorem exists_isotopic_isProduct_upper {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    (h : T₁.botWord = T₂.topWord) (hs₂ : T₂.toTangleB.HasStraightEnds)
    (hv₂ : T₂.toTangleB.HasVerticalEnds) (hb₂ : T₂.HasBlackboardEnds) :
    ∃ (S₁ : FramedTangleB a₁ c₁) (m n : ℕ) (T : FramedTangleB m n),
      T₁.IsotopicB S₁ ∧ S₁.height = T₁.height ∧
      (S₁.toTangleB.HasStraightEnds ∧ S₁.toTangleB.HasVerticalEnds ∧ S₁.HasBlackboardEnds) ∧
      S₁.IsProduct T₂ T ∧ T.toTangleB.HasStraightEnds ∧ T.HasBlackboardEnds := by
  obtain ⟨N, iN, hvN, hbN⟩ := T₁.exists_fixedEndIsotopic_normal
  have hN : N.botWord = T₂.topWord := by
    rw [← iN.toTangleB.botWord_eq]
    exact h
  -- the width of the first is rescaled so that the end points match
  obtain ⟨f, hf, hf0, hfw, hm⟩ := TangleB.exists_isIncrDiffeo_ends_match N.toTangleB T₂.toTangleB hN
  obtain ⟨R, hR, hRw, hRh, hRv, hRb, hRarc⟩ : ∃ R : FramedTangleB a₁ c₁, N.IsRescaling R ∧
      R.width = f N.width ∧ R.height = N.height ∧ R.toTangleB.HasVerticalEnds ∧
      R.HasBlackboardEnds ∧
      ∀ i t, R.arc i t = (f (N.arc i t).1, (N.arc i t).2.1, (N.arc i t).2.2) :=
    ⟨N.rescale f (fun t => t) hf TangleB.isIncrDiffeo_id hf0 rfl,
      isRescaling_rescale N hf TangleB.isIncrDiffeo_id hf0 rfl, rfl, rfl,
      hvN.rescale hf TangleB.isIncrDiffeo_id hf0 rfl,
      hbN.rescale hf TangleB.isIncrDiffeo_id hf0 rfl, fun _ _ => rfl⟩
  have hend : ∀ (x' : ℝ) (s : Bool),
      (∃ i, R.arc i (if s = false then 0 else 1) = (x', 0, 0)) ↔
        ∃ i, T₂.arc i (if s = true then 0 else 1) = (x', 0, T₂.height) := by
    intro x' s
    obtain ⟨x, rfl⟩ := hf.surjective x'
    rw [← hm x s]
    refine exists_congr fun i => ?_
    rw [hRarc]
    constructor
    · intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (hf.strictMono.injective e1) e2
    · intro e
      rw [e]
  -- the rescaled tangle is straightened at its ends
  obtain ⟨S₁, hRS₁, hs₁, hbS₁, he₁, hvt₁⟩ := exists_fixedEndIsotopic_hasStraightEnds hRv hRb
  have hw : S₁.width = T₂.width := hRS₁.toTangleB.width_eq.symm.trans (hRw.trans hfw)
  have hends := TangleB.ends_iff_of_hasStraightEnds hs₁ hs₂ hvt₁ hv₂.deriv_ends
    (fun x => by
      simp only [fun i => (he₁ i).1]
      simpa using hend x false)
    (fun x => by
      simp only [fun i => (he₁ i).2]
      simpa using hend x true)
  obtain ⟨m, n, T, hT, hbT, hP⟩ := exists_isProduct hw hends hs₁ hs₂ hbS₁ hb₂
  exact ⟨S₁, m, n, T, iN.isotopic.trans ⟨R, hR, hRS₁⟩,
    hRS₁.toTangleB.height_eq.symm.trans (hRh.trans iN.toTangleB.height_eq.symm),
    ⟨hs₁, hs₁.hasVerticalEnds hvt₁, hbS₁⟩, hP, hT, hbT⟩

/-- **Putting a framed tangle under a given one.**  Let `T₁` be a framed tangle with straight
vertical ends and with the framing `(0, -1, 0)` near the end points of its arcs.  If the word
of signs on the bottom line of `T₁` is the word on the top line of a framed tangle `T₂`, then
`T₂` is isotopic to a framed tangle `S₂` of the same height, with ends of the same kind, such
that `T₁` itself has a product with `S₂`; the product has straight ends, and its framing is
`(0, -1, 0)` near the end points of its arcs. -/
theorem exists_isotopic_isProduct_lower {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    (h : T₁.botWord = T₂.topWord) (hs₁ : T₁.toTangleB.HasStraightEnds)
    (hv₁ : T₁.toTangleB.HasVerticalEnds) (hb₁ : T₁.HasBlackboardEnds) :
    ∃ (S₂ : FramedTangleB a₂ c₂) (m n : ℕ) (T : FramedTangleB m n),
      T₂.IsotopicB S₂ ∧ S₂.height = T₂.height ∧
      (S₂.toTangleB.HasStraightEnds ∧ S₂.toTangleB.HasVerticalEnds ∧ S₂.HasBlackboardEnds) ∧
      T₁.IsProduct S₂ T ∧ T.toTangleB.HasStraightEnds ∧ T.HasBlackboardEnds := by
  obtain ⟨N, iN, hvN, hbN⟩ := T₂.exists_fixedEndIsotopic_normal
  have hN : T₁.botWord = N.topWord := by
    rw [← iN.toTangleB.topWord_eq]
    exact h
  -- the width of the second is rescaled so that the end points match
  obtain ⟨f, hf, hf0, hfw, hm⟩ := TangleB.exists_isIncrDiffeo_ends_match T₁.toTangleB N.toTangleB hN
  have hg := hf.invFun
  have hg0 := hf.invFun_zero hf0
  obtain ⟨R, hR, hRw, hRh, hRv, hRb, hRarc⟩ : ∃ R : FramedTangleB a₂ c₂, N.IsRescaling R ∧
      R.width = Function.invFun f N.width ∧ R.height = N.height ∧ R.toTangleB.HasVerticalEnds ∧
      R.HasBlackboardEnds ∧ ∀ i t, R.arc i t =
        (Function.invFun f (N.arc i t).1, (N.arc i t).2.1, (N.arc i t).2.2) :=
    ⟨N.rescale (Function.invFun f) (fun t => t) hg TangleB.isIncrDiffeo_id hg0 rfl,
      isRescaling_rescale N hg TangleB.isIncrDiffeo_id hg0 rfl, rfl, rfl,
      hvN.rescale hg TangleB.isIncrDiffeo_id hg0 rfl,
      hbN.rescale hg TangleB.isIncrDiffeo_id hg0 rfl, fun _ _ => rfl⟩
  have hend : ∀ (x : ℝ) (s : Bool),
      (∃ i, T₁.arc i (if s = false then 0 else 1) = (x, 0, 0)) ↔
        ∃ i, R.arc i (if s = true then 0 else 1) = (x, 0, R.height) := by
    intro x s
    rw [hm x s]
    refine exists_congr fun i => ?_
    rw [hRarc, hRh]
    constructor
    · intro e
      rw [e, hf.invFun_apply]
    · intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext ?_ e2
      rw [← e1, hf.apply_invFun]
  -- the rescaled tangle is straightened at its ends
  obtain ⟨S₂, hRS₂, hs₂, hbS₂, he₂, hvt₂⟩ := exists_fixedEndIsotopic_hasStraightEnds hRv hRb
  have hh : S₂.height = R.height := hRS₂.toTangleB.height_eq.symm
  have hw : T₁.width = S₂.width := by
    rw [← hRS₂.toTangleB.width_eq, hRw, ← hfw, hf.invFun_apply]
  have hends := TangleB.ends_iff_of_hasStraightEnds hs₁ hs₂ hv₁.deriv_ends hvt₂
    (fun x => by
      simp only [fun i => (he₂ i).2, hh]
      simpa using hend x false)
    (fun x => by
      simp only [fun i => (he₂ i).1, hh]
      simpa using hend x true)
  obtain ⟨m, n, T, hT, hbT, hP⟩ := exists_isProduct hw hends hs₁ hs₂ hb₁ hbS₂
  exact ⟨S₂, m, n, T, iN.isotopic.trans ⟨R, hR, hRS₂⟩,
    hh.trans (hRh.trans iN.toTangleB.height_eq.symm),
    ⟨hs₂, hs₂.hasVerticalEnds hvt₂, hbS₂⟩, hP, hT, hbT⟩

/-! ### The units -/

/-- **The vertical strands are a unit of the product of framed tangles, on the bottom.**  Every
framed tangle is isotopic to a framed tangle `S` which has a product with the vertical strands
of its word of signs on the bottom line, put under it; and this product is isotopic to `S`. -/
theorem exists_isotopic_isProduct_strands (T : FramedTangleB a c) :
    ∃ S P : FramedTangleB a c, T.IsotopicB S ∧ S.IsProduct (strands T.botWord) P ∧
      P.IsotopicB S := by
  have hbb : (strands T.botWord).IsBlackboard := ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
  obtain ⟨S, m, n, P, iS, -, ⟨hs, hv, -⟩, hP, -, -⟩ :=
    exists_isotopic_isProduct_upper (T₁ := T) (T₂ := strands T.botWord)
      (TangleB.strands_topWord _).symm (TangleB.strands_hasStraightEnds _)
      (TangleB.strands_hasVerticalEnds _) hbb.hasBlackboardEnds
  obtain ⟨P₀, hP₀, -⟩ := hs.exists_isProduct_strands hv.deriv_ends hP.1.width_eq hP.1.ends_iff
  obtain ⟨rfl, rfl⟩ := hP.1.components_eq hP₀
  exact ⟨S, P, iS, hP,
    isotopic_of_isProduct_vertical_right hP.1 (TangleB.strands_vertical _) hbb hP.2⟩

/-- **The vertical strands are a unit of the product of framed tangles, on the top.**  Every
framed tangle is isotopic to a framed tangle `S` such that the vertical strands of its word of
signs on the top line have a product with `S`, put under them; and this product is isotopic to
`S`. -/
theorem exists_isotopic_strands_isProduct (T : FramedTangleB a c) :
    ∃ S P : FramedTangleB a c, T.IsotopicB S ∧ (strands T.topWord).IsProduct S P ∧
      P.IsotopicB S := by
  have hbb : (strands T.topWord).IsBlackboard := ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
  obtain ⟨S, m, n, P, iS, -, ⟨hs, hv, -⟩, hP, -, -⟩ :=
    exists_isotopic_isProduct_lower (T₁ := strands T.topWord) (T₂ := T)
      (TangleB.strands_botWord _) (TangleB.strands_hasStraightEnds _)
      (TangleB.strands_hasVerticalEnds _) hbb.hasBlackboardEnds
  obtain ⟨P₀, hP₀, -⟩ := hs.exists_strands_isProduct hv.deriv_ends hP.1.width_eq hP.1.ends_iff
  obtain ⟨rfl, rfl⟩ := hP.1.components_eq hP₀
  exact ⟨S, P, iS, hP,
    isotopic_of_isProduct_vertical_left hP.1 (TangleB.strands_vertical _) hbb hP.2⟩

/-! ### Stacking three framed tangles -/

/-- **Three framed tangles can be stacked in both orders, up to isotopy.**  If the word of signs
on the bottom line of `T₁` is the word on the top line of `T₂`, and the word on the bottom line
of `T₂` is the word on the top line of `T₃`, the three are isotopic to framed tangles `S₁`,
`S₂`, `S₃` with products `U₁₂` of `S₁` and `S₂` and `U₂₃` of `S₂` and `S₃`, and with a framed
tangle that is a product of `U₁₂` and `S₃` as well as of `S₁` and `U₂₃`. -/
theorem exists_isotopic_isProduct_isProduct {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T₃ : FramedTangleB a₃ c₃} (h₁₂ : T₁.botWord = T₂.topWord) (h₂₃ : T₂.botWord = T₃.topWord) :
    ∃ (S₁ : FramedTangleB a₁ c₁) (S₂ : FramedTangleB a₂ c₂) (S₃ : FramedTangleB a₃ c₃)
      (m n m' n' k l : ℕ) (U₁₂ : FramedTangleB m n) (U₂₃ : FramedTangleB m' n')
      (U : FramedTangleB k l), T₁.IsotopicB S₁ ∧ T₂.IsotopicB S₂ ∧ T₃.IsotopicB S₃ ∧
      S₁.IsProduct S₂ U₁₂ ∧ S₂.IsProduct S₃ U₂₃ ∧ U₁₂.IsProduct S₃ U ∧ S₁.IsProduct U₂₃ U := by
  obtain ⟨S₃, i₃, hs₃, hv₃, hb₃⟩ := T₃.exists_fixedEndIsotopic_straight
  obtain ⟨S₂, m', n', U₂₃, i₂, -, ⟨hs₂, hv₂, hb₂⟩, hP₂₃, hsU, hbU⟩ :=
    exists_isotopic_isProduct_upper (T₁ := T₂) (T₂ := S₃)
      (h₂₃.trans i₃.toTangleB.topWord_eq) hs₃ hv₃ hb₃
  obtain ⟨S₁, m, n, U₁₂, i₁, -, ⟨hs₁, -, hb₁⟩, hP₁₂, -, -⟩ :=
    exists_isotopic_isProduct_upper (T₁ := T₁) (T₂ := S₂)
      (h₁₂.trans i₂.freeEndIsotopic.topWord_eq) hs₂ hv₂ hb₂
  obtain ⟨k, l, U, -, -, hU⟩ := exists_isProduct (T₁ := S₁) (T₂ := U₂₃)
    (hP₁₂.1.width_eq.trans hP₂₃.1.width_left.symm)
    (fun x v => (hP₁₂.1.ends_iff x v).trans (hP₂₃.1.top_iff x v).symm) hs₁ hsU hb₁ hbU
  exact ⟨S₁, S₂, S₃, m, n, m', n', k, l, U₁₂, U₂₃, U, i₁, i₂, i₃.isotopic, hP₁₂, hP₂₃,
    (hP₁₂.assoc hP₂₃).2 hU, hU⟩

/-- **Two framed tangles of height one can be stacked, up to isotopy.**  If the word of signs on
the bottom line of `T₁` is the word on the top line of `T₂`, the two are isotopic to framed
tangles of height `1` that have a product. -/
theorem exists_isotopic_isProduct_height_eq_one {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} (h : T₁.botWord = T₂.topWord) :
    ∃ (S₁ : FramedTangleB a₁ c₁) (S₂ : FramedTangleB a₂ c₂) (m n : ℕ) (T : FramedTangleB m n),
      T₁.IsotopicB S₁ ∧ T₂.IsotopicB S₂ ∧ S₁.height = 1 ∧ S₂.height = 1 ∧ S₁.IsProduct S₂ T := by
  obtain ⟨R₁, j₁, -, hR₁, -⟩ := T₁.exists_isotopic_height_eq_one
  obtain ⟨R₂, j₂, -, hR₂, -⟩ := T₂.exists_isotopic_height_eq_one
  obtain ⟨S₂, i₂, hs₂, hv₂, hb₂⟩ := R₂.exists_fixedEndIsotopic_straight
  have hw : R₁.botWord = S₂.topWord := by
    rw [← j₁.freeEndIsotopic.botWord_eq, ← i₂.toTangleB.topWord_eq,
      ← j₂.freeEndIsotopic.topWord_eq]
    exact h
  obtain ⟨S₁, m, n, T, i₁, hh, -, hP, -, -⟩ :=
    exists_isotopic_isProduct_upper (T₁ := R₁) (T₂ := S₂) hw hs₂ hv₂ hb₂
  exact ⟨S₁, S₂, m, n, T, j₁.trans i₁, j₂.trans i₂.isotopic, hh.trans hR₁,
    i₂.toTangleB.height_eq.symm.trans hR₂, hP⟩

end FramedTangleB
