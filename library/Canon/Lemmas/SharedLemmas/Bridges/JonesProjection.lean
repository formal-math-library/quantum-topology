/-
The Jones projections of the tower of boxes and those of the planar algebra.
-/
import Canon.Lemmas.GJS.Tower
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Subfactor

/-!
# The Jones projections of the tower of boxes

The construction of a subfactor from a planar algebra works in an algebra of operators on boxes,
in which `PlanarAlgebraB.GJS.IsRep.jones` are the Jones projections of the tower. The official
Jones projection `ShadedPlanar.Operations.jonesProjection` is an element of the planar algebra.
Every level `P (+, n)` of the planar algebra is a star-subalgebra of the algebra of boxes, an
element `a` being read as the tangle that consists of one box labelled by `a`
(`SharedLemmas.boxElt`). The two Jones projections are the same element.

## Main results

* `SharedLemmas.boxElt_jonesProjection`: the Jones projections agree.
-/

noncomputable section

namespace SharedLemmas

open PlanarAlgebraB PlanarAlgebraB.GJS PlanarEmbedding
open ShadedPlanar (Colour Operations IsSubfactor)

universe u v

/-- Two combinations of tangles on `k` strings have the same element in the algebra of boxes
exactly when they have the same value in the planar algebra. -/
theorem elt_eq_elt_iff {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
    {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl} [∀ k, InvolutiveStar (L k)]
    [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {vec : V L →ₗ[ℂ] K}
    {π : List (Slice L) → K →L[ℂ] K} (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {a b : V L}
    (ha : a ∈ Hom k k) (hb : b ∈ Hom k k) : R.elt h a = R.elt h b ↔ evL Φ k a = evL Φ k b := by
  have hb' := Submodule.smul_mem (Hom (L := L) k k) (-1 : ℂ) hb
  have e : R.elt h (a + (-1 : ℂ) • b) = R.elt h a - R.elt h b := by
    rw [R.elt_add h (hom_le_boxes le_rfl ha) (hom_le_boxes le_rfl hb'),
      R.elt_smul h _ (hom_le_boxes le_rfl hb), neg_one_smul, ← sub_eq_add_neg]
  rw [← sub_eq_zero, ← e, R.elt_eq_zero_iff h (add_mem ha hb'), map_add, map_smul, neg_one_smul,
    ← sub_eq_add_neg, sub_eq_zero]

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- A subfactor planar algebra, read on tangles labelled by its own elements, satisfies the
hypotheses of the construction of a subfactor from boxes. -/
theorem std_presentation (h : IsSubfactor O δ) : Std (subfactorCalculus h).presentation δ where
  spherical := (subfactorCalculus h).presentation_isSpherical
  cstar := (subfactorCalculus h).presentation_isSubfactorPlanarAlgebra.isCStar
  pos := h.pos_delta
  loop := (subfactorCalculus h).presentation_loopParameter false

variable (h : IsSubfactor O δ) {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] {vec : V (subfactorCalculus h).EndBox →ₗ[ℂ] K}
  {π : List (Slice (subfactorCalculus h).EndBox) → K →L[ℂ] K}
  (R : IsRep (subfactorCalculus h).presentation vec π)

/-- The tangle on `n` strings that consists of one box, labelled by an element of `P (+, n)`. -/
def boxWord (n : ℕ) (a : P (false, n)) : V (subfactorCalculus h).EndBox :=
  WordCalc.wd [Slice.box 0 (boxEquiv h n a)]

/-- A single box is a tangle on the strings that meet it. -/
theorem valid_box {L : ℕ → Type u} {n : ℕ} (l : L n) : Valid false n [Slice.box 0 l] n :=
  ⟨⟨(Nat.zero_add n).le, rfl⟩, show n - n + n = n by omega⟩

/-- The tangle with one box is a tangle on `n` strings. -/
theorem boxWord_mem (n : ℕ) (a : P (false, n)) : boxWord h n a ∈ Hom n n :=
  wd_mem_hom (valid_box _)

/-- The value of the tangle with one box is the label. -/
theorem evL_boxWord (n : ℕ) (a : P (false, n)) :
    evL (subfactorCalculus h).presentation n (boxWord h n a) = boxEquiv h n a := by
  rw [boxWord, evL_wd, ev_of_valid _ (valid_box _), (subfactorCalculus h).presentation_of]
  exact (subfactorCalculus h).valHom_box _

/-- An element of `P (+, n)` in the algebra of boxes: the operator of the tangle that consists of
one box, labelled by the element. -/
def boxElt (n : ℕ) (a : P (false, n)) : (R.data (std_presentation h)).alg :=
  R.elt (std_presentation h) (boxWord h n a)

/-- The element of a combination of tangles on `n` strings whose value is `a`. -/
theorem boxElt_eq {n : ℕ} {a : P (false, n)} {u : V (subfactorCalculus h).EndBox}
    (hu : u ∈ Hom n n) (e : evL (subfactorCalculus h).presentation n u = boxEquiv h n a) :
    boxElt h R n a = R.elt (std_presentation h) u :=
  (elt_eq_elt_iff R _ (boxWord_mem h n a) hu).2 ((evL_boxWord h n a).trans e.symm)

/-- The levels of the planar algebra embed into the algebra of boxes. -/
theorem boxElt_injective (n : ℕ) : Function.Injective (boxElt h R n) := fun a b hab => by
  have e := (elt_eq_elt_iff R _ (boxWord_mem h n a) (boxWord_mem h n b)).1 hab
  rw [evL_boxWord, evL_boxWord] at e
  exact (boxEquiv h n).injective e

/-- The embedding is additive. -/
theorem boxElt_add (n : ℕ) (a b : P (false, n)) :
    boxElt h R n (a + b) = boxElt h R n a + boxElt h R n b := by
  rw [boxElt_eq h R (add_mem (boxWord_mem h n a) (boxWord_mem h n b))
    (by rw [map_add, evL_boxWord, evL_boxWord, map_add])]
  exact R.elt_add _ (hom_le_boxes le_rfl (boxWord_mem h n a))
    (hom_le_boxes le_rfl (boxWord_mem h n b))

/-- The embedding is homogeneous. -/
theorem boxElt_smul (n : ℕ) (c : ℂ) (a : P (false, n)) :
    boxElt h R n (c • a) = c • boxElt h R n a := by
  rw [boxElt_eq h R (Submodule.smul_mem _ c (boxWord_mem h n a))
    (by rw [map_smul, evL_boxWord, map_smul])]
  exact R.elt_smul _ c (hom_le_boxes le_rfl (boxWord_mem h n a))

/-- The embedding respects products. -/
theorem boxElt_mul (n : ℕ) (a b : P (false, n)) :
    boxElt h R n (O.mul a b) = boxElt h R n a * boxElt h R n b := by
  rw [boxElt_eq h R (mul_mem_hom (boxWord_mem h n a) (boxWord_mem h n b))
    (by rw [evL_mul _ (boxWord_mem h n a) (boxWord_mem h n b), evL_boxWord, evL_boxWord,
      boxEquiv_mul])]
  exact R.elt_mul _ (boxWord_mem h n a) (boxWord_mem h n b)

/-- The embedding respects the unit. -/
theorem boxElt_unit (n : ℕ) : boxElt h R n (O.unit false n) = 1 := by
  rw [boxElt_eq h R (one_mem_hom n)
    (by rw [← WordCalc.wd_nil, evL_wd, ev_nil, boxEquiv_unit])]
  exact R.elt_one _

/-- The embedding respects adjoints. -/
theorem boxElt_star (n : ℕ) (a : P (false, n)) :
    boxElt h R n (O.star a) = star (boxElt h R n a) := by
  rw [boxElt_eq h R (starL_mem_hom (boxWord_mem h n a))
    (by rw [evL_starL _ (std_presentation h), evL_boxWord, boxEquiv_star])]
  exact (R.star_elt _ (boxWord_mem h n a)).symm

/-- The embeddings respect the inclusions of the levels. -/
theorem boxElt_incl (n : ℕ) (a : P (false, n)) :
    boxElt h R (n + 1) (O.incl a) = boxElt h R n a :=
  boxElt_eq h R (hom_le_succ n n (boxWord_mem h n a)) (by
    rw [evL_succ _ (boxWord_mem h n a), evL_boxWord]
    exact SubfactorCalculus.EndBox.ext (towerSingle_incl h a).symm)

/-- **The Jones projections of the tower of boxes are the Jones projections of the planar
algebra.** -/
theorem boxElt_jonesProjection (k : ℕ) :
    boxElt h R (k + 2) (O.jonesProjection k) = R.jones (std_presentation h) k := by
  set C := subfactorCalculus h
  have hE := wd_cup_cap_mem_hom (L := C.EndBox) k
  refine (boxElt_eq h R (Submodule.smul_mem _ (δ : ℂ)⁻¹ hE) ?_).trans
    (R.elt_smul _ _ (hom_le_boxes le_rfl hE))
  rw [map_smul, evL_wd, ev_of_valid _ (valid_jonesTangle k), C.presentation_of]
  refine SubfactorCalculus.EndBox.ext ?_
  rw [map_smul, val_boxEquiv, towerSingle_jonesProjection h, C.val_valHom]
  congr 1
  show C.cup k (C.cap k (C.cup (k + 1) (C.cup k (C.idn false k)))) =
    C.cup k (C.cup k (C.idn false k))
  rw [C.cap_cup_succ (C.cup_mem (C.idn_mem k) (by omega)) (by omega)]

end SharedLemmas

end
