import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.ColouringSum
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CrossingForm

/-!
# The surgery formula on link diagrams

The surgery formula of Reshetikhin and Turaev uses the signature of the linking matrix of a framed
link.  In the proofs, `Canon.reshetikhinTuraevFormula`, this is the matrix of a framed link in
space, and in the official formula it is read off the diagram.  For every diagram of a framed link
labelled by its components the two signatures agree, and so do the two formulas.

## Main results

* `signature_linkingMatrix`: the signatures agree.
* `reshetikhinTuraevFormula_eq`: the formulas agree.
-/

universe w v u

open CategoryTheory MonoidalCategory
open Canon.SlicedTangle (Generator IsPath NoCoupon Slice flux flux_append flux_cons flux_nil
  wordForm wordForm_cons)
open Diagram.Layered (Piece.cap Piece.cross Piece.cup)

namespace Published3.Links.SurgeryFormula

section LinkingMatrix

variable {κ : Type u}

/-- The sum over the pairs of ends of a row of the determinants of their fluxes. -/
private def wedge (z z' : κ → ℝ) : List (TangleEnd κ) → ℝ
  | [] => 0
  | a :: s => flux z [a] * flux z' s - flux z' [a] * flux z s + wedge z z' s

private theorem wedge_append (z z' : κ → ℝ) (s t : List (TangleEnd κ)) :
    wedge z z' (s ++ t) =
      wedge z z' s + (flux z s * flux z' t - flux z' s * flux z t) + wedge z z' t := by
  induction s with
  | nil => simp [wedge]
  | cons a s ih =>
    simp only [List.cons_append, wedge, ih, flux_append, flux_cons, flux_nil]
    ring

private theorem flux_src (z : κ → ℝ) (g : Generator κ (NoCoupon κ)) :
    flux z g.src = flux z g.tgt := by
  rcases g with ⟨⟨a, _ | _⟩, b, o⟩ | ⟨a, _ | _⟩ | ⟨a, _ | _⟩ | box
  case coupon => exact box.elim
  all_goals simp [Generator.src, Generator.tgt, Canon.TangleEnd.flip, add_comm]

variable [DecidableEq κ]

private theorem linkingSign_sub (i j : κ) (x : Slice κ (NoCoupon κ)) :
    2 * ((ElementaryTangle.linkingSign i j (simpleEquiv x).2.1 : ℝ) -
      ElementaryTangle.linkingSign j i (simpleEquiv x).2.1) =
        wedge (Pi.single i 1) (Pi.single j 1) x.src -
          wedge (Pi.single i 1) (Pi.single j 1) x.tgt := by
  obtain ⟨l, g, r⟩ := x
  simp only [Slice.src, Slice.tgt, wedge_append, flux_append, flux_src]
  suffices h : 2 * ((ElementaryTangle.linkingSign i j (elementaryEquiv g) : ℝ) -
      ElementaryTangle.linkingSign j i (elementaryEquiv g)) =
        wedge (Pi.single i 1) (Pi.single j 1) g.src -
          wedge (Pi.single i 1) (Pi.single j 1) g.tgt by
    refine h.trans ?_
    ring
  rcases g with ⟨⟨a, d⟩, ⟨b, d'⟩, o⟩ | ⟨a, _ | _⟩ | ⟨a, _ | _⟩ | box
  case coupon => exact box.elim
  case crossing =>
    simp only [elementaryEquiv, Equiv.coe_fn_mk, Piece.cross, ElementaryTangle.linkingSign,
      ElementaryTangle.sign, Generator.src, Generator.tgt, wedge, flux_cons, flux_nil,
      Pi.single_apply]
    cases d <;> cases d' <;> cases o <;> simp [ite_and]
    all_goals split_ifs <;> norm_num
  all_goals simp [elementaryEquiv, Piece.cup, Piece.cap, ElementaryTangle.linkingSign,
    Generator.src, Generator.tgt, wedge, Canon.TangleEnd.flip]
  all_goals ring

private theorem sum_linkingSign_sub (i j : κ) {t : List (TangleEnd κ)} :
    ∀ (w : List (Slice κ (NoCoupon κ))) {s : List (TangleEnd κ)}, IsPath s w t →
        2 * ((((w.map simpleEquiv).map fun l => ElementaryTangle.linkingSign i j l.2.1).sum : ℤ) -
          (((w.map simpleEquiv).map fun l => ElementaryTangle.linkingSign j i l.2.1).sum : ℤ) : ℝ) =
            wedge (Pi.single i 1) (Pi.single j 1) s - wedge (Pi.single i 1) (Pi.single j 1) t
  | [], _, h => by
    obtain rfl := h
    simp
  | x :: w, _, ⟨h, hw⟩ => by
    subst h
    have h₁ := linkingSign_sub i j x
    have h₂ := sum_linkingSign_sub i j w hw
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    linarith

/-- The linking matrix of a diagram without ends is symmetric. -/
theorem isSymm_linkingMatrix (d : Canon.SlicedTangle κ (NoCoupon κ) [] []) :
    (slicedTangleEquiv d).linkingMatrix.IsSymm := by
  ext i j
  have h := sum_linkingSign_sub j i d.slices d.isPath
  rw [sub_self, mul_eq_zero_iff_left two_ne_zero, sub_eq_zero] at h
  exact Int.cast_injective h

private theorem crossingForm_eq [Fintype κ] (z : κ → ℝ) (x : Slice κ (NoCoupon κ)) :
    x.crossingForm z =
      ∑ i, ∑ j, z i * (ElementaryTangle.linkingSign i j (simpleEquiv x).2.1 : ℝ) * z j := by
  obtain ⟨l, ⟨⟨a, d⟩, ⟨b, d'⟩, o⟩ | ⟨a⟩ | ⟨a⟩ | ⟨⟨⟩⟩, r⟩ := x
  · cases d <;> cases d' <;> cases o <;> simp [Slice.crossingForm, simpleEquiv, elementaryEquiv,
      Piece.cross, ElementaryTangle.linkingSign, ElementaryTangle.sign, ite_and, mul_comm]
  · simp [Slice.crossingForm, simpleEquiv, elementaryEquiv, Piece.cup,
      ElementaryTangle.linkingSign]
  · simp [Slice.crossingForm, simpleEquiv, elementaryEquiv, Piece.cap,
      ElementaryTangle.linkingSign]

/-- The quadratic form of the linking matrix is the sum over the crossings. -/
theorem toQuadraticForm_linkingMatrix [Fintype κ] (d : Canon.SlicedTangle κ (NoCoupon κ) [] [])
    (z : κ → ℝ) :
    ((slicedTangleEquiv d).linkingMatrix.map (Int.cast : ℤ → ℝ)).toQuadraticForm' z =
      wordForm z d.slices := by
  have key : ∀ w : List (Slice κ (NoCoupon κ)), wordForm z w = ∑ i, ∑ j, z i *
      (((w.map simpleEquiv).map fun l => ElementaryTangle.linkingSign i j l.2.1).sum : ℤ) *
        z j := by
    intro w
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [wordForm_cons, ih, crossingForm_eq]
      simp [← Finset.sum_add_distrib, mul_add, add_mul]
  rw [key, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, smul_eq_mul, mul_right_comm, ← mul_assoc]
  rfl

/-- **The signatures agree.**  For a diagram of a framed link labelled by its components the linking
matrix of the diagram has the signature of the linking matrix of the link. -/
theorem signature_linkingMatrix {m : ℕ} {d : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}
    (hd : d.IsComponentLabelled) {L : Canon.SpatialFramedLink}
    (hL : d.linkDiagram.RepresentsFramed L) :
    ((slicedTangleEquiv d).linkingMatrix.map (Int.cast : ℤ → ℝ)).signature =
      (L.sigmaPos : ℤ) - L.sigmaNeg := by
  obtain ⟨hp, hn⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm _
    ((isSymm_linkingMatrix d).map (Int.cast : ℤ → ℝ))
  obtain ⟨hp', hn'⟩ := hd.sigma_eq hL _ (toQuadraticForm_linkingMatrix d)
  rw [Matrix.signature, hp, hn, hp', hn']

end LinkingMatrix

attribute [local instance] instIsEmptyCouponNameNoCoupon

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFusionCategory k C]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Finite (Canon.SimpleClass C)]

/-- **The surgery formula.**  For a framed link and a diagram of it labelled by its components, the
number that the formula gives is the official one, for the twist of the ribbon category. -/
theorem reshetikhinTuraevFormula_eq (D : k) {L : Canon.SpatialFramedLink} {m : ℕ}
    {d : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    (hL : d.linkDiagram.RepresentsFramed L) :
    Canon.reshetikhinTuraevFormula k C D L d hd =
      reshetikhinTuraevFormula k (TensorCat.otherTwist C) D (slicedTangleEquiv d) := by
  have h := TensorCat.otherGaussSumInv_eq k (TensorCat.isRibbon_otherTwist C)
    ⟨TensorCat.IsFusion.of_otherFusionCategory k C, TensorCat.isRibbon_otherTwist C⟩
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at h
  rw [Canon.reshetikhinTuraevFormula, reshetikhinTuraevFormula, colouringSum_eq,
    ← signature_linkingMatrix hd hL, h, Fintype.card_fin]
  obtain rfl | hD := eq_or_ne D 0
  · have hM := Matrix.posInertia_add_negInertia_le
      ((slicedTangleEquiv d).linkingMatrix.map (Int.cast : ℤ → ℝ))
    rw [Fintype.card_fin] at hM
    rw [zero_zpow _ (by rw [Matrix.signature]; omega)]
    simp
  · rw [sub_sub, sub_eq_add_neg, ← Nat.cast_add_one, zpow_add₀ hD, zpow_neg, zpow_neg, zpow_natCast,
      div_zpow]
    ring

end Published3.Links.SurgeryFormula
