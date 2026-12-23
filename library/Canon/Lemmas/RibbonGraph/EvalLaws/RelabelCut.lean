/-
The cuttings of a relabelled ribbon diagram and their values.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.RelabelLegs
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue

/-!
# Cuttings of a relabelled diagram

A cutting of a ribbon diagram gives a cutting of the relabelled diagram: the tails are the same,
the cut diagram is the cut diagram with its ribbons renumbered, and the coupons are listed in
the same order under their new numbers. The plugs of the coupons are the same morphisms, and so
the two cuttings have the same value.

## Main definitions and results

* `RibbonGraphB.Diagram.Relabelling.exists_isCut_tails`: the relabelled diagram cut along the
  tails is a diagram, with the figure of the cut diagram.
* `RibbonGraphB.Diagram.Relabelling.plug_relabel`: the plugs of the relabelled diagram.
* `RibbonGraphB.Diagram.Relabelling.cutting`: the cutting of the relabelled diagram.
* `RibbonGraphB.Diagram.Relabelling.val_cutting`: it has the same value.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace Diagram

section Cut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {Γ : RibbonGraphB} {col : Γ.Colouring C}
  (R : D.Relabelling Γ col) (τ : D.TailSystem)

/-- **The relabelled diagram cut along the tails is the cut diagram relabelled**: if the
diagram cut along the tails with a splicing width is a diagram, then so is the relabelled diagram
cut along the same tails with the same width, and the two have the same figure. -/
theorem Relabelling.exists_hasStrands_tails {A' : Boundary C} {δ : ℝ} {E : Diagram A' B}
    (hE : E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ)) :
    ∃ E' : Diagram A' B,
      E'.HasStrands Γ.cut ((R.tails τ).cutStrand δ) ((R.tails τ).cutFraming δ) ∧
        E'.figure = E.figure := by
  obtain ⟨hg, hs⟩ := hE
  obtain ⟨g, colE, st, fr, pl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15⟩ := E
  dsimp only at hg
  subst hg
  let E : Diagram A' B := ⟨D.graph.cut, colE, st, fr, pl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15⟩
  let colc : Γ.cut.Colouring C := ⟨fun r => colE.ribbon (R.ribbon.symm r), fun c => c.elim0⟩
  let Rc : E.Relabelling Γ.cut colc :=
    { ribbon := R.ribbon
      coupon := Equiv.refl _
      flip := R.flip
      annular := R.annular
      dir := R.dir
      legs := fun c => c.elim0
      colour_ribbon := fun r => congrArg colE.ribbon (R.ribbon.symm_apply_apply r)
      colour_coupon := fun c => c.elim0 }
  refine ⟨E.relabel Rc, ⟨rfl, fun r t => ⟨?_, ?_⟩⟩, figure_relabel Rc⟩
  · exact (hs (R.ribbon.symm r) _).1.trans (R.cutStrand_tails τ δ r t).symm
  · exact (hs (R.ribbon.symm r) _).2.trans (R.cutFraming_tails τ δ r t).symm

end Cut

end Diagram

section Plug

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

/-- The morphism from the unit object to the product of the reversed word `w₀` followed by the
word `w₁` that is made from a morphism `g` from the product of the objects of the opposite of
`w₀` to the product of the objects of `w₁`: the morphism `g` with its source turned to the left
by the pairing of the reversed word with its opposite. -/
def plugOfHom (θ : 𝟭 V ≅ 𝟭 V) (w₀ w₁ : List (V × Bool)) {X Y : V} (g : X ⟶ Y)
    (e₀ : tensorList ((flipWord w₀).map signedObj) = X)
    (e₁ : Y = tensorList (w₁.map signedObj)) : 𝟙_ V ⟶ listObj signedObj (w₀.reverse ++ w₁) :=
  (wordPairing θ w₀).coevaluation' ≫
    listObj signedObj w₀.reverse ◁ ((tensorListIso signedObj (flipWord w₀)).inv ≫ eqToHom e₀ ≫
      g ≫ eqToHom e₁ ≫ (tensorListIso signedObj w₁).hom) ≫
      (appIso signedObj w₀.reverse w₁).inv

omit [Preadditive V] [MonoidalPreadditive V] in
/-- The morphism `plugOfHom` depends only on the two words and on the morphism as an arrow. -/
theorem plugOfHom_congr (θ : 𝟭 V ≅ 𝟭 V) {w₀ w₁ w₀' w₁' : List (V × Bool)} {X Y X' Y' : V}
    {g : X ⟶ Y} {g' : X' ⟶ Y'} (e₀ : tensorList ((flipWord w₀).map signedObj) = X)
    (e₁ : Y = tensorList (w₁.map signedObj)) (e₀' : tensorList ((flipWord w₀').map signedObj) = X')
    (e₁' : Y' = tensorList (w₁'.map signedObj)) (h₀ : w₀ = w₀') (h₁ : w₁ = w₁')
    (hg : Arrow.mk g = Arrow.mk g') :
    plugOfHom θ w₀ w₁ g e₀ e₁ = plugOfHom θ w₀' w₁' g' e₀' e₁' ≫
      (castIso signedObj (show w₀'.reverse ++ w₁' = w₀.reverse ++ w₁ by rw [h₀, h₁])).hom := by
  subst h₀ h₁
  obtain ⟨hX, hY, rfl⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  subst hX hY
  simp [plugOfHom]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The comparison of the product of a concatenation with the tensor product of the products is
compatible with the transports along equalities of the two words. -/
theorem castIso_tensorHom_appIso_inv {w₁ w₁' w₂ w₂' : List (V × Bool)} (h₁ : w₁ = w₁')
    (h₂ : w₂ = w₂') :
    ((castIso signedObj h₁).hom ⊗ₘ (castIso signedObj h₂).hom) ≫
        (appIso signedObj w₁' w₂').inv =
      (appIso signedObj w₁ w₂).inv ≫ (castIso signedObj (congrArg₂ (· ++ ·) h₁ h₂)).hom := by
  subst h₁ h₂
  simp

end Plug

namespace Diagram

section Value

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {Γ : RibbonGraphB} {col : Γ.Colouring V}
  (R : D.Relabelling Γ col)

namespace Relabelling

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The relabelled diagram cut along the tails**: if a diagram is the diagram cut along a
system of tails, then some diagram with the same figure is the relabelled diagram cut along the
same tails. -/
theorem exists_isCut_tails {τ : D.TailSystem} {A' : Boundary V} {E : Diagram A' B}
    (hE : τ.IsCut E) : ∃ E' : Diagram A' B, (R.tails τ).IsCut E' ∧ E'.figure = E.figure := by
  obtain ⟨hpts, δ₁, hall, δ, hδ, hEδ⟩ := hE
  obtain ⟨E', hE', hfig⟩ := R.exists_hasStrands_tails τ hEδ
  refine ⟨E', ⟨by rw [R.feet_tails]; exact hpts, δ₁, fun δ' hδ' => ?_, δ, hδ, hE'⟩, hfig⟩
  obtain ⟨E'', hE''⟩ := hall δ' hδ'
  obtain ⟨E₃, hE₃, -⟩ := R.exists_hasStrands_tails τ hE''
  exact ⟨E₃, hE₃⟩

/-! ### The words of the coupons -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of a base of a coupon of the relabelled diagram. -/
theorem baseWord_relabel (c : Fin Γ.coupons) (top : Bool) :
    (D.relabel R).baseWord c top = D.baseWord (R.coupon.symm c) top := by
  unfold baseWord
  show (Γ.legs c top).map (fun b => (col.ribbon b.1, Γ.upward b false)) = _
  rw [R.legs_symm, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  show (col.ribbon (R.ribbon b.1), Γ.upward (R.baseMap b) false) = _
  rw [R.colour_ribbon, R.upward_baseMap]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the feet of a coupon of the relabelled diagram. -/
theorem footWord_relabel (c : Fin Γ.coupons) :
    (D.relabel R).footWord c = D.footWord (R.coupon.symm c) := by
  unfold footWord
  rw [baseWord_relabel, baseWord_relabel]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the feet of a list of coupons, under their new numbers. -/
theorem footWords_relabel (σ : List (Fin D.graph.coupons)) :
    (D.relabel R).footWords (σ.map R.coupon) = D.footWords σ := by
  induction σ with
  | nil => rfl
  | cons c σ ih =>
    show (D.relabel R).footWord (R.coupon c) ++ (D.relabel R).footWords (σ.map R.coupon) =
      D.footWord c ++ D.footWords σ
    rw [ih, footWord_relabel, Equiv.symm_apply_apply]

/-! ### The plugs -/

/-- Morphisms from the unit to the products of the words of the feet of the coupons, as such
morphisms for the relabelled diagram. -/
def plugMap (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (c : Fin Γ.coupons) :
    𝟙_ V ⟶ listObj signedObj ((D.relabel R).footWord c) :=
  p (R.coupon.symm c) ≫ (castIso signedObj (R.footWord_relabel c).symm).hom

omit [Preadditive V] [MonoidalPreadditive V] in
/-- **The plugs of the relabelled diagram** are the plugs of the diagram. -/
theorem plug_relabel (θ : 𝟭 V ≅ 𝟭 V) : (D.relabel R).plug θ = R.plugMap (D.plug θ) := by
  funext c
  have hc := R.colour_coupon (R.coupon.symm c)
  rw [Equiv.apply_symm_apply] at hc
  exact plugOfHom_congr θ _ _ _ _ (R.baseWord_relabel c false) (R.baseWord_relabel c true) hc

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The morphism for the coupon with the new number of a coupon of the diagram. -/
theorem plugMap_coupon (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (c : Fin D.graph.coupons) :
    R.plugMap p (R.coupon c) = p c ≫ (castIso signedObj (show D.footWord c =
      (D.relabel R).footWord (R.coupon c) by
        rw [footWord_relabel, Equiv.symm_apply_apply])).hom := by
  have key : ∀ (c' : Fin D.graph.coupons) (h : c' = c)
      (h' : D.footWord c' = (D.relabel R).footWord (R.coupon c)),
      p c' ≫ (castIso signedObj h').hom = p c ≫ (castIso signedObj (h ▸ h')).hom := by
    rintro c' rfl h'
    rfl
  exact key _ (R.coupon.symm_apply_apply c) _

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The tensor product of the morphisms put in at the feet of a list of coupons, for the
relabelled diagram. -/
theorem plugs_relabel (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ : List (Fin D.graph.coupons)) :
    (D.relabel R).plugs (R.plugMap p) (σ.map R.coupon) =
      D.plugs p σ ≫ (castIso signedObj (R.footWords_relabel σ).symm).hom := by
  induction σ with
  | nil => exact (Category.comp_id (𝟙 (𝟙_ V))).symm
  | cons c σ ih =>
    show (λ_ (𝟙_ V)).inv ≫ (R.plugMap p (R.coupon c) ⊗ₘ
        (D.relabel R).plugs (R.plugMap p) (σ.map R.coupon)) ≫
        (appIso signedObj ((D.relabel R).footWord (R.coupon c))
          ((D.relabel R).footWords (σ.map R.coupon))).inv =
      ((λ_ (𝟙_ V)).inv ≫ (p c ⊗ₘ D.plugs p σ) ≫
        (appIso signedObj (D.footWord c) (D.footWords σ)).inv) ≫ _
    rw [ih, R.plugMap_coupon, ← tensorHom_comp_tensorHom, Category.assoc,
      castIso_tensorHom_appIso_inv]
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The morphism that puts in the plugs is the same** for the relabelled diagram. -/
theorem plugInsert_relabel (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ : List (Fin D.graph.coupons)) {A' : Boundary V}
    (hw : A'.colWord = A.colWord ++ D.footWords σ)
    (hw' : A'.colWord = A.colWord ++ (D.relabel R).footWords (σ.map R.coupon)) :
    (D.relabel R).plugInsert (R.plugMap p) (σ.map R.coupon) hw' = D.plugInsert p σ hw := by
  unfold plugInsert
  rw [R.plugs_relabel]
  have key : ∀ (w : List (V × Bool)) (h : D.footWords σ = w) (hw' : A'.colWord = A.colWord ++ w),
      listObj signedObj A.colWord ◁ (D.plugs p σ ≫ (castIso signedObj h).hom) ≫
        (appIso signedObj A.colWord w).inv ≫ (castIso signedObj hw'.symm).hom =
      listObj signedObj A.colWord ◁ D.plugs p σ ≫
        (appIso signedObj A.colWord (D.footWords σ)).inv ≫ (castIso signedObj hw.symm).hom := by
    rintro w rfl hw'
    simp
  rw [reassoc_of% key _ (R.footWords_relabel σ).symm hw']


/-! ### The cutting of the relabelled diagram -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The column from which the band of a coupon hangs is the same for the relabelled diagram. -/
theorem tailColumn_relabel (c : Fin Γ.coupons) :
    (D.relabel R).tailColumn c = D.tailColumn (R.coupon.symm c) := by
  unfold tailColumn
  rw [R.legPos_relabel]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The left end of the interval of the feet of a coupon is the same for the relabelled
diagram. -/
theorem footLeft_tails (τ : D.TailSystem) (c : Fin Γ.coupons) :
    (R.tails τ).footLeft c = τ.footLeft (R.coupon.symm c) :=
  rfl

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The right end of the interval of the feet of a coupon is the same for the relabelled
diagram. -/
theorem footRight_tails (τ : D.TailSystem) (c : Fin Γ.coupons) :
    (R.tails τ).footRight c = τ.footRight (R.coupon.symm c) :=
  rfl

/-- **The cutting of the relabelled diagram** that a cutting of the diagram gives: the same
tails, the coupons in the same order under their new numbers, and the relabelled diagram cut
along the tails. -/
def cutting (X : D.Cutting) : (D.relabel R).Cutting where
  tails := R.tails X.tails
  order := X.order.map R.coupon
  bottom := X.bottom
  diagram := (R.exists_isCut_tails X.isCut).choose
  isFanClear := R.isFanClear_tails _ X.isFanClear
  isMonotone c := X.isMonotone (R.coupon.symm c)
  column_eq c := by
    rw [R.tailColumn_relabel, ← X.column_eq]
    rfl
  isRightFooted a ha c := X.isRightFooted a ha (R.coupon.symm c)
  isFootOrder := by
    refine ⟨fun c => List.mem_map.2 ⟨R.coupon.symm c, X.isFootOrder.1 _,
      R.coupon.apply_symm_apply c⟩, List.pairwise_map.2 (X.isFootOrder.2.imp ?_)⟩
    intro c c' h
    rw [footRight_tails, footLeft_tails, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact h
  isCut := (R.exists_isCut_tails X.isCut).choose_spec.1
  colWord_bottom := X.colWord_bottom.trans (by rw [R.footWords_relabel])

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The cutting of the relabelled diagram has the same value**, for the same morphisms put
in at the feet. -/
theorem val_cutting (X : D.Cutting) (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (hA : A.IsCentred) (hB : B.IsCentred) :
    (R.cutting X).val hθ (R.plugMap p) hA hB = X.val hθ p hA hB := by
  rw [Cutting.val_eq, Cutting.val_eq]
  congr 1
  · exact R.plugInsert_relabel p X.order X.colWord_bottom _
  · exact freeVal_eq_of_figure_eq hθ _ _ _
      (congrArg Prod.fst (R.exists_isCut_tails X.isCut).choose_spec.2) _

/-- The cutting of the relabelled diagram has the same value with the plugs of the coupons. -/
theorem val_cutting_plug (X : D.Cutting) (hA : A.IsCentred) (hB : B.IsCentred) :
    (R.cutting X).val hθ ((D.relabel R).plug θ) hA hB = X.val hθ (D.plug θ) hA hB := by
  rw [R.plug_relabel θ]
  exact R.val_cutting hθ X (D.plug θ) hA hB

end Relabelling

end Value

end Diagram

end RibbonGraphB
