/-
The cut of a ribbon diagram with further ribbons attached to no coupon, and its value when the
further ribbons are vertical ribbons on the left.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.TensorUnion
import Canon.Lemmas.RibbonGraph.EvalLaws.RelabelCut
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingVal
import Canon.Lemmas.RibbonGraph.EvalLaws.InPlace
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord
import Canon.Lemmas.RibbonGraph.Tail.IsCut

/-!
# Cuttings of a diagram with further ribbons

Let the ribbon diagram `P` extend the ribbon diagram `D` by ribbons attached to no coupon
(`RibbonGraphB.Diagram.Extension`). A cutting of `D` whose bands the further ribbons do not meet
is a cutting of `P`, and the diagram `P` cut along it consists of the diagram `D` cut along it
and of the further ribbons.

## Main results

* `RibbonGraphB.Diagram.TailSystem.eventually_cutStrand_mem`: for small splicing widths the cut
  ribbons stay in every open set that contains the diagram and the bands.
* `RibbonGraphB.Diagram.Extension.figure_cutDiagram_tails`: the ribbons of the cut of the
  extension are the ribbons of the cut of the diagram and the further ribbons.
* `RibbonGraphB.Diagram.Extension.val_eq_whiskerLeft`: if the further ribbons are the vertical
  ribbons over a boundary `W` on the left of a plane and the diagram `D` with the bands of a
  cutting lies on the right of it, the value of `P` is the value of `D` whiskered by the product
  of the word of `W`.
-/

open CategoryTheory MonoidalCategory Set Filter Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Autonomous

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {L : Type*} (o : L → V)

/-- Putting a morphism from the unit in to the right of the product of a concatenation `W ++ A`
is putting it in to the right of the product of `A`, whiskered by the product of `W`. -/
theorem appIso_plug_assoc (W A F : List L) (q : 𝟙_ V ⟶ listObj o F) :
    (ρ_ (listObj o (W ++ A))).inv ≫ listObj o (W ++ A) ◁ q ≫
        (appIso o (W ++ A) F).inv ≫ (castIso o (List.append_assoc W A F)).hom ≫
          (appIso o W (A ++ F)).hom =
      (appIso o W A).hom ≫ listObj o W ◁ ((ρ_ (listObj o A)).inv ≫
        listObj o A ◁ q ≫ (appIso o A F).inv) := by
  have h := appIso_assoc o W A F
  have h' : (castIso o (List.append_assoc W A F)).hom ≫ (appIso o W (A ++ F)).hom =
      (appIso o (W ++ A) F).hom ≫ (appIso o W A).hom ▷ listObj o F ≫ (α_ _ _ _).hom ≫
        listObj o W ◁ (appIso o A F).inv := by
    have := congrArg (· ≫ listObj o W ◁ (appIso o A F).inv) h
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id] at this
    exact this.symm
  rw [h', Iso.inv_hom_id_assoc, whisker_exchange_assoc]
  monoidal

/-- The same for lists that are concatenations up to equality. -/
theorem appIso_plug_assoc_of_eq {X A A' X' F F' W : List L} (q : 𝟙_ V ⟶ listObj o F)
    (hF : F = F') (hw : A' = A ++ F) (hw' : X' = X ++ F') (hX : X = W ++ A)
    (hX' : X' = W ++ A') :
    (ρ_ (listObj o X)).inv ≫ listObj o X ◁ (q ≫ (castIso o hF).hom) ≫
        (appIso o X F').inv ≫ (castIso o hw'.symm).hom ≫ (castIso o hX').hom ≫
          (appIso o W A').hom =
      (castIso o hX).hom ≫ (appIso o W A).hom ≫ listObj o W ◁ ((ρ_ (listObj o A)).inv ≫
        listObj o A ◁ q ≫ (appIso o A F).inv ≫ (castIso o hw.symm).hom) := by
  subst hF hw hX hX'
  have h := appIso_plug_assoc o W A F q
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]
  exact h

end Autonomous

namespace RibbonGraphB

namespace Diagram

section Figure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y : Boundary C}

/-- **For small splicing widths the cut ribbons stay near the diagram and the bands**: in every
open set that contains the points of the diagram and the bands of the tails. -/
theorem TailSystem.eventually_cutStrand_mem {D : Diagram A B} (τ : D.TailSystem)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hD : D.support ⊆ U)
    (hband : ∀ c, (τ c).chart '' (τ c).band ⊆ U) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, τ.cutStrand δ r s ∈ U := by
  have hleg : ∀ ℓ : D.graph.Leg, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 (2 * δ),
      τ.splice δ ℓ t ∈ U := by
    intro ℓ
    have hmem : D.legPath ℓ 0 ∈ U := by
      rw [D.legPath_zero]
      exact hD (D.strand_mem_support _ (level_mem_Icc _))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hmem
    filter_upwards [τ.eventually_dist_splice_lt ℓ hε] with δ hδ t ht
    exact hball (hδ τ t ht)
  filter_upwards [eventually_all.2 hleg, self_mem_nhdsWithin] with δ hδ hpos r s hs
  have hpos' : (0 : ℝ) < δ := hpos
  rw [TailSystem.cutStrand]
  rcases τ.cutPath_cases r (τ.cutParam_mem r hs) with hu | ⟨ℓ, rfl, t, ht, hu⟩
  · rw [τ.cutPath_eq_strand hpos' r (by linarith [hu.1]) (by linarith [hu.2])]
    exact hD (D.strand_mem_support r hu)
  · rw [hu, τ.cutPath_eq_splice hpos' ℓ (by linarith [ht.1])]
    rcases le_or_gt t (2 * δ) with h2 | h2
    · exact hδ ℓ t ⟨ht.1.le, h2⟩
    · rw [τ.splice_of_ge hpos' ℓ h2.le]
      rcases τ.cont_mem_cases ℓ ⟨ht.1.le, ht.2⟩ with ⟨hq, hc⟩ | hq
      · rw [hc]
        exact hD (D.plaque_mem_support _ hq)
      · exact hband _ (mem_image_of_mem _ hq)

/-- The points of the ribbons of the diagram cut along a system of tails. -/
theorem TailSystem.mem_figure_cutDiagram {D : Diagram A B} {τ : D.TailSystem}
    (hτ : τ.IsSeparated) {δ η : ℝ} (hf : τ.IsFine δ η) (A' : Boundary C)
    (hA' : A'.pts = A.pts ∪ τ.feet) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (τ.cutDiagram hτ hf A' hA').figure.1 ↔ ∃ r : Fin D.graph.ribbons,
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (τ.cutStrand δ r s, (a * outward (D.graph.dir r)) • deriv (τ.cutStrand δ r) s,
          b • τ.cutFraming δ r s + c • deriv (τ.cutStrand δ r) s, D.colouring.ribbon r) :=
  Iff.rfl

namespace Extension

variable {D : Diagram A B} {P : Diagram X Y} (E : D.Extension P)

/-- The further ribbons of an extension, as a set of coloured points with tangent directions
and framing directions: the part of the ribbons of the figure of the extension that does not
come from the diagram. -/
def furtherFigure : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ r, (∀ r₀, E.ribbon r₀ ≠ r) ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
    ∃ c : ℝ, z = (P.strand r s, (a * outward (P.graph.dir r)) • deriv (P.strand r) s,
      b • P.framing r s + c • deriv (P.strand r) s, P.colouring.ribbon r)}

/-- Every point of a further ribbon is a point of the figure of the further ribbons. -/
theorem exists_mem_furtherFigure {r : Fin P.graph.ribbons} (hr : ∀ r₀, E.ribbon r₀ ≠ r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ z ∈ E.furtherFigure, z.1 = P.strand r s :=
  ⟨_, ⟨r, hr, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- **The ribbons of the cut of the extension** are the ribbons of the cut of the diagram and
the further ribbons, for a splicing width that is fine for both. -/
theorem figure_cutDiagram_tails (τ : D.TailSystem) (hτ : τ.IsSeparated)
    (hτ' : (E.tails τ).IsSeparated) {δ η η' : ℝ} (hf : τ.IsFine δ η)
    (hf' : (E.tails τ).IsFine δ η') (A' : Boundary C) (hA' : A'.pts = A.pts ∪ τ.feet)
    (X' : Boundary C) (hX' : X'.pts = X.pts ∪ (E.tails τ).feet) :
    ((E.tails τ).cutDiagram hτ' hf' X' hX').figure.1 =
      (τ.cutDiagram hτ hf A' hA').figure.1 ∪ E.furtherFigure := by
  ext z
  rw [mem_union, TailSystem.mem_figure_cutDiagram, TailSystem.mem_figure_cutDiagram]
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    by_cases hr : ∃ r₀, E.ribbon r₀ = r
    · obtain ⟨r₀, rfl⟩ := hr
      refine Or.inl ⟨r₀, s, hs, a, ha, b, hb, c, ?_⟩
      rw [E.cutStrand_tails, E.cutFraming_tails, E.dir, E.colour_ribbon]
    · have hr' : ∀ r₀, E.ribbon r₀ ≠ r := fun r₀ h => hr ⟨r₀, h⟩
      refine Or.inr ⟨r, hr', s, hs, a, ha, b, hb, c, ?_⟩
      rw [E.cutStrand_tails_of_forall_ne τ δ hr', E.cutFraming_tails_of_forall_ne τ δ hr']
  · rintro (⟨r₀, s, hs, a, ha, b, hb, c, rfl⟩ | ⟨r, hr, s, hs, a, ha, b, hb, c, rfl⟩)
    · refine ⟨E.ribbon r₀, s, hs, a, ha, b, hb, c, ?_⟩
      rw [E.cutStrand_tails, E.cutFraming_tails, E.dir, E.colour_ribbon]
    · refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      rw [E.cutStrand_tails_of_forall_ne τ δ hr, E.cutFraming_tails_of_forall_ne τ δ hr]

end Extension

/-- The further ribbons of the union of a diagram with a diagram without coupons are the
ribbons of the second diagram. -/
theorem furtherFigure_extensionUnion {A' B' : Boundary C} (D : Diagram A B) (S : Diagram A' B')
    (hdisj : Disjoint D.support S.support) (hX : X.pts = A.pts ∪ A'.pts)
    (hY : Y.pts = B.pts ∪ B'.pts) (h0 : S.graph.coupons = 0) :
    (D.extensionUnion S hdisj hX hY h0).furtherFigure = S.figure.1 := by
  ext z
  constructor
  · rintro ⟨r, hr, s, hs, a, ha, b, hb, c, rfl⟩
    revert hr
    refine Fin.addCases (fun r₁ hr => ?_) (fun r₂ _ => ?_) r
    · exact absurd rfl (hr r₁)
    · exact ⟨r₂, s, hs, a, ha, b, hb, c, by simp [union, Colouring.sum]⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨Fin.natAdd _ r, D.extensionUnion_ribbon_ne S hdisj hX hY h0 r, s, hs, a, ha, b, hb, c,
      by simp [union, Colouring.sum]⟩

end Figure

section Value

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B X Y : Boundary V} {D : Diagram A B} {P : Diagram X Y} (E : D.Extension P)

namespace Extension

/-! ### The words of the coupons and the plugs -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of a base of a coupon of the extension. -/
theorem baseWord_extend (c : Fin P.graph.coupons) (top : Bool) :
    P.baseWord c top = D.baseWord (E.coupon.symm c) top := by
  unfold baseWord
  rw [E.legs_symm, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  show (P.colouring.ribbon (E.ribbon b.1), P.graph.upward (E.baseMap b) false) = _
  rw [E.colour_ribbon, E.upward_baseMap]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the feet of a coupon of the extension. -/
theorem footWord_extend (c : Fin P.graph.coupons) :
    P.footWord c = D.footWord (E.coupon.symm c) := by
  unfold footWord
  rw [E.baseWord_extend, E.baseWord_extend]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the feet of a list of coupons, as coupons of the extension. -/
theorem footWords_extend (σ : List (Fin D.graph.coupons)) :
    P.footWords (σ.map E.coupon) = D.footWords σ := by
  induction σ with
  | nil => rfl
  | cons c σ ih =>
    show P.footWord (E.coupon c) ++ P.footWords (σ.map E.coupon) =
      D.footWord c ++ D.footWords σ
    rw [ih, E.footWord_extend, Equiv.symm_apply_apply]

/-- Morphisms from the unit to the products of the words of the feet of the coupons, as such
morphisms for the extension. -/
def plugMap (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (c : Fin P.graph.coupons) :
    𝟙_ V ⟶ listObj signedObj (P.footWord c) :=
  p (E.coupon.symm c) ≫ (castIso signedObj (E.footWord_extend c).symm).hom

omit [Preadditive V] [MonoidalPreadditive V] in
/-- **The plugs of the extension** are the plugs of the diagram. -/
theorem plug_extend (θ : 𝟭 V ≅ 𝟭 V) : P.plug θ = E.plugMap (D.plug θ) := by
  funext c
  have hc := E.colour_coupon (E.coupon.symm c)
  rw [Equiv.apply_symm_apply] at hc
  exact plugOfHom_congr θ _ _ _ _ (E.baseWord_extend c false) (E.baseWord_extend c true) hc

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The morphism for a coupon of the diagram, as a coupon of the extension. -/
theorem plugMap_coupon (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (c : Fin D.graph.coupons) :
    E.plugMap p (E.coupon c) = p c ≫ (castIso signedObj (show D.footWord c =
      P.footWord (E.coupon c) by rw [E.footWord_extend, Equiv.symm_apply_apply])).hom := by
  have key : ∀ (c' : Fin D.graph.coupons) (h : c' = c)
      (h' : D.footWord c' = P.footWord (E.coupon c)),
      p c' ≫ (castIso signedObj h').hom = p c ≫ (castIso signedObj (h ▸ h')).hom := by
    rintro c' rfl h'
    rfl
  exact key _ (E.coupon.symm_apply_apply c) _

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The tensor product of the morphisms put in at the feet of a list of coupons, for the
extension. -/
theorem plugs_extend (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ : List (Fin D.graph.coupons)) :
    P.plugs (E.plugMap p) (σ.map E.coupon) =
      D.plugs p σ ≫ (castIso signedObj (E.footWords_extend σ).symm).hom := by
  induction σ with
  | nil => exact (Category.comp_id (𝟙 (𝟙_ V))).symm
  | cons c σ ih =>
    show (λ_ (𝟙_ V)).inv ≫ (E.plugMap p (E.coupon c) ⊗ₘ
        P.plugs (E.plugMap p) (σ.map E.coupon)) ≫
        (appIso signedObj (P.footWord (E.coupon c)) (P.footWords (σ.map E.coupon))).inv =
      ((λ_ (𝟙_ V)).inv ≫ (p c ⊗ₘ D.plugs p σ) ≫
        (appIso signedObj (D.footWord c) (D.footWords σ)).inv) ≫ _
    rw [ih, E.plugMap_coupon, ← tensorHom_comp_tensorHom, Category.assoc,
      castIso_tensorHom_appIso_inv]
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

/-! ### Putting in the plugs -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The morphism that puts in the plugs, for an extension with a bottom that begins with a
boundary `W`**: if the word of the bottom of the extension is the word of `W` followed by the
word of the bottom of the diagram, then putting in the plugs for the extension is putting them in
for the diagram, whiskered by the product of the word of `W`. -/
theorem plugInsert_extend (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ : List (Fin D.graph.coupons)) {W A' X' : Boundary V}
    (hw : A'.colWord = A.colWord ++ D.footWords σ)
    (hw' : X'.colWord = X.colWord ++ P.footWords (σ.map E.coupon))
    (hX : X.colWord = W.colWord ++ A.colWord) (hX' : X'.colWord = W.colWord ++ A'.colWord) :
    P.plugInsert (E.plugMap p) (σ.map E.coupon) hw' ≫ X'.evalObjIso.hom ≫
        (castIso signedObj hX').hom ≫ (appIso signedObj W.colWord A'.colWord).hom =
      X.evalObjIso.hom ≫ (castIso signedObj hX).hom ≫
        (appIso signedObj W.colWord A.colWord).hom ≫
          listObj signedObj W.colWord ◁
            (A.evalObjIso.inv ≫ D.plugInsert p σ hw ≫ A'.evalObjIso.hom) := by
  have h := appIso_plug_assoc_of_eq signedObj (D.plugs p σ) (E.footWords_extend σ).symm hw hw' hX
    hX'
  unfold plugInsert
  rw [E.plugs_extend]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]

/-! ### The value -/

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of a diagram with vertical ribbons added on the left, in place.** Let the
diagram `P` extend the diagram `D` by the vertical ribbons over a boundary `W` whose points lie
on the side `y < m` of a line, and let the diagram `D` and the bands of a cutting of `D` lie on
the side `y > m` of the plane over it. If `P` has no annular ribbons, the value of `P` is the
value of the cutting of `D` whiskered by the product of the word of `W`, between the comparisons
of the products of the concatenated words. -/
theorem val_eq_whiskerLeft {W : Boundary V} (hfur : E.furtherFigure = W.cylinder.1)
    (hX : X.pts = W.pts ∪ A.pts) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hW : ∀ a ∈ W.pts, a.1.2 < m) (hD : ∀ p ∈ D.support, m < p.2.1) (Xc : D.Cutting)
    (hband : ∀ c, ∀ q ∈ (Xc.tails c).band, m < ((Xc.tails c).chart q).2.1)
    (hann : ∀ r, P.graph.annular r = false) (hA : A.IsCentred) (hB : B.IsCentred)
    (hW' : W.IsCentred) (hXc : X.IsCentred) (hYc : Y.IsCentred)
    (hwX : X.colWord = W.colWord ++ A.colWord) (hwY : Y.colWord = W.colWord ++ B.colWord) :
    P.val hθ hXc hYc = X.evalObjIso.hom ≫ (castIso signedObj hwX).hom ≫
      (appIso signedObj W.colWord A.colWord).hom ≫
        listObj signedObj W.colWord ◁
          (A.evalObjIso.inv ≫ Xc.val hθ (D.plug θ) hA hB ≫ B.evalObjIso.hom) ≫
        (appIso signedObj W.colWord B.colWord).inv ≫ (castIso signedObj hwY).inv ≫
          Y.evalObjIso.inv := by
  have hsep : Xc.tails.IsSeparated := Xc.isClear.isSeparated
  -- the further ribbons lie on the left of the plane and miss the bands
  have hfur_lt : ∀ r, (∀ r₀, E.ribbon r₀ ≠ r) → ∀ s ∈ Icc (0 : ℝ) 1, (P.strand r s).2.1 < m := by
    intro r hr s hs
    obtain ⟨z, hz, hz1⟩ := E.exists_mem_furtherFigure hr hs
    rw [hfur] at hz
    obtain ⟨a, ha, e⟩ := W.exists_eq_of_mem_cylinder hz
    rw [← hz1, e]
    exact hW a ha
  have hfree : ∀ c r, (∀ r₀, E.ribbon r₀ ≠ r) → ∀ s ∈ Icc (0 : ℝ) 1,
      P.strand r s ∉ (Xc.tails c).chart '' (Xc.tails c).band := by
    rintro c r hr s hs ⟨q, hq, hqe⟩
    have h1 := hband c q hq
    have h2 := hfur_lt r hr s hs
    rw [hqe] at h1
    linarith
  have hfan' : (E.tails Xc.tails).IsFanClear :=
    E.isFanClear_tails Xc.tails Xc.isFanClear hfree
  have hclear' : (E.tails Xc.tails).IsClear := hfan'.isClear
  have hsep' : (E.tails Xc.tails).IsSeparated := hclear'.isSeparated
  -- the feet and the points of the bottom of `D` lie on the right of the plane
  have hfoot : ∀ c, m < Xc.tails.footLeft c := by
    intro c
    have hd := (Xc.tails c).depth_pos
    have h := hband c ((Xc.tails c).column - (Xc.tails c).halfWidth, -(Xc.tails c).depth)
      ⟨⟨le_rfl, by linarith [(Xc.tails c).halfWidth_pos]⟩, ⟨le_rfl, by linarith⟩⟩
    rw [(Xc.tails c).chart_foot _ (by simp only; linarith [(Xc.tails c).margin_pos])] at h
    simp only [TailSystem.footLeft]
    simp only at h
    linarith
  have hApts : ∀ a ∈ A.pts, m < a.1.2 := by
    intro a ha
    obtain ⟨b, -, hb⟩ := D.boundary_covered false a ha
    have h := hD _ (D.strand_mem_support b.1 (level_mem_Icc b.2))
    rw [hb] at h
    exact h
  -- a splicing width that is fine for both diagrams, with the cut ribbons on the right
  obtain ⟨η, -, hfine⟩ := TailSystem.exists_isFine hsep
  obtain ⟨η', -, hfine'⟩ := TailSystem.exists_isFine hsep'
  have hU := Xc.tails.eventually_cutStrand_mem (U := {p | m < p.2.1})
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)) hD
    (by rintro c _ ⟨q, hq, rfl⟩; exact hband c q hq)
  obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hfine.and (hfine'.and hU))
  have hδ₁' : (0 : ℝ) < δ₁ := hδ₁
  have hmem : δ₁ / 2 ∈ Ioo (0 : ℝ) δ₁ := ⟨by positivity, by linarith⟩
  obtain ⟨hf, hf', hin⟩ := hsub hmem
  -- the two cut diagrams
  have hcut : Xc.tails.IsCut (Xc.tails.cutDiagram hsep hf Xc.bottom Xc.isCut.pts_eq) :=
    ⟨Xc.isCut.pts_eq, δ₁, fun δ hδ => ⟨Xc.tails.cutDiagram hsep (hsub hδ).1 _ Xc.isCut.pts_eq,
      TailSystem.hasStrands_cutDiagram hsep _ _ _⟩, δ₁ / 2, hmem,
      TailSystem.hasStrands_cutDiagram hsep hf _ _⟩
  have hcut' : (E.tails Xc.tails).IsCut ((E.tails Xc.tails).cutDiagram hsep' hf'
      ((E.tails Xc.tails).bottom hsep') rfl) :=
    ⟨rfl, δ₁, fun δ hδ => ⟨(E.tails Xc.tails).cutDiagram hsep' (hsub hδ).2.1 _ rfl,
      TailSystem.hasStrands_cutDiagram hsep' _ _ _⟩, δ₁ / 2, hmem,
      TailSystem.hasStrands_cutDiagram hsep' hf' _ _⟩
  -- the cutting of the extension
  have hright : (E.tails Xc.tails).IsRightFooted := by
    intro a ha c
    rw [hX] at ha
    rcases ha with ha | ha
    · exact (hW a ha).trans (hfoot (E.coupon.symm c))
    · exact Xc.isRightFooted a ha (E.coupon.symm c)
  have horder : (E.tails Xc.tails).IsFootOrder (Xc.order.map E.coupon) := by
    refine ⟨fun c => List.mem_map.2 ⟨E.coupon.symm c, Xc.isFootOrder.1 _,
      E.coupon.apply_symm_apply c⟩, List.pairwise_map.2 (Xc.isFootOrder.2.imp ?_)⟩
    intro c c' h
    show Xc.tails.footRight (E.coupon.symm (E.coupon c)) <
      Xc.tails.footLeft (E.coupon.symm (E.coupon c'))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact h
  let Xp : P.Cutting :=
    { tails := E.tails Xc.tails
      order := Xc.order.map E.coupon
      bottom := (E.tails Xc.tails).bottom hsep'
      diagram := (E.tails Xc.tails).cutDiagram hsep' hf' ((E.tails Xc.tails).bottom hsep') rfl
      isFanClear := hfan'
      isMonotone := E.isMonotone_tails Xc.tails Xc.isMonotone
      column_eq := fun c => by
        rw [E.tailColumn_extend, ← Xc.column_eq]
        rfl
      isRightFooted := hright
      isFootOrder := horder
      isCut := hcut'
      colWord_bottom := TailSystem.colWord_eq (E.tails Xc.tails) horder hright rfl }
  rw [val_eq_cutting_val hθ hann hXc hYc Xp, Cutting.val_eq, Cutting.val_eq,
    Xc.isCut.freeVal_eq hθ hcut (Xc.isCut.isCentred hA) hB, E.plug_extend θ]
  -- the value of the cut of the extension
  have hfig : ((E.tails Xc.tails).cutDiagram hsep' hf' ((E.tails Xc.tails).bottom hsep')
      rfl).figure.1 = W.cylinder.1 ∪
        (Xc.tails.cutDiagram hsep hf Xc.bottom Xc.isCut.pts_eq).figure.1 := by
    exact (E.figure_cutDiagram_tails Xc.tails hsep hsep' hf hf' Xc.bottom Xc.isCut.pts_eq _
      rfl).trans (by rw [hfur, union_comm])
  have hbotc : ((E.tails Xc.tails).bottom hsep').colWord = W.colWord ++ Xc.bottom.colWord := by
    refine Boundary.colWord_eq_append (c := m) ?_ hW ?_
    · rw [TailSystem.bottom_pts, E.feet_tails, hX, Xc.isCut.pts_eq, union_assoc]
    · intro a ha
      rw [Xc.isCut.pts_eq] at ha
      rcases ha with ha | ⟨ℓ, rfl⟩
      · exact hApts a ha
      · exact (hfoot ℓ.coupon).trans (TailSystem.footLeft_lt_foot Xc.tails ℓ)
  have hG : ∀ z ∈ (Xc.tails.cutDiagram hsep hf Xc.bottom Xc.isCut.pts_eq).figure.1,
      m < z.1.2.1 := by
    intro z hz
    obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := (TailSystem.mem_figure_cutDiagram hsep hf _ _).1 hz
    exact hin r s hs
  have key := cval_tangleClass_cylinder_union hθ hfig hm0 hm1 hW hG rfl rfl
    (TailSystem.isCentred_bottom hsep' hXc) hYc (Xc.isCut.isCentred hA) hB hW' hann hbotc hwY
  have hP := E.plugInsert_extend (D.plug θ) Xc.order (W := W) Xc.colWord_bottom
    Xp.colWord_bottom hwX hbotc
  rw [freeVal_eq, freeVal_eq, key]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% hP]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]

end Extension

end Value

end Diagram

end RibbonGraphB

end
