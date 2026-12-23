/-
The value of a cutting depends only on the isotopy class with free ends of the cut tangles.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.TailIndep.NoEvent

/-!
# Cuttings with isotopic cuts have the same value

The value of a cutting of a ribbon diagram is the value of the class of the tangles of the cut
diagram, after the plugs have been put in at the feet. The class is a class up to isotopy with
free ends, and the plugs see the feet only through the word that they read. So two cuttings
with the coupons in the same order have the same value as soon as the tangles of the diagrams
cut along their tails are isotopic with free ends: the feet may move.

* `RibbonGraphB.Diagram.plugVal_eq_of_freeEndIsotopic`: two diagrams without coupons whose
  bottoms read the same word and whose tangles are isotopic with free ends have the same value
  with plugs.
* `RibbonGraphB.Diagram.Cutting.val_eq_of_cutsIsotopic`: two cuttings with the coupons in the
  same order whose cuts are isotopic have the same value.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **Cut diagrams whose tangles are isotopic with free ends have the same value with plugs.**
The two diagrams may have different bottoms, as long as both bottoms read as the bottom of the
diagram `D` followed by the feet of the coupons in the order `σ`. -/
theorem plugVal_eq_of_freeEndIsotopic (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ : List (Fin D.graph.coupons)) {A₁ A₂ : Boundary V} {E₁ : Diagram A₁ B}
    {E₂ : Diagram A₂ B} (h₁ : E₁.graph.coupons = 0) (h₂ : E₂.graph.coupons = 0)
    (hA₁ : A₁.IsCentred) (hA₂ : A₂.IsCentred) (hB : B.IsCentred)
    (hw₁ : A₁.colWord = A.colWord ++ D.footWords σ)
    (hw₂ : A₂.colWord = A.colWord ++ D.footWords σ) {n c : ℕ} {T₁ T₂ : FramedTangleB n c}
    (hT₁ : E₁.IsTangle T₁) (hT₂ : E₂.IsTangle T₂) (h : T₁.FreeEndIsotopic T₂) :
    D.plugVal hθ p σ E₁ h₁ hA₁ hB hw₁ = D.plugVal hθ p σ E₂ h₂ hA₂ hB hw₂ := by
  have hs : A₁.signs = A₂.signs := by rw [hA₁.signs_eq, hA₂.signs_eq, hw₁, hw₂]
  have hc₁ := (hT₁.isClassOf h₁ hA₁ hB).of_freeEndIsotopic h
  have hc₂ := hT₂.isClassOf h₂ hA₂ hB
  -- two classes with a common member have the same value at equal words
  have key : ∀ {v₁ v₂ w : List Bool} (f₁ : TangleB.FramedHom v₁ w) (f₂ : TangleB.FramedHom v₂ w),
      v₁ = v₂ → f₁.IsClassOf T₂ → f₂.IsClassOf T₂ → ∀ {cw₁ cw₂ W cB : List (V × Bool)}
      (e₁ : W = cw₁) (e₂ : W = cw₂),
      (castIso signedObj e₁).hom ≫ f₁.cval hθ cw₁ cB =
        (castIso signedObj e₂).hom ≫ f₂.cval hθ cw₂ cB := by
    intro v₁ v₂ w f₁ f₂ hv h1 h2 cw₁ cw₂ W cB e₁ e₂
    subst hv e₁ e₂
    rw [h1.eq h2]
  simp only [plugVal, plugInsert, freeVal, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key _ _ hs hc₁ hc₂ hw₁.symm hw₂.symm]

namespace Cutting

open TailSystem

/-- The value of a cutting is the value with plugs of any diagram that is the diagram cut along
its tails. -/
theorem val_eq_plugVal (X : D.Cutting) (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (hA : A.IsCentred) (hB : B.IsCentred) {E : Diagram X.bottom B} (hE : X.tails.IsCut E) :
    X.val hθ p hA hB = D.plugVal hθ p X.order E hE.coupons_eq_zero (X.isCut.isCentred hA) hB
      X.colWord_bottom :=
  D.plugVal_congr hθ p X.order _ _ _ hB X.colWord_bottom
    (X.isCut.freeVal_eq hθ hE (X.isCut.isCentred hA) hB)

/-- **Two cuttings with the coupons in the same order whose cuts are isotopic have the same
value.** If for all small splicing widths the tangles of the diagrams cut along the tails of
the two cuttings are isotopic with free ends, then the two cuttings have the same value, for
any morphisms from the unit put in at the feet. -/
theorem val_eq_of_cutsIsotopic {X X' : D.Cutting}
    (h : CutsIsotopic X.tails X'.tails X.bottom X'.bottom) (hσ : X.order = X'.order)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    X.val hθ p hA hB = X'.val hθ p hA hB := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  obtain ⟨δ₁, hall, δ, hδ, -⟩ := X.isCut.exists_width
  obtain ⟨δ₁', hall', δ', hδ', -⟩ := X'.isCut.exists_width
  have hδ₁ : 0 < δ₁ := hδ.1.trans hδ.2
  have hδ₁' : 0 < δ₁' := hδ'.1.trans hδ'.2
  -- cuts of the two cuttings with one small width
  have hm0 : 0 < min δ₀ (min δ₁ δ₁') := lt_min hδ₀ (lt_min hδ₁ hδ₁')
  have hm : min δ₀ (min δ₁ δ₁') / 2 ∈ Ioo 0 δ₀ :=
    ⟨half_pos hm0, lt_of_lt_of_le (half_lt_self hm0) (min_le_left _ _)⟩
  have hm1 : min δ₀ (min δ₁ δ₁') / 2 ∈ Ioo 0 δ₁ :=
    ⟨half_pos hm0, lt_of_lt_of_le (half_lt_self hm0) ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hm1' : min δ₀ (min δ₁ δ₁') / 2 ∈ Ioo 0 δ₁' :=
    ⟨half_pos hm0,
      lt_of_lt_of_le (half_lt_self hm0) ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨E, hE⟩ := hall _ hm1
  obtain ⟨E', hE'⟩ := hall' _ hm1'
  have hcut : X.tails.IsCut E := ⟨X.isCut.pts_eq, δ₁, hall, _, hm1, hE⟩
  have hcut' : X'.tails.IsCut E' := ⟨X'.isCut.pts_eq, δ₁', hall', _, hm1', hE'⟩
  obtain ⟨T, hT⟩ := hE.exists_isTangle rfl (X.isCut.isCentred hA) hB
  obtain ⟨T', hT'⟩ := hE'.exists_isTangle rfl (X'.isCut.isCentred hA) hB
  rw [X.val_eq_plugVal hθ p hA hB hcut, X'.val_eq_plugVal hθ p hA hB hcut']
  have key : ∀ (σ' : List (Fin D.graph.coupons)) (_ : X.order = σ')
      (hw' : X'.bottom.colWord = A.colWord ++ D.footWords σ'),
      D.plugVal hθ p X.order E hcut.coupons_eq_zero (X.isCut.isCentred hA) hB X.colWord_bottom =
        D.plugVal hθ p σ' E' hcut'.coupons_eq_zero (X'.isCut.isCentred hA) hB hw' := by
    rintro σ' rfl hw'
    exact D.plugVal_eq_of_freeEndIsotopic hθ p X.order _ _ _ _ hB X.colWord_bottom hw' hT hT'
      (h _ hm _ hm E E' hE hE' T T' hT hT')
  exact key _ hσ _

end Cutting

end Diagram

end RibbonGraphB

end
