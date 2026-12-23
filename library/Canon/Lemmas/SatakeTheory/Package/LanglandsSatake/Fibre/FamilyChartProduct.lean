import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairSquares
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyCharts

/-!
# Charts of a family which are products with the parameters

The product of two smooth varieties is one, and forgetting a factor is cartesian.  So a chart whose
source and target are products with the base, compatibly with the projections, is a chart of a
family.

## Main definitions

* `LanglandsSatake.prodVariety`, with its projections and its maps.
* `LanglandsSatake.FamilyChart.ofProduct`: the chart from products.

## Main results

* `LanglandsSatake.isPullback_prodVariety`, `LanglandsSatake.isPullback_prodVarietyFst`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] (A B C : SmoothVariety k)

/-- The product of two smooth varieties. -/
abbrev prodVariety : SmoothVariety k :=
  ⟨A.obj ⨯ B.obj, smoothSeparated_prod A.property B.property⟩

/-- The first projection of a product of varieties. -/
def prodVarietyFst : prodVariety A B ⟶ A :=
  ObjectProperty.homMk prod.fst

/-- The second projection of a product of varieties. -/
def prodVarietySnd : prodVariety A B ⟶ B :=
  ObjectProperty.homMk prod.snd

variable {A B C} in
/-- A map times the identity. -/
def prodVarietyMap (f : A ⟶ B) (C : SmoothVariety k) : prodVariety A C ⟶ prodVariety B C :=
  ObjectProperty.homMk (prod.map f.hom (𝟙 _))

/-- The product is the fibre product over the point. -/
theorem isPullback_prodVariety :
    IsPullback (toSchemeHom (prodVarietyFst A B)) (toSchemeHom (prodVarietySnd A B))
      (toSchemeHom (toPoint A)) (toSchemeHom (toPoint B)) := by
  refine (IsPullback.of_hasPullback A.obj.hom B.obj.hom).of_iso
    (Over.prodLeftIsoPullback A.obj B.obj).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← Over.prodLeftIsoPullback_inv_fst]
    rfl
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← Over.prodLeftIsoPullback_inv_snd]
    rfl
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Forgetting the last factor is cartesian. -/
theorem isPullback_prodVarietyFst (f : A ⟶ B) :
    IsPullback (toSchemeHom (prodVarietyFst A C)) (toSchemeHom (prodVarietyMap f C))
      (toSchemeHom f) (toSchemeHom (prodVarietyFst B C)) := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_prodVariety B C)
  · have h := isPullback_prodVariety A C
    have e₁ : prodVarietyMap f C ≫ prodVarietySnd B C = prodVarietySnd A C :=
      ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))
    have e₂ : f ≫ toPoint B = toPoint A := hom_ext_point _ _
    rw [← e₁, ← e₂] at h
    exact h
  · have e : prodVarietyFst A C ≫ f = prodVarietyMap f C ≫ prodVarietyFst B C :=
      ObjectProperty.hom_ext _ (prod.map_fst _ _).symm
    exact congrArg toSchemeHom e

variable {A B C} {X₀ X₁ Y O T S B₁ B₀ V : SmoothVariety k} (pr : X₁ ⟶ X₀) (e : X₁ ⟶ Y)
  (q : O ⟶ Y) (D : O.obj.left.Opens) (off : X₀.obj.left.Opens) (π : O ⟶ T) (base : T ⟶ S)
  (p : T ⟶ B₁) (c : B₀ ⟶ B₁) [IsClosedImmersion (toSchemeHom c)] (l : B₀ ⟶ V)
  {U : V.obj.left.Opens} {S₀' T₁' : SmoothVariety k}
  (γ : prodVariety S₀' S ⟶ restrictOpen O (toSchemeHom π ⁻¹ᵁ familyOpen p c l U))
  (g : prodVariety S₀' S ⟶ X₁) (r : S₀' ⟶ X₀) (proj' : S₀' ⟶ T₁')
  (τ : prodVariety S₀' S ≅ prodVariety S₀' S)
  (ι : prodVariety T₁' S ⟶ restrictOpen T (familyOpen p c l U))
  (b₀ : prodVariety T₁' S ⟶ B₀) (v : T₁' ⟶ V)

/-- **A chart from products with the base.** -/
def FamilyChart.ofProduct [IsClosedImmersion (toSchemeHom γ)]
    (hγ : γ ≫ openInclusion O (toSchemeHom π ⁻¹ᵁ familyOpen p c l U) ≫ q = g ≫ e)
    (hg : g ≫ pr = prodVarietyFst S₀' S ≫ r)
    (hoff : ∀ x : point (k := k) ⟶ prodVariety S₀' S,
      pointImage (x ≫ γ ≫ openInclusion O (toSchemeHom π ⁻¹ᵁ familyOpen p c l U)) ∈ D →
        pointImage (x ≫ prodVarietyFst S₀' S ≫ r) ∈ off)
    (hπ : γ ≫ restrictHom π (familyOpen p c l U) _ le_rfl =
      τ.hom ≫ prodVarietyMap proj' S ≫ ι)
    (hcover : ∀ o,
      o ∈ toSchemeHom (openInclusion O (toSchemeHom π ⁻¹ᵁ familyOpen p c l U)) ⁻¹ᵁ D ∨
        o ∈ Set.range (toSchemeHom γ))
    (hbase : ι ≫ openInclusion T (familyOpen p c l U) ≫ base = prodVarietySnd T₁' S)
    (hp : ι ≫ openInclusion T (familyOpen p c l U) ≫ p = b₀ ≫ c)
    (hl : b₀ ≫ l = prodVarietyFst T₁' S ≫ v) :
    FamilyChart pr e q D off π base p c l U where
  source := prodVariety S₀' S
  source' := S₀'
  target := prodVariety T₁' S
  target' := T₁'
  γ := γ
  isClosedImmersion_γ := ‹_›
  lift := g
  γ_comp := hγ
  forget := prodVarietyFst S₀' S
  point₀ := r
  lift_comp := hg
  mem_off := hoff
  τ := τ
  proj := prodVarietyMap proj' S
  proj' := proj'
  forgetTarget := prodVarietyFst T₁' S
  isPullback_forget := isPullback_prodVarietyFst _ _ _ proj'
  ι := ι
  γ_restrict := hπ
  cover := hcover
  isPullback_base := by rw [hbase]; exact isPullback_prodVariety _ _
  point₁ := b₀
  ι_comp := hp
  point₁' := v
  point₁_comp := hl

end SatakePackage.LanglandsSatake

end
