import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeEtale
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.LevelSite

/-!
# The charts over the chart of a scheme

Let `p` be a scheme over a quotient stack. The charts over the chart of `p` of level `i` are the
schemes over `p`, each with a level up to `i`.

## Main definitions

* `WebsterWilliamson.levelCharts S F`: the functor that sends a level and a scheme to the chart of
  the scheme with this level. It is an equivalence between the objects over `(i, p)` and those over
  its chart.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack LisseEtale

section

variable {C D : Type*} [Category* C] [Category* D] {U : C ⥤ D} {X : C}

theorem full_post [U.Faithful] (h : ∀ {Y Z : C} (a : Y ⟶ X) (b : Z ⟶ X) (f : U.obj Y ⟶ U.obj Z),
    f ≫ U.map b = U.map a → ∃ g, U.map g = f) : (Over.post (X := X) U).Full where
  map_surjective {Y Z} f := by
    obtain ⟨g, hg⟩ := h Y.hom Z.hom f.left (Over.w f)
    exact ⟨Over.homMk g (U.map_injective (by rw [U.map_comp, hg]; exact Over.w f)),
      Over.OverMorphism.ext hg⟩

theorem essSurj_post (h : ∀ {A : D} (f : A ⟶ U.obj X), ∃ (Y : C) (a : Y ⟶ X) (e : A ≅ U.obj Y),
    e.hom ≫ U.map a = f) : (Over.post (X := X) U).EssSurj where
  mem_essImage q := by
    obtain ⟨Y, a, e, h⟩ := h q.hom
    exact ⟨.mk a, ⟨(Over.isoMk e h).symm⟩⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

theorem power_eq_zero {p q r : LisseEtale S F} {i j l : ℕ} {f : p.toChart i ⟶ q.toChart j}
    {g : q ⟶ r} {g' : p ⟶ r} {h : j ≤ l} {h' : i ≤ l} (e : f ≫ chartMap g h = chartMap g' h') :
    f.power = 0 :=
  (add_zero _).symm.trans congr(($e).power)

variable (S F) in
/-- The chart of a scheme over a quotient stack with a level. -/
@[simps]
def levelCharts : ℕ × LisseEtale S F ⥤ Chart S F where
  obj X := X.2.toChart X.1
  map f := chartMap f.2 f.1.le
  map_comp f g := (chartMap_comp f.2 g.2 f.1.le g.1.le).symm

instance : (levelCharts S F).IsContinuous (levelTopology ℕ (lisseEtaleTopology S F))
    (etaleTopology S F) where
  op_comp_isSheaf_of_types G := isSheaf_levelTopology ℕ fun i ↦
    (charts S F i).op_comp_isSheaf_of_isSheaf_type (lisseEtaleTopology S F)
      ((isSheaf_iff_isSheaf_of_type _ _).1 G.property)

instance : (levelCharts S F).Faithful where
  map_injective {_ _ f g} h := by
    rw [levelCharts_map, levelCharts_map] at h
    exact Prod.hom_ext (Subsingleton.elim _ _) (chartMap_injective h)

variable (X : ℕ × LisseEtale S F)

instance : (Over.post (X := X) (levelCharts S F)).Full := full_post fun a b f e ↦ by
  rw [levelCharts_map, levelCharts_map] at e
  obtain ⟨g, hg⟩ := exists_chartMap_eq f (power_eq_zero e)
  exact ⟨Prod.mkHom (homOfLE f.level_le) g, (levelCharts_map ..).trans hg⟩

instance : (Over.post (X := X) (levelCharts S F)).EssSurj := essSurj_post
  fun {q} (f : q ⟶ X.2.toChart X.1) ↦ by
  have hf : q.level ≤ X.1 := f.level_le
  let a := q.toScheme f.power le_rfl
  have ha : IsIso a := Chart.isIso_toScheme f.power rfl
  refine ⟨(q.level, q.scheme f.power), Prod.mkHom (homOfLE hf) (Chart.ofScheme f rfl),
    @asIso _ _ _ _ a ha, ?_⟩
  rw [levelCharts_map]
  calc a ≫ chartMap (Chart.ofScheme f rfl) hf
    _ = (a ≫ chartMap (𝟙 _) hf) ≫ chartMap (Chart.ofScheme f rfl) le_rfl := by
      rw [Category.assoc, chartMap_comp, Category.id_comp]
    _ = f := (congrArg (· ≫ _) (q.toScheme_level f.power le_rfl hf)).trans
      (Chart.toScheme_comp f rfl)

instance : (Over.post (X := X) (levelCharts S F)).IsEquivalence where

end WebsterWilliamson
