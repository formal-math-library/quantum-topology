import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChartCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PunctureAcyclic

/-!
# Charts that represent morphisms to a chart

Let a smooth map of quotient stacks have a fibre product with a chart of the target. Then morphisms
from the inverse image of the free sheaf of the chart are sections over the fibre product.

## Main definitions

* `WebsterWilliamson.QuotientStack.chartSection`: the section that a morphism of charts defines.

## Main results

* `WebsterWilliamson.QuotientStack.bijective_map_comp_of_existsUnique`: fibre products with charts.
* `WebsterWilliamson.QuotientStack.bijective_app_chartSection`: morphisms from the inverse image.
-/

open CategoryTheory Opposite Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} {hφ : φ.IsSmooth}

/-- A chart of the source represents the morphisms to a chart of the target if its point is
universal. -/
theorem bijective_map_comp_of_existsUnique {p : Chart S F} {q : Chart T F}
    {e : (chartMap hφ).obj p ⟶ q} (he : e.power = 0) (hl : q.level ≤ p.level)
    (h : ∀ {C : Type} [CommRing C] [Algebra k C] (f : q.ring →ₐ[k] C) (x : S.Points C)
      (g : T.Group C), g • φ.onPoints x = mapPoint f q.point →
        ∃! σ : (p.ring →ₐ[k] C) × S.Group C, σ.1.comp e.algHom = f ∧
          σ.2 • x = mapPoint σ.1 p.point ∧ mapGroup σ.1 e.translation * φ.onGroup C σ.2 = g)
    (p' : Chart S F) : Function.Bijective fun f : p' ⟶ p ↦ (chartMap hφ).map f ≫ e := by
  refine ⟨fun f g hfg ↦ ?_, fun g ↦ ?_⟩
  · have := (h _ p'.point _ ((chartMap hφ).map f ≫ e).translation_smul).unique
      (y₁ := (f.algHom, f.translation)) (y₂ := (g.algHom, g.translation))
      ⟨rfl, f.translation_smul, rfl⟩
      ⟨congr(($hfg).algHom).symm, g.translation_smul, congr(($hfg).translation).symm⟩
    exact Chart.Hom.ext congr($this.1) (add_right_cancel congr(($hfg).power)) congr($this.2)
  · obtain ⟨⟨s, c⟩, ⟨h₁, h₂, h₃⟩, -⟩ := h g.algHom p'.point g.translation g.translation_smul
    have hs (a : F) : s (algebraMap F p.ring ((Chart.frobenius k F ^ g.power) a)) =
        algebraMap F p'.ring a := by
      have ha := e.algHom_frobenius ((Chart.frobenius k F ^ g.power) a)
      rw [he, zpow_zero] at ha
      exact (congrArg s ha.symm).trans (congr($h₁ _).trans (g.algHom_frobenius a))
    exact ⟨.mk s g.power hs c h₂ (g.level_le.trans hl), Chart.Hom.ext h₁
      ((congrArg (g.power + ·) he).trans (add_zero _)) h₃⟩

section Free

variable {R : Type} [CommRing R] {q : Chart T F} {p : Chart S F} (e : (chartMap hφ).obj p ⟶ q)

variable (hφ R) in
/-- A morphism from the image of a chart, as a section of the inverse image of a free sheaf. -/
def chartSection : ((inverseImage hφ R).obj
    (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R))).obj.obj (op p) :=
  (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R)).obj.map e.op (sectionEquiv (𝟙 _))

variable (R) in
theorem chartSection_comp {q' : Chart T F} (f : (chartMap hφ).obj p ⟶ q') (g : q' ⟶ q) :
    chartSection hφ R (f ≫ g) = (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R)).obj.map
      f.op ((Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R)).obj.map g.op
        (sectionEquiv (𝟙 _))) :=
  ConcreteCategory.congr_hom (Functor.map_comp _ g.op f.op) _

/-- The map between the free sheaves of a chart and of its image takes sections to sections. -/
theorem freeChart_app_chartSection {U : QuotientStack k} {ψ : Map U S} {hψ : ψ.IsSmooth}
    {r : Chart U F} (e : (chartMap hψ).obj r ⟶ p) :
    (freeChart hφ R p).hom.app (op ((chartMap hψ).obj r)) (chartSection hψ R e) =
      (Sheaf.freeYoneda (etaleTopology T F) ((chartMap hφ).obj p) (ModuleCat.of R R)).obj.map
        ((chartMap hφ).map e).op (sectionEquiv (𝟙 _)) := by
  have h : (freeChart hφ R p).hom.app (op p) (sectionEquiv (𝟙 _)) = sectionEquiv (𝟙 _) :=
    (sectionEquiv_comp (𝟙 _) (freeChart hφ R p)).symm.trans
      ((congrArg sectionEquiv (Category.id_comp _)).trans (AddEquiv.apply_symm_apply _ _))
  exact (NatTrans.naturality_apply (freeChart hφ R p).hom e.op _).trans (congrArg
    (((inverseImage hφ R).obj (Sheaf.freeYoneda (etaleTopology T F) ((chartMap hφ).obj p)
      (ModuleCat.of R R))).obj.map e.op) h)

/-- If a chart of the source represents the morphisms to a chart of the target, then the maps from
the inverse image of the free sheaf of the chart are sections. -/
theorem bijective_app_chartSection {v : Chart T F ⥤ Chart S F} (adj : chartMap hφ ⊣ v)
    (he : ∀ p', Function.Bijective fun f : p' ⟶ p ↦ (chartMap hφ).map f ≫ e)
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} R)) :
    Function.Bijective fun f : (inverseImage hφ R).obj
      (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R)) ⟶ X ↦
        f.hom.app (op p) (chartSection hφ R e) := by
  let θ : p ⟶ v.obj q := adj.homEquiv p q e
  have hθ : (chartMap hφ).map θ ≫ adj.counit.app q = e :=
    (adj.homEquiv_counit ..).symm.trans ((adj.homEquiv p q).symm_apply_apply e)
  have : IsIso θ := isIso_of_yoneda_map_bijective _ fun p' ↦ by
    convert (adj.homEquiv p' q).bijective.comp (he p') using 1
    exact funext fun f ↦ (adj.homEquiv_naturality_left f e).symm
  let a := adjointSectionsAdjunction R adj
  have h₁ := (X.obj.mapIso (asIso θ).op).toLinearEquiv.bijective.comp
    ((sectionEquiv (X := q)).bijective.comp (a.homEquiv _ X).bijective)
  convert h₁ using 1
  funext f
  let P := Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R)
  have h₂ : sectionEquiv (a.unit.app P) = chartSection hφ R (adj.counit.app q) := by
    rw [← Category.id_comp (a.unit.app P)]
    exact sectionEquiv_comp (𝟙 P) (a.unit.app P)
  have h₃ : sectionEquiv (a.homEquiv P X f) =
      f.hom.app (op (v.obj q)) (chartSection hφ R (adj.counit.app q)) := by
    rw [a.homEquiv_unit, sectionEquiv_comp, h₂]
    rfl
  have h₄ : chartSection hφ R e = ((inverseImage hφ R).obj P).obj.map θ.op
      (chartSection hφ R (adj.counit.app q)) :=
    (congrArg (chartSection hφ R) hθ.symm).trans <| ConcreteCategory.congr_hom
      (P.obj.map_comp (adj.counit.app q).op ((chartMap hφ).map θ).op) (sectionEquiv (𝟙 P))
  refine (congrArg (f.hom.app (op p)) h₄).trans ((NatTrans.naturality_apply f.hom θ.op _).trans ?_)
  exact congrArg (X.obj.map θ.op) h₃.symm

end Free

end WebsterWilliamson.QuotientStack
