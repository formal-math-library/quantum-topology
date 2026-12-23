import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LevelSystem
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeMaps
import Canon.StatementNotions.WebsterWilliamson.Charts.GlobalSections

/-!
# The direct image of a Weil system and of its sheaf on the charts

-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

open QuotientStack QuotientStack.LisseEtale

namespace QuotientStack.Chart

/-- A chart as the chart of a scheme over the quotient stack. -/
def toSchemeChart (p : Chart S F) : p ⟶ (p.scheme 0).toChart p.level :=
  .mk (q := (p.scheme 0).toChart p.level) (AlgHom.id k p.ring) 0
    (fun c ↦ congrArg (algebraMap F p.ring) ((frobenius k F ^ (0 : ℤ)).symm_apply_apply c)) 1
    ((one_smul _ _).trans (mapPoint_id _).symm) le_rfl

theorem comp_toSchemeChart {p q : Chart S F} (f : p ⟶ q) (h : f.power + 0 = 0) :
    f ≫ q.toSchemeChart = p.toSchemeChart ≫ chartMap (schemeMap f h) f.level_le := by
  have h₁ : f.algHom.comp (AlgHom.id k q.ring) = (AlgHom.id k p.ring).comp f.algHom := rfl
  have h₂ : mapGroup f.algHom 1 * f.translation =
      mapGroup (AlgHom.id k p.ring) f.translation * 1 := by
    rw [mapGroup_id, map_one, mul_one, one_mul]
  exact Hom.ext h₁ h h₂

end QuotientStack.Chart

variable {R : Type} [CommRing R] (M : WeilSheaf S F R)

/-- The global sections of a sheaf on the charts as global sections of its projective system. -/
def toGlobalSections : geometricSections M →ₗ[R] Weil.globalSections (levelSystem M) where
  toFun s := ⟨fun m p ↦ s.1 (p.unop.toChart m.unop), fun _ _ _ f ↦ s.2 (chartMap f.unop le_rfl) rfl,
    fun _ _ f p ↦ s.2 (chartMap (𝟙 p.unop) f.unop.le) rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {M} in
theorem map_chartMap_apply (t : Weil.globalSections (levelSystem M)) {p q : LisseEtale S F}
    (f : p ⟶ q) {m n : ℕ} (h : m ≤ n) :
    M.obj.map (chartMap f h).op (t.1 (op n) (op q)) = t.1 (op m) (op p) := by
  have e := map_chartMap_comp M (𝟙 p) f h le_rfl
  rw [Category.id_comp] at e
  exact (congr($e.symm (t.1 (op n) (op q)))).trans ((congrArg (M.obj.map (chartMap (𝟙 p) h).op)
    (t.2.1 (op n) f.op)).trans (t.2.2 (homOfLE h).op (op p)))

theorem bijective_toGlobalSections : Function.Bijective (toGlobalSections M) := by
  refine ⟨fun s t h ↦ Subtype.ext (funext fun p ↦ ?_), fun t ↦ ⟨⟨fun p ↦
    M.obj.map p.toSchemeChart.op (t.1 (op p.level) (op (p.scheme 0))), fun p q f hf ↦ ?_⟩,
      Subtype.ext (funext₂ fun m p ↦ ?_)⟩⟩
  · exact (s.2 p.toSchemeChart rfl).symm.trans ((congrArg (M.obj.map p.toSchemeChart.op)
      congr($h.1 (op p.level) (op (p.scheme 0)))).trans (t.2 p.toSchemeChart rfl))
  · have h₀ : f.power + 0 = 0 := (add_zero _).trans hf
    have e := congrArg (fun g ↦ M.obj.map g.op) (Chart.comp_toSchemeChart f h₀)
    have e' := (M.obj.map_comp q.toSchemeChart.op f.op).symm.trans (e.trans (M.obj.map_comp _ _))
    exact congr($e' (t.1 (op q.level) (op (q.scheme 0)))).trans
      (congrArg (M.obj.map p.toSchemeChart.op) (map_chartMap_apply t _ f.level_le))
  · exact map_chartMap_apply t (p.unop.toScheme m.unop) le_rfl

theorem toGlobalSections_generator (s : geometricSections M) :
    toGlobalSections M (geometricSections.representation M (.ofAdd 1) s) =
      Weil.globalSections.representation ((toSystem S F R).obj M) (.ofAdd 1)
        (toGlobalSections M s) :=
  (Subtype.ext (funext₂ fun m p ↦
    geometricSections.weilAction_apply s (p.unop.chartConj m.unop) rfl)).trans
      (Weil.globalSections.representation_generator (V := (toSystem S F R).obj M) _).symm

variable (S F R) in
/-- The direct image of a sheaf on the charts is the direct image of its projective system. -/
def pushforwardHom : pushforward S F R ⟶ toSystem S F R ⋙ Weil.pushforward S F R where
  app M := Rep.ofHom ⟨toGlobalSections M, fun g ↦ LinearMap.ext fun s ↦
    Representation.map_apply_of_generator (toGlobalSections_generator M) g s⟩

instance : IsIso (pushforwardHom S F R) := by
  have h (N : WeilSheaf S F R) : IsIso ((pushforwardHom S F R).app N) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_toGlobalSections N)
  exact NatIso.isIso_of_isIso_app _

end WebsterWilliamson
