import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilySpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathDiagram

/-!
# Invertible families over an interval as sections of the diagram of invertible paths

A family over an interval whose edges at the points of the base are equivalences is a section of
the diagram of invertible paths, starting and ending at the two ends of the family.

## Main results

* `Canon.NerveSection.exists_pathSection`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X B : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- The small copy of a simplex of a standard simplex. -/
abbrev lowerSimplex {n : SimplexCategory} {k : SimplexCategoryᵒᵖ}
    (θ : (SSet.stdSimplex.{u}.obj n).obj k) : (SSet.stdSimplex.{0}.obj n).obj k :=
  SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv θ)

variable (n : SimplexCategory)

/-- A large prism maps to the lifted small prism. -/
def lowerPrism : SSet.stdSimplex.{u}.obj n ⊗ (Δ[1] : SSet.{u}) ⟶
    SSet.uliftFunctor.{u, 0}.obj (SSet.stdSimplex.{0}.obj n ⊗ (Δ[1] : SSet.{0})) where
  app _ := ↾fun z ↦ ⟨(lowerSimplex z.1, lowerSimplex z.2)⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

variable {n}

/-- Values of a section at equal simplices, pushed along matching arrows, are equal. -/
theorem map_app_congr (s : NerveSection p F) {m : SimplexCategoryᵒᵖ} {x y : X.obj m} (h : x = y)
    {c : I} (a : (chain p x).right ⟶ c) (b : (chain p y).right ⟶ c)
    (hab : a = eqToHom (congrArg (fun z ↦ (chain p z).right) h) ≫ b) :
    (F.map a).app m (s.app x) = (F.map b).app m (s.app y) := by
  subst h
  rw [eqToHom_refl, Category.id_comp] at hab
  rw [hab]

/-- An invertible family over an interval is a section of the diagram of invertible paths from
one of its ends to the other. -/
theorem exists_pathSection (t : NerveSection (fst X (Δ[1] : SSet.{0}) ≫ p) F)
    (ht : ∀ e : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e))) :
    ∃ s : NerveSection p (SSet.pathDiagram (𝟙 F)),
      s.push (SSet.pathDiagramStart (𝟙 F)) = t.atParam (SSet.stdSimplex.obj₀Equiv.symm 0) ∧
        s.push (SSet.pathDiagramEnd (𝟙 F)) = t.atParam (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  refine ⟨{
    app := fun {m} x ↦
      { start := (t.atParam (SSet.stdSimplex.obj₀Equiv.symm 0)).app x
        path := lowerPrism m.unop ≫ cellMap t (m := m.unop.len) x
        path_zero := ?_
        invertible := fun v ↦ ?_ }
    compat := fun {m m'} g x ↦ SSet.PathSimplex.ext
      ((t.atParam (SSet.stdSimplex.obj₀Equiv.symm 0)).compat g x) ?_ }, rfl, ?_⟩
  · refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun θ ↦ ?_
    refine Eq.trans ?_ ((t.atParam (SSet.stdSimplex.obj₀Equiv.symm 0)).compat
      (SSet.stdSimplex.objEquiv θ).op x)
    exact map_app_congr t rfl _ _ (Category.id_comp _).symm
  · refine SSet.isEquivalenceEdge_mk'_app (ht ((cellHom _ x).app _ ((lowerPrism m.unop).app _
      ((SSet.Edge.id v).edge, SSet.stdSimplex.objMk₁ 1)).down) ⟨X.map
        (SSet.stdSimplex.objEquiv v).op x, ?_⟩) (F.map (cellArrow p x _))
    show X.map (SimplexCategory.σ 0 ≫ SSet.stdSimplex.objEquiv v).op x = _
    rw [← X.map_comp_apply, ← op_comp,
      Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
  · refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    let y : ((SSet.stdSimplex.{0}.obj m'.unop) ⊗ (Δ[1] : SSet.{0})).obj k :=
      (lowerSimplex z.1, lowerSimplex z.2)
    show (F.map (lastHom p g x)).app k ((F.map (cellArrow p (m := m'.unop.len) (X.map g x) y)).app k
      (t.app _)) = _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) k) _).symm.trans ?_
    refine map_app_congr t (x := (cellHom _ (m := m'.unop.len) (X.map g x)).app k y)
      (y := ((X.map (g ≫ (SSet.stdSimplex.objEquiv z.1).op) x, y.2) :
      (X ⊗ (Δ[1] : SSet.{0})).obj k)) (Prod.ext ?_ rfl) _ _ ?_
    · show X.map (SSet.stdSimplex.objEquiv z.1).op (X.map g x) =
        X.map (g ≫ (SSet.stdSimplex.objEquiv z.1).op) x
      exact (X.map_comp_apply _ _ _).symm
    · exact lastHom_comp p g (SSet.stdSimplex.objEquiv z.1).op x
  · refine NerveSection.ext (funext fun m ↦ funext fun x ↦ ?_)
    let y : ((SSet.stdSimplex.{0}.obj m.unop) ⊗ (Δ[1] : SSet.{0})).obj m :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 m.unop), (SSet.stdSimplex.obj ⦋1⦌).map
        (SimplexCategory.const m.unop ⦋0⦌ 0).op (SSet.stdSimplex.obj₀Equiv.symm 1))
    show (F.map (cellArrow p (m := m.unop.len) x y)).app m (t.app _) = _
    obtain ⟨e, he⟩ := cellArrow_eq_eqToHom (p := p) (m := m.unop.len) x y fun i ↦ ⟨i, rfl⟩
    refine (map_app_congr t (x := (cellHom _ (m := m.unop.len) x).app m y)
      (y := ((x, y.2) : (X ⊗ (Δ[1] : SSet.{0})).obj m)) ?_ _ (𝟙 _) ?_).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) m) _)
    · refine Prod.ext ?_ rfl
      show X.map (𝟙 m.unop).op x = x
      exact X.map_id_apply m x
    · rw [he]
      exact (Category.comp_id _).symm

end Canon.NerveSection
