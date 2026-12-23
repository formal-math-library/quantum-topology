import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointCocone
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.Assembly
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConstantCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyFinal

/-!
# Binary families are composite

When every index of a multi-simplex is at most `1` every map into it is cellular, so a map from a
unit cell is initial in its bar index: the bar construction has the value at it as colimit.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial

universe u

namespace Canon

open MultiSimplex

variable {n : ℕ} {k : MultiSimplex n}

namespace MultiSimplex

/-- Into a multi-simplex with indices at most `1` every map is cellular. -/
theorem isCellular_of_le_one (hk : ∀ i, (k i).len ≤ 1) {l : MultiSimplex n} (g : l ⟶ k) :
    IsCellular g := fun i j ↦ by
  have := ((g i).toOrderHom j.succ).2
  have := hk i
  omega

/-- The map itself, in its bar index. -/
def barSelf (hk : ∀ i, (k i).len ≤ 1) (φ : one n ⟶ k) : BarIndex φ :=
  ⟨⟨Over.mk φ⟩, isCellular_of_le_one hk φ, by
    show endsMap (one n) ≫ φ = φ
    rw [endsMap_one, Category.id_comp]⟩

theorem barSelf_hom_ext {hk : ∀ i, (k i).len ≤ 1} {φ : one n ⟶ k} {ψ : BarIndex φ}
    (f g : barSelf hk φ ⟶ ψ) : f = g :=
  InducedCategory.hom_ext (InducedWideCategory.Hom.ext (Over.OverMorphism.ext
    ((eq_endsMap f.hom.2).trans (eq_endsMap g.hom.2).symm)))

/-- The map itself is initial in its bar index. -/
def isInitialBarSelf (hk : ∀ i, (k i).len ≤ 1) (φ : one n ⟶ k) : IsInitial (barSelf hk φ) :=
  IsInitial.ofUniqueHom (fun ψ ↦ ObjectProperty.homMk (barHom ψ))
    fun _ _ ↦ barSelf_hom_ext _ _

end MultiSimplex

variable {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- The bar map through the nerve of the active maps. -/
theorem barMap_app (s : NerveSection (nerveMap (Over.forget k).op) F) (φ : one n ⟶ k)
    {m : SimplexCategoryᵒᵖ} (σ : (SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex φ)ᵒᵖ)).obj m)
    (e : (Δ[1] : SSet.{u}).obj m) :
    (barMap s φ).app m (σ, e) = s.activePush.app m ⟨Functor.prod'
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor σ.down ⋙ barCylinder φ⟩ :=
  rfl

/-- For indices at most `1` every section in a quasicategory is composite. -/
theorem isCompositeAlgebra_of_le_one (hk : ∀ i, (k i).len ≤ 1)
    [SSet.Quasicategory (F.obj (op (one n)))]
    (s : NerveSection (nerveMap (Over.forget k).op) F) : IsCompositeAlgebra s := by
  intro φ
  let t : (BarIndex φ)ᵒᵖ := op (barSelf hk φ)
  let p : (ActiveOver k)ᵒᵖ := op ⟨Over.mk φ⟩
  let p₀ : (SSet.uliftFunctor.{u, 0}.obj (nerve (ActiveOver k)ᵒᵖ)) _⦋0⦌ :=
    ⟨ComposableArrows.mk₀ p⟩
  let z := s.activePush.app _ p₀
  have h₁ : SSet.ι₁ ≫ barMap s φ = SSet.const z := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine (barMap_app s φ σ _).trans ?_
    refine (app_eq_map_const s.activePush _ p ?_ ?_).trans ?_
    · intro i
      rfl
    · intro i j f
      exact (subsingleton_end_unitCell φ).elim _ _
    · rfl
  let H : SSet.Homotopy (SSet.ι₀ ≫ barMap s φ) (SSet.const z) :=
    { h := barMap s φ, rel := by ext _ ⟨⟨_, hh⟩, _⟩; exact hh.elim, h₀ := rfl, h₁ := h₁ }
  refine ⟨z, H, rfl, ?_⟩
  let Φ : Discrete PUnit.{1} ⥤ (BarIndex φ)ᵒᵖ := Discrete.functor fun _ ↦ t
  have hT : IsTerminal t := terminalOpOfInitial (isInitialBarSelf hk φ)
  have hΦ : ∀ l, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))) := by
    intro l
    let d : StructuredArrow l Φ := StructuredArrow.mk (Y := (⟨⟨⟩⟩ : Discrete PUnit.{1})) (hT.from l)
    refine isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj d) d
      { app := fun x ↦ StructuredArrow.homMk (Discrete.eqToHom (Subsingleton.elim _ _))
          (hT.hom_ext _ _)
        naturality := fun _ _ _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _) } (𝟙 _)
  let f := SSet.uliftFunctor.{u, 0}.map (nerveMap Φ)
  let H' : SSet.Homotopy (f ≫ SSet.ι₀ ≫ barMap s φ) (SSet.const z) :=
    { h := f ▷ Δ[1] ≫ barMap s φ
      rel := by ext _ ⟨⟨_, hh⟩, _⟩; exact hh.elim
      h₀ := by rw [← Category.assoc, SSet.ι₀_comp, Category.assoc]; rfl
      h₁ := by rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, h₁, SSet.comp_const]; rfl }
  let pt : (SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1}))) _⦋0⦌ :=
    ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩
  refine (SSet.coconeSpace_o.isColimitCocone_reindex_final Φ hΦ H H' rfl).1 ?_
  refine SSet.isColimitCocone_ofHomotopy_of_isTerminal ?_ H' pt ?_
  · exact isTerminalNervePoint
  · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id z) ?_
      ⟨{ inv := SSet.Edge.id z, homInvId := SSet.Edge.CompStruct.idComp _,
         invHomId := SSet.Edge.CompStruct.idComp _ }⟩
    refine Eq.symm (Eq.trans (barMap_app s φ (f.app _
      ((SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1}))).map
        (SimplexCategory.σ 0).op pt))
      (SSet.stdSimplex.objMk₁ 1)) ?_)
    refine (app_eq_map_const s.activePush _ p ?_ ?_).trans ?_
    · intro i
      fin_cases i <;> rfl
    · intro i j g
      fin_cases i <;> fin_cases j <;> exact (subsingleton_end_unitCell φ).elim _ _
    · exact congrArg (fun a ↦ (F.obj (op (one n))).map (Quiver.Hom.op a) z)
        (Subsingleton.elim _ (SimplexCategory.σ 0))

/-- Families over binary indices are composite. -/
theorem BimoduleFamily.isRelativeTensorComposite_of_le_one {C : EnMonoidalQuasicategory.{u} n}
    {v : MultiSimplex (n + 1)} (hv : ∀ i : Fin n, (v i.castSucc).len ≤ 1)
    (B : BimoduleFamily C.diagram v) : B.IsRelativeTensorComposite := fun _ ↦
  have := C.isQuasicategory (op (one n))
  isCompositeAlgebra_of_le_one hv _

end Canon
