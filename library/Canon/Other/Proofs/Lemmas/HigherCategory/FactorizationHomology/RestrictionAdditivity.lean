import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BoxesOver
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceUnitSection
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.GridPart
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.RestrictionUniqueness
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveEquivalence

/-!
# Restriction along the additivity map

The chains of multi-simplices lift to little discs by products of configurations of intervals, a
map over finite pointed sets, and grids of discs lift them homotopically in the same way. So
restriction along grids is pullback along this map: every algebra over little discs restricts to
an iterated algebra, and to those equivalent to its pullback only.

## Main results

* `Canon.DiscAlgebra.exists_pullback_restrictsTo_iff`
* `Canon.DiscAlgebra.exists_restrictsTo`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

/-- A section is a section over each map equal to its own. -/
theorem NerveSection.exists_section_of_eq {I : Type} [SmallCategory I] {X : SSet.{0}}
    {p q : X ⟶ CategoryTheory.nerve I} {F : I ⥤ SSet.{u}} (e : p = q) (s : NerveSection p F) :
    ∃ t : NerveSection q F, ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), t.app x ≍ s.app x := by
  subst e
  exact ⟨s, fun _ ↦ HEq.rfl⟩

namespace DiscAlgebra

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- A degenerate chain of pointed sets has an inert map. -/
theorem isInert_hom_of_eq_degenerate {w : ComposableArrows SegalGamma 1}
    {y : (CategoryTheory.nerve SegalGamma).obj (op ⦋0⦌)}
    (h : w = (CategoryTheory.nerve SegalGamma).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
    SegalGamma.IsInert w.hom := by
  subst h
  let y' : ComposableArrows SegalGamma 0 := y
  show SegalGamma.IsInert (y'.map (𝟙 (0 : Fin 1)))
  rw [y'.map_id]
  exact fun j ↦ ⟨j, rfl, fun _ h ↦ Option.some.inj h⟩

section

variable (D : DiscAlgebra n S) (σ : CategoryTheory.nerve (MultiSimplex n)ᵒᵖ ⟶ LittleDiscs.nerve n)
  (hσ : σ ≫ LittleDiscs.toGamma n = nerveMap (SegalGamma.ofSimplices n))
  {a : NerveSection (nerveMap (SegalGamma.ofSimplices n)) S.diagram}
  (ha : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve (MultiSimplex n)ᵒᵖ).obj m),
    a.app x ≍ D.toSection.app (σ.app m x))

include hσ ha in
/-- The pullback of an algebra along a lift of the multi-simplices is an iterated algebra read
over the tuples of edges. -/
theorem exists_labelledSection_eq :
    ∃ A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1)), labelledSection A.1 = a := by
  let t : NerveSection (nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
      ((S.gridDiagram n).obj (SegalGamma.mk 1)) :=
    (NerveSection.toComp (q := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
      (G₀ := SegalGamma.ofSimplices n) a).push (inv (S.oneLabel n))
  refine ⟨⟨t, fun e _ he ↦ SSet.isEquivalenceEdge_mk'_app ?_ ((inv (S.oneLabel n)).app _)⟩,
    NerveSection.ext (funext fun m ↦ funext fun x ↦ ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (IsIso.inv_hom_id (S.oneLabel n)) _) m) (a.app x))⟩
  have hc : NerveSection.chain (LittleDiscs.toGamma n) (σ.app (op ⦋1⦌) e) =
      (e ⋙ SegalGamma.ofSimplices n : ComposableArrows SegalGamma 1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋1⦌)) e
  have key : ∀ w : ComposableArrows SegalGamma 1, w = e ⋙ SegalGamma.ofSimplices n →
      SegalGamma.IsInert w.hom := by
    rintro _ rfl
    exact Bordism.FamilyBoxes.isInert_ofSimplicesHom he
  exact SSet.isEquivalenceEdge_of_heq
    (congrArg (fun w : ComposableArrows SegalGamma 1 ↦ S.diagram.obj w.right) hc)
        (ha (m := op ⦋1⦌) e).symm
    (D.inert _ (key _ hc))

variable {H : CategoryTheory.nerve (GridDiscs n) ⊗ (Δ[1] : SSet.{0}) ⟶ LittleDiscs.nerve n}
  (hH : H ≫ LittleDiscs.toGamma n = fst _ _ ≫ (GridDiscs.toLittleDiscs n).ofNerve ≫
    LittleDiscs.toGamma n)
  (hH₀ : SSet.ι₀ ≫ H = (GridDiscs.toLittleDiscs n).ofNerve)
  (hH₁ : SSet.ι₁ ≫ H = nerveMap (GridDiscs.toBase n) ≫ σ)

include ha hH hH₀ hH₁ in
/-- A homotopy over finite pointed sets from grids to a lift of the multi-simplices makes the
restriction along grids the pullback along the lift. -/
theorem isEquivalentTo_of_homotopy :
    (D.toSection.pullback (GridDiscs.toLittleDiscs n).ofNerve).IsEquivalentTo fun {m} c ↦
      a.app ((nerveMap (GridDiscs.toBase n)).app m c) := by
  obtain ⟨K, hK⟩ := NerveSection.exists_section_of_eq hH (D.toSection.pullback H)
  refine ⟨K, fun {m} c ↦ eq_of_heq ((hK _).trans ?_), fun {m} c ↦ eq_of_heq ((hK _).trans ?_),
    fun c ↦ ?_⟩
  · exact NerveSection.app_congr_heq D.toSection
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ m) c)
  · exact (NerveSection.app_congr_heq D.toSection
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ m) c)).trans (ha _).symm
  · let x : (CategoryTheory.nerve (GridDiscs n) ⊗ (Δ[1] : SSet.{0})).obj (op ⦋1⦌) :=
      ((CategoryTheory.nerve (GridDiscs n)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c,
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hH (op ⦋1⦌)) x
    refine SSet.isEquivalenceEdge_of_heq
      (congrArg (fun p : ComposableArrows SegalGamma 1 ↦ S.diagram.obj p.right) hx) (hK x).symm
      (D.inert _ (isInert_hom_of_eq_degenerate
        (y := ((GridDiscs.toLittleDiscs n).ofNerve ≫ LittleDiscs.toGamma n).app (op ⦋0⦌) c)
        (hx.trans ?_)))
    exact NatTrans.naturality_apply
      ((GridDiscs.toLittleDiscs n).ofNerve ≫ LittleDiscs.toGamma n) _ c

end

/-- **Restriction is pullback along an additivity map.** For every lift of the nerve of
`(Δ^op)^n` to little discs by products of configurations of intervals, each algebra over little
discs restricts exactly to the iterated algebras equivalent to its pullback along the lift, and
there is one. -/
theorem exists_pullback_restrictsTo_iff
    (s : CategoryTheory.nerve (MultiSimplex n)ᵒᵖ ⟶ (LittleDiscs.gridPart n : SSet.{0}))
    (hs : s ≫ LittleDiscs.gridPartBase n = 𝟙 _) (D : DiscAlgebra n S) :
    ∃ a : NerveSection (nerveMap (SegalGamma.ofSimplices n)) S.diagram,
      (∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve (MultiSimplex n)ᵒᵖ).obj m),
        a.app x ≍ D.toSection.app ((s ≫ LittleDiscs.gridPartDiscs n).app m x)) ∧
      (∃ A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1)), D.RestrictsTo A) ∧
      ∀ A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1)), D.RestrictsTo A ↔
        a.IsEquivalentTo fun {m} x ↦
          (S.diagram.map (SegalGamma.oneSmash _)).app m (A.1.app (m := m) x) := by
  let q := GridDiscs.toBase n
  obtain ⟨η, hη⟩ := SSet.exists_homotopy_of_rlp (LittleDiscs.rlp_gridPartBase (n := n))
    (f := GridDiscs.toGridPart n) (g := nerveMap q ≫ s) (SSet.Homotopy.constant (nerveMap q))
    GridDiscs.toGridPart_base
    (by rw [Category.assoc, hs, Category.comp_id])
  have hσ : (s ≫ LittleDiscs.gridPartDiscs n) ≫ LittleDiscs.toGamma n =
      nerveMap (SegalGamma.ofSimplices n) :=
    (LittleDiscs.comp_gridPart_toGamma s hs).trans (Category.id_comp _)
  have hF := S.isQuasicategory
  obtain ⟨a, ha⟩ := NerveSection.exists_section_of_eq hσ
    (D.toSection.pullback (s ≫ LittleDiscs.gridPartDiscs n))
  obtain ⟨B, hB⟩ := exists_labelledSection_eq D _ hσ ha
  have hres : D.RestrictsTo B := by
    subst hB
    exact isEquivalentTo_of_homotopy D _ ha
      (H := η.h ≫ LittleDiscs.gridPartDiscs n)
      ((LittleDiscs.comp_gridPart_toGamma _ hη).trans
        ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
            GridDiscs.ofNerve_toGamma_toBase.symm)))
      (by rw [← Category.assoc, η.h₀, GridDiscs.toGridPart_discs])
      (by rw [← Category.assoc, η.h₁, Category.assoc])
  subst hB
  refine ⟨_, ha, ⟨B, hres⟩, fun A ↦ ⟨fun hA ↦ ?_,
    fun h ↦ hres.trans_isEquivalentTo (isEquivalentTo_of_labelledSection (t' := A.1) h)⟩⟩
  obtain ⟨K, k₀, k₁, hK⟩ := (hres.isEquivalentTo hA).push (S.oneLabel n)
  exact ⟨NerveSection.ofComp K, fun c ↦ k₀ c, fun c ↦ k₁ c, hK⟩

/-- **Every algebra over little discs restricts to an iterated algebra.** -/
theorem exists_restrictsTo (D : DiscAlgebra n S) :
    ∃ A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1)), D.RestrictsTo A := by
  obtain ⟨s, hs⟩ := SSet.exists_hom_of_rlp (LittleDiscs.rlp_gridPartBase (n := n)) (𝟙 _)
  obtain ⟨_, -, h, -⟩ := exists_pullback_restrictsTo_iff s hs D
  exact h

end DiscAlgebra

end Canon
