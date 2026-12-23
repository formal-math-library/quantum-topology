import Canon.Bridge.Proofs.InfinityCat.Rectification.LiftsOverNerve
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Comparison
import Canon.Lemmas.HigherCat.TrivialFibrationAdjoints
import Canon.Lemmas.InfinityCat.Operators.SectionOperations
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.AdjointArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyDiagrams
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.InvariantAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SectionAlgebras
import Canon.Lemmas.LanglandsSpectral.RK1.InitialObjectUnique

/-!
# Arrows between trivial algebras

A composite algebra whose diagram sends all edges to coCartesian ones is determined by its
underlying object.  So the arrows of this kind in a Morita category come from the delooping of the
symmetric monoidal infinity-category.

## Main results

* `InfinityCat.areNaturallyEquivalentOver_of_isCoCartesianEdge`
* `Supplements.PointedMorita.exists_section_isInvertibleEdge`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat ComparisonTheorems.TCPresentation

noncomputable section

namespace InfinityCat

/-- **Diagrams of coCartesian edges on a category with an initial object** are equivalent over the
base if they have the same value there. -/
theorem areNaturallyEquivalentOver_of_isCoCartesianEdge {C : Type u} [Category.{0} C]
    {S D : SSet.{u}} [SSet.Quasicategory S] {q : D ⟶ S} (hq : IsCoCartesianFibration q) {x₀ : C}
    (hx : IsInitial x₀) {F G : nerve C ⟶ D}
    (hF : ∀ e, IsCoCartesianEdge q (F.app (op ⦋1⦌) e))
    (hG : ∀ e, IsCoCartesianEdge q (G.app (op ⦋1⦌) e)) (h : G ≫ q = F ≫ q)
    (e : F.app (op ⦋0⦌) (nerveEquiv.symm x₀) = G.app (op ⦋0⦌) (nerveEquiv.symm x₀)) :
    AreNaturallyEquivalentOver q F G := by
  have hl : SSet.leftFibrations ((Straightening.leftPart q).ι ≫ q) :=
    FurtherTheory.InfinityCat.leftFibrations_of_isCoCartesianEdge
      (Straightening.isCoCartesianFibration_leftPart hq)
      (Straightening.isCoCartesianEdge_leftPart hq)
  have := hl.innerFibration
  have := hq.1
  have hr {H : nerve C ⟶ D} (hH : ∀ e, IsCoCartesianEdge q (H.app (op ⦋1⦌) e)) :
      SSet.Subcomplex.range H ≤ Straightening.leftPart q := by
    rintro d _ ⟨x, rfl⟩ f
    exact (NatTrans.naturality_apply H f.op x) ▸ hH _
  let F' := SSet.Subcomplex.lift F (hr hF)
  let G' := SSet.Subcomplex.lift G (hr hG)
  have hc : SSet.const (X := Δ[0]) (nerveEquiv.symm x₀) ≫ F' =
      SSet.const (nerveEquiv.symm x₀) ≫ G' :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const (Subtype.ext e)).trans
      (SSet.const_comp _ _).symm)
  have key := LanglandsSpectral.areNaturallyEquivalentOver_of_initial hl hx (F := F') (G := G') h
    (hc ▸ .refl _ _)
  exact CatTransfer.areNaturallyEquivalentOver_comp_right (r := q) (Straightening.leftPart q).ι rfl
    key

end InfinityCat

namespace Supplements.PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (P : PointedMorita q w 1)
  (h : IsPointing q w)

/-- The delooping of a symmetric monoidal infinity-category, as algebras. -/
def sectionsMap : SegalGamma.ofSimplex ⋙ gammaSections q ⟶
    (lastShape 1).op ⋙ h.isMonoidalFibration.compositeFamily le_rfl (1 : ℕ) where
  app k := toAlgebras h.isSymmetricMonoidal h.hasGoodRelativeTensorProducts k.unop
  naturality _ _ f := toAlgebras_naturality _ _ ((exists_predStable_deltaPower
    h.isSymmetricMonoidal le_rfl h.hasGoodRelativeTensorProducts).1 (1 : ℕ)) f.unop

/-- The delooping of a symmetric monoidal infinity-category, as arrows between trivial algebras. -/
def ofSections : SegalGamma.ofSimplex ⋙ gammaSections q ⟶ lastFamily (P.plain.obj (1 : ℕ)) :=
  sectionsMap h ≫ (P.familyIso h le_rfl).inv

/-- **Arrows all of whose edges are coCartesian** come from the delooping, up to equivalence. -/
theorem exists_section_isInvertibleEdge {x : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌}
    (hx : ∀ e, IsCoCartesianEdge q ((P.diagram h le_rfl x).app (op ⦋1⦌) e))
    (v : (underlying q : SSet.{u}) _⦋0⦌)
    (hv : (P.diagram h le_rfl x).app (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk (𝟙 _)))) = v.1) :
    ∃ σ : ((gammaSections q).obj ((1 : ℕ) : SegalGamma)) _⦋0⦌,
      (gammaSections.toUnderlying q).app _ σ = v ∧
        ∃ e : SSet.Edge (((P.ofSections h).app (op ⦋1⦌)).app _ σ) x, IsInvertibleEdge e := by
  have hq := h.isSymmetricMonoidal
  have hqc := hq.isCoCartesianFibration
  let p := deltaPower.proj q 1 (1 : ℕ)
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one hqc sq
  have hp : IsCoCartesianFibration (deltaPower.proj q 1 (1 : ℕ)) := he ▸
    (isDeltaMonoidal_comp_of_rlp hr
      (isDeltaMonoidal_of_isPullback_cut sq hq)).isCoCartesianFibration
  have hC : IsCoCartesianFibration (pullback.snd q (NDelta.cut.{u} 1)) :=
    (isDeltaMonoidal_of_isPullback_cut sq hq).isCoCartesianFibration
  obtain ⟨σ, hσ⟩ := HigherCat.TrivialFibration.exists_app_eq
    (FurtherTheory.rlp_gammaSectionsEval hqc ((1 : ℕ) : SegalGamma)) v
  refine ⟨σ, hσ, ?_⟩
  have : SSet.InnerFibration p := hp.1
  have : SSet.Quasicategory (NDelta.{u} 1) := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory (deltaPower q 1 (1 : ℕ) : SSet.{u}) :=
    SSet.quasicategory_of_innerFibration p
  have : SSet.InnerFibration (pullback.snd q (NDelta.cut.{u} 1)) := hC.1
  have : SSet.Quasicategory (pullback q (NDelta.cut.{u} 1)) :=
    SSet.quasicategory_of_innerFibration (pullback.snd q (NDelta.cut.{u} 1))
  let y := ((P.familyIso h le_rfl).hom.app (op ⦋1⦌)).app _ x
  let y' := (toAlgebras hq h.hasGoodRelativeTensorProducts ⦋1⦌).app _ σ
  let M := (homVertexEquiv _ _).symm y.1
  let M' := (homVertexEquiv _ _).symm y'.1
  have hM : M ≫ p = NDelta.overProj _ := (sectionsWith_vertex y).1
  have hM' : M' ≫ p = NDelta.overProj _ := (sectionsWith_vertex y').1
  have hc (a) : IsCoCartesianEdge p (M.app (op ⦋1⦌) a) :=
    (isCoCartesianEdge_powerValue_iff hqc _).1 (hx a)
  have hc' (a) : IsCoCartesianEdge p (M'.app (op ⦋1⦌) a) :=
    isCoCartesianEdge_toAlgebras hq h.hasGoodRelativeTensorProducts ⦋1⦌ σ a
  let t : (NDelta.over.{u} ((lastShape 1).obj ⦋1⦌)) _⦋0⦌ := nerveEquiv.symm (op (Over.mk (𝟙 _)))
  have hv' : (M' ≫ powerValue q 1).app (op ⦋0⦌) t = v.1 :=
    (value_toAlgebras hq h.hasGoodRelativeTensorProducts ⦋1⦌ σ t).trans
      ((congrArg (fun z => (InfinityCat.Operators.sectionFam q ((1 : ℕ) : SegalGamma)).app (op ⦋0⦌)
        (z, σ)) wordMap_app_id).trans ((InfinityCat.Operators.gammaSectionsEval_zero σ).symm.trans
          (congrArg Subtype.val hσ)))
  have ht : (M' ≫ e).app (op ⦋0⦌) t = (M ≫ e).app (op ⦋0⦌) t := by
    have hk : (SSet.const ((M' ≫ e).app (op ⦋0⦌) t) : Δ[0] ⟶ _) =
        SSet.const ((M ≫ e).app (op ⦋0⦌) t) := by
      refine pullback.hom_ext ?_ ?_
      · rw [SSet.const_comp, SSet.const_comp]
        refine congrArg SSet.const ?_
        have h₁ : (M' ≫ e ≫ pullback.fst q (NDelta.cut.{u} 1)).app (op ⦋0⦌) t =
            (M ≫ e ≫ pullback.fst q (NDelta.cut.{u} 1)).app (op ⦋0⦌) t := by
          rw [het]
          exact hv'.trans hv.symm
        exact h₁
      · rw [SSet.const_comp, SSet.const_comp]
        refine congrArg SSet.const ?_
        have h₂ : (M' ≫ e ≫ pullback.snd q (NDelta.cut.{u} 1)).app (op ⦋0⦌) t =
            (M ≫ e ≫ pullback.snd q (NDelta.cut.{u} 1)).app (op ⦋0⦌) t := by
          rw [he]
          exact congrArg (fun f => f.app (op ⦋0⦌) t) (hM'.trans hM.symm)
        exact h₂
    exact (SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv hk).trans (SSet.yonedaEquiv_const _))
  have hE {N : NDelta.over.{u} ((lastShape 1).obj ⦋1⦌) ⟶ (deltaPower q 1 (1 : ℕ) : SSet.{u})}
      (hN : ∀ a, IsCoCartesianEdge p (N.app (op ⦋1⦌) a)) (a) :
      IsCoCartesianEdge (pullback.snd q (NDelta.cut.{u} 1)) ((N ≫ e).app (op ⦋1⦌) a) :=
    (isCoCartesianEdge_comp_iff_of_rlp hr _ _).1 (he.symm ▸ hN a)
  have key : AreNaturallyEquivalentOver (deltaPower.proj q 1 (1 : ℕ)) M' M :=
    he ▸ AreNaturallyEquivalentOver.of_comp_rlp hr
    (areNaturallyEquivalentOver_of_isCoCartesianEdge hC
      (initialOpOfTerminal Over.mkIdTerminal) (hE hc') (hE hc)
      ((Category.assoc M e _).trans ((congrArg (M ≫ ·) he).trans ((hM.trans hM'.symm).trans
        ((congrArg (M' ≫ ·) he.symm).trans (Category.assoc M' e _).symm)))) ht)
  have : SSet.Quasicategory (predAlg p (DeltaAlg.IsComposite p) fun _ : Fin 1 => ⦋1⦌ : SSet.{u}) :=
    quasicategory_sectionsWith (π := p) _
  obtain ⟨i⟩ := (HigherCat.nonempty_iso_sectionsWith_iff y' y).2 key
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq i.hom
  have hi : IsInvertibleEdge a := (isInvertibleEdge_iff_isIso_class a).2 (ha ▸ i.isIso_hom)
  let g := (P.familyIso h le_rfl).inv.app (op ⦋1⦌)
  have hg : g.app _ y = x :=
    ConcreteCategory.congr_hom (congr_app (((P.familyIso h le_rfl).app (op ⦋1⦌)).hom_inv_id) _) x
  exact hg ▸ ⟨a.map g, hi.map g⟩

end Supplements.PointedMorita

end
