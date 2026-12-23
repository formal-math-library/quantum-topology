import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.ModuleCategory.ConstantFamily
import Canon.Lemmas.InfinityCat.ModuleCategory.FoldColimits
import Canon.Lemmas.InfinityCat.ModuleCategory.Values
import Canon.Lemmas.InfinityCat.PrLTensor.AlgebraSegal

/-!
# Algebras among presentable infinity-categories and colimits

A commutative algebra among presentable infinity-categories is a presentably symmetric monoidal
infinity-category, and the functor of a map of such algebras preserves small colimits.

## Main results

* `Supplements.AlgebrasUnder.isPresentablySymmetricMonoidal`
* `Supplements.AlgebrasUnder.preservesSmallColimits_fibreMap`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.coCartesianArrowsOver FurtherTheory
open FurtherTheory.PrLAlgebra (keep_eq_some_iff)

noncomputable section

namespace Supplements.AlgebrasUnder

/-! ### Algebras -/

/-- The fibres of a classified fibration are the values of the diagram, and its transports are the
functors of the edges. -/
theorem exists_values {K X : SSet.{u}} [Quasicategory K]
    {F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : X ⟶ K} {c : catElements F ⟶ X}
    (h : IsClassifyingEquivalence F q c) :
    ∃ b : ∀ k, (CatInfty.obj (F.app _ ⟨k⟩)).obj ⟶ fibre q k, (∀ k, IsEquivalence (b k)) ∧
      ∀ {s t} (e : Edge s t) G, IsAssociatedFunctor q e G → AreNaturallyEquivalent
        ((CatInfty.functor ((Ulift.edgeUp e).map F)).hom ≫ b t) (b s ≫ G) := by
  have hF (i : Fin 2) {d : SimplexCategoryᵒᵖ} (z : K.obj d) :
      (SSet.uliftFunctor.{u + 1, u}.map (fst K Δ[1]) ≫ F).app d
        ⟨(cylinderArrows K ≫ arrowEnd _ i).app d z⟩ = F.app d ⟨z⟩ :=
    congrArg (fun φ : K ⟶ K => F.app d ⟨φ.app d z⟩)
      ((congrArg (· ≫ fst K (Δ[1] : SSet.{u})) (cylinderArrows_arrowEnd K i)).trans (lift_fst _ _))
  obtain ⟨-, b, -, hb, -, -, h'⟩ :=
    (isAssociatedMap_id_of_isClassifyingEquivalence h).exists_named_values h.1
      ((Category.id_comp q).symm ▸ h.1) (hF 0) (hF 1)
  exact ⟨b, hb, fun e G hG => h' e ((Ulift.edgeUp e).map F) G (hF 1 e.edge) hG⟩

/-- **A commutative algebra among presentable infinity-categories is presentably symmetric
monoidal.** -/
theorem isPresentablySymmetricMonoidal {O : NFin.{u + 1} ⟶ PrLTensor.{w, u}}
    (hO : IsOperadMap (𝟙 _) PrLTensor.proj O) (A : SymmetricMonoidalInfinityCategory.{u})
    {c : catElements (PrLTensor.diagram O) ⟶ A.total}
    (h : IsClassifyingEquivalence (PrLTensor.diagram O) A.proj c) :
    A.IsPresentablySymmetricMonoidal.{w} := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨b, hb, hbt⟩ := exists_values h
  have hp {d : SimplexCategoryᵒᵖ} (x : NFin.{u + 1}.obj d) :
      PrLTensor.proj.{w, u}.app _ (O.app _ x) = x :=
    ConcreteCategory.congr_hom (congr_app hO.1 _) x
  have hn (n : ℕ) : NFin.ofULift.app (op ⦋0⦌) ⟨NFin.pt.{u} n⟩ = NFin.pt n :=
    ComposableArrows.ext₀ rfl
  have hup {n m : ℕ} (α : FinPtd.of.{u} n ⟶ FinPtd.of m) :
      NFin.ofULift.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ α⟩ =
        ComposableArrows.mk₁ (show FinPtd.of.{u + 1} n ⟶ FinPtd.of m from α) :=
    ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  -- the edges of the algebra over those of the pointed finite sets
  let up {s t : NFin.{u} _⦋0⦌} (e : Edge s t) : Edge (O.app _ (NFin.ofULift.app _ ⟨s⟩))
      (O.app _ (NFin.ofULift.app _ ⟨t⟩)) :=
    ((Ulift.edgeUp e).map NFin.ofULift).map O
  have hρ (n : ℕ) (i : Fin n) : PrLTensor.proj.{w, u}.app _ (up (NFin.rho.{u} n i)).edge =
      (NFin.rho.{u + 1} n i).edge := (hp _).trans (hup _)
  have hc (n : ℕ) (i : Fin n) :
      IsCoCartesianEdge PrLTensor.proj.{w, u} (up (NFin.rho.{u} n i)).edge :=
    (congrArg (fun x => IsCoCartesianEdge PrLTensor.proj.{w, u} (O.app _ x)) (hup _)).mpr
      (hO.2 (NFin.rho.{u + 1} n i).edge ⟨(fun j => ⟨i, (keep_eq_some_iff i i j).2 rfl,
        fun l hl => (keep_eq_some_iff i l j).1 hl⟩ : FinPtd.IsInert (FinPtd.rho.{u + 1} n i)),
          isCoCartesianEdge_id _⟩).2
  have hb₁ := hb (NFin.pt 1)
  obtain ⟨_, hP⟩ := PrLTensor.isPresentable_of_rho ((hp _).trans (hn 1)) (up (NFin.rho.{u} 1 0))
    (hc 1 0) (hρ 1 0)
  obtain ⟨_, _, β, hβ, hβ'⟩ := id hb₁
  have hβe : IsEquivalence β := ⟨‹_›, ‹_›, _, hβ'.symm, hβ.symm⟩
  refine ⟨⟨inferInstance, hb₁.isPresentable_iff.1 hP⟩, fun T ⟨F, G, hF, hG, hT⟩ => ?_⟩
  have hm := PrLTensor.preservesColimitsInEachVariable_of_fold ((hp _).trans (hn 2)) (hc 2 0)
    (hc 2 1) (hρ 2 0) (hρ 2 1) ((hp (NFin.ofULift.app _ ⟨(NFin.fold.{u} 2).edge⟩)).trans (hup _))
    (f := up (NFin.fold.{u} 2)) (m := (b (NFin.pt 1) ⊗ₘ b (NFin.pt 1)) ≫ T ≫ β) (by
      have e₁ := ((hbt _ _ (hG 0)).prod_lift (hbt _ _ (hG 1))).comp_right (T ≫ β)
      have e₂ := (hT.comp_left (b (NFin.pt 2))).comp_right β
      have e₃ := (hbt _ _ hF).comp_right β
      have e₄ := hβ.comp_left (CatInfty.functor ((up (NFin.fold.{u} 2)).map opValue)).hom
      rw [← comp_lift, Category.assoc] at e₁
      simp only [Category.assoc] at e₂ e₃ e₄
      exact (congrArg (AreNaturallyEquivalent · _) (lift_map_assoc _ _ _ _ _)).mpr
        (e₁.trans (e₂.symm.trans (e₃.symm.trans e₄.symm))))
  refine ModuleAlong.preservesColimitsInEachVariable_of_comp hβe hβe.preservesSmallColimits
    hβe.preservesSmallColimits hm ?_
  have e := ((hβ'.comp_left (fst _ _)).prod_lift (hβ'.comp_left (snd _ _))).comp_right (T ≫ β)
  rw [Category.comp_id, Category.comp_id] at e
  exact e.symm

/-! ### Maps of algebras -/

/-- The functor of an edge over the identity of `{*, 1}` preserves small colimits. -/
theorem preservesSmallColimits_functor {x y : PrLTensor.{w, u} _⦋0⦌} (e : Edge x y)
    (he : PrLTensor.proj.{w, u}.app _ e.edge = (NFin.fold.{u + 1} 1).edge) :
    SSet.PreservesSmallColimits.{w} (CatInfty.functor (e.map opValue)).hom := by
  obtain ⟨C, rfl⟩ := PrLTensor.exists_eq_object (x := x) (n := 1) (by
    rw [← e.src_eq, SSet.δ_naturality_apply, he]
    exact (NFin.fold 1).src_eq)
  let s : ∀ l, l ≠ (0 : Fin 1) → (C l).carrier _⦋0⦌ := fun l h => absurd (Subsingleton.elim l 0) h
  have h₀ : piSSetProj (X := fun l => (C l).carrier) 0 ≫ piSSetInsert 0 s = 𝟙 _ :=
    piSSet_hom_ext fun k => by
      obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [Category.assoc, piSSetInsert_proj_self, Category.comp_id, Category.id_comp]
  have : IsIso (piSSetProj (X := fun l => (C l).carrier) (0 : Fin 1)) :=
    ⟨piSSetInsert 0 s, h₀, piSSetInsert_proj_self _ _⟩
  exact (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₀).trans (Category.id_comp _)))).mp
      (PresentableObj.preservesSmallColimits_comp (isEquivalence_of_isIso
        (piSSetProj (X := fun l => (C l).carrier) 0)).preservesSmallColimits
          (PrLTensor.preservesColimitsSeparately_functor C e he 0 s))

variable (G : NFin.{u + 1} ⊗ Δ[1] ⟶ PrLTensor.{w, u})

/-- The diagram of a map of algebras among presentable infinity-categories. -/
abbrev mapDiagram :
    SSet.uliftFunctor.{u + 1, u}.obj ((NFin.{u} : SSet.{u}) ⊗ Δ[1]) ⟶ CatInfty.{u} :=
  (LeftStraighten.Family.uliftTensorIso NFin.{u} ⦋1⦌).inv ≫ NFin.ofULift ▷ Δ[1] ≫ G ≫
    PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The diagram at an end. -/
theorem mapDiagram_arrowEnd (i : Fin 2) {d : SimplexCategoryᵒᵖ} (z : NFin.{u}.obj d) :
    (mapDiagram G).app d ⟨(cylinderArrows NFin.{u} ≫ arrowEnd _ i).app d z⟩ =
      opValue.app d (((cylinderArrows NFin.{u + 1} ≫ arrowEnd _ i) ≫ G).app d
        (NFin.ofULift.app d ⟨z⟩)) :=
  (congrArg (fun h : NFin.{u} ⟶ _ => (mapDiagram G).app d ⟨h.app d z⟩)
    (cylinderArrows_arrowEnd _ i)).trans (congrArg (fun h : NFin.{u + 1} ⟶ _ => opValue.app d
      (G.app d (h.app d (NFin.ofULift.app d ⟨z⟩)))) (cylinderArrows_arrowEnd _ i)).symm

variable {G} {D C : SSet.{u}} {q : C ⟶ NFin.{u}} {f : D ⟶ C}

/-- **The functor of a map of algebras preserves small colimits.** -/
theorem preservesSmallColimits_fibreMap (hG : G ≫ PrLTensor.proj = fst _ _)
    (h : IsAssociatedMap (catElements.proj (mapDiagram G)) q f) :
    SSet.PreservesSmallColimits.{w} (fibreMap (p := f ≫ q) (q := q) f rfl (NFin.pt.{u} 1)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hP := isCoCartesianFibration_catElementsProj (mapDiagram G)
  obtain ⟨a, b, ha, hb, h', -, -⟩ := h.exists_named_values (h.isCoCartesianFibration hP)
    (h.isCoCartesianFibration_comp hP) (mapDiagram_arrowEnd G 0) (mapDiagram_arrowEnd G 1)
  let z : NFin.{u + 1} _⦋0⦌ := NFin.ofULift.app _ ⟨NFin.pt.{u} 1⟩
  let e := (edgeAt (cylinderArrows NFin.{u + 1}) z).map G
  have hz := ihomEdge_app (cylinderArrows NFin.{u + 1}) z
  have hz' := ihomEdge_app (cylinderArrows NFin.{u}) (NFin.pt 1)
  rw [MonoidalClosed.uncurry_curry] at hz hz'
  have he := h' (NFin.pt 1) (e.map opValue) ((congrArg (fun y => (mapDiagram G).app _ ⟨y⟩)
    hz').trans (congrArg (fun y => opValue.app _ (G.app _ y)) hz).symm)
  have hp : PrLTensor.proj.{w, u}.app _ e.edge = (NFin.fold.{u + 1} 1).edge := by
    refine (ConcreteCategory.congr_hom (congr_app hG (op ⦋1⦌)) _).trans
      ((congrArg (fun y => (fst NFin.{u + 1} (Δ[1] : SSet.{u + 1})).app _ y) hz).trans ?_)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, braiding_hom_fst, lift_snd]
    exact ComposableArrows.ext₁ rfl rfl (funext fun i => congrArg some (Subsingleton.elim _ _))
  obtain ⟨_, _, α, hα, hα'⟩ := id (ha (NFin.pt 1))
  have hαe : IsEquivalence α := ⟨‹_›, ‹_›, _, hα'.symm, hα.symm⟩
  obtain ⟨_, _, -⟩ := id (hb (NFin.pt 1))
  have e' := hα'.comp_right (fibreMap (p := f ≫ q) (q := q) f rfl (NFin.pt.{u} 1))
  rw [Category.id_comp, Category.assoc] at e'
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e').1
    (PresentableObj.preservesSmallColimits_comp hαe.preservesSmallColimits
      ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent he).2
        (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_functor e hp)
          (hb (NFin.pt 1)).preservesSmallColimits)))

end Supplements.AlgebrasUnder
