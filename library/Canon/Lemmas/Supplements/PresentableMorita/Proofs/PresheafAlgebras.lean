import Canon.Lemmas.HigherCat.HomotopyLan
import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.AlgebraFamilies
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.MapsOver
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.Models
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.AlgebraFamilies
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ChainObjects
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FacesOfChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.MonoidDiagrams
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.OppositeCategories
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Pointing
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PointsMap
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafObjects
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.StrictFamilies
import Canon.Lemmas.Supplements.PresentableMorita.StrictOpposites

/-!
# Presheaves on the rigid braided categories

The opposites of the rigid braided categories are a family of algebras with two compatible
multiplications among small infinity-categories. So the presheaves on them are a family of algebras
among presentable ones, and the categories are full subcategories of the points of these.

## Main results

* `Supplements.exists_presheafObjects_algebras`
* `Supplements.nonempty_presheafObjects`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat HigherFusion
open CobordismProgram (AreWeaklyEquivalent)
open CobordismGeneral.FirstVertex (firstObject)

noncomputable section

namespace Supplements

/-- A natural map from a functor on pairs to a functor in two variables. -/
def homOfUncurry {C D E : Type*} [Category* C] [Category* D] [Category* E] {M : C × D ⥤ E}
    {H : C ⥤ D ⥤ E} (m : M ⟶ Functor.uncurry.obj H) : Functor.curry.obj M ⟶ H where
  app x :=
    { app := fun K => m.app (x, K)
      naturality := fun _ _ _ => by simp }
  naturality _ _ _ := by
    ext
    simp

section Families

variable {C : SymmetricMonoidalInfinityCategory.{u}} {n : ℕ} {X : SSet.{u}}
  (f : X ⟶ (InfinityCat.core (algebraSections C n : SSet.{u}) : SSet.{u}))

/-- A family of algebras, in terms of the algebras. -/
theorem whiskerRight_comp_algebraFamily : f ▷ _ ≫ algebraFamily C n =
    (β_ _ _).hom ≫ MonoidalClosed.uncurry
      (f ≫ (InfinityCat.core _).ι ≫ (algebraSections C n).ι) := by
  rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left]

/-- The member of a family of algebras. -/
theorem const_comp_algebraFamily (c : X _⦋0⦌) :
    lift (SSet.const c) (𝟙 _) ≫ f ▷ _ ≫ algebraFamily C n =
      (homVertexEquiv _ _).symm (f.app _ c).1.1 := by
  rw [whiskerRight_comp_algebraFamily]
  exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry
    (f ≫ (InfinityCat.core _).ι ≫ (algebraSections C n).ι) c).symm

/-- A family of algebras lies over the cut functor. -/
theorem algebraFamily_proj :
    (f ▷ _ ≫ algebraFamily C n) ≫ C.proj = snd _ _ ≫ NDelta.cut n := by
  obtain ⟨B, h₁, h₂, -⟩ := exists_family_cut C (f ≫ (InfinityCat.core _).ι)
  rw [whiskerRight_comp_algebraFamily, ← Category.assoc f, ← h₁, Category.assoc, Category.assoc,
    Limits.pullback.condition, reassoc_of% h₂]
  rfl

/-- The members of a family of algebras at `(1, 1)` consist of one object. -/
theorem algebraFamily_proj_app {C : SymmetricMonoidalInfinityCategory.{u}}
    (f : X ⟶ (InfinityCat.core (algebraSections C 2 : SSet.{u}) : SSet.{u})) (c : X _⦋0⦌) :
    C.proj.app _ ((f ▷ _ ≫ algebraFamily C 2).app _ (c, NDelta.pt ![⦋1⦌, ⦋1⦌])) = NFin.pt 1 := by
  have h := congrArg (fun g : X ⊗ NDelta.{u} 2 ⟶ NFin.{u} =>
    g.app (op ⦋0⦌) (c, NDelta.pt ![⦋1⦌, ⦋1⦌])) (algebraFamily_proj f)
  refine h.trans ((NDelta.cut_pt ![⦋1⦌, ⦋1⦌]).trans (congrArg NFin.pt ?_))
  exact Fin.prod_univ_two _

end Families

section Members

variable {A : Type 1} [Category.{0} A] {V W₀ W : SSet.{1}} [SSet.Quasicategory V]
  [SSet.Quasicategory (nerve A ⊗ NDelta.{1} 2 : SSet.{1})] {G : nerve A ⊗ NDelta.{1} 2 ⟶ V}
  {w₀ : W₀ ⟶ nerve A ⊗ NDelta.{1} 2} {w : W ⟶ V} (h₀ : IsCoCartesianFibration w₀)
  (hw : IsCoCartesianFibration w) {θ : W₀ ⟶ W} (hθ : θ ≫ w = w₀ ≫ G)

include h₀ hw hθ

/-- If a map is a free cocompletion of opposites on a fibre, then so is the inclusion of the full
subcategory on the values of the lifts to chains with one member. -/
theorem isFreeCocompletion_memberPoint (c : (nerve A) _⦋0⦌)
    (hf : InfinityCat.IsFullyFaithful (fibreMapOver G θ hθ
      (c, NDelta.pt ![⦋1⦌, ⦋1⦌])))
    (hj : IsFreeCocompletion.{0} (SSet.opFunctor.map (fibreMapOver G θ hθ
      (c, NDelta.pt ![⦋1⦌, ⦋1⦌]))))
    {β : ((chainLifts (𝟙 _) w₀).obj ⟨op ⦋0⦌, c⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]) ⟶
      ((chainLifts G w).obj ⟨op ⦋0⦌, c⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])}
    (hβ : ∀ i z, chainValue G w _ _ i (β.app _ z) = θ.app _ (chainValue (𝟙 _) w₀ _ _ i z))
    {N : SSet.{1}} (b : N ⟶
      ((chainLifts G w).obj ⟨op ⦋0⦌, c⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]))
    (hb : Set.range (SSet.mapπ₀ b) = Set.range (SSet.mapπ₀ β)) (v : V _⦋0⦌)
    (hv : v = G.app _ (c, NDelta.pt ![⦋1⦌, ⦋1⦌])) :
    IsFreeCocompletion.{0} (SSet.opFunctor.map (InfinityCat.fullSubcomplex (fibre w v : SSet.{1})
      {p | ∃ z : N _⦋0⦌, memberPoint G w c (b.app _ z) = p.1}).ι) := by
  have := h₀.1
  have := hw.1
  let x : (nerve A).Elements := ⟨op ⦋0⦌, c⟩
  let K : Fin 3 → SimplexCategory := ![⦋1⦌, ⦋1⦌, ⦋0⦌]
  let i : (SSet.stdSimplex.{1}.obj (K 2)) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hs : startValue (𝟙 _) x (op K) = (c, NDelta.pt ![⦋1⦌, ⦋1⦌]) :=
    Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ (congrArg op (congrArg _
      (funext fun i : Fin 2 => by fin_cases i <;> rfl))))
  rw [← hs] at hf hj hv
  obtain rfl : v = startValue G x (op K) := hv
  have hz (z) : (fibreMapOver G θ hθ (startValue (𝟙 _) x (op K))).app _
      (chainObject (𝟙 _) h₀ x K i z) = chainObject G hw x K i (β.app _ z) :=
    Subtype.ext ((congrArg (θ.app _) (chainObject_val _ h₀ x K i z)).trans
      ((hβ i z).symm.trans (chainObject_val G hw x K i _).symm))
  refine hj.op_fullSubcomplex_ι hf (fun p hp => ?_) fun d => ?_
  · obtain ⟨z, hp⟩ := hp
    obtain rfl : chainObject G hw x K i (b.app _ z) = p :=
      Subtype.ext ((chainObject_val G hw x K i _).trans hp)
    obtain ⟨y, hy⟩ := hb.le ⟨SSet.π₀.mk z, rfl⟩
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    exact ⟨chainObject (𝟙 _) h₀ x K i y, hz y ▸ nonempty_iso_chainObject G hw x K i hy⟩
  · obtain ⟨y, ⟨hy⟩⟩ := exists_chainObject (𝟙 _) h₀ x K i d
    obtain ⟨z, hz'⟩ := hb.ge ⟨SSet.π₀.mk y, rfl⟩
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
    obtain ⟨e₁⟩ := nonempty_iso_hoObj_app (fibreMapOver G θ hθ _) ⟨hy.symm⟩
    obtain ⟨e₂⟩ := nonempty_iso_chainObject G hw x K i hz'.symm
    exact ⟨chainObject G hw x K i (b.app _ z), ⟨z, (chainObject_val G hw x K i _).symm⟩,
      ⟨e₁ ≪≫ eqToIso (congrArg SSet.hoObj (hz y)) ≪≫ e₂⟩⟩

end Members

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}} {P : PresentableMorita S T}

/-- The algebras of presheaves on a family of algebras of infinity-categories whose opposites are
the rigid braided categories. -/
theorem exists_presheafObjects_of_family (hT : IsOpposite T) (F : PresheafFunctor S.proj S.toPrL)
    (f₀ : nerve RigidBraided ⟶ (InfinityCat.core
      (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) : SSet.{1}))
    {φ : SSet.uliftFunctor.{2, 1}.obj (nerve RigidBraided ⊗ NDelta.{1} 2) ⟶ CatInfty.{1}}
    (hφ : AreNaturallyEquivalent φ (SSet.uliftFunctor.{2, 1}.map (f₀ ▷ _ ≫ algebraFamily _ 2) ≫
      CatInftyTimes.raise ≫ CatInftyTimes.product ≫ T))
    (e : AreWeaklyEquivalent (Functor.uncurry.obj (firstObject RigidBraided ⋙ liftedDiagram))
      (Functor.uncurry.obj (chainLifts (𝟙 _) (catElements.proj φ))))
    {r : nerve RigidBraided ⟶ P.pointedFold.core}
    (hr : AreNaturallyEquivalent (r ▷ _ ≫ P.values)
      ((f₀ ▷ _ ≫ algebraFamily _ 2) ≫ F.functor)) :
    ∃ X : PresheafObjects P, X.r = r := by
  have : SSet.Quasicategory CatInfty.{1} := Straightening.quasicategory_catInfty
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{1} := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory S.V := SSet.quasicategory_of_innerFibration S.proj
  have : SSet.Quasicategory (NDelta.{1} 2) := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory (nerve RigidBraided ⊗ NDelta.{1} 2 : SSet.{1}) :=
    quasicategory_tensorObj _ _
  let G := r ▷ _ ≫ P.values
  obtain ⟨θ, hθ, hc, hf, hj⟩ := exists_pointsMap F hT hφ (G := G) hr
  have h₀ : IsCoCartesianFibration (catElements.proj φ) := isCoCartesianFibration_catElementsProj φ
  have hw : IsCoCartesianFibration (S.pointsProj T) := isCoCartesianFibration_catElementsProj _
  obtain ⟨β, hβ, hβv, hβr⟩ := exists_map_chainLifts h₀ hw hθ hc fun k f hk => by
    obtain rfl : f = fibreMapOver G θ hθ k := (cancel_mono (fibre _ _).ι).1 hk
    exact hf k
  obtain ⟨M, m, b, hm, hb, hR⟩ := exists_span_isComponentEquivalence e
    (β := Functor.uncurry.map β) fun d => hβ d.1 d.2
  have hR' x K : Set.range (SSet.mapπ₀ (b.app (x, K))) =
      Set.range (SSet.mapπ₀ ((β.app x).app K)) := hR (x, K)
  refine ⟨{ r := r, M := Functor.curry.obj M, a := homOfUncurry m, b := homOfUncurry b,
            isWeakEquivalence_a := fun x K => hm (x, K)
            isComponentEquivalence_b := fun x K => hb (x, K)
            isFull_b := fun x K z hz => ?_
            isFreeCocompletion := fun C v hv => ?_ }, rfl⟩
  · refine (hR' x _).ge (mk_mem_range_of_faces hθ hc (fun c => ?_) (fun c => ?_) hβr x K z
      fun f => (hR' x _).le (hz f))
    · have h := isMonoidDiagram_raise hT.isEquivalence (f₀.app _ c).1
      rw [← const_comp_algebraFamily, Functor.map_comp, Category.assoc] at h
      exact h.of_areNaturallyEquivalent ((hφ.symm.comp_left (SSet.uliftFunctor.{2, 1}.map
        (lift (SSet.const c) (𝟙 _)))).comp_left (NDelta.uliftIso 2).inv)
    · obtain ⟨g, -, hg⟩ := P.exists_core_algebras (S.isPointing hT) one_le_two
      have h := S.isMonoidDiagram_categories hT.isEquivalence ((r ≫ g).app _ c).1
      rw [← const_comp_algebraFamily, comp_whiskerRight, Category.assoc, hg] at h
      exact h
  · let x : (nerve RigidBraided).Elements := ⟨op ⦋0⦌, C.vertex⟩
    have hv' := hβv x ![⦋1⦌, ⦋1⦌, ⦋0⦌]
    have hx := hR' x (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])
    have hp := hj (C.vertex, NDelta.pt ![⦋1⦌, ⦋1⦌]) (algebraFamily_proj_app f₀ C.vertex)
    exact isFreeCocompletion_memberPoint h₀ hw hθ C.vertex (hf _) hp hv'
      (b.app (x, op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) hx v hv

/-- **The algebras of presheaves on the rigid braided categories**, with the categories as full
subcategories of their points: any family `r` that is naturally equivalent to them. -/
theorem exists_presheafObjects_eq (hT : IsOpposite T) (F : PresheafFunctor S.proj S.toPrL)
    {f₀ : nerve RigidBraided ⟶ (InfinityCat.core
      (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) : SSet.{1})}
    (hf₀ : AreNaturallyEquivalent (f₀ ▷ _ ≫ algebraFamily _ 2 ≫ CatInftyTimes.product)
      (smallCategories RigidBraided.oppositeCategories))
    {r : nerve RigidBraided ⟶ P.pointedFold.core}
    (hr : AreNaturallyEquivalent (r ▷ _ ≫ P.values) (f₀ ▷ _ ≫ algebraFamily _ 2 ≫ F.functor)) :
    ∃ X : PresheafObjects P, X.r = r := by
  rw [← Category.assoc] at hf₀ hr
  exact exists_presheafObjects_of_family hT F f₀ (areNaturallyEquivalent_strictCategories hT _ hf₀)
    ((RigidBraided.areWeaklyEquivalent_oppositeCategories.whiskerLeft
      ((firstObject RigidBraided).prod (𝟭 _))).trans _ _ _
        (areWeaklyEquivalent_chainLifts_strictCategories _)) hr

/-- Maps of algebras along a functor that keeps families and coCartesian edges. -/
theorem exists_algebraSections_map (F : PresheafFunctor S.proj S.toPrL) (n : ℕ) :
    ∃ Ψ : (algebraSections CatInftyTimes.symmetricMonoidal.{0} n : SSet.{1}) ⟶
        (algebraSections ⟨S.V, S.proj, S.isSymmetricMonoidal⟩ n : SSet.{1}),
      Ψ ≫ (algebraSections _ n).ι = (algebraSections _ n).ι ≫ (ihom _).map F.functor := by
  refine ⟨mapsOverMap (A := {a | ∀ e, NDelta.IsInertEdge e →
      IsCoCartesianEdge CatInftyTimes.proj (a.app (op ⦋1⦌) e)}) (A' := {a | ∀ e,
        NDelta.IsInertEdge e → IsCoCartesianEdge S.proj (a.app (op ⦋1⦌) e)}) (𝟙 _) F.functor
          (Category.id_comp _) F.functor_proj fun a ha e he => F.isCoCartesianEdge _ (ha e he),
    (mapsOverMap_ι ..).trans ?_⟩
  rw [ihomMap, MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp]
  rfl

variable (P) in
/-- **Presheaves on rigid braided categories form algebras, naturally**: those that a functor to
presheaves gives. -/
theorem exists_presheafObjects_algebras (hT : IsOpposite T) :
    ∃ (F : PresheafFunctor S.proj S.toPrL) (f₀ : nerve RigidBraided ⟶ (InfinityCat.core
        (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) : SSet.{1}))
      (Ψ : (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) ⟶
        (algebraSections ⟨S.V, S.proj, S.isSymmetricMonoidal⟩ 2 : SSet.{1}))
      (g : P.pointedFold.core ⟶ (InfinityCat.core
        (algebraSections ⟨S.V, S.proj, S.isSymmetricMonoidal⟩ 2 : SSet.{1}) : SSet.{1}))
      (X : PresheafObjects P),
      AreNaturallyEquivalent (f₀ ▷ _ ≫ algebraFamily _ 2 ≫ CatInftyTimes.product)
        (smallCategories RigidBraided.oppositeCategories) ∧
      Ψ ≫ (algebraSections _ 2).ι = (algebraSections _ 2).ι ≫ (ihom _).map F.functor ∧
      InfinityCat.IsEquivalence g ∧ g ▷ _ ≫ algebraFamily _ 2 = P.values ∧
      AreNaturallyEquivalent (X.r ≫ g) (f₀ ≫ coreMap Ψ) := by
  have : SSet.Quasicategory CatInfty.{0} := Straightening.quasicategory_catInfty
  have : SSet.Quasicategory NFin.{1} := inferInstanceAs (SSet.Quasicategory (nerve _))
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory S.V := SSet.quasicategory_of_innerFibration S.proj
  obtain ⟨F⟩ := nonempty_presheafFunctor S.isSymmetricMonoidal.isCoCartesianFibration
    S.isEquivalence S.comp_proj
  obtain ⟨f₀, hf₀⟩ := exists_core_algebraFamily
    (C := CatInftyTimes.symmetricMonoidal.{0}) CatInftyTimes.isCartesianStructure_product
    (smallCategories RigidBraided.oppositeCategories)
    (fun C => by
      obtain ⟨C, rfl⟩ := nerveEquiv.symm.surjective C
      exact C.isMonoidDiagram_oppositeCategories)
    (isInvertibleEdge_smallCategories _ RigidBraided.isEquivalence_oppositeCategories_map)
  obtain ⟨Ψ, hΨ⟩ := exists_algebraSections_map F 2
  obtain ⟨g, hg, hgP⟩ := P.exists_core_algebras (S.isPointing hT) one_le_two
  obtain ⟨g', -, hg'⟩ := hg.2.2
  let r := (f₀ ≫ coreMap Ψ) ≫ g'
  have hr : AreNaturallyEquivalent (r ≫ g) (f₀ ≫ coreMap Ψ) := by
    have h := hg'.comp_left (f₀ ≫ coreMap Ψ)
    rwa [← Category.assoc, Category.comp_id] at h
  have e₁ : r ▷ _ ≫ P.values = (β_ _ _).hom ≫ MonoidalClosed.uncurry
      ((r ≫ g) ≫ (InfinityCat.core _).ι ≫ (algebraSections _ 2).ι) := by
    rw [← hgP, ← comp_whiskerRight_assoc, whiskerRight_comp_algebraFamily]
  have e₂ : f₀ ▷ _ ≫ algebraFamily _ 2 ≫ F.functor = (β_ _ _).hom ≫ MonoidalClosed.uncurry
      ((f₀ ≫ coreMap Ψ) ≫ (InfinityCat.core _).ι ≫ (algebraSections _ 2).ι) := by
    have h : (f₀ ≫ coreMap Ψ) ≫ (InfinityCat.core _).ι ≫ (algebraSections _ 2).ι =
        (f₀ ≫ (InfinityCat.core _).ι ≫ (algebraSections _ 2).ι) ≫ (ihom _).map F.functor := by
      simp only [Category.assoc]
      exact congrArg (fun t => f₀ ≫ (InfinityCat.core _).ι ≫ t) hΨ
    rw [h, MonoidalClosed.uncurry_natural_right, ← Category.assoc, whiskerRight_comp_algebraFamily,
      Category.assoc]
  obtain ⟨X, hX⟩ := exists_presheafObjects_eq (P := P) hT F hf₀ (r := r) (by
    rw [e₁, e₂]
    exact (hr.comp_right ((InfinityCat.core _).ι ≫ (algebraSections _ 2).ι)).uncurry.comp_left _)
  exact ⟨F, f₀, Ψ, g, X, hf₀, hΨ, hg, hgP, hX ▸ hr⟩

variable (P) in
/-- **Presheaves on rigid braided categories form algebras, naturally.** -/
theorem nonempty_presheafObjects (hT : IsOpposite T) : Nonempty (PresheafObjects P) := by
  obtain ⟨-, -, -, -, X, -⟩ := exists_presheafObjects_algebras P hT
  exact ⟨X⟩

end Supplements

end
