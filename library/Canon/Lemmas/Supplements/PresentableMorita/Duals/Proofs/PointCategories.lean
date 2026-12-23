import Canon.Lemmas.FurtherTheory.PrLAlgebra.Segal
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.TensorColimits

/-!
# The points of a presentable infinity-category

The points of a presentable infinity-category are its objects, with the opposite arrows.  So they
form a presentable infinity-category, up to the direction of the arrows, and functors that preserve
small colimits do so on points.

## Main results

* `Supplements.PrLModel.isPresentable_points`
* `Supplements.PrLModel.preservesSmallColimits_points`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace Supplements

/-- The identity of one member, as an edge. -/
theorem mk₁_id_one : (ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} 1)) : NFin.{u} _⦋1⦌) =
    NFin.{u}.σ 0 (NFin.pt 1) :=
  ComposableArrows.ext₁ rfl rfl rfl

/-- The only projection from one member is the identity. -/
theorem rho_one_edge : (NFin.rho.{u} 1 0).edge = NFin.{u}.σ 0 (NFin.pt 1) :=
  (congrArg ComposableArrows.mk₁ (funext fun j : Fin 1 => (if_pos (Subsingleton.elim j 0)).trans
    (congrArg some (Subsingleton.elim (α := Fin 1) 0 j)))).trans mk₁_id_one

/-- The only operation on one member is the identity. -/
theorem fold_one_edge : (NFin.fold.{u} 1).edge = NFin.{u}.σ 0 (NFin.pt 1) :=
  (congrArg ComposableArrows.mk₁ (funext fun j : Fin 1 =>
    congrArg some (Subsingleton.elim (α := Fin 1) 0 j))).trans mk₁_id_one

/-- Functors to a product are naturally equivalent if their components are. -/
theorem areNaturallyEquivalent_of_pi {ι : Type} {X : ι → SSet.{u}} {A : SSet.{u}}
    {f g : A ⟶ piSSet X} (h : ∀ i, AreNaturallyEquivalent (f ≫ piSSetProj i) (g ≫ piSSetProj i)) :
    AreNaturallyEquivalent f g := by
  choose H h₀ h₁ hH using h
  refine ⟨piSSetLift H, piSSet_hom_ext h₀, piSSet_hom_ext h₁, fun k => ?_⟩
  exact IsInvertibleEdge.of_pi fun i => isInvertibleEdge_of_edge_eq rfl (hH i k)

/-- Equivalences can be cancelled. -/
theorem areNaturallyEquivalent_of_comp_isEquivalence {A B C : SSet.{u}} {E : B ⟶ C}
    (hE : InfinityCat.IsEquivalence E) {f g : A ⟶ B} (h : AreNaturallyEquivalent (f ≫ E) (g ≫ E)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨hB, -, E', hE₁, -⟩ := hE
  have a := h.comp_right E'
  have b (Z : A ⟶ B) := hE₁.comp_left Z
  rw [Category.assoc, Category.assoc] at a
  simp only [Category.comp_id] at b
  exact (b f).trans (a.trans (b g).symm)

/-- Functors to a product are naturally equivalent if they are so after functors that are
projections followed by equivalences. -/
theorem areNaturallyEquivalent_of_pi_comp {ι : Type} {X Y : ι → SSet.{u}} {E : ∀ j, X j ⟶ Y j}
    (hE : ∀ j, InfinityCat.IsEquivalence (E j)) {F : ∀ j, piSSet X ⟶ Y j}
    (hF : ∀ j, AreNaturallyEquivalent (F j) (piSSetProj j ≫ E j)) {A : SSet.{u}}
    {Z Z' : A ⟶ piSSet X} (h : ∀ j, AreNaturallyEquivalent (Z ≫ F j) (Z' ≫ F j)) :
    AreNaturallyEquivalent Z Z' := by
  refine areNaturallyEquivalent_of_pi fun j => ?_
  have := (hE j).2.1
  refine areNaturallyEquivalent_of_comp_isEquivalence (hE j) ?_
  rw [Category.assoc, Category.assoc]
  exact ((hF j).comp_left Z).symm.trans ((h j).trans ((hF j).comp_left Z'))

open PrLTensor in
/-- Functors to the product of a family of presentable infinity-categories are naturally equivalent
if their members are. -/
theorem areNaturallyEquivalent_of_members {n : ℕ} {x z : PrLTensor.{w, u} _⦋0⦌}
    {y : Fin n → PrLTensor.{w, u} _⦋0⦌} {e : ∀ j, Edge x (y j)}
    (he : ∀ j, PrLTensor.proj.app _ (e j).edge = (NFin.rho n j).edge ∧
      IsCoCartesianEdge PrLTensor.proj (e j).edge) {f : Edge x z}
    (hf : PrLTensor.proj.app _ f.edge = (NFin.fold n).edge) {A : SSet.{u}}
    {X X' : A ⟶ (CatInfty.obj (toCatInfty.app _ x)).obj}
    (h : ∀ j, AreNaturallyEquivalent (X ≫ (CatInfty.functor ((e j).map toCatInfty)).hom)
      (X' ≫ (CatInfty.functor ((e j).map toCatInfty)).hom)) : AreNaturallyEquivalent X X' := by
  obtain ⟨⟨k, C⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  obtain rfl : k = n := congrArg (fun v : NFin.{u + 1} _⦋0⦌ => (nerveEquiv v).card)
    ((f.map PrLTensor.proj).src_eq.symm.trans
      ((congrArg (NFin.{u + 1}.δ 1) hf).trans (NFin.fold n).src_eq))
  choose E hE hF using fun j => exists_isEquivalence_of_rho (e j) (he j).2 j (he j).1 j rfl
  exact areNaturallyEquivalent_of_pi_comp hE hF h

/-- A presentable infinity-category has an object. -/
theorem nonempty_of_isPresentable {C : SSet.{u}} [Quasicategory C]
    (h : InfinityCat.IsPresentable.{w} C) : Nonempty (C _⦋0⦌) := by
  let E : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  have hE : ∀ d, IsEmpty ((E : SSet.{u}).obj d) := fun d => ⟨fun x => x.2⟩
  obtain ⟨c, -⟩ := h.1 (E : SSet.{u}) (fun d => inferInstance)
    { app := fun d => ↾fun x => (hE d).elim x
      naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun x => (hE d).elim x }
  exact ⟨coconeApex c⟩

namespace PrLModel

variable (S : PrLModel) {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : IsOpposite T)

/-- The identity of an object over one member lies over the projection and the multiplication. -/
theorem proj_id {x : S.V _⦋0⦌} (hx : S.proj.app _ x = NFin.pt 1) :
    S.proj.app _ (Edge.id x).edge = NFin.{1}.σ 0 (NFin.pt 1) :=
  (σ_naturality_apply S.proj 0 x).trans (congrArg (NFin.{1}.σ 0) hx)

/-- Identities are coCartesian. -/
theorem isCoCartesianEdge_id (x : S.V _⦋0⦌) : IsCoCartesianEdge S.proj (Edge.id x).edge :=
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve _))
  isCoCartesianEdge_app_σ S.isSymmetricMonoidal.isCoCartesianFibration.1 (𝟙 S.V) x

/-- The points of a family form an infinity-category. -/
theorem quasicategory_points (x : S.V _⦋0⦌) :
    Quasicategory (fibre (S.pointsProj T) x : SSet.{1}) :=
  have := (isCoCartesianFibration_catElementsProj (S.categories ≫ T)).1
  quasicategory_fibre _ _

include hT

/-- **The points of a presentable infinity-category** form a presentable infinity-category, up to
the direction of their arrows. -/
theorem isPresentable_points {x : S.V _⦋0⦌} (hx : S.proj.app _ x = NFin.pt 1) :
    ∃ _ : SSet.Quasicategory (opFunctor.obj (fibre (S.pointsProj T) x : SSet.{1})),
      InfinityCat.IsPresentable.{0} (opFunctor.obj (fibre (S.pointsProj T) x : SSet.{1})) := by
  obtain ⟨ψ, hψ, -⟩ := hT.exists_isEquivalence_fibre S.categories
  obtain ⟨C, E, -, hE, -⟩ := FurtherTheory.PrLAlgebra.exists_isEquivalence_of_rho (i := (0 : Fin 1))
    ((Edge.id x).ulift.map S.toPrL) (S.isCoCartesianEdge_toPrL (S.isCoCartesianEdge_id x))
    ((S.proj_toPrL _).trans ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩)
      ((S.proj_id hx).trans rho_one_edge.symm)).trans (PrLTensor.ofULift_rho 1 0)))
  have := (hψ x).1
  have := (hψ x).2.1
  have := hE.2.1
  exact ⟨inferInstance, (hψ x).isPresentable_iff.2 (hE.isPresentable_iff.1 (C 0).2.2)⟩

/-- **Functors of presentable infinity-categories keep small colimits of points.** -/
theorem preservesSmallColimits_points {x y : S.V _⦋0⦌} {f : Edge x y}
    (hf : S.proj.app _ f.edge = NFin.{1}.σ 0 (NFin.pt 1))
    {G : (fibre (S.pointsProj T) x : SSet.{1}) ⟶ fibre (S.pointsProj T) y}
    (hG : IsAssociatedFunctor (S.pointsProj T) f G) :
    PreservesSmallColimits.{0} (opFunctor.map G) := by
  have hx : S.proj.app _ x = NFin.pt 1 := by
    have h := (congrArg (NFin.{1}.δ 1) hf).trans (δ_comp_σ_succ_apply (0 : Fin 1) _)
    rwa [← δ_naturality_apply, f.src_eq] at h
  have := S.quasicategory_points (T := T) y
  have := JoyalHorn.quasicategory_op (S := (fibre (S.pointsProj T) y : SSet.{1}))
  obtain ⟨_, hp⟩ := S.isPresentable_points hT hx
  obtain ⟨V⟩ := nonempty_of_isPresentable hp
  have hp₁ := isCoCartesianFibration_catElementsProj (S.categories ≫ T)
  obtain ⟨L, hL, -, hLG⟩ := S.exists_insertion hT (e := fun _ : Fin 1 => Edge.id x) (f := f)
    (fun j => ⟨(S.proj_id hx).trans (Subsingleton.elim 0 j ▸ rho_one_edge.symm),
      S.isCoCartesianEdge_id x⟩) (hf.trans fold_one_edge.symm)
    (F := fun _ => 𝟙 _) (fun _ => isAssociatedFunctor_id hp₁ x) hG 0 fun _ => opObjEquiv V
  rw [Category.comp_id] at hL
  have e := (hL.comp_right G).symm.op
  rw [Category.id_comp] at e
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e).1 hLG

variable {n : ℕ} {x z : S.V _⦋0⦌} {y : Fin n → S.V _⦋0⦌} {e : ∀ j, Edge x (y j)} {f : Edge x z}

/-- Families of points are equivalent if their members are. -/
theorem areNaturallyEquivalent_points (he : ∀ j, S.proj.app _ (e j).edge = (NFin.rho n j).edge ∧
      IsCoCartesianEdge S.proj (e j).edge) (hf : S.proj.app _ f.edge = (NFin.fold n).edge)
    {F : ∀ j, (fibre (S.pointsProj T) x : SSet.{1}) ⟶ fibre (S.pointsProj T) (y j)}
    (hF : ∀ j, IsAssociatedFunctor (S.pointsProj T) (e j) (F j)) {A : SSet.{1}}
    {X X' : A ⟶ (fibre (S.pointsProj T) x : SSet.{1})}
    (h : ∀ j, AreNaturallyEquivalent (X ≫ F j) (X' ≫ F j)) : AreNaturallyEquivalent X X' := by
  have hq := fun j => S.quasicategory_points (T := T) (y j)
  obtain ⟨ψ, hψ, hψF⟩ := hT.exists_isEquivalence_fibre S.categories
  have hψq := fun s => (hψ s).2.1
  have key : AreNaturallyEquivalent (opFunctor.map X ≫ ψ x) (opFunctor.map X' ≫ ψ x) := by
    refine areNaturallyEquivalent_of_members (e := fun j => (e j).ulift.map S.toPrL)
      (fun j => ⟨(S.proj_toPrL (e j)).trans ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩)
        (he j).1).trans (PrLTensor.ofULift_rho n j)), S.isCoCartesianEdge_toPrL (he j).2⟩)
      (f := f.ulift.map S.toPrL) ((S.proj_toPrL f).trans ((congrArg (fun a =>
        NFin.ofULift.app _ ⟨a⟩) hf).trans (PrLTensor.ofULift_fold n))) fun j => ?_
    have a := (hψF (e j) (F j) (hF j)).comp_left (opFunctor.map X)
    have a' := (hψF (e j) (F j) (hF j)).comp_left (opFunctor.map X')
    have b := (h j).symm.op.comp_right (ψ (y j))
    simp only [Functor.map_comp, Category.assoc] at a a' b ⊢
    exact a.symm.trans (b.trans a')
  have := S.quasicategory_points (T := T) x
  have := (hψ x).1
  exact FurtherTheorems.FunctorFamilies.areNaturallyEquivalent_of_op
    (areNaturallyEquivalent_of_comp_isEquivalence (hψ x) key).symm

/-- **Tensoring with points keeps small colimits**: a functor to a family of points with one member
varying by a functor that keeps small colimits, and the others fixed, gives such a functor under
each operation. -/
theorem preservesSmallColimits_of_members (he : ∀ j, S.proj.app _ (e j).edge = (NFin.rho n j).edge ∧
      IsCoCartesianEdge S.proj (e j).edge) (hf : S.proj.app _ f.edge = (NFin.fold n).edge)
    {F : ∀ j, (fibre (S.pointsProj T) x : SSet.{1}) ⟶ fibre (S.pointsProj T) (y j)}
    (hF : ∀ j, IsAssociatedFunctor (S.pointsProj T) (e j) (F j))
    {G : (fibre (S.pointsProj T) x : SSet.{1}) ⟶ fibre (S.pointsProj T) z}
    (hG : IsAssociatedFunctor (S.pointsProj T) f G) (i : Fin n)
    (V : ∀ j, (fibre (S.pointsProj T) (y j) : SSet.{1}) _⦋0⦌) {A : SSet.{1}}
    {X : A ⟶ (fibre (S.pointsProj T) x : SSet.{1})}
    {Y : A ⟶ (fibre (S.pointsProj T) (y i) : SSet.{1})}
    (hi : AreNaturallyEquivalent (X ≫ F i) Y) (hY : PreservesSmallColimits.{0} (opFunctor.map Y))
    (hj : ∀ j, j ≠ i → AreNaturallyEquivalent (X ≫ F j) (const (V j))) :
    PreservesSmallColimits.{0} (opFunctor.map (X ≫ G)) := by
  have := S.quasicategory_points (T := T) z
  have := JoyalHorn.quasicategory_op (S := (fibre (S.pointsProj T) z : SSet.{1}))
  have hq := fun j => S.quasicategory_points (T := T) (y j)
  obtain ⟨L, hL, hLj, hLG⟩ := S.exists_insertion hT he hf hF hG i V
  have key : AreNaturallyEquivalent (Y ≫ L) X :=
    S.areNaturallyEquivalent_points hT he hf hF fun j => by
      by_cases h : j = i
      · subst h
        have a := hL.comp_left Y
        rw [Category.comp_id, ← Category.assoc] at a
        exact a.trans hi.symm
      · have a := (hLj j h).comp_left Y
        rw [comp_const, ← Category.assoc] at a
        exact a.trans (hj j h).symm
  have a := (key.comp_right G).symm.op
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent a).1 ?_
  rw [Category.assoc, Functor.map_comp]
  exact PresentableObj.preservesSmallColimits_comp hY hLG

end PrLModel

end Supplements

end
