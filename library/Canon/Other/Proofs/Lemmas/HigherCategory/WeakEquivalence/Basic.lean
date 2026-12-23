import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.WeakEquivalence

/-!
# Elementary properties of weak equivalences of simplicial sets

Isomorphisms, homotopy equivalences and anodyne extensions are weak equivalences, and weak
equivalences satisfy two out of three.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {X Y Z W : SSet.{u}}

/-- The vertex of the simplicial set of maps given by a morphism. -/
noncomputable def ihomVertex (u : X ⟶ Z) : ((ihom X).obj Z) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (CartesianMonoidalCategory.fst X Δ[0] ≫ u))

lemma ihomVertex_surjective (x : ((ihom X).obj Z) _⦋0⦌) :
    ∃ u : X ⟶ Z, ihomVertex u = x := by
  refine ⟨CartesianMonoidalCategory.lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) ≫
    uncurry (SSet.yonedaEquiv.symm x), ?_⟩
  have h : CartesianMonoidalCategory.fst X Δ[0] ≫
      CartesianMonoidalCategory.lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [ihomVertex, ← Category.assoc, h, Category.id_comp, curry_uncurry, Equiv.apply_symm_apply]

lemma pre_app_ihomVertex (f : X ⟶ Y) (u : Y ⟶ Z) :
    ((MonoidalClosed.pre f).app Z).app _ (ihomVertex u) = ihomVertex (f ≫ u) := by
  rw [ihomVertex, ← SSet.yonedaEquiv_comp, curry_pre_app,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]
  rfl

lemma mapπ₀_pre_ihomVertex (f : X ⟶ Y) (u : Y ⟶ Z) :
    SSet.mapπ₀ ((MonoidalClosed.pre f).app Z) (.mk (ihomVertex u)) =
      .mk (ihomVertex (f ≫ u)) := by
  rw [SSet.mapπ₀_mk, pre_app_ihomVertex]

lemma π₀_ihomVertex_eq {u v : X ⟶ Z} (H : X ⊗ Δ[1] ⟶ Z) (hu : SSet.ι₀ ≫ H = u)
    (hv : SSet.ι₁ ≫ H = v) : SSet.π₀.mk (ihomVertex u) = SSet.π₀.mk (ihomVertex v) := by
  have δ₁ : SSet.stdSimplex.δ (1 : Fin 2) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) :=
    SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by
      ext i; fin_cases i; rfl))
  have δ₀ : SSet.stdSimplex.δ (0 : Fin 2) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) :=
    SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by
      ext i; fin_cases i; rfl))
  have h₁ : X ◁ SSet.stdSimplex.δ (1 : Fin 2) =
      CartesianMonoidalCategory.fst X Δ[0] ≫ SSet.ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [δ₁])
  have h₀ : X ◁ SSet.stdSimplex.δ (0 : Fin 2) =
      CartesianMonoidalCategory.fst X Δ[0] ≫ SSet.ι₁ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [δ₀])
  have hd₁ : ((ihom X).obj Z).δ (1 : Fin 2) (SSet.yonedaEquiv (curry H)) = ihomVertex u := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, h₁, Category.assoc, hu]
    rfl
  have hd₀ : ((ihom X).obj Z).δ (0 : Fin 2) (SSet.yonedaEquiv (curry H)) = ihomVertex v := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, h₀, Category.assoc, hv]
    rfl
  rw [← hd₁, ← hd₀]
  exact SSet.π₀.sound (SSet.Edge.mk' _)

lemma π₀_ihom_induction {motive : SSet.π₀ ((ihom X).obj Z) → Prop}
    (h : ∀ u : X ⟶ Z, motive (.mk (ihomVertex u))) (x : SSet.π₀ ((ihom X).obj Z)) : motive x := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨u, rfl⟩ := ihomVertex_surjective x
  exact h u

namespace IsWeakEquivalence

lemma of_homotopy_inverse (f : X ⟶ Y) (g : Y ⟶ X) (h : SSet.Homotopy (f ≫ g) (𝟙 X))
    (k : SSet.Homotopy (g ≫ f) (𝟙 Y)) : IsWeakEquivalence f := by
  intro Z _
  refine Function.bijective_iff_has_inverse.2
    ⟨SSet.mapπ₀ ((MonoidalClosed.pre g).app Z), ?_, ?_⟩
  · refine π₀_ihom_induction fun u ↦ ?_
    rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex]
    exact π₀_ihomVertex_eq (k.h ≫ u) (by simp) (by simp)
  · refine π₀_ihom_induction fun u ↦ ?_
    rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex]
    exact π₀_ihomVertex_eq (h.h ≫ u) (by simp) (by simp)

lemma comp_iff_right {f : X ⟶ Y} {g : Y ⟶ W} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (f ≫ g) ↔ IsWeakEquivalence g := by
  refine forall₂_congr fun Z hZ ↦ ?_
  have : SSet.mapπ₀ ((MonoidalClosed.pre (f ≫ g)).app Z) =
      SSet.mapπ₀ ((MonoidalClosed.pre f).app Z) ∘ SSet.mapπ₀ ((MonoidalClosed.pre g).app Z) := by
    funext x; simp
  rw [this, (hf Z hZ).of_comp_iff']

lemma comp_iff_left {f : X ⟶ Y} {g : Y ⟶ W} (hg : IsWeakEquivalence g) :
    IsWeakEquivalence (f ≫ g) ↔ IsWeakEquivalence f := by
  refine forall₂_congr fun Z hZ ↦ ?_
  have : SSet.mapπ₀ ((MonoidalClosed.pre (f ≫ g)).app Z) =
      SSet.mapπ₀ ((MonoidalClosed.pre f).app Z) ∘ SSet.mapπ₀ ((MonoidalClosed.pre g).app Z) := by
    funext x; simp
  rw [this, Function.Bijective.of_comp_iff _ (hg Z hZ)]

lemma comp {f : X ⟶ Y} {g : Y ⟶ W} (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) :
    IsWeakEquivalence (f ≫ g) :=
  (comp_iff_right hf).2 hg

lemma of_isIso (f : X ⟶ Y) [IsIso f] : IsWeakEquivalence f := by
  intro Z _
  have : Function.LeftInverse (SSet.mapπ₀ ((MonoidalClosed.pre (inv f)).app Z))
      (SSet.mapπ₀ ((MonoidalClosed.pre f).app Z)) ∧
      Function.RightInverse (SSet.mapπ₀ ((MonoidalClosed.pre (inv f)).app Z))
      (SSet.mapπ₀ ((MonoidalClosed.pre f).app Z)) := by
    constructor <;> refine π₀_ihom_induction fun u ↦ ?_ <;>
      simp [mapπ₀_pre_ihomVertex, -SSet.mapπ₀_mk]
  exact Function.bijective_iff_has_inverse.2 ⟨_, this⟩

lemma id (X : SSet.{u}) : IsWeakEquivalence (𝟙 X) :=
  of_isIso _

/-- The projection from the interval to the point is a weak equivalence. -/
lemma stdSimplex_one :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.{u}.from Δ[1]) := by
  let H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] :=
    { app := fun l ↦ ↾fun x ↦ SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk
          ⟨fun k ↦ SSet.stdSimplex.asOrderHom x.1 k ⊓ SSet.stdSimplex.asOrderHom x.2 k,
            fun a b hab ↦ inf_le_inf ((SSet.stdSimplex.asOrderHom x.1).monotone hab)
              ((SSet.stdSimplex.asOrderHom x.2).monotone hab)⟩)
      naturality := fun _ _ _ ↦ rfl }
  refine .of_homotopy_inverse _
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ?_ ?_
  · refine
      { h := H, rel := SSet.hom_ext fun l ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx, h₀ := ?_, h₁ := ?_ }
    · apply SSet.hom_ext; intro l; ext x
      apply SSet.stdSimplex.objEquiv.injective
      ext k
      exact congrArg Fin.val (show SSet.stdSimplex.asOrderHom x k ⊓ (0 : Fin 2) = 0 from by simp)
    · apply SSet.hom_ext; intro l; ext x
      apply SSet.stdSimplex.objEquiv.injective
      ext k
      exact congrArg Fin.val (show SSet.stdSimplex.asOrderHom x k ⊓ (1 : Fin 2) =
        SSet.stdSimplex.asOrderHom x k from inf_eq_left.2 (Fin.le_last _))
  · exact
      { h := CartesianMonoidalCategory.fst _ _
        h₀ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        h₁ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        rel := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }

end IsWeakEquivalence

/-- A map which has the right lifting property with respect to all monomorphisms induces a
bijection of connected components. -/
lemma mapπ₀_bijective_of_rlp {E B : SSet.{u}} (p : E ⟶ B)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    Function.Bijective (SSet.mapπ₀ p) := by
  have lift₀ (b : B _⦋0⦌) : ∃ x, p.app _ x = b := by
    have := hp ((⊥ : SSet.Subcomplex Δ[0]).ι) (inferInstanceAs (Mono _))
    have sq : CommSq (SSet.Subcomplex.isInitialBot.to E)
        (⊥ : SSet.Subcomplex Δ[0]).ι p (SSet.yonedaEquiv.symm b) :=
      ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
    exact ⟨SSet.yonedaEquiv sq.lift,
      by rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]⟩
  have lift₁ {x y : E _⦋0⦌} (e : SSet.Edge (p.app _ x) (p.app _ y)) :
      Nonempty (SSet.Edge x y) := by
    classical
    let φ : (∂Δ[1] : SSet.{u}) ⟶ E :=
      { app := fun n ↦ ↾fun s ↦ if SSet.stdSimplex.asOrderHom s.1 0 = 0 then
          E.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x else
          E.map (SimplexCategory.const n.unop ⦋0⦌ 0).op y
        naturality := fun n m a ↦ by
          ext ⟨s, hs⟩
          have hconst : ∀ i, SSet.stdSimplex.asOrderHom s i =
              SSet.stdSimplex.asOrderHom s 0 := by
            intro i
            by_contra h
            apply hs
            intro j
            by_contra hj
            simp only [not_exists] at hj
            have := hj i
            have := hj 0
            omega
          change ite (SSet.stdSimplex.asOrderHom s (a.unop.toOrderHom 0) = 0) _ _ =
            E.map a (ite (SSet.stdSimplex.asOrderHom s 0 = 0) _ _)
          rw [hconst]
          split <;> · rw [← Functor.map_comp_apply]; rfl }
    have key (s : (∂Δ[1] : SSet.{u}).obj (op ⦋0⦌)) :
        φ.app _ s = if SSet.stdSimplex.asOrderHom s.1 0 = 0 then x else y := by
      simp [φ, SimplexCategory.const_eq_id]
    have hφ₁ : φ.app _ (SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 2))) = x :=
      (key _).trans (if_pos rfl)
    have hφ₀ : φ.app _ (SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2))) = y :=
      (key _).trans (if_neg fun h : (1 : Fin 2) = 0 ↦ Fin.zero_ne_one h.symm)
    have := hp (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι (inferInstanceAs (Mono _))
    have sq : CommSq φ (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι p
        (SSet.yonedaEquiv.symm e.edge) := by
      refine ⟨SSet.boundary.hom_ext fun i ↦ SSet.yonedaEquiv.injective ?_⟩
      rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      fin_cases i
      · exact (congrArg (p.app _) hφ₀).trans e.tgt_eq.symm
      · exact (congrArg (p.app _) hφ₁).trans e.src_eq.symm
    have hd₁ : E.δ (1 : Fin 2) (SSet.yonedaEquiv sq.lift) = x := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, sq.fac_left,
        SSet.yonedaEquiv_comp]
      exact hφ₁
    have hd₀ : E.δ (0 : Fin 2) (SSet.yonedaEquiv sq.lift) = y := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, sq.fac_left,
        SSet.yonedaEquiv_comp]
      exact hφ₀
    exact ⟨⟨SSet.yonedaEquiv sq.lift, hd₁, hd₀⟩⟩
  refine ⟨fun a b ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := a.mk_surjective
    obtain ⟨y, rfl⟩ := b.mk_surjective
    intro h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.π₀.mk_eq_mk_iff] at h
    suffices ∀ u v, Relation.EqvGen SSet.π₀Rel u v → ∀ x y, p.app _ x = u → p.app _ y = v →
        SSet.π₀.mk x = SSet.π₀.mk y from this _ _ h x y rfl rfl
    intro u v h
    induction h with
    | rel u v e =>
      intro x y hx hy
      subst hx hy
      exact e.elim fun e ↦ (lift₁ e).elim SSet.π₀.sound
    | refl u =>
      intro x y hx hy
      exact (lift₁ (x := x) (y := y) (hy ▸ hx ▸ SSet.Edge.id _)).elim SSet.π₀.sound
    | symm u v _ ih => exact fun x y hx hy ↦ (ih y x hy hx).symm
    | trans u w v _ _ ih₁ ih₂ =>
      intro x y hx hy
      obtain ⟨z, hz⟩ := lift₀ w
      exact (ih₁ x z hx hz).trans (ih₂ z y hz hy)
  · obtain ⟨b, rfl⟩ := c.mk_surjective
    obtain ⟨x, hx⟩ := lift₀ b
    exact ⟨.mk x, by rw [SSet.mapπ₀_mk, hx]⟩

lemma rlp_monomorphisms_pre_app {A B Z : SSet.{u}} {i : A ⟶ B}
    (hi : SSet.anodyneExtensions i) (hZ : SSet.KanComplex Z) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app Z) := by
  let : MonoidalClosed SSet.{u} := FunctorToTypes.monoidalClosed
  intro K L j hj
  have : Mono j := hj
  let sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i (Limits.terminal.from Z) :=
    Functor.PullbackObjObj.ofIsTerminal _ i (Limits.terminal.from Z) Limits.terminalIsTerminal
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have h : HasLiftingProperty j sq₁₃.π := by
    rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
    exact SSet.anodyneExtensions_pushoutObjObjι' sq₁₂ hi _
      ((HomotopicalAlgebra.fibration_iff _).1 (inferInstanceAs (Fibration _)))
  exact h

lemma IsWeakEquivalence.of_anodyne {A B : SSet.{u}} {i : A ⟶ B}
    (hi : SSet.anodyneExtensions i) : IsWeakEquivalence i :=
  fun _ hZ ↦ mapπ₀_bijective_of_rlp _ (rlp_monomorphisms_pre_app hi hZ)

/-- The product with a fixed simplicial set preserves weak equivalences. -/
lemma IsWeakEquivalence.whiskerLeft (A : SSet.{u}) {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsWeakEquivalence f) : IsWeakEquivalence (A ◁ f) := by
  intro Z hZ
  have e : (MonoidalClosed.pre (A ◁ f)).app Z ≫ ihomCurry A X Z =
      ihomCurry A Y Z ≫ (MonoidalClosed.pre f).app ((ihom A).obj Z) := by
    apply uncurry_injective
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_uncurry_ihomCurry, uncurry_pre_app,
      uncurry_natural_left, uncurry_uncurry_ihomCurry, associator_inv_naturality_right_assoc,
      associator_inv_naturality_middle_assoc]
    congr 1
  have bij : ∀ (W : SSet.{u}), Function.Bijective (SSet.mapπ₀ (ihomCurry A W Z)) := fun W ↦
    Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ (ihomUncurry A W Z),
      fun x ↦ by rw [← SSet.mapπ₀_comp_apply, ihomCurry_ihomUncurry, SSet.mapπ₀_id_apply],
      fun x ↦ by rw [← SSet.mapπ₀_comp_apply, ihomUncurry_ihomCurry, SSet.mapπ₀_id_apply]⟩
  have h : SSet.mapπ₀ (ihomCurry A X Z) ∘ SSet.mapπ₀ ((MonoidalClosed.pre (A ◁ f)).app Z) =
      SSet.mapπ₀ ((MonoidalClosed.pre f).app ((ihom A).obj Z)) ∘
        SSet.mapπ₀ (ihomCurry A Y Z) := by
    funext x
    simp only [Function.comp_apply, ← SSet.mapπ₀_comp_apply, e]
  exact ((bij X).of_comp_iff' _).1 (h ▸ (hf _ inferInstance).comp (bij Y))

end Canon
