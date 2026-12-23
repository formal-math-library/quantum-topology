/-
Relative Deligne products of semisimple categories over a multifusion category are semisimple.
-/
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.Lemmas.TensorCat.KongZheng.DualMultifusion
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Lemmas.TensorCat.VecGModule.Transitive

/-!
# Relative Deligne products over multifusion categories are semisimple

Let a multifusion category `B` in characteristic zero act on semisimple categories `M` and `N`
and let `T : M × N → P` be a relative Deligne tensor product. A generator `p` of `N` with
sections of the evaluations that commute with the action makes the identity of `P` a retract of a
composite `P ⥤ M ⥤ P` of right exact functors, so every epimorphism of `P` splits.

* `TensorCat.isSemisimple_of_retract_comp`: a locally finite category whose identity is a retract
  of a right exact functor through a semisimple category is semisimple.
* `TensorCat.IsRelativeDeligneProduct.exists_functor_internalHom`: the functor
  `T (x, n) ↦ x ⊙ᵣ Hom(p, n)` out of a relative product.
* `TensorCat.IsRelativeDeligneProduct.isSemisimple_of_isMultifusion`: the relative product is
  semisimple.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Ostrik

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u v₂ u₂

/-- A locally finite category is semisimple when its identity functor is a retract of a
composite `P ⥤ M ⥤ P` of right exact functors through a semisimple category. -/
theorem isSemisimple_of_retract_comp (k : Type w) [Field k] {P : Type u} [Category.{v} P]
    [Preadditive P] [Linear k P] [IsLocallyFinite k P] {M : Type u₂} [Category.{v₂} M]
    [Preadditive M] [Linear k M] [IsLocallyFinite k M] [IsSemisimple M] (G : P ⥤ M)
    [PreservesFiniteColimits G] (H : M ⥤ P) (ι : 𝟭 P ⟶ G ⋙ H) (π : G ⋙ H ⟶ 𝟭 P)
    (h : ι ≫ π = 𝟙 (𝟭 P)) : IsSemisimple P := by
  have hlen : ∀ X : P, HasFiniteLength X := IsLocallyFinite.hasFiniteLength (k := k)
  have hsplit : ∀ {X Y : P} (f : X ⟶ Y) [Epi f], IsSplitEpi f := fun {X Y} f _ => by
    have : IsSplitEpi (G.map f) :=
      IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k (G.map f)
    refine IsSplitEpi.mk' ⟨ι.app Y ≫ H.map (section_ (G.map f)) ≫ π.app X, ?_⟩
    have hπ : π.app X ≫ f = H.map (G.map f) ≫ π.app Y := (π.naturality f).symm
    rw [Category.assoc, Category.assoc, hπ, ← H.map_comp_assoc, IsSplitEpi.id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact congrArg (fun t => t.app Y) h
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := P)
  subst ha
  refine VecGModule.isSemisimple_of_forall_projective (fun X => ⟨fun {E Y} f e _ => ?_⟩) hlen
  -- pull the epimorphism back along `f` and split it
  have : IsSplitEpi (pullback.fst f e) := hsplit _
  exact ⟨section_ (pullback.fst f e) ≫ pullback.snd f e, by
    rw [Category.assoc, ← pullback.condition, IsSplitEpi.id_assoc]⟩

/-- Out of a relative Deligne tensor product of `M` and a semisimple `N` there is a right exact
linear functor to `M` that is `x ⊙ᵣ Hom(p, n)` at the objects `T (x, n)`, for internal Homs out
of an object `p` of `N`, with the balancing the associator and the lineator of `Hom(p, -)`. -/
theorem IsRelativeDeligneProduct.exists_functor_internalHom {k : Type w} [Field k]
    {B M N P : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [RigidCategory B]
    [Preadditive B] [Linear k B] [IsLocallyFinite k B] [Category.{v} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction B M] [IsLocallyFinite k M] [Category.{v} N] [Preadditive N]
    [Linear k N] [MonoidalLeftAction B N] [ActionLinear k B N] [IsLocallyFinite k N]
    [IsSemisimple N] [Category.{v} P] [Preadditive P] [Linear k P]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T) {p : N}
    (ih : ∀ n : N, InternalHom B p n) :
    ∃ (G : P ⥤ M) (_ : IsRightExactLinear k G)
      (e : ∀ (x : M) (n : N), G.obj ((T.functor.obj x).obj n) ≅ x ⊙ᵣ (ih n).obj),
      (∀ {x x' : M} (f : x ⟶ x') (n : N),
        G.map ((T.functor.map f).app n) ≫ (e x' n).hom = (e x n).hom ≫ f ⊵ᵣ (ih n).obj) ∧
      (∀ (x : M) {n n' : N} (g : n ⟶ n'),
        G.map ((T.functor.obj x).map g) ≫ (e x n').hom = (e x n).hom ≫ x ⊴ᵣ ihomMap ih g) ∧
      ∀ (x : M) (c : B) (n : N),
        G.map (T.balancing x c n).hom ≫ (e x (c ⊙ₗ n)).hom =
          (e (x ⊙ᵣ c) n).hom ≫ (αᵣ x c (ih n).obj).inv ≫ x ⊴ᵣ tau ih c n := by
  have := ihom_additive (k := k) ih
  have hΨ : IsRightExactLinear k (ihom ih) := ⟨this, ihom_linear (k := k) ih,
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst haM
  let _ := CompositeModel.monObj ih
  let mo := CompositeModel.monad M ih
  have h1 : Functor.Additive (mo : M ⥤ M) := (hM.1 (ih p).obj).1
  have h2 : Functor.Linear k (mo : M ⥤ M) := (hM.1 (ih p).obj).2.1
  have h3 : PreservesFiniteColimits (mo : M ⥤ M) := (hM.1 (ih p).obj).2.2
  let _ := MonadAlgebra.linear k mo
  have hforget : IsRightExactLinear k mo.forget :=
    ⟨inferInstance, MonadAlgebra.forget_linear k _, MonadAlgebra.preservesFiniteColimits_forget _⟩
  let F := (CompositeModel.balancedFunctor ih hM hΨ).postcomp mo.forget hforget
  obtain ⟨_, hT₂⟩ := hT
  have hE : (T.postcompFunctor M).IsEquivalence := hT₂ M
  let G := (T.postcompFunctor M).objPreimage F
  let i := (T.postcompFunctor M).objObjPreimageIso F
  refine ⟨G.1, G.2, fun x n => ⟨(i.hom.1.app x).app n, (i.inv.1.app x).app n, ?_, ?_⟩,
    fun {x x'} f n => ?_, fun x {n n'} g => ?_, fun x c n => ?_⟩
  · have h := congrArg (fun t => (t.1.app x).app n) i.hom_inv_id
    exact h
  · have h := congrArg (fun t => (t.1.app x).app n) i.inv_hom_id
    exact h
  · have h := congrArg (fun t => t.app n) (i.hom.1.naturality f)
    exact h
  · have h := (i.hom.1.app x).naturality g
    exact h
  · have h := i.hom.2 x c n
    exact h

/-- **Relative Deligne products over multifusion categories.** Over an algebraically closed field
of characteristic zero a relative Deligne tensor product, over a multifusion category, of two
finite semisimple module categories is semisimple, when it is locally finite. -/
theorem IsRelativeDeligneProduct.isSemisimple_of_isMultifusion {k : Type w} [Field k]
    [IsAlgClosed k] [CharZero k] {B M N P : Type (max u v)} [Category.{v} B]
    [MonoidalCategory B] [Preadditive B] [Linear k B] [IsMultifusion k B]
    [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
    [IsLocallyFinite k M] [IsSemisimple M] [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction B N] [IsFiniteAbelian k N] [IsSemisimple N] [Category.{v} P]
    [Preadditive P] [Linear k P] [IsLocallyFinite k P]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T) : IsSemisimple P := by
  have : MonoidalPreadditive B := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k B := IsMultitensor.monoidalLinear
  have : ActionLinear k B N := actionLinear_of_isRightExactBilinear hN
  let _ : RigidCategory B := IsMultitensor.rigidCategory k B
  -- a generator of `N` with sections of the evaluations that commute with the action
  obtain ⟨p, hp⟩ := exists_generator_of_isFiniteAbelian k (C := B) (M := N)
  have ih : ∀ n : N, InternalHom B p n := fun n => (nonempty_internalHom k p n).some
  obtain ⟨D, hD⟩ := IsMultifusion.exists_averagingDatum_of_charZero k (C := B)
  obtain ⟨q, hqn, hq⟩ := exists_natural_section_ev k ih hp
  have hiso : ∀ (X : B) (n : N), IsIso (tau ih X n) := fun X n => isIso_tau ih X (Xᘁ) n
  obtain ⟨σ, hσ, hσn, hσa⟩ := exists_action_section_ev k ih
    (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩) D hD hiso q hqn hq
  -- the functor `T (x, n) ↦ x ⊙ᵣ Hom(p, n)` to `M`
  obtain ⟨G, hG, e, hFl, hFr, hFb⟩ := hT.exists_functor_internalHom hM ih
  let H : M ⥤ P := T.functor.flip.obj p
  have hH : IsRightExactLinear k H := T.isRightExactBilinear.2 p
  -- the two transformations on the objects `T (x, n)`
  let θ : ∀ (x : M) (n : N),
      (T.functor.obj x).obj n ⟶ H.obj (G.obj ((T.functor.obj x).obj n)) := fun x n =>
    (T.functor.obj x).map (σ n) ≫ (T.balancing x (ih n).obj p).inv ≫
      (T.functor.map (e x n).inv).app p
  let π₀ : ∀ (x : M) (n : N),
      H.obj (G.obj ((T.functor.obj x).obj n)) ⟶ (T.functor.obj x).obj n := fun x n =>
    (T.functor.map (e x n).hom).app p ≫ (T.balancing x (ih n).obj p).hom ≫
      (T.functor.obj x).map (ih n).ev
  have hπbal : ∀ (x : M) (c : B) (n : N),
      H.map (G.map (T.balancing x c n).hom) ≫ π₀ x (c ⊙ₗ n) =
        π₀ (x ⊙ᵣ c) n ≫ (T.balancing x c n).hom := fun x c n => by
    change (T.functor.map (G.map (T.balancing x c n).hom)).app p ≫ _ = _
    simp only [π₀, Category.assoc]
    rw [← NatTrans.comp_app_assoc, ← T.functor.map_comp, hFb, T.functor.map_comp,
      NatTrans.comp_app_assoc, T.functor.map_comp, NatTrans.comp_app_assoc,
      reassoc_of% (T.balancing_naturality_middle x (tau ih c n) p), ← (T.functor.obj x).map_comp,
      tau_ev, (T.functor.obj x).map_comp,
      reassoc_of% ((T.balancing_comp_balancing x c (ih n).obj p).symm),
      T.balancing_naturality_right x c (ih n).ev]
  have hθbal : ∀ (x : M) (c : B) (n : N),
      (T.balancing x c n).hom ≫ θ x (c ⊙ₗ n) =
        θ (x ⊙ᵣ c) n ≫ H.map (G.map (T.balancing x c n).hom) := fun x c n => by
    change _ = _ ≫ (T.functor.map (G.map (T.balancing x c n).hom)).app p
    have hGb : G.map (T.balancing x c n).hom =
        (e (x ⊙ᵣ c) n).hom ≫ (αᵣ x c (ih n).obj).inv ≫ x ⊴ᵣ tau ih c n ≫
          (e x (c ⊙ₗ n)).inv := by
      rw [← reassoc_of% (hFb x c n), Iso.hom_inv_id, Category.comp_id]
    simp only [θ, Category.assoc, hσa, (T.functor.obj x).map_comp, hGb]
    rw [← reassoc_of% (T.balancing_naturality_right x c (σ n)), ← NatTrans.comp_app,
      ← T.functor.map_comp, Iso.inv_hom_id_assoc, T.functor.map_comp, NatTrans.comp_app,
      T.functor.map_comp, NatTrans.comp_app]
    congr 1
    rw [← cancel_epi (T.balancing (x ⊙ᵣ c) (ih n).obj p).hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% ((T.balancing_comp_balancing x c (ih n).obj p).symm)]
    rw [homActIso_hom, (T.functor.obj x).map_comp, Category.assoc,
      ← (T.functor.obj x).map_comp_assoc (αₗ c (ih n).obj p).hom, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← reassoc_of% (T.balancing_naturality_middle x (tau ih c n) p), Iso.hom_inv_id_assoc]
  have hab := hT.abelian
  obtain ⟨ι, hι⟩ := hT.exists_natTrans hab (H := 𝟭 P) (H' := G ⋙ H) isRightExactLinear_id
    (hG.comp hH) θ
    (fun {x x' n n'} f g => by
      change ((T.functor.map f).app n ≫ (T.functor.obj x').map g) ≫ θ x' n' =
        θ x n ≫ (T.functor.map (G.map ((T.functor.map f).app n ≫
          (T.functor.obj x').map g))).app p
      have h1 : G.map ((T.functor.map f).app n ≫ (T.functor.obj x').map g) =
          (e x n).hom ≫ f ⊵ᵣ (ih n).obj ≫ x' ⊴ᵣ ihomMap ih g ≫ (e x' n').inv := by
        rw [← reassoc_of% (hFl f n), ← reassoc_of% (hFr x' g), Iso.hom_inv_id, Category.comp_id,
          G.map_comp]
      simp only [θ, Category.assoc, h1]
      rw [← (T.functor.obj x').map_comp_assoc, hσn g, (T.functor.obj x').map_comp_assoc,
        ← NatTrans.naturality_assoc, ← NatTrans.comp_app, ← T.functor.map_comp,
        Iso.inv_hom_id_assoc, T.functor.map_comp, NatTrans.comp_app, T.functor.map_comp,
        NatTrans.comp_app]
      congr 1
      rw [← cancel_epi (T.balancing x (ih n).obj p).hom, Iso.hom_inv_id_assoc]
      have h2 := T.balancing_naturality f (ihomMap ih g) (𝟙 p)
      simp only [MonoidalRightAction.actionHom_def, T.functor.map_comp, NatTrans.comp_app,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
        MonoidalLeftAction.actionHom_id] at h2
      rw [← reassoc_of% h2, Iso.hom_inv_id_assoc])
    (fun x c n => hθbal x c n)
  obtain ⟨π, hπ⟩ := hT.exists_natTrans hab (H := G ⋙ H) (H' := 𝟭 P) (hG.comp hH)
    isRightExactLinear_id π₀
    (fun {x x' n n'} f g => by
      change (T.functor.map (G.map ((T.functor.map f).app n ≫
          (T.functor.obj x').map g))).app p ≫ π₀ x' n' =
        π₀ x n ≫ (T.functor.map f).app n ≫ (T.functor.obj x').map g
      simp only [π₀, Category.assoc]
      rw [← NatTrans.comp_app_assoc, ← T.functor.map_comp, G.map_comp, Category.assoc, hFr,
        reassoc_of% (hFl f n), T.functor.map_comp, NatTrans.comp_app_assoc, T.functor.map_comp,
        NatTrans.comp_app_assoc]
      have h2 := T.balancing_naturality f (ihomMap ih g) (𝟙 p)
      simp only [MonoidalRightAction.actionHom_def, T.functor.map_comp, NatTrans.comp_app,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
        MonoidalLeftAction.actionHom_id] at h2
      rw [reassoc_of% h2, ← (T.functor.obj x').map_comp, ihomMap_ev,
        (T.functor.obj x').map_comp, ← NatTrans.naturality_assoc])
    (fun x c n => hπbal x c n)
  have : PreservesFiniteColimits G := hG.2.2
  refine isSemisimple_of_retract_comp k G H ι π (hT.natTrans_ext hab isRightExactLinear_id
    isRightExactLinear_id fun x n => ?_)
  rw [NatTrans.comp_app, hι, hπ]
  simp only [θ, π₀, Category.assoc]
  rw [← NatTrans.comp_app_assoc, ← T.functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Iso.inv_hom_id_assoc,
    ← (T.functor.obj x).map_comp, hσ, CategoryTheory.Functor.map_id]
  rfl

end TensorCat
