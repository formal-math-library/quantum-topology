import Canon.Other.Proofs.Category.AbelianCategory
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Small
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.OfDetectors
import Canon.Other.Proofs.Lemmas.Category.RegularModule
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Existence

/-!
# The module functors into a multifusion category form a finite semisimple category

For a cocomplete multifusion category `C` and a module category `M` over it which is the
ind-completion of a finite semisimple category, the cocontinuous module functors from `M` to `C`
again form the ind-completion of a finite semisimple category: internal morphisms out of the
simple objects of `M` are its simple objects.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 7.10.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u₁ u₂

attribute [local instance] MonoidalCategory.selfLeftAction

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsIndMultifusionCategory k C]
  {M : Type u₂} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
  [MonoidalLeftAction C M]
  (hMr : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m))
  (hMl : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M c))

include hMl in
/-- A morphism of module functors into the acting category is invertible if it is bijective on
morphisms from the unit into the values at simple objects. -/
theorem isIso_of_bijective_unit {F G : CocontinuousModuleFunctor k C M C} (α : F ⟶ G)
    (h : ∀ S : M, Simple S →
      Function.Bijective fun x : 𝟙_ C ⟶ F.obj.functor.obj S ↦ x ≫ app α S) : IsIso α := by
  classical
  have hc : ∀ m : M, IsFinitelyPresentable.{v} m →
      Function.Bijective fun x : 𝟙_ C ⟶ F.obj.functor.obj m ↦ x ≫ app α m := fun m hm ↦ by
    obtain ⟨ι, _, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ :=
      (IsIndFiniteSemisimple.isFinitelyPresentable_iff_exists_cofan k m).1 hm
    have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
    have := IsIndFiniteSemisimple.hasColimits k (M := M)
    have := isFinitelyPresentable_of_cofan hc fun i ↦
      IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hf i)
    obtain ⟨t, ht⟩ := exists_finset_eq_sum_cofanProj hc (𝟙 c.pt)
    let p := fun i ↦ a.inv ≫ cofanProj hc i
    let q := fun i ↦ c.inj i ≫ a.hom
    have hid : 𝟙 m = ∑ i ∈ t, p i ≫ q i := by
      have h1 := a.inv ≫= ht =≫ a.hom
      simp only [Category.id_comp, Iso.inv_hom_id, Preadditive.sum_comp,
        Preadditive.comp_sum, Category.assoc] at h1
      simpa [p, q] using h1
    have hnat : ∀ {m m' : M} (y : m ⟶ m'),
        F.obj.functor.map y ≫ app α m' = app α m ≫ G.obj.functor.map y :=
      fun y ↦ α.hom.natTrans.naturality y
    refine ⟨fun x x' e ↦ ?_, fun y ↦ ?_⟩
    · rw [← Category.comp_id x, ← Category.comp_id x', ← F.obj.functor.map_id, hid,
        Functor.map_sum, Preadditive.comp_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) ((h _ (hf i)).1 ?_)
      change (x ≫ _) ≫ _ = (x' ≫ _) ≫ _
      rw [Category.assoc, hnat, Category.assoc, hnat, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) e
    · choose x hx using fun i ↦ (h _ (hf i)).2 (y ≫ G.obj.functor.map (p i))
      refine ⟨∑ i ∈ t, x i ≫ F.obj.functor.map (q i), ?_⟩
      change (∑ i ∈ t, x i ≫ F.obj.functor.map (q i)) ≫ app α m = y
      rw [Preadditive.sum_comp]
      conv_rhs => rw [← Category.comp_id y, ← G.obj.functor.map_id, hid, Functor.map_sum,
        Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Category.assoc, hnat, ← Category.assoc, show x i ≫ app α (f i) = _ from hx i]
      simp
  have hs : ∀ S : M, Simple S → IsIso (app α S) := fun S hS ↦
    IsIndFiniteSemisimple.isIso_of_bijective_simple k (app α S) fun c hcs ↦ by
      have hcp := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) c hcs
      have hSp := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) S hS
      obtain ⟨⟨_⟩, -⟩ := IsIndMultifusionCategory.hasDuals_of_compact (k := k) c hcp
      have := IsIndMultifusionCategory.isFinitelyPresentable_leftDual k c
      have hb := hc _ (isFinitelyPresentable_actionObj (k := k) hMl (ᘁc) S)
      let E : ∀ Y : CocontinuousModuleFunctor k C M C,
          (c ⟶ Y.obj.functor.obj S) ≃ (𝟙_ C ⟶ Y.obj.functor.obj ((ᘁc) ⊙ₗ S)) := fun Y ↦
        ((ρ_ c).symm.homCongr (Iso.refl _)).trans ((tensorLeftHomEquiv (𝟙_ C) (ᘁc) c _).trans
          ((Iso.refl _).homCongr (Functor.LeftLinear.μₗIso Y.obj.functor (ᘁc) S)))
      have hE : ∀ x : c ⟶ F.obj.functor.obj S,
          E G (x ≫ app α S) = E F x ≫ app α ((ᘁc) ⊙ₗ S) := fun x ↦ by
        simp only [E, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom,
          Category.id_comp, Category.comp_id, Iso.symm_inv]
        rw [← Category.assoc, tensorLeftHomEquiv_naturality, Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (app_μₗ α (ᘁc) S).symm
      refine ⟨fun x x' e ↦ (E F).injective (hb.1 ?_), fun y ↦ ?_⟩
      · change E F x ≫ _ = E F x' ≫ _
        rw [← hE, ← hE]
        exact congrArg (E G) e
      · obtain ⟨x, hx⟩ := hb.2 (E G y)
        refine ⟨(E F).symm x, (E G).injective ?_⟩
        rw [hE, Equiv.apply_symm_apply]
        exact hx
  exact isIso_of_isIso_app α fun m ↦
    IsIndFiniteSemisimple.isIso_app k α.hom.natTrans hs m

variable {g : M} {U : M ⥤ C} (adj : MonoidalLeftAction.actionRight C g ⊣ U)

omit [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsIndMultifusionCategory k C] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M] in
/-- Every morphism from the unit into a value of `U · ⊗ 𝟙` comes from a morphism out of `g`. -/
theorem exists_eq_unit_comp {m : M} (x : 𝟙_ C ⟶ U.obj m ⊗ 𝟙_ C) :
    ∃ e : g ⟶ m, x = ((λ_ (𝟙_ C)).inv ≫ InternalEnd.one adj ▷ 𝟙_ C) ≫ U.map e ▷ 𝟙_ C := by
  refine ⟨(λₗ g).inv ≫ (x ≫ (ρ_ (U.obj m)).hom) ⊵ₗ g ≫ InternalEnd.ev adj m, ?_⟩
  rw [← cancel_mono (ρ_ (U.obj m)).hom, Category.assoc, Category.assoc, rightUnitor_naturality,
    rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]
  refine InternalEnd.ext adj ?_
  simp only [comp_actionHomLeft, Category.assoc, InternalEnd.map_ev, InternalEnd.one_ev_assoc,
    Iso.hom_inv_id_assoc]

include hMr hMl in
/-- The cocontinuous module functors from `M` to `C`, with small spaces of morphisms, form the
ind-completion of a finite semisimple category. -/
theorem exists_isIndFiniteSemisimple [IsBilinearAction k C C]
    [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)] :
    ∃ h : IsAbelianCategory (ShrinkHoms (CocontinuousModuleFunctor k C M C)),
      letI := h.abelian
      IsIndFiniteSemisimple k (ShrinkHoms (CocontinuousModuleFunctor k C M C)) := by
  classical
  let N := CocontinuousModuleFunctor k C M C
  let E := ShrinkHoms.equivalence N
  have := IsIndFiniteSemisimple.hasColimits k (M := C)
  have hshape : ∀ (J : Type v) [Category.{v} J], HasColimitsOfShape J N := fun J _ ↦
    have : ∀ c : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft C c) := fun c ↦
      have := IsIndMultifusionCategory.preservesColimits_tensorLeft (k := k) c
      inferInstanceAs (PreservesColimitsOfShape J (tensorLeft c))
    hasColimitsOfShape
  have : HasColimitsOfSize.{v, v} N := ⟨fun J _ ↦ hshape J⟩
  have : HasColimitsOfSize.{v, v} (ShrinkHoms N) :=
    Adjunction.has_colimits_of_equivalence E.inverse
  have : HasColimitsOfSize.{0, 0} (ShrinkHoms N) :=
    hasSmallestColimitsOfHasColimits (ShrinkHoms N)
  obtain ⟨m, r, hr, hrep, hne⟩ : ∃ (m : ℕ) (r : Fin m → M), (∀ s, Simple (r s)) ∧
      (∀ S : M, Simple S → ∃ s, Nonempty (r s ≅ S)) ∧ ∀ s t, Nonempty (r s ≅ r t) → s = t := by
    have := IsIndFiniteSemisimple.finite_simpleClass (k := k) (M := M)
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimpleClass M)
    refine ⟨m, fun s ↦ (e.symm s).rep, fun _ ↦ inferInstance, fun S hS ↦
      ⟨e (SimpleClass.mk S), ?_⟩, fun s t he ↦ e.symm.injective ?_⟩
    · obtain ⟨i⟩ := IsIndFiniteSemisimple.nonempty_iso_rep S
      exact ⟨eqToIso (congrArg SimpleClass.rep (e.symm_apply_apply _)) ≪≫ i⟩
    · rw [← SimpleClass.mk_rep (e.symm s), ← SimpleClass.mk_rep (e.symm t)]
      exact SimpleClass.mk_eq_mk_iff.2 he
  have hex := fun s ↦
    have := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hr s)
    exists_internalHom hMr hMl (r s)
  choose U adj hcp hU htau using hex
  have := htau
  have hC : ∀ x : C,
      IsCocontinuousLinear k (MonoidalLeftAction.actionRight C x : C ⥤ C) := fun x ↦
    ⟨inferInstanceAs (tensorRight x).Additive, inferInstanceAs ((tensorRight x).Linear k),
      IsIndMultifusionCategory.preservesColimits_tensorRight (k := k) x⟩
  let A := fun j ↦ (freeAdjunction (adj j) (hU j) hC).comp E.toAdjunction
  let P : Fin m → ShrinkHoms N := fun j ↦ (freeFunctor (adj j) (hU j) hC ⋙ E.functor).obj (𝟙_ C)
  let R := fun j ↦ E.inverse ⋙ forget k C M C ⋙ (evaluation M C).obj (r j)
  have hR : ∀ {j} {X Y : ShrinkHoms N} (f : X ⟶ Y) (z : P j ⟶ X),
      (A j).homEquiv (𝟙_ C) Y (z ≫ f) = (A j).homEquiv (𝟙_ C) X z ≫ (R j).map f :=
    fun f z ↦ (A _).homEquiv_naturality_right z f
  have : E.inverse.Additive := inferInstanceAs (ShrinkHoms.inverse N).Additive
  have hRadd : ∀ j, (R j).Additive := fun j ↦ ⟨fun {X Y f f'} ↦
    congrArg (fun t ↦ app t (r j)) ((E.inverse).map_add (f := f) (g := f'))⟩
  have hRlin : ∀ j {X Y : ShrinkHoms N} (c : k) (f : X ⟶ Y),
      (R j).map (c • f) = c • (R j).map f := fun j X Y c f ↦
    congrArg (fun t ↦ app t (r j)) (inverse_map_smul c f)
  let lin : ∀ j (X : ShrinkHoms N), (P j ⟶ X) →ₗ[k] (𝟙_ C ⟶ (R j).obj X) := fun j X ↦
    { toFun := fun z ↦ (A j).homEquiv (𝟙_ C) X z
      map_add' := fun z z' ↦ by
        have := hRadd j
        simp only [Adjunction.homEquiv_unit]
        change (A j).unit.app _ ≫ (R j).map (z + z') =
          (A j).unit.app _ ≫ (R j).map z + (A j).unit.app _ ≫ (R j).map z'
        rw [(R j).map_add, Preadditive.comp_add]
      map_smul' := fun c z ↦ by
        simp only [Adjunction.homEquiv_unit]
        change (A j).unit.app _ ≫ (R j).map (c • z) = c • ((A j).unit.app _ ≫ (R j).map z)
        rw [hRlin, Linear.comp_smul] }
  let u : ∀ i, 𝟙_ C ⟶ (U i).obj (r i) ⊗ 𝟙_ C := fun i ↦
    (λ_ (𝟙_ C)).inv ≫ InternalEnd.one (adj i) ▷ 𝟙_ C
  have hu : ∀ i, (A i).homEquiv (𝟙_ C) (P i) (𝟙 _) = u i := fun i ↦ by
    have h : E.toAdjunction.homEquiv (free (adj i) (hU i) hC (𝟙_ C)) (P i) (𝟙 _) = 𝟙 _ :=
      (Adjunction.homEquiv_id _ _).trans rfl
    simp only [A, Adjunction.comp_homEquiv, Equiv.trans_apply]
    erw [h]
    simp only [freeAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
    change (λ_ (𝟙_ C)).inv ≫ InternalEnd.one (adj i) ▷ 𝟙_ C ≫
      𝟙 ((U i).obj (r i) ⊗ 𝟙_ C) = u i
    rw [Category.comp_id]
  let el : ∀ i j, (r j ⟶ r i) →ₗ[k] (𝟙_ C ⟶ (U j).obj (r i) ⊗ 𝟙_ C) := fun i j ↦
    { toFun := fun e ↦
        ((λ_ (𝟙_ C)).inv ≫ InternalEnd.one (adj j) ▷ 𝟙_ C) ≫ (U j).map e ▷ 𝟙_ C
      map_add' := fun e e' ↦ by
        have := (hU j).additive
        rw [Functor.map_add, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]
      map_smul' := fun c e ↦ by
        have := (hU j).linear
        rw [Functor.map_smul, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
          RingHom.id_apply] }
  have hel : ∀ i j, Function.Surjective (el i j) := fun i j x ↦ by
    obtain ⟨e, he⟩ := exists_eq_unit_comp (adj j) (m := r i) x
    exact ⟨e, he.symm⟩
  have horth : ∀ i j, i ≠ j → ∀ f : P i ⟶ P j, f = 0 := fun i j hij f ↦ by
    refine (A i).homEquiv (𝟙_ C) _ |>.injective ?_
    obtain ⟨e, he⟩ := hel i j ((A i).homEquiv (𝟙_ C) (P j) f)
    have e0 : e = 0 := by
      by_contra h
      have := hr i
      have := hr j
      have := isIso_of_hom_simple (f := e) h
      exact hij (hne _ _ ⟨(asIso e).symm⟩)
    rw [e0, map_zero] at he
    exact he.symm.trans (map_zero (lin i (P j))).symm
  have hiso : ∀ {X Y : ShrinkHoms N} (f : X ⟶ Y),
      (∀ j, Function.Bijective fun h : P j ⟶ X ↦ h ≫ f) → IsIso f := fun {X Y} f hf ↦ by
    have : IsIso (E.inverse.map f) := isIso_of_bijective_unit hMl _ fun S hS ↦ by
      obtain ⟨j, ⟨e⟩⟩ := hrep S hS
      have hj : Function.Bijective fun x : 𝟙_ C ⟶ (R j).obj X ↦ x ≫ (R j).map f := by
        have : (fun x : 𝟙_ C ⟶ (R j).obj X ↦ x ≫ (R j).map f) =
            (A j).homEquiv _ Y ∘ (fun h : P j ⟶ X ↦ h ≫ f) ∘ ((A j).homEquiv _ X).symm := by
          funext x
          simp only [Function.comp_apply]
          rw [hR, Equiv.apply_symm_apply]
        rw [this]
        exact ((A j).homEquiv _ Y).bijective.comp
          ((hf j).comp ((A j).homEquiv _ X).symm.bijective)
      let eX := (E.inverse.obj X).obj.functor.mapIso e
      let eY := (E.inverse.obj Y).obj.functor.mapIso e
      have hn : app (E.inverse.map f) (r j) ≫ eY.hom = eX.hom ≫ app (E.inverse.map f) S :=
        ((E.inverse.map f).hom.natTrans.naturality e.hom).symm
      have : (fun x : 𝟙_ C ⟶ (E.inverse.obj X).obj.functor.obj S ↦
          x ≫ app (E.inverse.map f) S) =
          (Iso.refl _).homCongr eY ∘ (fun x : 𝟙_ C ⟶ (R j).obj X ↦ x ≫ (R j).map f) ∘
            ((Iso.refl _).homCongr eX).symm := by
        funext x
        change _ = (Iso.refl (𝟙_ C)).inv ≫
          (((Iso.refl (𝟙_ C)).hom ≫ x ≫ eX.inv) ≫ app (E.inverse.map f) (r j)) ≫ eY.hom
        simp [hn]
      rw [this]
      exact (Equiv.bijective _).comp (hj.comp (Equiv.bijective _))
    exact isIso_of_reflects_iso f E.inverse
  have hfin : ∀ i j, Module.Finite k (P i ⟶ P j) := fun i j ↦ by
    have := IsIndFiniteSemisimple.finiteDimensional_hom (k := k) _ _ (hr j) (hr i)
    have : Module.Finite k (𝟙_ C ⟶ (R i).obj (P j)) :=
      Module.Finite.of_surjective (el i j) (hel i j)
    exact Module.Finite.of_injective (lin i (P j)) ((A i).homEquiv _ _).injective
  refine exists_isIndFiniteSemisimple_of_detectors k P (fun j ↦ ?_) (fun j ↦ ?_) (fun j f hf ↦ ?_)
    horth hiso hfin
  · have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
    have : (R j).IsCardinalAccessible Cardinal.aleph0.{v} := ⟨fun J _ _ ↦
      have : ∀ c : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft C c) := fun c ↦
        have := IsIndMultifusionCategory.preservesColimits_tensorLeft (k := k) c
        inferInstanceAs (PreservesColimitsOfShape J (tensorLeft c))
      have := preservesColimitsOfShape_evaluation (k := k) (C := C) (L := C) (J := J) (r j)
      inferInstanceAs (PreservesColimitsOfShape J
        (E.inverse ⋙ forget k C M C ⋙ (evaluation M C).obj (r j)))⟩
    have := IsIndFiniteSemisimple.isFinitelyPresentable_unit k (C := C)
      (IsIndMultifusionCategory.preservesColimits_tensorLeft (k := k))
      fun Y hY ↦ (IsIndMultifusionCategory.hasDuals_of_compact (k := k) (C := C) Y hY).2
    exact (A j).isCardinalPresentable_leftAdjoint_obj _ (𝟙_ C)
  · intro h0
    have h1 := congrArg (lin j (P j)) h0
    rw [map_zero] at h1
    have h2 : u j = 0 := (hu j).symm.trans h1
    have h3 : InternalEnd.one (adj j) = 0 := by
      have h4 := (λ_ (𝟙_ C)).hom ≫= h2 =≫ (ρ_ ((U j).obj (r j))).hom
      simpa [u, unitors_equal] using h4
    have := (hMr (r j)).additive
    have := hr j
    refine id_nonzero (r j) ((cancel_epi (λₗ[C] (r j)).hom).1 ?_)
    rw [Category.comp_id, comp_zero, ← InternalEnd.one_ev (adj j), h3]
    exact (congrArg (· ≫ _) ((MonoidalLeftAction.actionRight C (r j)).map_zero _ _)).trans zero_comp
  · refine hiso f fun i ↦ ?_
    rcases ne_or_eq i j with hij | rfl
    · exact ⟨fun a b _ ↦ (horth i j hij a).trans (horth i j hij b).symm,
        fun b ↦ ⟨0, zero_comp.trans (horth i j hij b).symm⟩⟩
    have hinj : Function.Injective fun h : P i ⟶ P i ↦ h ≫ f := fun a b hab ↦ by
      let u' := (A i).homEquiv (𝟙_ C) (P i) (𝟙 _)
      by_contra hne'
      obtain ⟨e, he⟩ := hel i i ((A i).homEquiv (𝟙_ C) (P i) (a - b))
      have he0 : e ≠ 0 := fun h ↦ hne' (sub_eq_zero.1 ((A i).homEquiv _ _ |>.injective (by
        rw [← he, h, map_zero]
        exact (map_zero (lin i (P i))).symm)))
      have := hr i
      have : IsIso e := isIso_of_hom_simple he0
      have hz : u i ≫ (U i).map e ▷ 𝟙_ C ≫ (R i).map f = 0 := by
        have h5 : (A i).homEquiv (𝟙_ C) (P i) ((a - b) ≫ f) = 0 := by
          rw [Preadditive.sub_comp, show a ≫ f = b ≫ f from hab, sub_self]
          exact map_zero (lin i (P i))
        rw [hR, ← he] at h5
        exact (Category.assoc _ _ _).symm.trans h5
      have hn : (U i).map e ▷ 𝟙_ C ≫ (R i).map f = (R i).map f ≫ (U i).map e ▷ 𝟙_ C :=
        (E.inverse.map f).hom.natTrans.naturality e
      have hz' : (u i ≫ (R i).map f) ≫ (U i).map e ▷ 𝟙_ C = 0 :=
        (Category.assoc _ _ _).trans ((congrArg (u i ≫ ·) hn.symm).trans hz)
      have : IsIso ((U i).map e ▷ 𝟙_ C) := inferInstance
      refine hf ((A i).homEquiv (𝟙_ C) (P i) |>.injective ?_)
      have h6 : u i ≫ (R i).map f = 0 :=
        (@cancel_mono C _ _ _ _ ((U i).map e ▷ 𝟙_ C) inferInstance _ _).1
          (hz'.trans zero_comp.symm)
      rw [← Category.id_comp f, hR, hu]
      exact h6.trans (map_zero (lin i (P i))).symm
    let φ : (P i ⟶ P i) →ₗ[k] (P i ⟶ P i) := Linear.rightComp k (P i) f
    have := hfin i i
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := φ)).1 hinj⟩

end Canon.CocontinuousModuleFunctor
