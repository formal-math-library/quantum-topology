/-
The unit of the canonical algebra of a fusion category has a retraction.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.HopfFreeSwap
import Canon.Lemmas.TensorCat.UnitPairing

/-!
# The unit of the canonical algebra splits

Let `T` be a fusion category and `P = T ⊠ Tᵐᵒᵖ` its enveloping category, acting on `T` by
tensoring on the two sides. The unit `𝟙 ⟶ A` of the canonical algebra `A` of `T`, the internal
endomorphisms of `𝟙` for this action, has a retraction.

For `Y` in `T` let `a i : 𝟙 ⟶ Y` and `b i : Y ⟶ 𝟙` be dual bases. The morphisms
`∑ i, (𝟙 ⊗ a i) ⊠ b i : X ⊠ Y ⟶ (X ⊗ Y) ⊠ 𝟙` are natural in `X` and `Y`, so that they extend to
morphisms `p ⟶ (p ⊙ₗ 𝟙) ⊠ 𝟙` natural in the object `p` of `P`. At `p = A`, followed by the
evaluation `A ⊙ₗ 𝟙 ⟶ 𝟙`, they are the retraction.

## Main results

* `TensorCat.exists_sum_unit`: dual bases of the morphisms from and to the unit object.
* `TensorCat.exists_retraction_one`: the retraction.
* `TensorCat.exists_one_comp_eq_smul`: a Frobenius form of the canonical algebra does not vanish on
  the unit.
-/

universe w v₁ u₁ v₃ u₃

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction

section Unit

variable (k : Type w) [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [IsFusion k T]

include k in
/-- An object `Y` of a fusion category has finitely many morphisms `a i : 𝟙 ⟶ Y` and
`b i : Y ⟶ 𝟙` such that `∑ i, b i ≫ a i` fixes every morphism from or to the unit object. -/
theorem exists_sum_unit (Y : T) : ∃ (n : ℕ) (a : Fin n → (𝟙_ T ⟶ Y)) (b : Fin n → (Y ⟶ 𝟙_ T)),
    (∀ f : 𝟙_ T ⟶ Y, ∑ i, (f ≫ b i) ≫ a i = f) ∧ ∀ f : Y ⟶ 𝟙_ T, ∑ i, b i ≫ a i ≫ f = f := by
  classical
  have := IsLocallyFinite.hasKernels k T
  have := IsFusion.simple_unit k T
  obtain ⟨n, S, β, hS, ⟨hβ⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
  have h : ∀ i, ∃ (u : 𝟙_ T ⟶ S i) (v : S i ⟶ 𝟙_ T),
      (∀ f : 𝟙_ T ⟶ S i, (f ≫ v) ≫ u = f) ∧ ∀ f : S i ⟶ 𝟙_ T, v ≫ u ≫ f = f := by
    intro i
    have := hS i
    by_cases hi : Nonempty (S i ≅ 𝟙_ T)
    · obtain ⟨j⟩ := hi
      exact ⟨j.inv, j.hom, fun f => by simp, fun f => by simp⟩
    · refine ⟨0, 0, fun f => ?_, fun f => ?_⟩
      · by_contra hf
        have := isIso_of_hom_simple (f := f) fun h0 => hf (by rw [h0, comp_zero])
        exact hi ⟨(asIso f).symm⟩
      · by_contra hf
        have := isIso_of_hom_simple (f := f) fun h0 => hf (by rw [h0, zero_comp])
        exact hi ⟨asIso f⟩
  choose u v hu hv using h
  refine ⟨n, fun i => u i ≫ β.ι i ≫ e.inv, fun i => e.hom ≫ β.π i ≫ v i, fun f => ?_, fun f => ?_⟩
  · calc _ = ∑ i, f ≫ e.hom ≫ (β.π i ≫ β.ι i) ≫ e.inv := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 := hu i (f ≫ e.hom ≫ β.π i)
          simp only [Category.assoc] at h1 ⊢
          rw [reassoc_of% h1]
      _ = f := by
          rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
            IsBilimit.total hβ]
          simp
  · calc _ = ∑ i, e.hom ≫ (β.π i ≫ β.ι i) ≫ e.inv ≫ f := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 := hv i (β.ι i ≫ e.inv ≫ f)
          simp only [Category.assoc] at h1 ⊢
          rw [h1]
      _ = f := by
          rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hβ]
          simp

end Unit

section Retraction

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T] [IsFusion k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] [MonoidalLeftAction P T]
  {E : EnvelopingCategory k T P}

/-- There are morphisms `p ⟶ (p ⊙ₗ 𝟙) ⊠ 𝟙`, natural in the object `p` of the enveloping category
of a fusion category, of which the one at `𝟙 ⊠ 𝟙` is an isomorphism. -/
theorem exists_natTrans_actionRight (hE : E.IsNaturalAction) :
    ∃ N : 𝟭 P ⟶ actionRight P (𝟙_ T) ⋙ E.tensor.flip.obj (𝟙_ T),
      IsIso (N.app ((E.tensor.obj (𝟙_ T)).obj (𝟙_ T))) := by
  obtain ⟨hR, φ, -⟩ := hE
  choose n a b ha hb using exists_sum_unit k (T := T)
  obtain ⟨_, _, _⟩ := hR (𝟙_ T)
  have _ : ∀ X, (E.tensor.obj X).Additive := fun X => (E.tensor_left X).fst
  have _ : ∀ X, (E.tensor.obj X).Linear k := fun X => (E.tensor_left X).snd.1
  have _ : ∀ Y, (E.tensor.flip.obj Y).Additive := fun Y => (E.tensor_right Y).fst
  have _ : ∀ Y, (E.tensor.flip.obj Y).Linear k := fun Y => (E.tensor_right Y).snd.1
  let F : T → T ⥤ T := fun X => E.tensor.obj X ⋙ actionRight P (𝟙_ T)
  have _ : ∀ X, (F X).Additive := fun X => inferInstanceAs (_ ⋙ _).Additive
  have _ : ∀ X, (F X).Linear k := fun X => inferInstanceAs ((_ ⋙ _).Linear k)
  choose s hs using fun f : 𝟙_ T ⟶ 𝟙_ T => show ∃ s : k, f = s • 𝟙 _ from
    ((IsFusion.unit_end (k := k) (C := T)).2 f).imp fun r h => by
      rw [← h, Algebra.algebraMap_eq_smul_one]
      rfl
  have hs₁ : ∀ {Y : T} (f : Y ⟶ 𝟙_ T) (z : 𝟙_ T ⟶ 𝟙_ T), f ≫ z = s z • f := fun f z => by
    conv_lhs => rw [hs z, Linear.comp_smul, Category.comp_id]
  have hs₂ : ∀ {Y : T} (f : 𝟙_ T ⟶ Y) (z : 𝟙_ T ⟶ 𝟙_ T), z ≫ f = s z • f := fun f z => by
    conv_lhs => rw [hs z, Linear.smul_comp, Category.id_comp]
  have key : ∀ {V V' W W' : T} (p : V ≅ W) (q : V' ≅ W') (u : V ⟶ V') (f : W ⟶ W'),
      u ≫ q.hom = p.hom ≫ f → f ≫ q.inv = p.inv ≫ u := by
    intro V V' W W' p q u f h
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  let l : ∀ X : T, X ⟶ (F X).obj (𝟙_ T) := fun X =>
    (EnvelopingCategory.leftActionUnitIso φ X).inv
  have hl : ∀ {X X' : T} (f : X ⟶ X'), f ≫ l X' =
      l X ≫ (actionRight P (𝟙_ T)).map ((E.tensor.flip.obj (𝟙_ T)).map f) := fun f =>
    key _ _ _ _ (EnvelopingCategory.leftActionUnitIso_naturality φ f)
  let m : ∀ X Y : T, (E.tensor.obj X).obj Y ⟶ (E.tensor.obj ((F X).obj Y)).obj (𝟙_ T) :=
    fun X Y => ∑ i, (E.tensor.flip.obj Y).map (l X ≫ (F X).map (a Y i)) ≫
      (E.tensor.obj _).map (b Y i)
  have hX : ∀ {X X' : T} (f : X ⟶ X') (Y : T), (E.tensor.flip.obj Y).map f ≫ m X' Y =
      m X Y ≫ (E.tensor.flip.obj (𝟙_ T)).map ((actionRight P (𝟙_ T)).map
        ((E.tensor.flip.obj Y).map f)) := by
    intro X X' f Y
    have h1 : ∀ i, f ≫ l X' ≫ (F X').map (a Y i) =
        (l X ≫ (F X).map (a Y i)) ≫
          (actionRight P (𝟙_ T)).map ((E.tensor.flip.obj Y).map f) := fun i => by
      rw [reassoc_of% (hl f), Category.assoc]
      congr 1
      exact (Functor.map_comp _ _ _).symm.trans
        ((congrArg _ ((E.tensor.map f).naturality _).symm).trans (Functor.map_comp _ _ _))
    simp only [m, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Functor.map_comp_assoc, h1, Functor.map_comp, Category.assoc, Category.assoc]
    congr 1
    exact ((E.tensor.map _).naturality _).symm
  have hY : ∀ (X : T) {Y Y' : T} (g : Y ⟶ Y'), (E.tensor.obj X).map g ≫ m X Y' =
      m X Y ≫ (E.tensor.flip.obj (𝟙_ T)).map ((F X).map g) := by
    intro X Y Y' g
    have h1 : ∀ j, g ≫ b Y' j = ∑ i, s (a Y i ≫ g ≫ b Y' j) • b Y i := fun j =>
      (hb Y _).symm.trans (Finset.sum_congr rfl fun i _ => hs₁ _ _)
    have h2 : ∀ i, a Y i ≫ g = ∑ j, s (a Y i ≫ g ≫ b Y' j) • a Y' j := fun i =>
      (ha Y' _).symm.trans (Finset.sum_congr rfl fun j _ =>
        (congrArg (· ≫ a Y' j) (Category.assoc _ _ _)).trans (hs₂ _ _))
    have h3 : ∀ j, (E.tensor.obj X).map g ≫
        (E.tensor.flip.obj Y').map (l X ≫ (F X).map (a Y' j)) ≫ (E.tensor.obj _).map (b Y' j) =
        ∑ i, s (a Y i ≫ g ≫ b Y' j) • ((E.tensor.flip.obj Y).map (l X ≫ (F X).map (a Y' j)) ≫
          (E.tensor.obj _).map (b Y i)) := fun j => by
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) ((E.tensor.map _).naturality g)).trans ?_
      rw [Category.assoc, ← Functor.map_comp]
      conv_lhs => rw [h1 j]
      simp only [Functor.map_sum, Functor.map_smul, Preadditive.comp_sum, Linear.comp_smul]
      rfl
    have h4 : ∀ i, ((E.tensor.flip.obj Y).map (l X ≫ (F X).map (a Y i)) ≫
        (E.tensor.obj _).map (b Y i)) ≫ (E.tensor.flip.obj (𝟙_ T)).map ((F X).map g) =
        ∑ j, s (a Y i ≫ g ≫ b Y' j) • ((E.tensor.flip.obj Y).map (l X ≫ (F X).map (a Y' j)) ≫
          (E.tensor.obj _).map (b Y i)) := fun i => by
      rw [Category.assoc]
      refine (congrArg (_ ≫ ·) ((E.tensor.map _).naturality _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (Functor.map_comp (E.tensor.flip.obj Y) _ _).symm).trans ?_
      rw [Category.assoc, ← Functor.map_comp]
      conv_lhs => rw [h2 i]
      simp only [Functor.map_sum, Functor.map_smul, Preadditive.comp_sum, Linear.comp_smul,
        Preadditive.sum_comp, Linear.smul_comp]
    simp only [m, Preadditive.comp_sum, Preadditive.sum_comp, h3, h4]
    exact Finset.sum_comm
  let τ : E.tensor ⋙ (Functor.whiskeringRight T P P).obj (𝟭 P) ⟶
      E.tensor ⋙ (Functor.whiskeringRight T P P).obj
        (actionRight P (𝟙_ T) ⋙ E.tensor.flip.obj (𝟙_ T)) :=
    { app := fun X => { app := m X, naturality := fun Y Y' g => hY X g }
      naturality := fun X X' f => by
        ext Y
        exact hX f Y }
  obtain ⟨N, hN⟩ := (E.fullyFaithful P (𝟭 P) (actionRight P (𝟙_ T) ⋙ E.tensor.flip.obj (𝟙_ T))
    ⟨inferInstance, inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance, have := (E.tensor_right (𝟙_ T)).snd.2; inferInstance⟩).2 τ
  refine ⟨N, ?_⟩
  have h1 : N.app ((E.tensor.obj (𝟙_ T)).obj (𝟙_ T)) = m (𝟙_ T) (𝟙_ T) :=
    congrArg (fun t => (t.app (𝟙_ T)).app (𝟙_ T)) hN
  have h2 : m (𝟙_ T) (𝟙_ T) = (E.tensor.flip.obj (𝟙_ T)).map (l (𝟙_ T)) := by
    have h3 : ∀ i, l (𝟙_ T) ≫ (F (𝟙_ T)).map (a (𝟙_ T) i) = s (a (𝟙_ T) i) • l (𝟙_ T) :=
      fun i => by
        conv_lhs => rw [hs (a (𝟙_ T) i), Functor.map_smul, CategoryTheory.Functor.map_id,
          Linear.comp_smul, Category.comp_id]
    have h4 : 𝟙 (𝟙_ T) = ∑ i, s (a (𝟙_ T) i) • b (𝟙_ T) i :=
      (hb _ _).symm.trans (Finset.sum_congr rfl fun i _ => by rw [Category.comp_id, hs₁])
    conv_rhs => rw [← Category.comp_id ((E.tensor.flip.obj (𝟙_ T)).map (l (𝟙_ T)))]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((congrArg _ h4).symm.trans
      (CategoryTheory.Functor.map_id (E.tensor.obj ((F (𝟙_ T)).obj (𝟙_ T))) (𝟙_ T))))
    simp only [m, h3, Functor.map_sum, Functor.map_smul, Preadditive.comp_sum, Linear.comp_smul,
      Linear.smul_comp]
  rw [h1, h2]
  have : IsIso (l (𝟙_ T)) := (EnvelopingCategory.leftActionUnitIso φ (𝟙_ T)).isIso_inv
  infer_instance

variable [HasInternalHom P T]

/-- The unit `𝟙 ⟶ A` of the canonical algebra `A` of a fusion category has a retraction. -/
theorem exists_retraction_one (hE : E.IsNaturalAction) :
    ∃ r : (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ⟶ 𝟙_ P,
      (MonObj.one : 𝟙_ P ⟶ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫ r = 𝟙 _ := by
  obtain ⟨N, hN⟩ := exists_natTrans_actionRight hE
  let _ := E.tensorMonoidal
  let e : 𝟙_ P ≅ (E.tensor.obj (𝟙_ T)).obj (𝟙_ T) :=
    Functor.Monoidal.εIso ((𝟭 T).prod (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
  let ev : (actionRight P (𝟙_ T)).obj ((internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⟶ 𝟙_ T :=
    internalHomEv P (𝟙_ T) (𝟙_ T)
  let u : (actionRight P (𝟙_ T)).obj (𝟙_ P) ≅ 𝟙_ T := λₗ (𝟙_ T)
  have h1 : (actionRight P (𝟙_ T)).map MonObj.one ≫ ev = u.hom :=
    ((internalHomAdjunction P (𝟙_ T)).homEquiv_counit _ _ _).symm.trans
      (Equiv.symm_apply_apply _ _)
  let r : (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ⟶ 𝟙_ P :=
    N.app _ ≫ (E.tensor.flip.obj (𝟙_ T)).map ev ≫ e.inv
  have h2 : MonObj.one ≫ r = N.app (𝟙_ P) ≫ (E.tensor.flip.obj (𝟙_ T)).map u.hom ≫ e.inv := by
    rw [← h1, Functor.map_comp, Category.assoc]
    exact N.naturality_assoc _ _
  have := (NatTrans.isIso_app_iff_of_iso N e).2 hN
  have : IsIso (MonObj.one ≫ r) := by
    rw [h2]
    infer_instance
  exact ⟨r ≫ inv (MonObj.one ≫ r), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

/-- Every morphism from the unit object to the canonical algebra of a fusion category is a
multiple of the unit of the algebra. -/
theorem exists_eq_smul_one (hE : E.IsNaturalAction)
    (g : 𝟙_ P ⟶ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) : ∃ s : k, g = s • MonObj.one := by
  obtain ⟨_, _, _⟩ := hE.1 (𝟙_ T)
  let L := internalHomAdjunction P (𝟙_ T)
  let u : (actionRight P (𝟙_ T)).obj (𝟙_ P) ≅ 𝟙_ T := λₗ (𝟙_ T)
  have h1 : (L.homEquiv _ _).symm MonObj.one = u.hom := Equiv.symm_apply_apply _ _
  obtain ⟨s, hs⟩ := (IsFusion.unit_end (k := k) (C := T)).2 (u.inv ≫ (L.homEquiv _ _).symm g)
  refine ⟨s, (L.homEquiv _ _).symm.injective ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, Iso.eq_inv_comp] at hs
  rw [← hs, L.homEquiv_counit, Functor.map_smul, Linear.smul_comp, ← L.homEquiv_counit, h1,
    Linear.comp_smul]
  exact congrArg _ (Category.comp_id _)

variable [RightRigidCategory P]

/-- A Frobenius form `l` of the canonical algebra `A` of a fusion category, that is a morphism
`A ⟶ 𝟙` for which `mul ≫ l` is the pairing of an isomorphism of `A` with its dual, does not
vanish on the unit of `A`. -/
theorem exists_one_comp_eq_smul (hE : E.IsNaturalAction)
    (l : (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ⟶ 𝟙_ P)
    (w : (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ≅
      (((internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))ᘁ : P))
    (hw : w.hom ▷ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ≫ ε_ _ _ = MonObj.mul ≫ l) :
    ∃ a : k, a ≠ 0 ∧
      (MonObj.one : 𝟙_ P ⟶ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫ l = a • 𝟙 (𝟙_ P) := by
  obtain ⟨r, hr⟩ := exists_retraction_one hE
  have h : ∀ {A : P} (r : A ⟶ 𝟙_ P), ∃ f : 𝟙_ P ⟶ (Aᘁ : P), f ▷ A ≫ ε_ A _ = (λ_ A).hom ≫ r :=
    fun {A} r => ⟨tensorRightHomEquiv _ _ (Aᘁ : P) (𝟙_ P) ((λ_ A).hom ≫ r) ≫ (λ_ _).hom,
      (tensorRightHomEquiv _ _ (Aᘁ : P) (𝟙_ P)).injective (by
        rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, Category.assoc, Iso.hom_inv_id,
          Category.comp_id])⟩
  obtain ⟨f, hf⟩ := h r
  obtain ⟨s, hs⟩ := exists_eq_smul_one hE (f ≫ w.inv)
  rw [Iso.comp_inv_eq, Linear.smul_comp] at hs
  rw [hs, MonoidalLinear.smul_whiskerRight, comp_whiskerRight, Linear.smul_comp, Category.assoc,
    hw, MonObj.one_mul_assoc, ← Linear.comp_smul, cancel_epi] at hf
  rw [← hf, Linear.comp_smul] at hr
  by_cases h0 : s = 0
  · rw [h0, zero_smul] at hr
    exact ⟨1, one_ne_zero, by rw [← hr, smul_zero, ← Category.comp_id (_ ≫ l), ← hr, comp_zero]⟩
  · exact ⟨s⁻¹, inv_ne_zero h0, by rw [← hr, smul_smul, inv_mul_cancel₀ h0, one_smul]⟩

end Retraction

end TensorCat
