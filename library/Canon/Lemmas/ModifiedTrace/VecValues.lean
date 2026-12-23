/-
Traces and partial traces in finite-dimensional vector spaces, for the trivial twist.
-/
import Canon.Lemmas.TensorCat.VecTrace
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Partial traces of finite-dimensional vector spaces

The symmetric monoidal category `FGModuleCat K` of finite-dimensional vector spaces over a
field `K` has the identity as a ribbon structure (`ModifiedTrace.fgModuleCat_isRibbon_refl`).
With the resulting two-sided duals `TensorCat.twistedPairing (Iso.refl _) W`, this file
computes the traces and partial traces of `Canon.Lemmas.Pivotal.Trace`:

* the right and the left trace of an endomorphism are its trace as a linear map
  (`fgModuleCat_rightTrace`, `fgModuleCat_leftTrace`), bundled as the linear form
  `ModifiedTrace.fgModuleCatTrace`;
* the partial trace of `f ⊗ g` over the factor of `g` is `tr g • f`, on either side
  (`fgModuleCat_rightPartialTrace_tensorHom`, `fgModuleCat_leftPartialTrace_tensorHom`);
* the trace of an endomorphism of `V ⊗ W` is the trace of its right partial trace
  (`fgModuleCat_trace_rightPartialTrace`);
* for the projection `E` of `K²` onto its first coordinate axis, the right partial trace of
  `E ⊗ 𝟙` is `2 • E` and the left one is the identity, and they differ
  (`fgModuleCat_leftPartialTrace_ne_rightPartialTrace`), whereas the two partial traces agree
  on the scalar multiples of an identity;
* the endomorphisms of the unit object, of `K²` and of the zero space, compared with the
  scalars.
-/

open CategoryTheory MonoidalCategory Module

universe v u

namespace ModifiedTrace

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left partial trace of a tensor product `g ⊗ f` over the first factor is `f` followed
by the left trace of `g`, an endomorphism of the unit object acting on the left. -/
theorem leftPartialTrace_tensorHom_eq (X X' : C) [ExactPairing X X'] [ExactPairing X' X]
    {V W : C} (g : X ⟶ X) (f : V ⟶ W) :
    Pivotal.leftPartialTrace X X' (g ⊗ₘ f) =
      f ≫ (λ_ W).inv ≫ Pivotal.leftTrace X X' g ▷ W ≫ (λ_ W).hom := by
  dsimp only [Pivotal.leftPartialTrace, Pivotal.leftTrace]
  rw [tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ (η_ X' X ▷ V ≫ (X' ⊗ X) ◁ f) ⊗≫ (X' ◁ g) ▷ W ⊗≫ ε_ X X' ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

end General

variable (K : Type u) [Field K]

/-! ### The trivial twist -/

/-- The identity is a twist of the symmetric category of finite-dimensional vector spaces. -/
theorem fgModuleCat_isTwist_refl : TensorCat.IsTwist (Iso.refl (𝟭 (FGModuleCat K))) := by
  intro X Y
  simp

/-- The identity is a ribbon structure of the category of finite-dimensional vector spaces. -/
theorem fgModuleCat_isRibbon_refl : TensorCat.IsRibbon (Iso.refl (𝟭 (FGModuleCat K))) :=
  ⟨fgModuleCat_isTwist_refl K, fun X => by
    simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
    exact rightAdjointMate_id⟩

/-! ### Traces -/

/-- The trace of linear maps on the endomorphisms of a finite-dimensional vector space, as a
linear form on the endomorphisms in `FGModuleCat K`. -/
noncomputable def fgModuleCatTrace (V : FGModuleCat K) : (V ⟶ V) →ₗ[K] K where
  toFun f := LinearMap.trace K V f.hom.hom
  map_add' f g := by
    change LinearMap.trace K V (f.hom.hom + g.hom.hom) = _
    rw [map_add]
  map_smul' c f := by
    change LinearMap.trace K V (c • f.hom.hom) = _
    rw [map_smul]
    rfl

/-- The value of `fgModuleCatTrace`. -/
theorem fgModuleCatTrace_apply (V : FGModuleCat K) (f : V ⟶ V) :
    fgModuleCatTrace K V f = LinearMap.trace K V f.hom.hom :=
  rfl

/-- The trace of the identity is the dimension. -/
theorem fgModuleCatTrace_id (V : FGModuleCat K) :
    fgModuleCatTrace K V (𝟙 V) = (Module.finrank K V : K) :=
  LinearMap.trace_id K V

/-- The trace is cyclic across objects. -/
theorem fgModuleCatTrace_comp_comm {V W : FGModuleCat K} (f : V ⟶ W) (g : W ⟶ V) :
    fgModuleCatTrace K V (f ≫ g) = fgModuleCatTrace K W (g ≫ f) :=
  LinearMap.trace_comp_comm' f.hom.hom g.hom.hom

/-- In finite-dimensional vector spaces with the trivial twist, the right trace is the trace of
linear maps. -/
theorem fgModuleCat_rightTrace (W : FGModuleCat K) (g : W ⟶ W) :
    @Pivotal.rightTrace _ _ _ W Wᘁ _ (TensorCat.twistedPairing (Iso.refl _) W) g =
      fgModuleCatTrace K W g • 𝟙 (𝟙_ (FGModuleCat K)) := by
  rw [← TensorCat.ribbonTrace_eq_rightTrace, TensorCat.ribbonTrace_eq_braiding_comp_evaluation,
    fgModuleCatTrace_apply, ← TensorCat.fgModuleCat_loop_braiding K W g]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, Category.comp_id]

/-- In finite-dimensional vector spaces with the trivial twist, the left trace is the trace of
linear maps. -/
theorem fgModuleCat_leftTrace (W : FGModuleCat K) (g : W ⟶ W) :
    @Pivotal.leftTrace _ _ _ W Wᘁ _ (TensorCat.twistedPairing (Iso.refl _) W) g =
      fgModuleCatTrace K W g • 𝟙 (𝟙_ (FGModuleCat K)) := by
  let _ := TensorCat.twistedPairing (Iso.refl (𝟭 (FGModuleCat K))) W
  dsimp only [Pivotal.leftTrace]
  rw [Pivotal.twistedSwap_coevaluation, fgModuleCatTrace_apply,
    ← TensorCat.fgModuleCat_loop_braiding K W g]
  have h : (β_ (Wᘁ : FGModuleCat K) W).inv = (β_ W (Wᘁ : FGModuleCat K)).hom :=
    (SymmetricCategory.braiding_swap_eq_inv_braiding _ _).symm
  simp only [Iso.app_inv, Iso.refl_inv, NatTrans.id_app, Functor.id_obj,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc, h,
    BraidedCategory.braiding_naturality_left_assoc]

/-! ### Partial traces -/

/-- The right partial trace of `f ⊗ g` over the second factor, in finite-dimensional vector
spaces with the trivial twist, is `tr g • f`. -/
theorem fgModuleCat_rightPartialTrace_tensorHom {V V' W : FGModuleCat K} (f : V ⟶ V')
    (g : W ⟶ W) :
    @Pivotal.rightPartialTrace _ _ _ W Wᘁ _ (TensorCat.twistedPairing (Iso.refl _) W) V V'
      (f ⊗ₘ g) = fgModuleCatTrace K W g • f := by
  let _ := TensorCat.twistedPairing (Iso.refl (𝟭 (FGModuleCat K))) W
  rw [Pivotal.rightPartialTrace_tensorHom, fgModuleCat_rightTrace]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
    Linear.smul_comp, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

/-- The left partial trace of `g ⊗ f` over the first factor, in finite-dimensional vector
spaces with the trivial twist, is `tr g • f`. -/
theorem fgModuleCat_leftPartialTrace_tensorHom {V V' W : FGModuleCat K} (g : W ⟶ W)
    (f : V ⟶ V') :
    @Pivotal.leftPartialTrace _ _ _ W Wᘁ _ (TensorCat.twistedPairing (Iso.refl _) W) V V'
      (g ⊗ₘ f) = fgModuleCatTrace K W g • f := by
  let _ := TensorCat.twistedPairing (Iso.refl (𝟭 (FGModuleCat K))) W
  rw [leftPartialTrace_tensorHom_eq, fgModuleCat_leftTrace]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul,
    Linear.smul_comp, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

/-- In finite-dimensional vector spaces with the trivial twist, the trace of an endomorphism
of `V ⊗ W` is the trace of its right partial trace over `W`. -/
theorem fgModuleCat_trace_rightPartialTrace {V W : FGModuleCat K} (h : V ⊗ W ⟶ V ⊗ W) :
    fgModuleCatTrace K V (@Pivotal.rightPartialTrace _ _ _ W Wᘁ _
      (TensorCat.twistedPairing (Iso.refl _) W) V V h) = fgModuleCatTrace K (V ⊗ W) h := by
  have h1 := TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace (fgModuleCat_isTwist_refl K) h
  rw [TensorCat.ribbonTrace_eq_rightTrace, TensorCat.ribbonTrace_eq_rightTrace,
    fgModuleCat_rightTrace, fgModuleCat_rightTrace] at h1
  exact (TensorCat.fgModuleCat_smul_id_unit_injective K h1).symm

/-- In finite-dimensional vector spaces with the trivial twist, the two partial traces of a
scalar multiple of the identity of `W ⊗ W` agree. -/
theorem fgModuleCat_leftPartialTrace_smul_id (W : FGModuleCat K) (c : K) :
    @Pivotal.leftPartialTrace _ _ _ W Wᘁ _ (TensorCat.twistedPairing (Iso.refl _) W) W W
        (c • 𝟙 (W ⊗ W)) =
      @Pivotal.rightPartialTrace _ _ _ W Wᘁ _ (TensorCat.twistedPairing (Iso.refl _) W) W W
        (c • 𝟙 (W ⊗ W)) := by
  let _ := TensorCat.twistedPairing (Iso.refl (𝟭 (FGModuleCat K))) W
  rw [Pivotal.leftPartialTrace_smul, Pivotal.rightPartialTrace_smul, ← id_tensorHom_id,
    fgModuleCat_leftPartialTrace_tensorHom, fgModuleCat_rightPartialTrace_tensorHom]

/-! ### The plane -/

/-- The two-dimensional vector space `K²`. -/
noncomputable def twoDim : FGModuleCat K := FGModuleCat.of K (Fin 2 → K)

/-- The projection of `K²` onto its first coordinate axis. -/
noncomputable def firstProj : twoDim K ⟶ twoDim K :=
  FGModuleCat.ofHom (LinearMap.single K (fun _ : Fin 2 => K) 0 ∘ₗ LinearMap.proj 0)

/-- The projection of `K²` onto its first coordinate axis has trace `1`. -/
theorem fgModuleCatTrace_firstProj : fgModuleCatTrace K (twoDim K) (firstProj K) = 1 := by
  change LinearMap.trace K (Fin 2 → K)
    (LinearMap.single K (fun _ : Fin 2 => K) 0 ∘ₗ LinearMap.proj 0) = 1
  rw [LinearMap.trace_comp_comm']
  have h : (LinearMap.proj 0 : (Fin 2 → K) →ₗ[K] K) ∘ₗ LinearMap.single K (fun _ : Fin 2 => K) 0 =
      LinearMap.id := by
    ext
    simp
  rw [h, LinearMap.trace_id]
  simp

/-- The identity of `K²` has trace `2`. -/
theorem fgModuleCatTrace_id_twoDim : fgModuleCatTrace K (twoDim K) (𝟙 (twoDim K)) = 2 := by
  rw [fgModuleCatTrace_id]
  change ((Module.finrank K (Fin 2 → K) : ℕ) : K) = 2
  simp

/-- The projection of `K²` onto its first coordinate axis kills the second basis vector. -/
theorem firstProj_apply_single_one :
    (firstProj K).hom.hom (Pi.single 1 1 : Fin 2 → K) = 0 := by
  change (LinearMap.single K (fun _ : Fin 2 => K) 0 ∘ₗ LinearMap.proj 0 :
    (Fin 2 → K) →ₗ[K] (Fin 2 → K)) (Pi.single 1 1) = 0
  simp

/-- No scalar multiple of the projection of `K²` onto its first coordinate axis is the
identity. -/
theorem smul_firstProj_ne_id (c : K) : c • firstProj K ≠ 𝟙 (twoDim K) := by
  intro h
  have h2 : (c • firstProj K).hom.hom (Pi.single 1 1 : Fin 2 → K) =
      c • (firstProj K).hom.hom (Pi.single 1 1 : Fin 2 → K) := rfl
  have h3 : (𝟙 (twoDim K) : twoDim K ⟶ twoDim K).hom.hom (Pi.single 1 1 : Fin 2 → K) =
      Pi.single 1 1 := rfl
  rw [h, h3, firstProj_apply_single_one, smul_zero] at h2
  have h4 : (1 : K) = 0 := congrFun h2 1
  exact one_ne_zero h4

/-- The projection of `K²` onto its first coordinate axis is not a scalar multiple of the
identity. -/
theorem firstProj_ne_smul_id (c : K) : firstProj K ≠ c • 𝟙 (twoDim K) := by
  intro h
  have h2 : ∀ v : Fin 2 → K, (c • 𝟙 (twoDim K) : twoDim K ⟶ twoDim K).hom.hom v = c • v :=
    fun v => rfl
  have h3 : (firstProj K).hom.hom (Pi.single 0 1 : Fin 2 → K) = Pi.single 0 1 := by
    change (LinearMap.single K (fun _ : Fin 2 => K) 0 ∘ₗ LinearMap.proj 0 :
      (Fin 2 → K) →ₗ[K] (Fin 2 → K)) (Pi.single 0 1) = _
    simp
  have h1 := firstProj_apply_single_one K
  rw [h, h2] at h1 h3
  have hc1 : c * 1 = 0 := congrFun h1 1
  have hc0 : c * 1 = 1 := congrFun h3 0
  rw [hc1] at hc0
  exact zero_ne_one hc0

/-- The right partial trace of `E ⊗ 𝟙`, for the projection `E` of `K²` onto its first
coordinate axis, is `2 • E`. -/
theorem fgModuleCat_rightPartialTrace_firstProj :
    @Pivotal.rightPartialTrace _ _ _ (twoDim K) (twoDim K)ᘁ _
        (TensorCat.twistedPairing (Iso.refl _) (twoDim K)) (twoDim K) (twoDim K)
        (firstProj K ⊗ₘ 𝟙 (twoDim K)) = (2 : K) • firstProj K := by
  rw [fgModuleCat_rightPartialTrace_tensorHom, fgModuleCatTrace_id_twoDim]

/-- The left partial trace of `E ⊗ 𝟙`, for the projection `E` of `K²` onto its first
coordinate axis, is the identity. -/
theorem fgModuleCat_leftPartialTrace_firstProj :
    @Pivotal.leftPartialTrace _ _ _ (twoDim K) (twoDim K)ᘁ _
        (TensorCat.twistedPairing (Iso.refl _) (twoDim K)) (twoDim K) (twoDim K)
        (firstProj K ⊗ₘ 𝟙 (twoDim K)) = 𝟙 (twoDim K) := by
  rw [fgModuleCat_leftPartialTrace_tensorHom, fgModuleCatTrace_firstProj, one_smul]

/-- On `K² ⊗ K²` the left and the right partial trace differ, in every characteristic. -/
theorem fgModuleCat_leftPartialTrace_ne_rightPartialTrace :
    @Pivotal.leftPartialTrace _ _ _ (twoDim K) (twoDim K)ᘁ _
        (TensorCat.twistedPairing (Iso.refl _) (twoDim K)) (twoDim K) (twoDim K)
        (firstProj K ⊗ₘ 𝟙 (twoDim K)) ≠
      @Pivotal.rightPartialTrace _ _ _ (twoDim K) (twoDim K)ᘁ _
        (TensorCat.twistedPairing (Iso.refl _) (twoDim K)) (twoDim K) (twoDim K)
        (firstProj K ⊗ₘ 𝟙 (twoDim K)) := by
  rw [fgModuleCat_leftPartialTrace_firstProj, fgModuleCat_rightPartialTrace_firstProj]
  exact fun h => smul_firstProj_ne_id K 2 h.symm

/-! ### Scalars and endomorphisms -/

/-- Scalar multiples of the identity of `K²` determine the scalar. -/
theorem fgModuleCat_smul_id_twoDim_injective :
    Function.Injective fun a : K => a • 𝟙 (twoDim K) := by
  intro a c h
  have h2 : ∀ (d : K) (v : Fin 2 → K),
      (d • 𝟙 (twoDim K) : twoDim K ⟶ twoDim K).hom.hom v = d • v := fun d v => rfl
  have h1 : (a • 𝟙 (twoDim K) : twoDim K ⟶ twoDim K).hom.hom (Pi.single 0 1 : Fin 2 → K) =
      (c • 𝟙 (twoDim K) : twoDim K ⟶ twoDim K).hom.hom (Pi.single 0 1 : Fin 2 → K) :=
    congrArg (fun f : twoDim K ⟶ twoDim K => f.hom.hom (Pi.single 0 1 : Fin 2 → K)) h
  rw [h2, h2] at h1
  have h3 : a * 1 = c * 1 := congrFun h1 0
  simpa using h3

/-- Not every endomorphism of `K²` is a scalar multiple of the identity. -/
theorem fgModuleCat_smul_id_twoDim_not_surjective :
    ¬ Function.Surjective fun a : K => a • 𝟙 (twoDim K) := by
  intro h
  obtain ⟨c, hc⟩ := h (firstProj K)
  exact firstProj_ne_smul_id K c hc.symm

/-- Every endomorphism of the unit object of `FGModuleCat K` is a unique scalar multiple of
the identity. -/
theorem fgModuleCat_smul_id_unit_bijective :
    Function.Bijective fun a : K => a • 𝟙 (𝟙_ (FGModuleCat K)) := by
  refine ⟨TensorCat.fgModuleCat_smul_id_unit_injective K, fun f => ⟨f.hom.hom (1 : K), ?_⟩⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact TensorCat.fgModuleCat_smul_id_unit_apply_one K _

/-- Every endomorphism of `𝟙 ⊗ 𝟙` in `FGModuleCat K` is a scalar multiple of the identity. -/
theorem fgModuleCat_end_unit_tensor_unit
    (f : 𝟙_ (FGModuleCat K) ⊗ 𝟙_ (FGModuleCat K) ⟶ 𝟙_ (FGModuleCat K) ⊗ 𝟙_ (FGModuleCat K)) :
    ∃ c : K, f = c • 𝟙 (𝟙_ (FGModuleCat K) ⊗ 𝟙_ (FGModuleCat K)) := by
  obtain ⟨c, hc⟩ := (fgModuleCat_smul_id_unit_bijective K).2
    ((λ_ (𝟙_ (FGModuleCat K))).inv ≫ f ≫ (λ_ (𝟙_ (FGModuleCat K))).hom)
  replace hc : c • 𝟙 (𝟙_ (FGModuleCat K)) =
      (λ_ (𝟙_ (FGModuleCat K))).inv ≫ f ≫ (λ_ (𝟙_ (FGModuleCat K))).hom := hc
  refine ⟨c, ?_⟩
  have h : f = (λ_ (𝟙_ (FGModuleCat K))).hom ≫
      ((λ_ (𝟙_ (FGModuleCat K))).inv ≫ f ≫ (λ_ (𝟙_ (FGModuleCat K))).hom) ≫
        (λ_ (𝟙_ (FGModuleCat K))).inv := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h, ← hc]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]

/-- The zero vector space. -/
noncomputable def zeroDim : FGModuleCat K := FGModuleCat.of K PUnit

/-- Every endomorphism of the zero vector space is a scalar multiple of the identity. -/
theorem fgModuleCat_smul_id_zeroDim_surjective :
    Function.Surjective fun a : K => a • 𝟙 (zeroDim K) := by
  intro f
  refine ⟨0, ?_⟩
  apply FGModuleCat.hom_ext
  ext x
  exact Subsingleton.elim (α := PUnit) _ _

/-- On the zero vector space the scalar of a multiple of the identity is not determined. -/
theorem fgModuleCat_smul_id_zeroDim_not_injective :
    ¬ Function.Injective fun a : K => a • 𝟙 (zeroDim K) := by
  intro h
  have h1 : (fun a : K => a • 𝟙 (zeroDim K)) 1 = (fun a : K => a • 𝟙 (zeroDim K)) 0 := by
    apply FGModuleCat.hom_ext
    ext x
    exact Subsingleton.elim (α := PUnit) _ _
  exact one_ne_zero (h h1)

/-- The endomorphisms of a finite-dimensional vector space `V` are the unique scalar multiples
of the identity if and only if `V` has dimension one. -/
theorem fgModuleCat_smul_id_bijective_iff (V : FGModuleCat K) :
    Function.Bijective (fun a : K => a • 𝟙 V) ↔ Module.finrank K V = 1 := by
  have hfin : Module.finrank K (V →ₗ[K] V) = Module.finrank K V * Module.finrank K V :=
    Module.finrank_linearMap K K V V
  have key : Function.Bijective (fun a : K => a • 𝟙 V) ↔
      Function.Bijective (LinearMap.toSpanSingleton K (V →ₗ[K] V) LinearMap.id) := by
    have hcomp : (fun a : K => a • 𝟙 V) =
        (fun g : V →ₗ[K] V => FGModuleCat.ofHom g) ∘
          (LinearMap.toSpanSingleton K (V →ₗ[K] V) LinearMap.id) := by
      funext a
      rfl
    have hbij : Function.Bijective (fun g : V →ₗ[K] V => (FGModuleCat.ofHom g : V ⟶ V)) :=
      ⟨fun g g' h => congrArg (fun f : V ⟶ V => f.hom.hom) h,
        fun f => ⟨f.hom.hom, rfl⟩⟩
    rw [hcomp]
    exact ⟨fun h => (Function.Bijective.of_comp_iff' hbij _).1 h, fun h => hbij.comp h⟩
  rw [key]
  constructor
  · intro h
    have h1 := (LinearEquiv.ofBijective _ h).finrank_eq
    rw [Module.finrank_self, hfin] at h1
    exact Nat.eq_one_of_mul_eq_one_left h1.symm
  · intro h
    have hinj : Function.Injective (LinearMap.toSpanSingleton K (V →ₗ[K] V) LinearMap.id) := by
      obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K) (M := V)).1 (by omega)
      intro a b hab
      have h2 := LinearMap.congr_fun hab v
      simp only [LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, LinearMap.id_coe,
        id_eq] at h2
      exact smul_left_injective K hv h2
    refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
    rw [Module.finrank_self, hfin, h]

/-- In finite-dimensional vector spaces the evaluation `φ ⊗ v ↦ φ v` precomposed with the flip
sends `v ⊗ φ` to `φ v`. -/
theorem fgModuleCat_braiding_comp_evaluation_apply (V : FGModuleCat K) (v : V)
    (φ : Module.Dual K V) :
    ((β_ V Vᘁ).hom ≫ ε_ V Vᘁ).hom.hom (v ⊗ₜ[K] φ) = φ v := rfl

end ModifiedTrace
