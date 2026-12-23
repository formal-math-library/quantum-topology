import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint.CalabiYau
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace


universe w

namespace VectFdCalabiYau

open CategoryTheory Limits

variable {K : Type w} [Field K]

def fdHomLin {X Y : FGModuleCat.{w} K} : (X ⟶ Y) ≃ₗ[K] (X →ₗ[K] Y) :=
  InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv

@[simp] lemma fdHomLin_id (X : FGModuleCat.{w} K) : fdHomLin (𝟙 X) = LinearMap.id := rfl

@[simp] lemma fdHomLin_comp {X Y Z : FGModuleCat.{w} K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    fdHomLin (f ≫ g) = fdHomLin g ∘ₗ fdHomLin f := rfl

noncomputable def fdTrace (X : FGModuleCat.{w} K) : (X ⟶ X) →ₗ[K] K :=
  LinearMap.trace K X ∘ₗ fdHomLin.toLinearMap

lemma fdTrace_comp_comm {X Y : FGModuleCat.{w} K} (f : X ⟶ Y) (g : Y ⟶ X) :
    fdTrace X (f ≫ g) = fdTrace Y (g ≫ f) := by
  simp only [fdTrace, LinearMap.comp_apply, LinearEquiv.coe_coe, fdHomLin_comp]
  exact LinearMap.trace_comp_comm' _ _

lemma fdTrace_id (X : FGModuleCat.{w} K) : fdTrace X (𝟙 X) = Module.finrank K X := by
  simp only [fdTrace, LinearMap.comp_apply, LinearEquiv.coe_coe, fdHomLin_id, LinearMap.trace_id]

lemma fdTrace_sep {X Y : FGModuleCat.{w} K} (f : X ⟶ Y) (h : ∀ g : Y ⟶ X, fdTrace X (f ≫ g) = 0) :
    f = 0 := by
  by_contra hf
  have : fdHomLin f ≠ 0 := fun h0 => hf (fdHomLin.injective (by rw [h0, map_zero]))
  obtain ⟨v, hv⟩ := not_forall.mp fun h' => this (LinearMap.ext h')
  obtain ⟨ψ, hψ⟩ := not_forall.mp fun h' => hv ((Module.forall_dual_apply_eq_zero_iff K _).mp h')
  apply hψ
  have := h (fdHomLin.symm (ψ.smulRight v))
  simp only [fdTrace, LinearMap.comp_apply, LinearEquiv.coe_coe, fdHomLin_comp,
    LinearEquiv.apply_symm_apply] at this
  rw [← this]
  have e : ψ.smulRight v ∘ₗ fdHomLin f = (ψ ∘ₗ fdHomLin f).smulRight v := by ext; simp
  rw [e, LinearMap.trace_smulRight]
  rfl

abbrev fdUnit : FGModuleCat.{w} K := FGModuleCat.of K (ULift.{w} K)

noncomputable def fdPt {X : FGModuleCat.{w} K} (v : X) : (fdUnit : FGModuleCat.{w} K) ⟶ X :=
  fdHomLin.symm (LinearMap.toSpanSingleton K X v ∘ₗ ULift.moduleEquiv.toLinearMap)

@[simp] lemma fdHomLin_fdPt {X : FGModuleCat.{w} K} (v : X) (c : ULift.{w} K) :
    fdHomLin (fdPt v) c = c.down • v := by
  simp [fdPt]

lemma injective_of_mono {X Y : FGModuleCat.{w} K} (f : X ⟶ Y) [Mono f] :
    Function.Injective (fdHomLin f) := by
  intro a b h
  have : fdPt a = fdPt b := by
    rw [← cancel_mono f]
    apply fdHomLin.injective
    ext c
    rw [fdHomLin_comp, fdHomLin_comp, LinearMap.comp_apply, LinearMap.comp_apply, fdHomLin_fdPt,
      fdHomLin_fdPt, map_smul, map_smul, h]
  have h1 := congrArg (fun t => fdHomLin t (ULift.up 1)) this
  rw [fdHomLin_fdPt, fdHomLin_fdPt] at h1
  simpa using h1

lemma isIso_of_bijective {X Y : FGModuleCat.{w} K} (f : X ⟶ Y)
    (hf : Function.Bijective (fdHomLin f)) : IsIso f := by
  let e := LinearEquiv.ofBijective (fdHomLin f) hf
  refine ⟨fdHomLin.symm e.symm.toLinearMap, fdHomLin.injective ?_, fdHomLin.injective ?_⟩
  · ext x
    rw [fdHomLin_comp, LinearEquiv.apply_symm_apply, fdHomLin_id]
    exact e.symm_apply_apply x
  · ext x
    rw [fdHomLin_comp, LinearEquiv.apply_symm_apply, fdHomLin_id]
    exact e.apply_symm_apply x

lemma exists_ne_zero {X : FGModuleCat.{w} K} (hX : ¬ IsZero X) : ∃ v : X, v ≠ 0 := by
  by_contra h
  push Not at h
  exact hX ((IsZero.iff_id_eq_zero X).mpr (fdHomLin.injective (LinearMap.ext fun v => by
    simp [h v])))

instance simple_fdUnit : Simple (fdUnit : FGModuleCat.{w} K) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      subst h0
      have h := IsIso.inv_hom_id (0 : Y ⟶ fdUnit)
      rw [Limits.comp_zero] at h
      have := congrArg (fun t => fdHomLin t (ULift.up (1 : K))) h
      simp only [map_zero, fdHomLin_id, LinearMap.zero_apply, LinearMap.id_apply] at this
      exact zero_ne_one (congrArg ULift.down this)
    · intro hf
      refine isIso_of_bijective f ⟨injective_of_mono f, fun c => ?_⟩
      have : fdHomLin f ≠ 0 := fun h0 => hf (fdHomLin.injective (by rw [h0, map_zero]))
      obtain ⟨y, hy⟩ := not_forall.mp fun h' => this (LinearMap.ext h')
      have hy' : (fdHomLin f y).down ≠ 0 := fun h => hy (ULift.ext _ _ h)
      refine ⟨(c.down / (fdHomLin f y).down) • y, ULift.ext _ _ ?_⟩
      simp [div_mul_cancel₀ _ hy']

lemma mono_of_injective {X Y : FGModuleCat.{w} K} (f : X ⟶ Y)
    (hf : Function.Injective (fdHomLin f)) : Mono f :=
  ⟨fun g h e => fdHomLin.injective (LinearMap.ext fun y => hf (by
    simpa using congrArg (fun t => fdHomLin t y) e))⟩

noncomputable def basisBicone (X : FGModuleCat.{w} K) :
    Bicone fun _ : Fin (Module.finrank K X) => (fdUnit : FGModuleCat.{w} K) where
  pt := X
  π i := fdHomLin.symm (ULift.moduleEquiv.symm.toLinearMap ∘ₗ (Module.finBasis K X).coord i)
  ι i := fdPt (Module.finBasis K X i)
  ι_π j j' := by
    split_ifs with h
    · subst h
      apply fdHomLin.injective
      ext c
      rw [fdHomLin_comp, LinearMap.comp_apply, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
        fdHomLin_fdPt]
      simp only [eqToHom_refl, fdHomLin_id, LinearMap.id_apply]
      simp
    · apply fdHomLin.injective
      ext c
      rw [fdHomLin_comp, LinearMap.comp_apply, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
        fdHomLin_fdPt]
      simp [h]

lemma sum_coord_pt (X : FGModuleCat.{w} K) :
    ∑ j, fdHomLin.symm (ULift.moduleEquiv.symm.toLinearMap ∘ₗ (Module.finBasis K X).coord j) ≫
      fdPt (Module.finBasis K X j) = 𝟙 X := by
  apply fdHomLin.injective
  ext x
  rw [map_sum, LinearMap.sum_apply, fdHomLin_id, LinearMap.id_apply]
  conv_rhs => rw [← (Module.finBasis K X).sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fdHomLin_comp, LinearMap.comp_apply, LinearEquiv.apply_symm_apply, fdHomLin_fdPt]
  simp

lemma nondegenerate_of (tr : ∀ X : FGModuleCat.{w} K, (X ⟶ X) →ₗ[K] K)
    (hcomm : ∀ {X Y : FGModuleCat.{w} K} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hsep : ∀ {X Y : FGModuleCat.{w} K} (f : X ⟶ Y), (∀ g, tr X (f ≫ g) = 0) → f = 0)
    (X Y : FGModuleCat.{w} K) : ((Linear.comp X Y X).compr₂ (tr X)).Nondegenerate :=
  ⟨fun f hf => hsep f fun g => hf g,
    fun g hg => hsep g fun f => (hcomm f g).symm.trans (hg f)⟩

variable (K) in
noncomputable abbrev vectFdScaled (c : K) (hc : c ≠ 0) : CalabiYauCategory.{w, w} K where
  carrier := FGModuleCat.{w} K
  finiteDimensional_hom X Y := inferInstanceAs (Module.Finite K (X ⟶ Y))
  semisimple X := ⟨_, _, basisBicone X, fun _ => simple_fdUnit,
    ⟨isBilimitOfTotal _ (sum_coord_pt X)⟩, ⟨Iso.refl _⟩⟩
  finite_simple := ⟨1, fun _ => fdUnit, fun X hX => by
    obtain ⟨v, hv⟩ := exists_ne_zero (Simple.not_isZero X)
    have : Mono (fdPt v) := mono_of_injective _ fun c d h => ULift.ext _ _
      (smul_left_injective K hv (by rwa [fdHomLin_fdPt, fdHomLin_fdPt] at h))
    have : IsIso (fdPt v) := isIso_of_mono_of_nonzero fun h0 => hv (by
      have h1 := congrArg (fun t => fdHomLin t (ULift.up 1)) h0
      rw [fdHomLin_fdPt] at h1
      simpa using h1)
    exact ⟨0, ⟨(asIso (fdPt v)).symm⟩⟩⟩
  trace X := c • fdTrace X
  trace_comp_comm f g := by
    simp only [LinearMap.smul_apply, fdTrace_comp_comm f g]
  trace_biprod f g := by
    simp only [LinearMap.smul_apply, ← smul_add]
    congr 1
    rw [biprod.map_eq, map_add, fdTrace_comp_comm biprod.fst, fdTrace_comp_comm biprod.snd]
    simp
  nondegenerate := nondegenerate_of (fun X => c • fdTrace X)
    (fun f g => by simp only [LinearMap.smul_apply, fdTrace_comp_comm f g])
    fun f h => fdTrace_sep f fun g => (smul_eq_zero.mp (h g)).resolve_left hc

lemma vectFdScaled_trace_id (c : K) (hc : c ≠ 0) (X : FGModuleCat.{w} K) :
    (vectFdScaled K c hc).trace X (𝟙 X) = c * Module.finrank K X := by
  change c • fdTrace X (𝟙 X) = _
  rw [fdTrace_id, smul_eq_mul]

@[simps]
noncomputable def doubling (C : CalabiYauCategory.{w, w} K) : C.carrier ⥤ C.carrier where
  obj X := X ⊞ X
  map f := biprod.map f f
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

instance doubling_additive (C : CalabiYauCategory.{w, w} K) : (doubling C).Additive where
  map_add {X Y f g} := by
    have h : biprod.map (f + g) (f + g) = biprod.map f f + biprod.map g g := by
      apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
        simp only [biprod.map_fst, biprod.map_snd, Preadditive.add_comp, Preadditive.comp_add,
          biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
          zero_comp, add_zero]
    exact h

instance doubling_linear (C : CalabiYauCategory.{w, w} K) : (doubling C).Linear K where
  map_smul {X Y} f r := by
    have h : biprod.map (r • f) (r • f) = r • biprod.map f f := by
      apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
        simp only [biprod.map_fst, biprod.map_snd, Linear.smul_comp, Linear.comp_smul,
          biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
          zero_comp, smul_zero]
    exact h

lemma trace_doubling_map (C : CalabiYauCategory.{w, w} K) {X : C.carrier} (f : X ⟶ X) :
    C.trace _ ((doubling C).map f) = C.trace X f + C.trace X f :=
  C.trace_biprod f f

end VectFdCalabiYau
