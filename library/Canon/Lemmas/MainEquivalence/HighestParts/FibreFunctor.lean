import Canon.Lemmas.Comodule.Tannaka.FibreFunctor.Comparison
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.MainEquivalence.HighestParts.FiniteGeneration
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SimpleTensor
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Fibre functors on the representations of a monoid

Let `A` be the functions on a monoid that is the open part of a group where a character is not
zero. A fibre functor on the representations of the monoid that does not kill the character is
isomorphic to the forgetful functor: the class of the character is not a zero divisor in the
algebra of the functor, so there is a point where it is not zero, and duals up to a character show
that the map given by this point is bijective.

## Main results

* `FDComod.bijective_of_twisted`: duals up to a line.
* `FDComod.exists_monoidal_iso_forgetModule_of_localization`: the isomorphism.
-/

open scoped TensorProduct Classical

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe u

noncomputable section

namespace FDComod

variable {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]

section Comparison

variable {F : FDComod k A ⥤ ModuleCat.{u} k} [F.Monoidal]

/-- The pairing of `M` and `N` with values in a line, applied to the first factor of a tensor. -/
def contract {M N L : FDComod k A} (p : M ⊗ N ⟶ L) (x : F.obj M) : F.obj N →ₗ[k] F.obj L :=
  (F.map p).hom ∘ₗ (μ F M N).hom ∘ₗ TensorProduct.mk k _ _ x

/-- A vector is exchanged with a vector of the line by the pairing and its dual vector. -/
theorem map_contract
    (hF : ∀ (M N : FDComod k A) (x : F.obj M) (y : F.obj N),
      (F.map (flip M N)).hom ((μ F M N).hom (x ⊗ₜ y)) = (μ F N M).hom (y ⊗ₜ x))
    {M N L : FDComod k A} {p : M ⊗ N ⟶ L} {q : L ⟶ N ⊗ M}
    (h : M ◁ q ≫ (α_ M N M).inv ≫ p ▷ M = flip M L) (x : F.obj M) (l : F.obj L)
    (t : F.obj N ⊗[k] F.obj M) (ht : (μ F N M).hom t = (F.map q).hom l) :
    (contract p x).rTensor (F.obj M) t = l ⊗ₜ x := by
  have hinj : Function.Injective (μ F L M).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  refine hinj ?_
  rw [← hF, ← h, F.map_comp]
  have h1 : (F.map (M ◁ q)).hom ((μ F M L).hom (x ⊗ₜ l)) =
      (μ F M (N ⊗ M)).hom (x ⊗ₜ (F.map q).hom l) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (μ_natural_right F M q)) (x ⊗ₜ[k] l)).symm
  change _ = (F.map ((α_ M N M).inv ≫ p ▷ M)).hom ((F.map (M ◁ q)).hom _)
  rw [h1, ← ht]
  clear ht h1
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | tmul n m =>
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (associativity_inv F M N M)) (x ⊗ₜ[k] (n ⊗ₜ[k] m))
    have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (μ_natural_left F p M))
      ((μ F M N).hom (x ⊗ₜ[k] n) ⊗ₜ[k] m)
    rw [F.map_comp]
    exact h3.trans (congrArg (F.map (p ▷ M)).hom h2.symm)

/-- A map to the forgetful functor at one object. -/
abbrev valueAt (e : F ⟶ forgetModule) (M : FDComod k A) : F.obj M →ₗ[k] M :=
  (e.app M).hom

variable {e : F ⟶ forgetModule} [NatTrans.IsMonoidal e]

/-- Maps to the forgetful functor respect the pairing. -/
theorem valueAt_contract {M N L : FDComod k A} (p : M ⊗ N ⟶ L) (x : F.obj M) (y : F.obj N) :
    valueAt e L (contract p x y) = Hom.toLinearMap p (valueAt e M x ⊗ₜ[k] valueAt e N y) := by
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.naturality p))
    ((μ F M N).hom (x ⊗ₜ[k] y))
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (NatTrans.IsMonoidal.tensor (τ := e) M N)) (x ⊗ₜ[k] y)
  exact h1.trans (congrArg (Hom.toLinearMap p) h2)

/-- **A map to the forgetful functor is bijective at an object with a dual up to a line**, if it is
bijective at the line. -/
theorem bijective_of_twisted
    (hF : ∀ (M N : FDComod k A) (x : F.obj M) (y : F.obj N),
      (F.map (flip M N)).hom ((μ F M N).hom (x ⊗ₜ y)) = (μ F N M).hom (y ⊗ₜ x))
    {M N L : FDComod k A} {p : M ⊗ N ⟶ L} {q : L ⟶ N ⊗ M}
    (h : M ◁ q ≫ (α_ M N M).inv ≫ p ▷ M = flip M L) (hL : Function.Bijective (valueAt e L))
    [Nontrivial L] : Function.Bijective (valueAt e M) := by
  obtain ⟨l', hl'⟩ := exists_ne (0 : L)
  obtain ⟨l, rfl⟩ := hL.2 l'
  have hl : l ≠ 0 := by
    rintro rfl
    exact hl' (map_zero _)
  obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective (μ F N M)).1 inferInstance ((F.map q).hom l)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h1 : contract p x = 0 := LinearMap.ext fun y => hL.1 (by
      rw [valueAt_contract, hx, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply, map_zero])
    have h2 := map_contract hF h x l t ht
    rw [h1, LinearMap.rTensor_zero, LinearMap.zero_apply] at h2
    obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_ne_zero k hl
    have h3 := congrArg (fun z => TensorProduct.lid k _ (ξ.rTensor (F.obj M) z)) h2
    simp only [map_zero, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left hξ
  · intro y
    have h1 : (μ forgetModule N M).hom (TensorProduct.map (valueAt e N) (valueAt e M) t) =
        (forgetModule.map q).hom (valueAt e L l) := by
      have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (NatTrans.IsMonoidal.tensor (τ := e) N M)) t
      have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.naturality q)) l
      exact h1.symm.trans ((congrArg (e.app (N ⊗ M)).hom ht).trans h2)
    have h2 := map_contract (F := forgetModule) (fun _ _ _ _ => rfl) h y _ _ h1
    obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_ne_zero k hl'
    let c : N →ₗ[k] L := contract (F := forgetModule) p y
    have h3 (t : F.obj N ⊗[k] F.obj M) : TensorProduct.lid k M (ξ.rTensor M (c.rTensor M
        (TensorProduct.map (valueAt e N) (valueAt e M) t))) ∈ LinearMap.range (valueAt e M) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, zero_mem]
      | add a b ha hb => simpa only [map_add] using add_mem ha hb
      | tmul n m => exact Submodule.smul_mem _ _ ⟨m, rfl⟩
    have h4 := h3 t
    rw [show c.rTensor M (TensorProduct.map (valueAt e N) (valueAt e M) t) =
      valueAt e L l ⊗ₜ[k] y from h2, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h4
    exact (Submodule.smul_mem_iff _ hξ).1 h4

/-- A monoidal map that is bijective at two objects is bijective at their product. -/
theorem isIso_app_tensor (M N : FDComod k A) [IsIso (e.app M)] [IsIso (e.app N)] :
    IsIso (e.app (M ⊗ N)) :=
  have : IsIso (μ F M N ≫ e.app (M ⊗ N)) := by
    rw [NatTrans.IsMonoidal.tensor]
    infer_instance
  IsIso.of_isIso_comp_left (μ F M N) _

/-- A monoidal map that is bijective at a character is bijective at its powers. -/
theorem isIso_app_characterObj_pow {g : A} (hg : IsGroupLikeElem k g)
    [IsIso (e.app (characterObj g hg))] (n : ℕ) : IsIso (e.app (characterObj (g ^ n) hg.pow)) := by
  induction n with
  | zero =>
    have h : 𝟙_ (FDComod k A) ≅ characterObj (g ^ 0) hg.pow :=
      eqToIso (by simp only [pow_zero]; rfl)
    rw [← NatTrans.isIso_app_iff_of_iso e h]
    have : IsIso (ε F ≫ e.app (𝟙_ _)) := by
      rw [NatTrans.IsMonoidal.unit]
      infer_instance
    exact IsIso.of_isIso_comp_left (ε F) _
  | succ n ih =>
    have h : characterObj (g ^ n) hg.pow ⊗ characterObj g hg ≅ characterObj (g ^ (n + 1)) hg.pow :=
      characterObjMul hg.pow hg ≪≫ eqToIso (by simp only [pow_succ])
    rw [← NatTrans.isIso_app_iff_of_iso e h]
    exact isIso_app_tensor _ _

end Comparison

variable (F : FDComod k A ⥤ ModuleCat.{u} k) [F.PreservesMonomorphisms]

/-- The class of a vector is not zero when the coefficient map is injective. -/
theorem coeffClass_ne_zero {M : FDComod k A} {ξ : M →ₗ[k] k}
    (hξ : Function.Injective (coeffMap M ξ)) {x : F.obj M} (hx : x ≠ 0) :
    coeffClass F M ξ x ≠ 0 := fun h => by
  obtain ⟨V, hWV, hz⟩ := RegularValue.zero_exact h
  have hinj : Function.Injective (Hom.toLinearMap
      (StableSub.coeffHom ξ le_rfl ≫ StableSub.inclusion _ V hWV)) := fun c d hcd => hξ (by
    have h1 := congrArg (regularSubIncl V.1 V.2.2) hcd
    simpa only [StableSub.coeffHom_inclusion, StableSub.regularSubIncl_coeffHom] using h1)
  have : Mono (StableSub.coeffHom ξ le_rfl ≫ StableSub.inclusion _ V hWV) := mono_of_injective hinj
  refine hx ((ModuleCat.mono_iff_injective _).1 (inferInstance : Mono (F.map
    (StableSub.coeffHom ξ le_rfl ≫ StableSub.inclusion _ V hWV))) ?_)
  rw [F.map_comp, map_zero]
  exact hz

variable [F.Monoidal]

/-- The class of a character that is not a zero divisor is not a zero divisor. -/
theorem mul_coeffClass_characterObj_ne_zero {g : A} (hg : IsGroupLikeElem k g)
    (h : ∀ a : A, a * g = 0 → a = 0) {x : F.obj (characterObj g hg)} (hx : x ≠ 0)
    {z : RegularValue F} (hz : z ≠ 0) :
    z * coeffClass F (characterObj g hg) LinearMap.id x ≠ 0 := by
  obtain ⟨W, y, rfl⟩ := exists_eq_coeffClass F z
  have hy : y ≠ 0 := by
    rintro rfl
    exact hz (map_zero _)
  rw [coeffClass_mul]
  refine coeffClass_ne_zero F ((injective_iff_map_eq_zero _).2 fun v hv => ?_) fun h0 => ?_
  · obtain ⟨w, rfl⟩ := (TensorProduct.rid k W.comod).symm.surjective v
    rw [TensorProduct.rid_symm_apply] at hv ⊢
    have h1 := (coeffMap_tensor W.comod (characterObj g hg) W.counitFun .id w (1 : k)).symm.trans hv
    rw [StableSub.coeffMap_counitFun] at h1
    have h2 : coeffMap (characterObj g hg) LinearMap.id (1 : k) = g := by
      rw [coeffMap_apply]
      exact (TensorProduct.lid_tmul _ _).trans (one_smul k g)
    rw [h2] at h1
    rw [regularSubIncl_injective W.1 W.2.2 ((h _ h1).trans (map_zero _).symm),
      TensorProduct.zero_tmul]
  · have h1 := (ModuleCat.mono_iff_injective (μ F W.comod (characterObj g hg))).1 inferInstance
      (h0.trans (map_zero _).symm)
    exact SatakeTheory.tmul_ne_zero hy hx h1

/-- **Fibre functors of a monoid that is the open part of a group where a character is not zero**
are isomorphic to the forgetful functor. -/
theorem exists_monoidal_iso_forgetModule_of_localization [IsAlgClosed k]
    [F.PreservesEpimorphisms] [F.Additive] [F.Linear k] [∀ M, Module.Finite k (F.obj M)]
    (hF : ∀ (M N : FDComod k A) (x : F.obj M) (y : F.obj N),
      (F.map (flip M N)).hom ((μ F M N).hom (x ⊗ₜ y)) = (μ F N M).hom (y ⊗ₜ x))
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {i : A →ₐc[k] H}
    (hi : Function.Injective i) {g : A} (hg : IsGroupLikeElem k g)
    (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n)
    (hL : Module.finrank k (F.obj (characterObj g hg)) = 1) :
    ∃ e : F ≅ forgetModule, NatTrans.IsMonoidal e.hom := by
  have : Nontrivial (F.obj (characterObj g hg)) :=
    Module.nontrivial_of_finrank_pos (R := k) (hL ▸ one_pos)
  obtain ⟨x, hx⟩ := exists_ne (0 : F.obj (characterObj g hg))
  let _ : CommRing (RegularValue F) :=
    { (inferInstance : Ring (RegularValue F)) with mul_comm := regularValue_mul_comm F hF }
  have : Nontrivial (RegularValue F) := nontrivial_regularValue F
  obtain ⟨t, ht⟩ := exists_finset_mul_pow_mem_adjoin F hi hg hloc x
  let u : RegularValue F := coeffClass F (characterObj g hg) LinearMap.id x
  have hg0 (a : A) (ha : a * g = 0) : a = 0 := hi (by
    rw [map_zero]
    exact (hg.map i).isUnit.mul_left_eq_zero.1 (by rw [← map_mul, ha, map_zero]))
  have hu : u ∈ nonZeroDivisors (RegularValue F) := mem_nonZeroDivisors_iff_right.2 fun z hz => by
    by_contra h
    exact mul_coeffClass_characterObj_ne_zero F hg hg0 hx h hz
  have := Localization.finiteType_away ht
  have : Nontrivial (Localization.Away u) :=
    (IsLocalization.injective (Localization.Away u) (Submonoid.powers_le.2 hu)).nontrivial
  obtain ⟨s'⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := k) (B := Localization.Away u)
  let s : RegularValue F →ₐ[k] k := s'.comp (IsScalarTower.toAlgHom k _ _)
  have hs : s u ≠ 0 := ((IsLocalization.Away.algebraMap_isUnit u).map s').ne_zero
  have hv : valueAt (pointTrans F s) (characterObj g hg) x = s u := apply_pointApp F s _ .id x
  have : IsIso ((pointTrans F s).app (characterObj g hg)) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero
      (valueAt (pointTrans F s) (characterObj g hg))).2 fun y hy => ?_, fun (c : k) =>
        ⟨(c / s u) • x, ?_⟩⟩
    · obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' x hx).1 hL y
      rw [map_smul, hv, smul_eq_zero] at hy
      rw [hy.resolve_right hs, zero_smul]
    · refine (map_smul (valueAt (pointTrans F s) (characterObj g hg)) _ _).trans ?_
      rw [hv]
      exact div_mul_cancel₀ c hs
  have (M : FDComod k A) : IsIso ((pointTrans F s).app M) := by
    let b := Module.finBasis k M
    have hc := isComatrix_coeff M b
    obtain ⟨n, c', hc', h1, h2⟩ := hc.exists_inverse hi hg hloc
    rw [NatTrans.isIso_app_iff_of_iso _ (isoOfMatrix M b)]
    have := isIso_app_characterObj_pow (e := pointTrans F s) hg n
    exact (ConcreteCategory.isIso_iff_bijective _).2 (bijective_of_twisted hF
      (whiskerLeft_copairingOfMatrix hg.pow hc hc' h1 h2)
        ((ConcreteCategory.isIso_iff_bijective _).1 this))
  have := NatIso.isIso_of_isIso_app (pointTrans F s)
  exact ⟨asIso (pointTrans F s), isMonoidal_pointTrans F s⟩

end FDComod
