import Canon.Lemmas.MatrixFactorization.LocalizedCech

/-!
# Homotopy equivalences of total Čech complexes

A linear map of differential modules over a ring induces a map of their total Čech complexes for a
family of scalars, and a homotopy induces a homotopy.  So a homotopy equivalence `M ≃ M'` that is
linear over the ring, as from the translation complex of a fibre to its constants, gives a homotopy
equivalence of the total Čech complexes (`differential_cochainMap`,
`sub_cochainMap_cochainMap`).
-/

noncomputable section

open Finset LocalizedCech

namespace OblomkovRozansky.CechHomotopy

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] (g : ι → R)
  {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M'']
  {N : Finset ι → Type*} [∀ J, AddCommGroup (N J)] [∀ J, Module R (N J)]
  (φ : ∀ J, M →ₗ[R] N J) [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ J)]
  {N' : Finset ι → Type*} [∀ J, AddCommGroup (N' J)] [∀ J, Module R (N' J)]
  (φ' : ∀ J, M' →ₗ[R] N' J) [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ' J)]
  {N'' : Finset ι → Type*} [∀ J, AddCommGroup (N'' J)] [∀ J, Module R (N'' J)]
  (φ'' : ∀ J, M'' →ₗ[R] N'' J)
  [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ'' J)]

/-- The map of localizations induced by a linear map. -/
def localHom (J : Finset ι) : (M →ₗ[R] M') →ₗ[R] N J →ₗ[R] N' J :=
  IsLocalizedModule.map (Submonoid.powers (∏ j ∈ J, g j)) (φ J) (φ' J)

omit [LinearOrder ι] in
/-- The induced map on an element. -/
@[simp]
theorem localHom_apply (J : Finset ι) (f : M →ₗ[R] M') (m : M) :
    localHom g φ φ' J f (φ J m) = φ' J (f m) :=
  IsLocalizedModule.map_apply _ _ _ _ _

omit [LinearOrder ι] in
/-- The induced maps compose. -/
theorem localHom_comp (J : Finset ι) (f : M →ₗ[R] M') (f' : M' →ₗ[R] M'') (x : N J) :
    localHom g φ' φ'' J f' (localHom g φ φ' J f x) = localHom g φ φ'' J (f'.comp f) x :=
  LinearMap.congr_fun (IsLocalizedModule.linearMap_ext (Submonoid.powers (∏ j ∈ J, g j)) (φ J)
    (φ'' J) (g := localHom g φ' φ'' J f' ∘ₗ localHom g φ φ' J f)
    (g' := localHom g φ φ'' J (f'.comp f)) (LinearMap.ext fun m => by simp)) x

/-- The induced maps commute with restriction. -/
theorem localHom_restrict {I J : Finset ι} (h : I ⊆ J) (f : M →ₗ[R] M') (x : N I) :
    localHom g φ φ' J f (restrict g φ I J x) = restrict g φ' I J (localHom g φ φ' I f x) := by
  refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (∏ j ∈ I, g j)) (φ I)
    (j := localHom g φ φ' J f ∘ₗ restrict g φ I J)
    (k := restrict g φ' I J ∘ₗ localHom g φ φ' I f)
    (isUnit_prod_of_subset g φ' h) ?_) x
  ext m
  simp [h]

/-- The map of cochains induced by a linear map. -/
def cochainMap (f : M →ₗ[R] M') : (∀ J, N J) →ₗ[R] ∀ J, N' J :=
  LinearMap.pi fun J => localHom g φ φ' J f ∘ₗ LinearMap.proj J

omit [LinearOrder ι] in
/-- The map of cochains at a set. -/
theorem cochainMap_apply (f : M →ₗ[R] M') (x : ∀ J, N J) (J : Finset ι) :
    cochainMap g φ φ' f x J = localHom g φ φ' J f (x J) :=
  rfl

/-- A chain map induces a chain map of the total Čech complexes. -/
theorem differential_cochainMap {d : Module.End R M} {d' : Module.End R M'} {f : M →ₗ[R] M'}
    (hf : d'.comp f = f.comp d) (x : ∀ J, N J) :
    differential g φ' d' (cochainMap g φ φ' f x) =
      cochainMap g φ φ' f (differential g φ d x) := by
  funext J
  simp only [differential_apply, cochainMap_apply, map_add, map_sum, map_smul]
  congr 1
  · rw [show localEnd g φ' J d' = localHom g φ' φ' J d' from rfl, localHom_comp,
      show localEnd g φ J d = localHom g φ φ J d from rfl, localHom_comp, hf]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [localHom_restrict g φ φ' (J.erase_subset i)]

omit [LinearOrder ι] in
/-- The induced maps of cochains compose. -/
theorem cochainMap_cochainMap (f : M →ₗ[R] M') (f' : M' →ₗ[R] M'') (x : ∀ J, N J) :
    cochainMap g φ' φ'' f' (cochainMap g φ φ' f x) = cochainMap g φ φ'' (f'.comp f) x :=
  funext fun J => localHom_comp g φ φ' φ'' J f f' (x J)

omit [LinearOrder ι] in
/-- The identity induces the identity. -/
theorem cochainMap_id (x : ∀ J, N J) : cochainMap g φ φ LinearMap.id x = x :=
  funext fun J => LinearMap.congr_fun (IsLocalizedModule.linearMap_ext
    (Submonoid.powers (∏ j ∈ J, g j)) (φ J) (φ J) (g := localHom g φ φ J LinearMap.id)
    (g' := LinearMap.id) (LinearMap.ext fun m => by simp)) (x J)

/-- The homotopy of cochains induced by a homotopy. -/
def cochainHomotopy (h : Module.End R M) (x : ∀ J, N J) : ∀ J, N J :=
  fun J => (-1 : R) ^ J.card • localHom g φ φ J h (x J)

/-- A homotopy equivalence induces one: if `f' ∘ f` differs from the identity by the
anticommutator of `d` and `h`, so does the map of total complexes by that of the induced
homotopy. -/
theorem sub_cochainMap_cochainMap {d : Module.End R M} {f : M →ₗ[R] M'} {f' : M' →ₗ[R] M}
    {h : Module.End R M} (hh : d * h + h * d = LinearMap.id - f'.comp f) (x : ∀ J, N J) :
    x - cochainMap g φ' φ f' (cochainMap g φ φ' f x) =
      differential g φ d (cochainHomotopy g φ h x) +
        cochainHomotopy g φ h (differential g φ d x) := by
  funext J
  have hsq : (-1 : R) ^ J.card * (-1 : R) ^ J.card = 1 := by rw [← mul_pow]; simp
  have key : localHom g φ φ J d (localHom g φ φ J h (x J)) +
      localHom g φ φ J h (localHom g φ φ J d (x J)) =
      x J - cochainMap g φ φ (f'.comp f) x J := by
    rw [localHom_comp, localHom_comp, ← LinearMap.add_apply, ← map_add,
      show d.comp h + h.comp d = LinearMap.id - f'.comp f from hh, map_sub, LinearMap.sub_apply,
      ← cochainMap_apply g φ φ LinearMap.id x J, cochainMap_id]
    rfl
  rw [Pi.sub_apply, Pi.add_apply, cochainMap_cochainMap, differential_apply]
  simp only [cochainHomotopy, differential_apply, map_add, map_sum, map_smul,
    show localEnd g φ J d = localHom g φ φ J d from rfl, smul_add, Finset.smul_sum, smul_smul, hsq,
    one_smul]
  rw [show ∀ a b c e : N J, a + b + (c + e) = (a + c) + (b + e) by intros; abel, key,
    ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  intro i hi
  rw [localHom_restrict g φ φ (J.erase_subset i), ← Finset.card_erase_add_one hi, pow_succ]
  module

end OblomkovRozansky.CechHomotopy
