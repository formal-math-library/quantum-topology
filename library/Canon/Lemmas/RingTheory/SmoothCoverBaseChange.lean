import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.Lemmas.DerivedGeometry.SmoothDescent.FiniteSubcover
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Base change descends along smooth covers

Let `f : M → N` be a semilinear map over a map of rings `R → S`.  If, for each member `S → T` of a
smooth cover of `S`, the composite of `f` with a base change of `N` to `T` is a base change of `M`,
then `f` is a base change.

## Main results

* `DerivedGeometry.bijective_of_smooth_cover`: a linear map is bijective if it is so over each
  member of a smooth cover.
* `DerivedGeometry.isSemilinearBaseChange_of_smooth_cover`: base change descends along smooth covers
  of the target ring.
-/

open TensorProduct

universe u

namespace DerivedGeometry

/-- A linear map is bijective if it is so over each member of a smooth cover. -/
theorem bijective_of_smooth_cover {S : Type*} {M N : Type u} [CommRing S] [AddCommGroup M]
    [Module S M] [AddCommGroup N] [Module S N] {ι : Type*} {T : ι → Type*} [∀ i, CommRing (T i)]
    [∀ i, Algebra S (T i)] [∀ i, Algebra.Smooth S (T i)]
    (h : ∀ p : PrimeSpectrum S, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap S (T i))))
    (L : M →ₗ[S] N) (hL : ∀ i, Function.Bijective (L.lTensor (T i))) : Function.Bijective L := by
  classical
  obtain ⟨s, -, hs⟩ := Algebra.exists_finset_smooth_faithfullyFlat_pi h
  rw [← Module.FaithfullyFlat.lTensor_bijective_iff_bijective S (∀ i : s, T i)]
  let E (X : Type _) [AddCommGroup X] [Module S X] :
      (∀ i : s, T i) ⊗[S] X ≃ₗ[S] ∀ i : s, T i ⊗[S] X :=
    TensorProduct.comm S _ X ≪≫ₗ piRight S S X (fun i : s => T i) ≪≫ₗ
      LinearEquiv.piCongrRight fun i : s => TensorProduct.comm S X (T i)
  have e : (E N).toLinearMap ∘ₗ L.lTensor (∀ i : s, T i) =
      LinearMap.pi (fun i : s => L.lTensor (T i) ∘ₗ LinearMap.proj i) ∘ₗ (E M).toLinearMap :=
    TensorProduct.ext' fun f x => funext fun i => by simp [E]
  have hb : Function.Bijective
      (LinearMap.pi (fun i : s => L.lTensor (T i) ∘ₗ LinearMap.proj i) ∘ₗ (E M).toLinearMap) :=
    (Function.Bijective.piMap fun i : s => hL i).comp (E M).bijective
  rw [← e] at hb
  exact (Function.Bijective.of_comp_iff' (E N).bijective _).1 hb

/-- A linear map becomes bijective over an algebra where its target is a base change, if the
composite with this base change is one of its source. -/
theorem bijective_lTensor_liftBaseChange_of_comp {R S T M N O : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] [AddCommGroup O]
    [Module R O] [Module S O] [Module T O] [IsScalarTower R S O] [IsScalarTower S T O]
    [IsScalarTower R T O] (f : M →ₗ[R] N) {g : N →ₗ[S] O} (hg : IsBaseChange T g)
    (hgf : IsBaseChange T (g.restrictScalars R ∘ₗ f)) :
    Function.Bijective ((LinearMap.liftBaseChange S f).lTensor T) := by
  let L : S ⊗[R] M →ₗ[S] N := LinearMap.liftBaseChange S f
  let j : M →ₗ[R] T ⊗[S] (S ⊗[R] M) :=
    ((TensorProduct.mk S T (S ⊗[R] M) 1).restrictScalars R).comp (TensorProduct.mk R S M 1)
  have hj : IsBaseChange T j :=
    (TensorProduct.isBaseChange R M S).comp (TensorProduct.isBaseChange S (S ⊗[R] M) T)
  have key : (hg.equiv : T ⊗[S] N →ₗ[T] O) ∘ₗ L.baseChange T =
      ((hj.equiv.symm.trans hgf.equiv : T ⊗[S] (S ⊗[R] M) ≃ₗ[T] O) :
        T ⊗[S] (S ⊗[R] M) →ₗ[T] O) := hj.algHom_ext _ _ fun m => by
    have hjm : j m = (1 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m) := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    rw [IsBaseChange.equiv_symm_apply hj m, IsBaseChange.equiv_tmul, one_smul, hjm,
      LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul, IsBaseChange.equiv_tmul,
      one_smul]
    rfl
  have hb : Function.Bijective (fun x => hg.equiv (L.baseChange T x)) := by
    rw [show (fun x => hg.equiv (L.baseChange T x)) =
      (hj.equiv.symm.trans hgf.equiv : T ⊗[S] (S ⊗[R] M) ≃ₗ[T] O) from
        funext fun x => LinearMap.congr_fun key x]
    exact LinearEquiv.bijective _
  exact (Function.Bijective.of_comp_iff' hg.equiv.bijective _).1 hb

/-- The map from the base change to the target of a semilinear map. -/
noncomputable abbrev fromBaseChange {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {φ : R →+* S} (f : M →ₛₗ[φ] N) :
    letI := φ.toAlgebra
    S ⊗[R] M →ₗ[S] N :=
  letI := φ.toAlgebra
  letI := Module.compHom N φ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  LinearMap.liftBaseChange S
    ({ toFun := f, map_add' := map_add f, map_smul' := fun a x => f.map_smulₛₗ a x } : M →ₗ[R] N)

/-- The map from the base change of a semilinear map becomes bijective over an algebra where its
target is a base change, if the composite with this base change is one of its source. -/
theorem bijective_lTensor_fromBaseChange_of_comp {R S T M N O : Type*}
    [CommRing R] [CommRing S] [CommRing T] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module S N] [AddCommGroup O] [Module T O] {φ : R →+* S} {ψ : S →+* T} {χ : R →+* T}
    [RingHomCompTriple φ ψ χ] (f : M →ₛₗ[φ] N) {g : N →ₛₗ[ψ] O} (hg : g.IsSemilinearBaseChange)
    (hgf : (g.comp f : M →ₛₗ[χ] O).IsSemilinearBaseChange) :
    letI := φ.toAlgebra
    letI := ψ.toAlgebra
    Function.Bijective ((fromBaseChange f).lTensor T) := by
  obtain rfl : ψ.comp φ = χ := RingHomCompTriple.comp_eq
  unfold LinearMap.IsSemilinearBaseChange at hg hgf
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  let _ := (ψ.comp φ).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Module R N := Module.compHom N φ
  let _ : Module S O := Module.compHom O ψ
  let _ : Module R O := Module.compHom O (ψ.comp φ)
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S T O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R T O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact bijective_lTensor_liftBaseChange_of_comp (T := T)
    ({ toFun := f, map_add' := map_add f, map_smul' := fun a x => f.map_smulₛₗ a x } : M →ₗ[R] N)
    (g := { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }) hg hgf

/-- **Base change descends along smooth covers of the target ring.** -/
theorem isSemilinearBaseChange_of_smooth_cover {R S M N : Type u} [CommRing R]
    [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {φ : R →+* S}
    (f : M →ₛₗ[φ] N) {ι : Type*} {T O : ι → Type*} [∀ i, CommRing (T i)]
    [∀ i, AddCommGroup (O i)] [∀ i, Module (T i) (O i)] {ψ : ∀ i, S →+* T i} {χ : ∀ i, R →+* T i}
    [∀ i, RingHomCompTriple φ (ψ i) (χ i)] (hψ : ∀ i, (ψ i).Smooth)
    (hs : ∀ p : PrimeSpectrum S, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (ψ i)))
    {g : ∀ i, N →ₛₗ[ψ i] O i} (hg : ∀ i, (g i).IsSemilinearBaseChange)
    (hgf : ∀ i, ((g i).comp f : M →ₛₗ[χ i] O i).IsSemilinearBaseChange) :
    f.IsSemilinearBaseChange := by
  unfold LinearMap.IsSemilinearBaseChange
  let _ := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _ := fun i => (ψ i).toAlgebra
  have : ∀ i, Algebra.Smooth S (T i) := hψ
  have hL : Function.Bijective (fromBaseChange f) :=
    bijective_of_smooth_cover hs _ fun i =>
      bijective_lTensor_fromBaseChange_of_comp f (hg i) (hgf i)
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective _ hL) fun m => ?_
  exact (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)

end DerivedGeometry
