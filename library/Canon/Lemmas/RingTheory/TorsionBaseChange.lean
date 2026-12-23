import Canon.DerivedGeometry.DG.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat

/-!
# Maps bijective away from elements generating the unit ideal

A map of rings, or a semilinear map over it, may have kernel and cokernel killed by powers of each
of a family of elements of the source whose images generate the unit ideal of the target. Such a
map of rings is flat and such a semilinear map is a base change.

## Main results

* `RingHom.isLocalizationAway_of_bijective_away`.
* `RingHom.flat_of_bijective_away`.
* `LinearMap.bijective_away_of_localisations`: maps bijective after inverting one element.
* `LinearMap.IsSemilinearBaseChange.of_bijective_away`.
-/

universe u

open TensorProduct

/-- If a ring map is bijective up to powers of `a`, inverting the image of `a` in the target is
inverting `a` in the source. -/
theorem RingHom.isLocalizationAway_of_bijective_away {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a : R) (hker : ∀ x, φ x = 0 → ∃ n, a ^ n * x = 0)
    (hsurj : ∀ y, ∃ n x, φ a ^ n * y = φ x) :
    letI := ((algebraMap S (Localization.Away (φ a))).comp φ).toAlgebra
    IsLocalization.Away a (Localization.Away (φ a)) := by
  let := ((algebraMap S (Localization.Away (φ a))).comp φ).toAlgebra
  refine IsLocalization.Away.mk a (IsLocalization.Away.algebraMap_isUnit (φ a)) (fun z => ?_)
    fun x y h => ?_
  · obtain ⟨n, s, hs⟩ := IsLocalization.Away.surj (φ a) z
    obtain ⟨m, r, hr⟩ := hsurj s
    refine ⟨n + m, r, ?_⟩
    show z * algebraMap S (Localization.Away (φ a)) (φ a) ^ (n + m) =
      algebraMap S (Localization.Away (φ a)) (φ r)
    rw [pow_add, ← mul_assoc, hs, ← hr, map_mul, map_pow, mul_comm]
  · obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (φ a) (show algebraMap S
      (Localization.Away (φ a)) (φ x) = algebraMap S (Localization.Away (φ a)) (φ y) from h)
    obtain ⟨m, hm⟩ := hker (a ^ n * (x - y)) (by
      rw [map_mul, map_pow, map_sub, mul_sub, hn, sub_self])
    refine ⟨m + n, sub_eq_zero.1 ?_⟩
    rw [← mul_sub, pow_add, mul_assoc, hm]

/-- A ring map bijective up to powers of elements whose images generate the unit ideal of the
target is flat. -/
theorem RingHom.flat_of_bijective_away {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {ι : Type*} (a : ι → R) (hspan : Ideal.span (Set.range fun j => φ (a j)) = ⊤)
    (hker : ∀ j x, φ x = 0 → ∃ n, a j ^ n * x = 0)
    (hsurj : ∀ j y, ∃ n x, φ (a j) ^ n * y = φ x) : φ.Flat := by
  refine RingHom.Flat.ofLocalizationSpanTarget φ _ hspan ?_
  rintro ⟨_, j, rfl⟩
  let := ((algebraMap S (Localization.Away (φ (a j)))).comp φ).toAlgebra
  have := φ.isLocalizationAway_of_bijective_away (a j) (hker j) (hsurj j)
  exact IsLocalization.flat (Localization.Away (φ (a j))) (Submonoid.powers (a j))

/-- A semilinear map `Φ : M → M'` is bijective up to powers of `a` if a localisation `U` of `M` at
`a` factors through it, compatibly with a localisation `V` of `M'` at the image of `a`. -/
theorem LinearMap.bijective_away_of_localisations {R S T T' M M' N N' : Type*} [CommRing R]
    [CommRing S] [CommRing T] [CommRing T'] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module S M'] [AddCommGroup N] [Module T N] [AddCommGroup N'] [Module T' N'] {φ : R →+* S}
    {ψ : S →+* T} {μ : R →+* T} {ν : S →+* T'} {χ : T →+* T'} (Φ : M →ₛₗ[φ] M')
    (Ψ : M' →ₛₗ[ψ] N) (U : M →ₛₗ[μ] N) (V : M' →ₛₗ[ν] N') (X : N →ₛₗ[χ] N') {a : R}
    (hu : ∀ x, Ψ (Φ x) = U x) (hv : ∀ x', X (Ψ x') = V x') (hcomp : ∀ x, X (U x) = V (Φ x))
    (ha : ψ (φ a) = μ a) (hkerU : ∀ x, U x = 0 → ∃ n : ℕ, a ^ n • x = 0)
    (hsurjU : ∀ y, ∃ (n : ℕ) (x : M), μ a ^ n • y = U x)
    (hkerV : ∀ x', V x' = 0 → ∃ n : ℕ, φ a ^ n • x' = 0) :
    (∀ x, Φ x = 0 → ∃ n : ℕ, a ^ n • x = 0) ∧
      ∀ x', ∃ (n : ℕ) (x : M), φ a ^ n • x' = Φ x := by
  refine ⟨fun x hx => hkerU x (by rw [← hu, hx, map_zero]), fun x' => ?_⟩
  obtain ⟨m, x, hx⟩ := hsurjU (Ψ x')
  have h : V (φ a ^ m • x' - Φ x) = 0 := by
    rw [map_sub, ← hv, ← hcomp, map_smulₛₗ Ψ, map_pow, ha, hx, sub_self]
  obtain ⟨n, hn⟩ := hkerV _ h
  refine ⟨n + m, a ^ n • x, ?_⟩
  rw [map_smulₛₗ Φ, map_pow, pow_add, mul_smul, ← sub_eq_zero, ← smul_sub]
  exact hn

namespace LinearMap.IsSemilinearBaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

/-- A semilinear map bijective up to powers of elements whose images generate the unit ideal of
the target ring, over a ring map surjective up to these powers, is a base change. -/
theorem of_bijective_away (g : M →ₛₗ[φ] N) {ι : Type*} (a : ι → R)
    (hspan : Ideal.span (Set.range fun j => φ (a j)) = ⊤)
    (hring : ∀ j s, ∃ n r, φ (a j) ^ n * s = φ r)
    (hker : ∀ j x, g x = 0 → ∃ n, a j ^ n • x = 0)
    (hsurj : ∀ j y, ∃ n x, φ (a j) ^ n • y = g x) : g.IsSemilinearBaseChange := by
  unfold LinearMap.IsSemilinearBaseChange
  let _ := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g' : M →ₗ[R] N :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  let E : S ⊗[R] M →ₗ[S] N := (TensorProduct.isBaseChange R M S).lift g'
  have hE : ∀ m, E (1 ⊗ₜ m) = g m := fun m => (TensorProduct.isBaseChange R M S).lift_eq g' m
  have hone : ∀ j (t : S ⊗[R] M), ∃ n m, φ (a j) ^ n • t = (1 : S) ⊗ₜ[R] m := fun j t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by rw [smul_zero, TensorProduct.tmul_zero]⟩
    | tmul s m =>
      obtain ⟨n, r, hr⟩ := hring j s
      refine ⟨n, r • m, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, hr, ← TensorProduct.smul_tmul, Algebra.smul_def,
        mul_one]
      rfl
    | add t t' ht ht' =>
      obtain ⟨n, m, hm⟩ := ht
      obtain ⟨n', m', hm'⟩ := ht'
      refine ⟨n + n', a j ^ n' • m + a j ^ n • m', ?_⟩
      rw [smul_add, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        ← hm, ← hm', ← algebraMap_smul S (a j ^ n'), ← algebraMap_smul S (a j ^ n), map_pow,
        map_pow, show algebraMap R S (a j) = φ (a j) from rfl, ← mul_smul, ← mul_smul, ← pow_add,
        ← pow_add, add_comm n' n]
  have hinj : Function.Injective E := (injective_iff_map_eq_zero E).2 fun t ht => by
    refine Submodule.mem_bot S |>.1 (Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥ _ hspan t ?_)
    rintro ⟨_, j, rfl⟩
    obtain ⟨n, m, hm⟩ := hone j t
    obtain ⟨n', hn'⟩ := hker j m (by rw [← hE, ← hm, map_smul, ht, smul_zero])
    refine ⟨n' + n, (Submodule.mem_bot S).2 ?_⟩
    show φ (a j) ^ (n' + n) • t = 0
    rw [pow_add, mul_smul, hm, ← map_pow, show φ (a j ^ n') = algebraMap R S (a j ^ n') from rfl,
      algebraMap_smul, ← TensorProduct.tmul_smul, hn', TensorProduct.tmul_zero]
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective E ⟨hinj, fun y => ?_⟩) hE
  refine LinearMap.mem_range.1
    (Submodule.mem_of_span_eq_top_of_smul_pow_mem (LinearMap.range E) _ hspan y ?_)
  rintro ⟨_, j, rfl⟩
  obtain ⟨n, m, hm⟩ := hsurj j y
  exact ⟨n, LinearMap.mem_range.2 ⟨1 ⊗ₜ m, (hE m).trans hm.symm⟩⟩

end LinearMap.IsSemilinearBaseChange
