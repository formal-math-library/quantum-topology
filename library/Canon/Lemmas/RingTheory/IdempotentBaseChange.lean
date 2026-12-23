import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.RingTheory.Localization.Away.Lemmas
import Mathlib.RingTheory.RingHom.Flat

/-!
# Base change to what an idempotent cuts out

A surjection of rings whose kernel is killed by an idempotent going to one is flat, and a base
change map along it is surjective and loses only what the idempotent kills.

## Main results

* `RingHom.flat_of_surjective_idempotent`: flatness.
* `RingHom.IsBaseChangeMap.smul_eq_zero_of_surjective`: the kernel of a base change map.
* `RingHom.IsBaseChangeMap.surjective`: base change maps along surjections are surjective.
-/

universe u

noncomputable section

/-- A surjection whose kernel is killed by an idempotent going to one is flat. -/
theorem RingHom.flat_of_surjective_idempotent {R S : Type u} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Surjective φ) {ε : R} (hidem : IsIdempotentElem ε)
    (hε : φ ε = 1) (hzero : ∀ r, φ r = 0 → ε * r = 0) : φ.Flat := by
  algebraize [φ]
  have : IsLocalization.Away ε S := by
    refine IsLocalization.away_of_isIdempotentElem hidem (le_antisymm (fun a ha => ?_) ?_) hφ
    · refine Ideal.mem_span_singleton'.2 ⟨a, ?_⟩
      rw [mul_sub, mul_one, mul_comm a, hzero a (RingHom.mem_ker.1 ha), sub_zero]
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
        map_one]
      exact sub_eq_zero.2 hε.symm
  exact IsLocalization.flat S (Submonoid.powers ε)

/-- A base change along a surjection whose kernel is killed by an element loses only what that
element kills. -/
theorem RingHom.IsBaseChangeMap.smul_eq_zero_of_surjective {R S M N : Type u} [CommRing R]
    [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {φ : R →+* S}
    (hφ : Function.Surjective φ) {u : M →+ N} (hu : φ.IsBaseChangeMap u) {ε : R}
    (hzero : ∀ r, φ r = 0 → ε * r = 0) {x : M} (hx : u x = 0) : ε • x = 0 := by
  let K : Submodule R M := LinearMap.ker (LinearMap.lsmul R M ε)
  let : SMul S (M ⧸ K) := ⟨fun c q => Function.surjInv hφ c • q⟩
  have hc : ∀ r (q : M ⧸ K), φ r • q = r • q := fun r q => by
    obtain ⟨v, rfl⟩ := K.mkQ_surjective q
    refine (K.mkQ.map_smul (Function.surjInv hφ (φ r)) v).symm.trans
      (((Submodule.Quotient.eq K).2 ?_).trans (K.mkQ.map_smul r v))
    show ε • (Function.surjInv hφ (φ r) • v - r • v) = 0
    rw [← sub_smul, smul_smul, hzero _ (by rw [map_sub, Function.surjInv_eq hφ, sub_self]),
      zero_smul]
  let : Module S (M ⧸ K) := Function.Surjective.moduleLeft φ hφ hc
  obtain ⟨w, hw, -⟩ := hu.existsUnique (M ⧸ K) K.mkQ.toAddMonoidHom fun r v =>
    (K.mkQ.map_smul r v).trans (hc r _).symm
  have h : K.mkQ x = 0 := (hw x).symm.trans (by rw [hx, map_zero])
  exact (Submodule.Quotient.mk_eq_zero K).1 h

/-- A base change along a surjection is surjective. -/
theorem RingHom.IsBaseChangeMap.surjective {R S M N : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {φ : R →+* S}
    (hφ : Function.Surjective φ) {u : M →+ N} (hu : φ.IsBaseChangeMap u) :
    Function.Surjective u := fun y => by
  have hy : y ∈ Submodule.span S (Set.range u) := hu.span_range ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => exact ⟨0, map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', rfl⟩ := hz
    exact ⟨x + x', map_add _ _ _⟩
  | smul a y _ hy =>
    obtain ⟨a, rfl⟩ := hφ a
    obtain ⟨x, rfl⟩ := hy
    exact ⟨a • x, hu.map_smul a x⟩

end
