import Canon.Lemmas.RingTheory.LengthAtPrime.Endomorphism

/-!
# Restriction to an open set and lengths at a prime

The sections of a quasi-coherent sheaf over the open set where a function `t` does not vanish are
quotients of sections by powers of `t`. An endomorphism of the sheaf has no longer kernel and no
longer cokernel there, if those over the whole set have finite length at a prime.

## Main results

* `Module.lengthAt_quotient_le`, `Module.lengthAt_ker_le`, `Module.lengthAt_off_le`
-/

noncomputable section

namespace Module

variable {S : Type*} [CommRing S] (θ : Ideal S) [θ.IsPrime] {M M' : Type*} [AddCommGroup M]
  [Module S M] [AddCommGroup M'] [Module S M'] {f : M →ₗ[S] M'} {t₀ x₀ : End S M} {t e x : End S M'}

/-- Restriction to an open set does not make quotients longer, at a prime. -/
theorem lengthAt_quotient_le {R₀ : Submodule S M} {R : Submodule S M'} (ht : Function.Surjective t)
    (hft : ∀ m, f (t₀ m) = t (f m)) (hi : ∀ y, ∃ (i : ℕ) (m : M), f m = (t ^ i) y)
    (hR₀ : R₀ ≤ R.comap f) (hR : R.comap t = R) (h : lengthAt θ (M ⧸ R₀) ≠ ⊤) :
    lengthAt θ (M' ⧸ R) ≤ lengthAt θ (M ⧸ R₀) := by
  refine lengthAt_le_of_exists_pow θ (f := R₀.mapQ R f hR₀) (t := R.mapQ R t hR.ge) ⟨?_, ?_⟩ ?_ ?_ h
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, hR, Submodule.mkQ_map_self]
  · rw [← LinearMap.range_eq_top, Submodule.range_mapQ, LinearMap.range_eq_top.2 ht,
      Submodule.map_top, Submodule.range_mkQ]
  · intro m
    obtain ⟨m, rfl⟩ := R₀.mkQ_surjective m
    exact ⟨R₀.mkQ (t₀ m), by simp [hft]⟩
  · intro y
    obtain ⟨y, rfl⟩ := R.mkQ_surjective y
    obtain ⟨i, m, hm⟩ := hi y
    refine ⟨i, R₀.mkQ m, ?_⟩
    rw [← Submodule.mapQ_pow]
    simp [hm]

variable (ht : Function.Bijective t) (he : Function.Injective e) (hft : ∀ m, f (t₀ m) = t (f m))
  (hi : ∀ y, ∃ (i : ℕ) (m : M), f m = (t ^ i) y) (hk : ∀ m, f m = 0 → ∃ i : ℕ, (t₀ ^ i) m = 0)
  (hfx : ∀ m, f (x₀ m) = e (x (f m))) (hx₀ : Commute x₀ t₀) (hx : Commute x t) (hex : Commute e x)

include hfx hex in
theorem map_pow_eq (n : ℕ) (m : M) : f ((x₀ ^ n) m) = (e ^ n) ((x ^ n) (f m)) := by
  rw [← End.mul_apply, ← hex.mul_pow]
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', End.mul_apply, hfx, ih, pow_succ' (e * x)]; rfl

include hft in
theorem map_pow_coord_eq (i : ℕ) (m : M) : f ((t₀ ^ i) m) = (t ^ i) (f m) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', End.mul_apply, hft, ih, pow_succ', End.mul_apply]

include hft hi hk hfx hx₀ hx hex in
theorem exists_mem_ker_pow {n : ℕ} {y : M'} (hy : y ∈ LinearMap.ker (x ^ n)) :
    ∃ i : ℕ, ∃ m ∈ LinearMap.ker (x₀ ^ n), f m = (t ^ i) y := by
  obtain ⟨i, m, hm⟩ := hi y
  obtain ⟨j, hj⟩ := hk ((x₀ ^ n) m) (by
    rw [map_pow_eq hfx hex, hm, ← End.mul_apply (x ^ n), (hx.pow_pow n i).eq, End.mul_apply,
      LinearMap.mem_ker.1 hy, map_zero, map_zero])
  refine ⟨j + i, (t₀ ^ j) m, ?_, ?_⟩
  · rw [LinearMap.mem_ker, ← End.mul_apply, (hx₀.pow_pow n j).eq, End.mul_apply, hj]
  · rw [map_pow_coord_eq hft, hm, pow_add, End.mul_apply]

include ht he hft hi hk hfx hx₀ hx hex in
theorem ker_pow_succ_le {n : ℕ} (h : LinearMap.ker (x₀ ^ (n + 1)) ≤ LinearMap.ker (x₀ ^ n)) :
    LinearMap.ker (x ^ (n + 1)) ≤ LinearMap.ker (x ^ n) := fun y hy => by
  obtain ⟨i, m, hm, h1⟩ := exists_mem_ker_pow hft hi hk hfx hx₀ hx hex hy
  have h2 := map_pow_eq hfx hex n m
  rw [LinearMap.mem_ker.1 (h hm), map_zero, h1, ← End.mul_apply (x ^ n), (hx.pow_pow n i).eq,
    End.mul_apply] at h2
  have h3 : Function.Injective (e ^ n) := by
    rw [End.coe_pow]
    exact he.iterate n
  have h4 : Function.Injective (t ^ i) := by
    rw [End.coe_pow]
    exact ht.1.iterate i
  exact h4 (h3 (h2.symm.trans (by simp)))

include ht he hft hi hk hfx hx₀ hx hex in
/-- Restriction to an open set does not make kernels longer, at a prime. -/
theorem lengthAt_ker_le (h : lengthAt θ (LinearMap.ker x₀) ≠ ⊤) :
    lengthAt θ (LinearMap.ker x) ≤ lengthAt θ (LinearMap.ker x₀) := by
  have h1 : ∀ m ∈ LinearMap.ker x₀, f m ∈ LinearMap.ker x := fun m hm => he (by
    rw [← hfx, LinearMap.mem_ker.1 hm, map_zero, map_zero])
  have h2 : ∀ y ∈ LinearMap.ker x, t y ∈ LinearMap.ker x := fun y hy => by
    rw [LinearMap.mem_ker, ← End.mul_apply, hx.eq, End.mul_apply, LinearMap.mem_ker.1 hy, map_zero]
  refine lengthAt_le_of_exists_pow θ (f := f.restrict h1) (t := t.restrict h2) ⟨?_, ?_⟩ ?_ ?_ h
  · exact fun a b hab => Subtype.ext (ht.1 (congrArg Subtype.val hab))
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := ht.2 y
    refine ⟨⟨z, ht.1 ?_⟩, rfl⟩
    rw [map_zero, ← End.mul_apply, ← hx.eq]
    exact hy
  · rintro ⟨m, hm⟩
    refine ⟨⟨t₀ m, ?_⟩, Subtype.ext (hft m)⟩
    rw [LinearMap.mem_ker, ← End.mul_apply, hx₀.eq, End.mul_apply, LinearMap.mem_ker.1 hm, map_zero]
  · rintro ⟨y, hy⟩
    obtain ⟨i, m, hm, h3⟩ := exists_mem_ker_pow (n := 1) hft hi hk hfx hx₀ hx hex
      (by rwa [pow_one])
    rw [pow_one] at hm
    refine ⟨i, ⟨m, hm⟩, Subtype.ext ?_⟩
    rw [End.pow_restrict]
    exact h3

include ht he hft hi hfx hx hex in
/-- Restriction to an open set does not make the cokernel off the nilpotent part longer. -/
theorem lengthAt_off_le {n : ℕ}
    (h : lengthAt θ (M ⧸ LinearMap.range x₀ ⊔ LinearMap.ker (x₀ ^ n)) ≠ ⊤) :
    lengthAt θ (M' ⧸ LinearMap.range x ⊔ LinearMap.ker (x ^ n)) ≤
      lengthAt θ (M ⧸ LinearMap.range x₀ ⊔ LinearMap.ker (x₀ ^ n)) := by
  have hn : ∀ y, (x ^ n) (t y) = t ((x ^ n) y) := fun y => LinearMap.congr_fun (hx.pow_left n).eq y
  refine lengthAt_quotient_le θ ht.2 hft hi (sup_le ?_ ?_) (le_antisymm ?_ (sup_le ?_ ?_)) h
  · rintro _ ⟨m, rfl⟩
    refine Submodule.mem_sup_left ⟨e (f m), ?_⟩
    rw [hfx]
    exact (LinearMap.congr_fun hex.eq (f m)).symm
  · intro m hm
    refine Submodule.mem_sup_right ?_
    have h3 : Function.Injective (e ^ n) := by
      rw [End.coe_pow]
      exact he.iterate n
    exact h3 (by rw [← map_pow_eq hfx hex, LinearMap.mem_ker.1 hm, map_zero, map_zero])
  · intro y hy
    obtain ⟨_, ⟨a, rfl⟩, b, hb, h1⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 hy)
    obtain ⟨a, rfl⟩ := ht.2 a
    obtain ⟨b, rfl⟩ := ht.2 b
    refine Submodule.mem_sup.2 ⟨x a, ⟨a, rfl⟩, b, ht.1 ?_, ht.1 ?_⟩
    · rw [← hn, LinearMap.mem_ker.1 hb, map_zero]
    · rw [← h1, map_add]
      exact congrArg (· + t b) (LinearMap.congr_fun hx.eq a).symm
  · rintro _ ⟨a, rfl⟩
    exact Submodule.mem_sup_left ⟨t a, LinearMap.congr_fun hx.eq a⟩
  · intro b hb
    refine Submodule.mem_sup_right ?_
    rw [LinearMap.mem_ker, hn, LinearMap.mem_ker.1 hb, map_zero]

end Module
