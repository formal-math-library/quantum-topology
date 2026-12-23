/-
Functions that are constant on the fibres of a map to a smooth variety.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.Birational
import Canon.Lemmas.StatementNotions.GenusOne.IntegralFractions

/-!
# Functions that are constant on fibres

Let a map of affine varieties go to a smooth variety, and let it be onto where a function `D` on the
smooth variety is not zero. If a function is constant on the fibres over these points, then its
product with a power of `D` comes from the smooth variety.

## Main results

* `StatementNotions.GenusOne.exists_map_eq_pow_mul`
-/

open Polynomial

namespace StatementNotions.GenusOne

/-- **Poles of a fraction on a normal variety**, whose ring contains the fractions that are integral
over it: if no power of `D` clears the denominator of `a / b`, then a multiple of `a / b` has a pole
along a subvariety on which `D` is not zero. -/
theorem exists_isPrime_mul_eq_mul {A : Type*} [CommRing A] [IsDomain A] [hA : IsNoetherianRing A]
    (hA' : ∀ {f g : A} {p : A[X]}, p.Monic → (p.scaleRoots f).eval g = 0 → f ∣ g) {a b D : A}
    (hb : b ≠ 0) (h : ∀ i : ℕ, ¬ b ∣ D ^ i * a) :
    ∃ J : Ideal A, J.IsPrime ∧ D ∉ J ∧ ∃ π ∈ J, ∃ u ∉ J, ∃ s, π * (s * a) = u * b := by
  let I (s : A) : Ideal A := Submodule.comap (LinearMap.mulRight A (s * a)) (Ideal.span {b})
  have hI {s x : A} : x ∈ I s ↔ b ∣ x * (s * a) := Ideal.mem_span_singleton
  obtain ⟨_, ⟨s, rfl, hs⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hA
    {J : Ideal A | ∃ s, J = I s ∧ ∀ i : ℕ, D ^ i ∉ J}
    ⟨I 1, 1, rfl, fun i hi ↦ h i (by simpa using hI.1 hi)⟩
  have hle {t x : A} (ht : ∀ i : ℕ, D ^ i ∉ I (t * s)) (hx : x ∈ I (t * s)) : x ∈ I s := by
    by_contra hx'
    refine hmax _ ⟨_, rfl, ht⟩ (lt_of_le_of_ne (fun y hy ↦ hI.2 ?_) fun he ↦ hx' (he ▸ hx))
    rw [show y * (t * s * a) = t * (y * (s * a)) by ring]
    exact (hI.1 hy).mul_left t
  refine ⟨I s, ⟨fun hT ↦ hs 0 (hT ▸ Submodule.mem_top), fun {x y} hxy ↦ ?_⟩,
    fun hD ↦ hs 1 (by rwa [pow_one]), ?_⟩
  · by_cases hy : ∀ i : ℕ, D ^ i ∉ I (y * s)
    · exact .inl (hle hy (hI.2 (by convert hI.1 hxy using 1; ring)))
    push Not at hy
    obtain ⟨i, hi⟩ := hy
    refine .inr (hle (t := D ^ i) (fun j hj ↦ hs (j + i) (hI.2 ?_)) (hI.2 ?_))
    · convert hI.1 hj using 1
      ring
    · convert hI.1 hi using 1
      ring
  -- otherwise the fraction is integral
  by_contra! H
  let K := FractionRing A
  have hb' : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb
  obtain ⟨p, hp, h0⟩ := isIntegral_of_smul_mem_submodule
    (Submodule.map (Algebra.linearMap A K) (I s))
    (fun h0 ↦ hb' ((Submodule.mem_bot A).1 (h0 ▸ Submodule.mem_map_of_mem
      (f := Algebra.linearMap A K) (hI.2 (dvd_mul_right b _)))))
    ((hA.noetherian (I s)).map _) (algebraMap A K (s * a) / algebraMap A K b) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨u, hu⟩ := hI.1 hx
      have hu' := by_contra fun h' ↦ H x hx u h' s (hu.trans (mul_comm _ _))
      refine ⟨u, hu', ?_⟩
      simp only [Algebra.linearMap_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hb', ← map_mul, ← map_mul, mul_comm u, ← hu, mul_comm])
  refine hs 0 (hI.2 ?_)
  rw [pow_zero, one_mul]
  refine hA' hp (IsFractionRing.injective A K ?_)
  have h2 := scaleRoots_eval₂_mul (p := p) (algebraMap A K)
    (algebraMap A K (s * a) / algebraMap A K b) b
  rwa [mul_div_cancel₀ _ hb', h0, mul_zero, eval₂_at_apply, ← map_zero (algebraMap A K)] at h2

/-- **Functions that are constant on the fibres of a map to a smooth variety** come from it, up to
a power of a function outside of whose zeros the map is onto. -/
theorem exists_map_eq_pow_mul {A S : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.Smooth ℂ A] [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S]
    (c : A →ₐ[ℂ] S) {D : A} (hD0 : D ≠ 0)
    (hD : ∀ x : A →ₐ[ℂ] ℂ, x D ≠ 0 → ∃ y : S →ₐ[ℂ] ℂ, y.comp c = x) {m : S}
    (hm : ∀ y y' : S →ₐ[ℂ] ℂ, y.comp c = y'.comp c → y (c D) ≠ 0 → y m = y' m) :
    ∃ (k : ℕ) (b : A), c b = c D ^ k * m := by
  have hc : Function.Injective c := (injective_iff_map_eq_zero c).2 fun a ha ↦ by
    refine (mul_eq_zero.1 (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ)
      (x := D * a) fun x ↦ ?_).eq_zero).resolve_left hD0
    by_cases hx : x D = 0
    · rw [map_mul, hx, zero_mul]
    · obtain ⟨y, rfl⟩ := hD x hx
      rw [map_mul, AlgHom.comp_apply y c a, ha, map_zero, mul_zero]
  obtain ⟨_, ⟨b, rfl⟩, hb, a, ha⟩ := ShortProofs.GoodLocus.exists_fraction_of_forall_eq c.range
    (c D * m) fun g g' h ↦ by
      rw [map_mul, map_mul, ← show g (c D) = g' (c D) from h _ ⟨D, rfl⟩]
      by_cases hg : g (c D) = 0
      · rw [hg, zero_mul, zero_mul]
      · rw [hm g g' (AlgHom.ext fun a ↦ h _ ⟨a, rfl⟩) hg]
  replace ha : c a = c b * (c D * m) := ha
  replace hb : c b ≠ 0 := hb
  by_cases h : ∃ i : ℕ, b ∣ D ^ i * a
  · obtain ⟨i, e, he⟩ := h
    refine ⟨i + 1, e, mul_left_cancel₀ hb ?_⟩
    rw [← map_mul, ← he, map_mul, map_pow, ha]
    ring
  push Not at h
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  obtain ⟨J, hJ, hDJ, π, hπ, u, hu, s, hs⟩ :=
    exists_isPrime_mul_eq_mul (dvd_of_eval_scaleRoots ℂ) (fun h ↦ hb (by rw [h, map_zero])) h
  have hu' : c π * (c s * (c D * m)) = c u := mul_left_cancel₀ hb (by
    rw [← map_mul c b u, mul_comm b u, ← hs, map_mul, map_mul, ha]
    ring)
  have h0 := (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ)
    (x := Ideal.Quotient.mk J (u * D)) fun x ↦ by
      by_cases hx : x (Ideal.Quotient.mk J D) = 0
      · rw [map_mul, map_mul, hx, mul_zero]
      · obtain ⟨y, hy⟩ := hD (x.comp (Ideal.Quotient.mkₐ ℂ J)) hx
        have hy' (a : A) : x (Ideal.Quotient.mk J a) = y (c a) := (DFunLike.congr_fun hy a).symm
        rw [map_mul, map_mul, hy' u, ← hu', map_mul, ← hy' π, Ideal.Quotient.eq_zero_iff_mem.2 hπ,
          map_zero, zero_mul, zero_mul]).eq_zero
  exact ((hJ.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 h0)).elim hu hDJ).elim

end StatementNotions.GenusOne
