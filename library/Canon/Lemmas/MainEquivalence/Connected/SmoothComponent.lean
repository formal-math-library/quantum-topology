import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Canon.Lemmas.RingTheory.RegularLocal.Smooth

/-!
# Two points in one component of a smooth algebra

In a ring whose local rings are domains the functions that vanish near a point are those that vanish
on its component. In a smooth algebra over a field, two points whose components meet that of a third
lie in an open part that is a domain.

## Main results

* `Localization.AtPrime.ker_algebraMap_eq_of_le`: the functions vanishing near a point.
* `Algebra.Smooth.exists_isDomain_away`: the domain.
-/

/-- The functions that vanish near a prime with a domain as local ring vanish near every smaller
prime, and conversely. -/
theorem Localization.AtPrime.ker_algebraMap_eq_of_le {B : Type*} [CommRing B] {q p : Ideal B}
    [q.IsPrime] [p.IsPrime] [IsDomain (Localization.AtPrime p)] (h : q ≤ p) :
    RingHom.ker (algebraMap B (Localization.AtPrime p)) =
      RingHom.ker (algebraMap B (Localization.AtPrime q)) := by
  ext b
  rw [RingHom.mem_ker, RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl,
    IsLocalization.map_eq_zero_iff q.primeCompl]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨⟨s, fun hq ↦ s.2 (h hq)⟩, hs⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  have h₀ := congrArg (algebraMap B (Localization.AtPrime p)) hs
  rw [map_mul, map_zero, mul_eq_zero, IsLocalization.map_eq_zero_iff p.primeCompl,
    IsLocalization.map_eq_zero_iff p.primeCompl] at h₀
  refine h₀.resolve_left fun ⟨t, ht⟩ ↦ ?_
  exact (‹q.IsPrime›.mem_or_mem (ht ▸ q.zero_mem : (t : B) * s ∈ q)).elim (fun h' ↦ t.2 (h h')) s.2

/-- **Two points in one component of a smooth algebra** lie in an open part that is a domain. -/
theorem Algebra.Smooth.exists_isDomain_away (k : Type*) {B : Type*} [Field k] [CommRing B]
    [Algebra k B] [Algebra.Smooth k B] {p₀ p₁ p₂ q q' : Ideal B} [p₀.IsPrime] [p₁.IsPrime]
    [p₂.IsPrime] [q.IsPrime] [q'.IsPrime] (h₀ : q ≤ p₀) (h₁ : q ≤ p₁) (h₁' : q' ≤ p₁)
    (h₂ : q' ≤ p₂) : ∃ b, b ∉ p₀ ∧ b ∉ p₂ ∧ IsDomain (Localization.Away b) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hdom (p : Ideal B) [p.IsPrime] : IsDomain (Localization.AtPrime p) := by
    have := Algebra.isRegularLocalRing_of_mem_smoothLocus k ⟨p, ‹_›⟩
      (by rw [Algebra.smoothLocus_eq_univ_iff.mpr inferInstance]; trivial)
    exact IsRegularLocalRing.isDomain _
  have := hdom p₀
  have := hdom p₁
  have := hdom p₂
  let N := RingHom.ker (algebraMap B (Localization.AtPrime p₀))
  have hN : N = RingHom.ker (algebraMap B (Localization.AtPrime p₂)) :=
    (Localization.AtPrime.ker_algebraMap_eq_of_le h₀).trans
      ((Localization.AtPrime.ker_algebraMap_eq_of_le h₁).symm.trans
        ((Localization.AtPrime.ker_algebraMap_eq_of_le h₁').trans
          (Localization.AtPrime.ker_algebraMap_eq_of_le h₂).symm))
  have key (p : Ideal B) [p.IsPrime]
      (hp : N = RingHom.ker (algebraMap B (Localization.AtPrime p))) :
      ¬ Module.annihilator B N ≤ p := fun hle ↦ by
    refine Module.notMem_support_iff'.2 (fun x ↦ ?_)
      (Module.mem_support_iff_of_finite.2 hle : (⟨p, ‹_›⟩ : PrimeSpectrum B) ∈ _)
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) x.1).1
      (RingHom.mem_ker.1 (hp ▸ x.2))
    exact ⟨s, s.2, Subtype.ext hs⟩
  obtain ⟨b, hb, hbp⟩ : ∃ b ∈ Module.annihilator B N, b ∉ (p₀ : Set B) ∪ p₂ := by
    by_contra! hle
    exact (Ideal.subset_union.1 hle).elim (key p₀ rfl) (key p₂ hN)
  refine ⟨b, fun h ↦ hbp (.inl h), fun h ↦ hbp (.inr h), ?_⟩
  have hu : IsUnit (algebraMap B (Localization.AtPrime p₀) b) :=
    IsLocalization.map_units (M := p₀.primeCompl) _ ⟨b, fun h ↦ hbp (.inl h)⟩
  refine Function.Injective.isDomain (IsLocalization.Away.lift b hu)
    ((IsLocalization.lift_injective_iff _).2 fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩)
  · simpa only [IsLocalization.Away.lift_eq] using congrArg (IsLocalization.Away.lift b hu) hxy
  · have hxy' : x - y ∈ N := by rw [RingHom.mem_ker, map_sub, hxy, sub_self]
    have h0 : b * (x - y) = 0 := congrArg Subtype.val (Module.mem_annihilator.1 hb ⟨_, hxy'⟩)
    exact (IsLocalization.eq_iff_exists (.powers b) _).2
      ⟨⟨b, Submonoid.mem_powers b⟩, sub_eq_zero.1 ((mul_sub b x y).symm.trans h0)⟩
