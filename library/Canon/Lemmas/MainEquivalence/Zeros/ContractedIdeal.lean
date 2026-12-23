import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.Basic

/-!
# Contractions of principal ideals to the base

Let `b` be an element of a faithfully flat algebra that is near each point of the base the product
of a function on the base and a unit.  Then the contraction of the ideal of `b` to the base is
locally principal and generates the ideal of `b`.

## Main results

* `MainEquivalence.map_comap_span`: the contraction generates the ideal.
* `MainEquivalence.exists_comap_span_dvd`: the contraction is locally principal.
-/

namespace MainEquivalence

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {b : B}

/-- If an element divides another one in a localisation, then it divides a multiple of it. -/
theorem exists_dvd_mul_of_localization {S : Type*} [CommRing S] [Algebra B S] (M : Submonoid B)
    [IsLocalization M S] {x y : B} (h : algebraMap B S x ∣ algebraMap B S y) :
    ∃ m ∈ M, x ∣ m * y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨⟨w, m⟩, rfl⟩ := IsLocalization.mk'_surjective M c
  obtain ⟨n, hn⟩ := (IsLocalization.eq_iff_exists M S).1 (show algebraMap B S (y * m) =
    algebraMap B S (x * w) by
      rw [map_mul, hc, mul_assoc, IsLocalization.mk'_spec, map_mul])
  exact ⟨n * m, mul_mem n.2 m.2, n * w, by linear_combination hn⟩

/-- An element that is associated to one of the base in the localisation at a prime of the base is
so near this prime. -/
theorem exists_dvd_of_associated {p : Ideal A} [p.IsPrime] {S : Type*} [CommRing S] [Algebra B S]
    [Algebra A S] [IsScalarTower A B S]
    [IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl) S] {a : A}
    (h : Associated (algebraMap B S b) (algebraMap A S a)) :
    ∃ f ∉ p, ∃ a : A, b ∣ algebraMap A B a ∧ algebraMap A B a ∣ algebraMap A B f * b := by
  rw [IsScalarTower.algebraMap_apply A B S] at h
  obtain ⟨_, ⟨f, hf, rfl⟩, h₁⟩ := exists_dvd_mul_of_localization
    (Algebra.algebraMapSubmonoid B p.primeCompl) h.dvd
  obtain ⟨_, ⟨g, hg, rfl⟩, h₂⟩ := exists_dvd_mul_of_localization
    (Algebra.algebraMapSubmonoid B p.primeCompl) h.dvd'
  refine ⟨f * g, p.primeCompl.mul_mem hf hg, f * a, by rwa [map_mul], ?_⟩
  rw [map_mul, map_mul, mul_assoc]
  exact mul_dvd_mul_left _ h₂

variable (h : ∀ p : Ideal A, p.IsPrime → ∃ f ∉ p, ∃ a : A, b ∣ algebraMap A B a ∧
  algebraMap A B a ∣ algebraMap A B f * b)

include h

/-- **The contraction generates the ideal.** -/
theorem map_comap_span :
    ((Ideal.span {b}).comap (algebraMap A B)).map (algebraMap A B) = Ideal.span {b} := by
  refine le_antisymm Ideal.map_comap_le ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  let J := ((Ideal.span {b}).comap (algebraMap A B)).map (algebraMap A B)
  let I : Ideal A := (J.colon {b}).comap (algebraMap A B)
  have hI : I = ⊤ := by
    by_contra hI
    obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨f, hf, a, h₁, h₂⟩ := h p hp.isPrime
    exact hf (hIp (Ideal.mem_comap.2 (Submodule.mem_colon_singleton.2 (J.mem_of_dvd h₂
      (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 h₁)))))))
  have h₁ : (1 : A) ∈ I := hI ▸ Submodule.mem_top
  have := Submodule.mem_colon_singleton.1 (Ideal.mem_comap.1 h₁)
  rwa [map_one, one_smul] at this

/-- **The contraction is locally principal.** -/
theorem exists_comap_span_dvd [Module.FaithfullyFlat A B] (p : Ideal A) (hp : p.IsPrime) :
    ∃ f ∉ p, ∃ a ∈ (Ideal.span {b}).comap (algebraMap A B),
      ∀ j ∈ (Ideal.span {b}).comap (algebraMap A B), a ∣ f * j := by
  obtain ⟨f, hf, a, h₁, h₂⟩ := h p hp
  refine ⟨f, hf, a, Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 h₁), fun j hj => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B)
    (Ideal.span {a}), Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton, map_mul]
  exact h₂.trans (mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hj)))

end MainEquivalence
