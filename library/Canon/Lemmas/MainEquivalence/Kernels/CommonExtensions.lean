import Canon.Lemmas.LanglandsTheory.ChartDetect.Algebra

/-!
# Common extensions of domains

Let `B → G` be an injective map of domains of finite type over a field. Every map from `B` to a
domain `S` that does not kill a certain function extends to `G` after an extension of `S`. So a
property of the primes of a noetherian ring that spreads from each prime to an open part of its
closure holds for all of them in the same bound.

## Main results

* `MainEquivalence.exists_ne_zero_forall_extension`: common extensions, in a field.
* `MainEquivalence.exists_smooth_domain`: in a smooth domain of finite type.
* `MainEquivalence.exists_forall_primeSpectrum`: bounds for all primes.
-/

universe u

open Function
open scoped TensorProduct

namespace MainEquivalence

/-- **Noetherian induction for bounds.** A property of numbers and primes that holds for all large
numbers on an open part of the closure of each prime holds for all large numbers everywhere. -/
theorem exists_forall_primeSpectrum {D : Type*} [CommRing D] [IsNoetherianRing D]
    {P : ℕ → PrimeSpectrum D → Prop}
    (h : ∀ p : PrimeSpectrum D, ∃ f ∉ p.asIdeal, ∃ m₀, ∀ m ≥ m₀, ∀ q : PrimeSpectrum D,
      p ≤ q → f ∉ q.asIdeal → P m q) : ∃ m₀, ∀ m ≥ m₀, ∀ q, P m q := by
  suffices key : ∀ I : Ideal D, ∃ m₀, ∀ m ≥ m₀, ∀ q : PrimeSpectrum D, I ≤ q.asIdeal → P m q by
    obtain ⟨m₀, h⟩ := key ⊥
    exact ⟨m₀, fun m hm q => h m hm q bot_le⟩
  intro I
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    have hspan {f : D} (hf : f ∉ I) := ih (I ⊔ Ideal.span {f})
      (left_lt_sup.2 fun h => hf (h (Ideal.mem_span_singleton_self f)))
    have hle {f : D} {q : PrimeSpectrum D} (hq : I ≤ q.asIdeal) (hf : f ∈ q.asIdeal) :
        I ⊔ Ideal.span {f} ≤ q.asIdeal := sup_le hq ((Ideal.span_singleton_le_iff_mem _).2 hf)
    by_cases hI : Ideal.IsPrime I
    · obtain ⟨f, hf, m₁, h₁⟩ := h ⟨I, hI⟩
      obtain ⟨m₂, h₂⟩ := hspan hf
      refine ⟨max m₁ m₂, fun m hm q hq => ?_⟩
      by_cases hfq : f ∈ q.asIdeal
      · exact h₂ m (le_of_max_le_right hm) q (hle hq hfq)
      · exact h₁ m (le_of_max_le_left hm) q hq hfq
    · obtain h' | ⟨a, ha, b, hb, hab⟩ := Ideal.not_isPrime_iff.1 hI
      · exact ⟨0, fun m _ q hq => absurd (top_le_iff.1 (h'.ge.trans hq)) q.2.ne_top⟩
      · obtain ⟨m₁, h₁⟩ := hspan ha
        obtain ⟨m₂, h₂⟩ := hspan hb
        refine ⟨max m₁ m₂, fun m hm q hq =>
          (q.2.mem_or_mem (hq hab)).elim (fun h => ?_) fun h => ?_⟩
        · exact h₁ m (le_of_max_le_left hm) q (hle hq h)
        · exact h₂ m (le_of_max_le_right hm) q (hle hq h)

variable {k : Type u} [Field k] {S G : Type u} [CommRing S] [Algebra k S] [CommRing G] [Algebra k G]

/-- **Common extensions of domains**: away from one function, maps to domains extend along an
injective map of finite type after an extension of the domain. -/
theorem exists_ne_zero_forall_extension {B : Type u} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] [IsDomain G] [Algebra.FiniteType k G] {φ : B →ₐ[k] G}
    (hφ : Injective φ) : ∃ f : B, f ≠ 0 ∧ ∀ {S : Type u} [CommRing S] [IsDomain S] [Algebra k S]
      (p : B →ₐ[k] S), p f ≠ 0 → ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (i : S →ₐ[k] Ω)
        (j : G →ₐ[k] Ω), Injective i ∧ i.comp p = j.comp φ := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hft : φ.toRingHom.FiniteType :=
    RingHom.FiniteType.of_comp_finiteType (f := algebraMap k B) (by
      rw [show φ.toRingHom.comp (algebraMap k B) = algebraMap k G from φ.comp_algebraMap]
      exact RingHom.finiteType_algebraMap.2 inferInstance)
  obtain ⟨f, hf, h⟩ := LanglandsTheory.exists_ne_zero_forall_mem_range_comap
    (RingHom.FinitePresentation.of_finiteType.1 hft)
    ⟨⊥, PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).1 hφ)⟩
  refine ⟨f, hf, fun {S} _ _ _ p hp => ?_⟩
  let P : PrimeSpectrum B := ⟨RingHom.ker p, RingHom.ker_isPrime p⟩
  obtain ⟨Q, hQ⟩ := h P hp
  have hQ : Q.asIdeal.comap φ = RingHom.ker p := congrArg PrimeSpectrum.asIdeal hQ
  let L := FractionRing S
  let M := FractionRing (G ⧸ Q.asIdeal)
  let γ : (B ⧸ RingHom.ker p) →ₐ[k] L :=
    (IsScalarTower.toAlgHom k S L).comp (Ideal.kerLiftAlg p)
  let δ : (B ⧸ RingHom.ker p) →ₐ[k] M :=
    (IsScalarTower.toAlgHom k (G ⧸ Q.asIdeal) M).comp (Ideal.quotientMapₐ Q.asIdeal φ hQ.ge)
  obtain ⟨N, _, _, g, h, e⟩ := LanglandsTheory.exists_extension_pair γ δ
    ((IsFractionRing.injective S L).comp (Ideal.kerLiftAlg_injective p))
    ((IsFractionRing.injective _ M).comp (Ideal.quotientMap_injective' (H := hQ.ge) hQ.le))
  refine ⟨N, inferInstance, inferInstance, g.comp (IsScalarTower.toAlgHom k S L),
    h.comp ((IsScalarTower.toAlgHom k (G ⧸ Q.asIdeal) M).comp (Ideal.Quotient.mkₐ k _)),
    g.toRingHom.injective.comp (IsFractionRing.injective S L), ?_⟩
  exact congrArg (fun t : (B ⧸ RingHom.ker p) →ₐ[k] N => t.comp (Ideal.Quotient.mkₐ k _)) e

/-- **Models in smooth domains**: maps to a field factor through a smooth domain of finite type, in
which a given function that is not zero in the field is invertible. -/
theorem exists_smooth_domain [PerfectField k] [Algebra.FiniteType k S] [Algebra.FiniteType k G]
    {Ω : Type u} [Field Ω] [Algebra k Ω] (i : S →ₐ[k] Ω) (j : G →ₐ[k] Ω) {g : G} (hg : j g ≠ 0) :
    ∃ (S' : Type u) (_ : CommRing S') (_ : IsDomain S') (_ : Algebra k S')
      (_ : Algebra.FiniteType k S') (_ : Algebra.Smooth k S') (κ : S' →ₐ[k] Ω) (_ : Injective κ)
      (i' : S →ₐ[k] S') (j' : G →ₐ[k] S'), κ.comp i' = i ∧ κ.comp j' = j ∧ IsUnit (j' g) := by
  let ψ := Algebra.TensorProduct.productMap i j
  let A := ψ.range
  have : Algebra.FiniteType k (S ⊗[k] G) := .trans (S := S) inferInstance inferInstance
  have : Algebra.FiniteType k A := .of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  let i₀ : S →ₐ[k] A := ψ.rangeRestrict.comp Algebra.TensorProduct.includeLeft
  let j₀ : G →ₐ[k] A := ψ.rangeRestrict.comp Algebra.TensorProduct.includeRight
  obtain ⟨a, ha, hs⟩ := LanglandsTheory.exists_ne_zero_and_smooth_away (k := k) A
  have hi : A.val.comp i₀ = i := Algebra.TensorProduct.productMap_left i j
  have hj : A.val.comp j₀ = j := Algebra.TensorProduct.productMap_right i j
  have hg₀ : a * j₀ g ≠ 0 := mul_ne_zero ha fun h =>
    hg ((AlgHom.congr_fun hj g).symm.trans (congrArg A.val h))
  let S' := Localization.Away (a * j₀ g)
  have := hs (j₀ g)
  have h₀ := powers_le_nonZeroDivisors_of_noZeroDivisors hg₀
  have : IsDomain S' := IsLocalization.isDomain_localization h₀
  let κ : S' →ₐ[k] Ω := IsLocalization.liftAlgHom (M := .powers (a * j₀ g)) (f := A.val) (by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 fun h => pow_ne_zero n hg₀ (Subtype.ext h))
  have hκ : κ.comp (IsScalarTower.toAlgHom k A S') = A.val :=
    AlgHom.ext fun x => IsLocalization.lift_eq _ x
  refine ⟨S', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, κ, ?_,
    (IsScalarTower.toAlgHom k A S').comp i₀, (IsScalarTower.toAlgHom k A S').comp j₀, ?_, ?_, ?_⟩
  · exact (IsLocalization.lift_injective_iff _).2 fun x y =>
      (IsLocalization.injective S' h₀).eq_iff.trans Subtype.ext_iff
  · rw [← AlgHom.comp_assoc, hκ, hi]
  · rw [← AlgHom.comp_assoc, hκ, hj]
  · exact isUnit_of_dvd_unit (map_dvd (algebraMap A S') (Dvd.intro_left a rfl))
      (IsLocalization.Away.algebraMap_isUnit (S := S') (a * j₀ g))

end MainEquivalence
