import Canon.AlgebraicTopology.StableHomotopy.AndersonDual.Sanity
import Canon.Lemmas.FurtherProofs.ReflectionComparison.PrimaryCharacter
import Canon.Lemmas.StableHomotopy.SignLoopAdditive

/-!
# Restriction of maps to the Anderson dual along a map that kills an element

For `K = Σ^m Iℤ(1)` and a map of spectra `i : A → M` that kills an element of `π_{m-1} A` other than
the identity, where `π_{m-1} A` has no homomorphisms to `ℂ`, the restriction `[M, K] → [A, K]` is
not bijective.  A character of `π_{m-1} A` that can be divided by all powers of a number gives a
class in `[A, K]` with this property; a class in `[M, K]` with this property induces the trivial map
on `π_m`, whose values are integers, so it is a character of `π_{m-1} M`.

## Main results

* `FurtherProofs.ReflectionComparison.not_bijective_comp`
-/

universe u

open CategoryTheory SequentialSpectrum

namespace FurtherProofs.ReflectionComparison

variable {A M K : SequentialSpectrum.{u}} {m : ℤ}

/-- A class of maps to `Σ^m Iℤ(1)` that can be divided by all powers of a number induces the trivial
homomorphism on `π_m`. -/
theorem hom_eq_one_of_divisible (hK : K.IsAndersonDual m) {q : ℕ} (hq : 2 ≤ q)
    {g : HomotopyClasses M K} (h : ∀ k : ℕ, ∃ g' : HomotopyClasses M K, q ^ k • g' = g) :
    ((hoHomotopyGroupCommGrp m).map g).hom = 1 := by
  obtain ⟨κ, hinj, hrange, -⟩ := hK.exists_homotopyClasses_eq
  have hint : ∀ (g : HomotopyClasses M K) (b : M.homotopyGroup m), ∃ n : ℤ,
      Multiplicative.toAdd (κ (((hoHomotopyGroupCommGrp m).map g).hom b)) =
        n * (2 * Real.pi * Complex.I) := fun g b => by
    have h1 : κ (((hoHomotopyGroupCommGrp m).map g).hom b) ∈ Set.range κ := ⟨_, rfl⟩
    rw [hrange] at h1
    exact Complex.exp_eq_one_iff.1 h1
  refine MonoidHom.ext fun b => hinj (Multiplicative.toAdd.injective ?_)
  obtain ⟨n, hn⟩ := hint g b
  have hdvd : ∀ k : ℕ, (q : ℤ) ^ k ∣ n := fun k => by
    obtain ⟨g', rfl⟩ := h k
    obtain ⟨n', hn'⟩ := hint g' b
    refine ⟨n', ?_⟩
    have h1 := (congrArg Multiplicative.toAdd
      ((congrArg κ (hoHomotopyGroupCommGrp_map_nsmul (q ^ k) m g' b)).trans
        (map_pow κ _ _))).symm.trans hn
    rw [toAdd_pow, hn', nsmul_eq_mul, ← mul_assoc] at h1
    exact_mod_cast (mul_right_cancel₀ Complex.two_pi_I_ne_zero h1).symm
  have hn0 : n = 0 := Int.eq_zero_of_abs_lt_dvd (hdvd n.natAbs) (by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_pow_self hq)
  refine hn.trans ?_
  rw [hn0, Int.cast_zero, zero_mul]
  exact (congrArg Multiplicative.toAdd (map_one κ)).symm

/-- **Restriction to the Anderson dual is not bijective** along a map that kills an element of
`π_{m-1}`. -/
theorem not_bijective_comp (hK : K.IsAndersonDual m) (i : HomotopyClasses A M)
    (hA : ∀ a : A.homotopyGroup (m - 1) →* Multiplicative ℂ, a = 1) {t : A.homotopyGroup (m - 1)}
    (ht : t ≠ 1) (hit : ((hoHomotopyGroupCommGrp (m - 1)).map i).hom t = 1) :
    ¬ Function.Bijective fun u : HomotopyClasses M K => i ≫ u := by
  intro hr
  obtain ⟨Φ, hΦ₁, hΦ₂, hΦ₃⟩ := hK.exists_exact
  obtain ⟨χ, q, hq, hχ, hdiv⟩ := exists_character_ne_one ht
  obtain ⟨u, hu⟩ := hr.2 (Multiplicative.toAdd (Φ A χ))
  have h1 : ((hoHomotopyGroupCommGrp m).map u).hom = 1 := by
    refine hom_eq_one_of_divisible hK hq fun k => ?_
    obtain ⟨χ', hχ'⟩ := hdiv k
    obtain ⟨u', hu'⟩ := hr.2 (Multiplicative.toAdd (Φ A χ'))
    refine ⟨u', hr.1 ?_⟩
    change i ≫ (q ^ k • u') = i ≫ u
    rw [Preadditive.comp_nsmul]
    refine (congrArg (q ^ k • ·) hu').trans (Eq.trans ?_ hu.symm)
    exact (congrArg Multiplicative.toAdd ((map_pow (Φ A) χ' (q ^ k)).symm.trans
      (congrArg (Φ A) hχ')))
  obtain ⟨ψ, hψ⟩ := (hΦ₂ M u).1 h1
  let ψ' : A.homotopyGroup (m - 1) →* ℂˣ := ψ.comp ((hoHomotopyGroupCommGrp (m - 1)).map i).hom
  have h2 : Φ A ψ' = Φ A χ :=
    (hΦ₃ M A i ψ).trans (congrArg Multiplicative.ofAdd
      ((congrArg (fun x => i ≫ Multiplicative.toAdd x) hψ).trans hu))
  obtain ⟨a, ha⟩ := (hΦ₁ A (χ / ψ')).1 ((map_div (Φ A) _ _).trans (div_eq_one.2 h2.symm))
  refine hχ (Units.ext ?_)
  have h3 := ha t
  have h4 : ψ' t = 1 := (congrArg ψ hit).trans (map_one ψ)
  rw [hA a, MonoidHom.div_apply, h4, div_one] at h3
  exact h3.trans Complex.exp_zero

end FurtherProofs.ReflectionComparison
