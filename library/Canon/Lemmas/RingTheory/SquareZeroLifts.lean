import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Maps of algebras that agree modulo a square-zero ideal

Two maps of algebras that agree modulo a square-zero ideal differ by a derivation, so linear
combinations of such differences can be added to a map.  For a finitely presented algebra a
difference defined after inverting an element `b` is, up to a power of `b`, the difference of maps
defined before.

## Main results

* `AlgHom.exists_apply_eq_add_sum`: adding a combination of differences.
* `AlgHom.exists_extension_pow_smul`: clearing denominators of a difference.
* `AlgHom.exists_pow_smul_sub_eq_zero`: torsion differences are killed by a single power.
-/

/-- A power of `b` killing each of finitely many elements can be chosen uniformly. -/
theorem exists_forall_pow_smul_eq_zero {A M κ : Type*} [Monoid A] [AddMonoid M]
    [DistribMulAction A M] [Finite κ]
    (b : A) (z : κ → M) (h : ∀ i, ∃ n : ℕ, b ^ n • z i = 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ i, b ^ n • z i = 0 := by
  have := Fintype.ofFinite κ
  choose m hm using h
  refine ⟨Finset.univ.sup m, fun n hn i => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((Finset.le_sup (Finset.mem_univ i)).trans hn)
  rw [add_comm, pow_add, mul_smul, hm, smul_zero]

namespace AlgHom

variable {A C R R' : Type*} [CommRing A] [CommRing C] [Algebra A C] [CommRing R] [Algebra A R]
  [CommRing R'] [Algebra A R'] {J : Ideal R}

/-- A map plus a linear combination of its differences to maps that agree with it modulo a
square-zero ideal is a map of algebras. -/
theorem exists_apply_eq_add_sum (hJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) (f : C →ₐ[A] R) {κ : Type*}
    [Fintype κ] (g : κ → C →ₐ[A] R) (hg : ∀ i x, g i x - f x ∈ J) (c : κ → R) :
    ∃ h : C →ₐ[A] R, (∀ x, h x = f x + ∑ i, c i * (g i x - f x)) ∧ ∀ x, h x - f x ∈ J := by
  let D : C → R := fun x => ∑ i, c i * (g i x - f x)
  have hD : ∀ x, D x ∈ J := fun x => sum_mem fun i _ => J.mul_mem_left _ (hg i x)
  have hmul : ∀ x y, D (x * y) = f x * D y + f y * D x := fun x y => by
    simp only [D, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul]
    linear_combination c i * hJ _ (hg i x) _ (hg i y)
  refine ⟨{ toFun := fun x => f x + D x
            map_one' := by simp [D]
            map_mul' := fun x y => by
              rw [map_mul, hmul]
              linear_combination -(hJ _ (hD x) _ (hD y))
            map_zero' := by simp [D]
            map_add' := fun x y => by
              simp only [D, map_add, add_sub_add_comm, mul_add, Finset.sum_add_distrib]
              ring
            commutes' := fun r => by simp [D] }, fun _ => rfl, fun x => ?_⟩
  show f x + D x - f x ∈ J
  rw [add_sub_cancel_left]
  exact hD x

/-- A map plus a multiple of the difference to a map that agrees with it modulo a square-zero
ideal is a map of algebras. -/
theorem exists_apply_eq_add_smul (hJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) (f g : C →ₐ[A] R)
    (hg : ∀ x, g x - f x ∈ J) (c : A) :
    ∃ h : C →ₐ[A] R, (∀ x, h x = f x + c • (g x - f x)) ∧ ∀ x, h x - f x ∈ J := by
  obtain ⟨h, h₁, h₂⟩ := exists_apply_eq_add_sum hJ f (fun _ : Unit => g) (fun _ => hg)
    fun _ => algebraMap A R c
  exact ⟨h, fun x => by simpa [Algebra.smul_def] using h₁ x, h₂⟩

/-- Agreement modulo an ideal holds as soon as it holds on the variables. -/
theorem sub_mem_of_forall_X {n : Type*} {f g : MvPolynomial n A →ₐ[A] R}
    (h : ∀ t, f (MvPolynomial.X t) - g (MvPolynomial.X t) ∈ J) (p : MvPolynomial n A) :
    f p - g p ∈ J :=
  Ideal.Quotient.eq.1 (AlgHom.congr_fun (MvPolynomial.algHom_ext
    (f := (Ideal.Quotient.mkₐ A J).comp f) (g := (Ideal.Quotient.mkₐ A J).comp g)
      fun t => Ideal.Quotient.eq.2 (h t)) p)

/-- A difference that dies under a map inverting `b` is killed by a single power of `b`. -/
theorem exists_pow_smul_sub_eq_zero [Algebra.FiniteType A C] (hJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0)
    (ρ : R →ₐ[A] R') {b : A} (hker : ∀ z, ρ z = 0 → ∃ n, b ^ n • z = 0)
    (f h : C →ₐ[A] R) (hh : ∀ x, h x - f x ∈ J) (hρ : ∀ x, ρ (h x) = ρ (f x)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ x, b ^ n • (h x - f x) = 0 := by
  obtain ⟨m, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType A C)
  obtain ⟨N, hN⟩ := exists_forall_pow_smul_eq_zero b (fun t => h (π (MvPolynomial.X t)) -
    f (π (MvPolynomial.X t))) fun t => hker _ (by rw [map_sub, hρ, sub_self])
  refine ⟨N, fun n hn x => ?_⟩
  obtain ⟨u, hu, -⟩ := exists_apply_eq_add_smul hJ f h hh (b ^ n)
  obtain ⟨p, rfl⟩ := hπ x
  have : u.comp π = f.comp π := MvPolynomial.algHom_ext fun t => by
    show u (π _) = f (π _)
    rw [hu, hN n hn t, add_zero]
  have hp : u (π p) = f (π p) := AlgHom.congr_fun this p
  rwa [hu, add_eq_left] at hp

/-- **Clearing denominators.** If `ρ` inverts `b` on the square-zero ideals, a map of a finitely
presented algebra to `R'` near `ρ ∘ f` becomes, after scaling its difference by a high power of
`b`, the image of a map near `f`. -/
theorem exists_extension_pow_smul [Algebra.FinitePresentation A C]
    (hJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {J' : Ideal R'} (hJ' : ∀ x ∈ J', ∀ y ∈ J', x * y = 0)
    (ρ : R →ₐ[A] R') {b : A} (hsurj : ∀ z ∈ J', ∃ n : ℕ, ∃ y ∈ J, ρ y = b ^ n • z)
    (hker : ∀ z, ρ z = 0 → ∃ n, b ^ n • z = 0) (f : C →ₐ[A] R) (g : C →ₐ[A] R')
    (hg : ∀ x, g x - ρ (f x) ∈ J') :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ h : C →ₐ[A] R, (∀ x, h x - f x ∈ J) ∧
      ∀ x, ρ (h x) = ρ (f x) + b ^ n • (g x - ρ (f x)) := by
  suffices h : ∃ N : ℕ, ∃ h : C →ₐ[A] R, (∀ x, h x - f x ∈ J) ∧
      ∀ x, ρ (h x) = ρ (f x) + b ^ N • (g x - ρ (f x)) by
    obtain ⟨N, h₀, h₀J, h₀ρ⟩ := h
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨h, hh, hhJ⟩ := exists_apply_eq_add_smul hJ f h₀ h₀J (b ^ d)
    refine ⟨h, hhJ, fun x => ?_⟩
    rw [hh, map_add, map_smul, map_sub, h₀ρ, add_sub_cancel_left, smul_smul, ← pow_add,
      add_comm d]
  obtain ⟨m, π, hπ, hfg⟩ := Algebra.FinitePresentation.out (R := A) (A := C)
  let P := MvPolynomial (Fin m) A
  choose e y hy hyρ using fun t => hsurj _ (hg (π (MvPolynomial.X t)))
  let E := Finset.univ.sup e
  have hle : ∀ t, e t ≤ E := fun t => Finset.le_sup (Finset.mem_univ t)
  let φ : P →ₐ[A] R :=
    MvPolynomial.aeval fun t => f (π (MvPolynomial.X t)) + b ^ (E - e t) • y t
  have hφJ : ∀ p, φ p - f.comp π p ∈ J := fun p => sub_mem_of_forall_X (g := f.comp π) (fun t => by
    simpa [φ] using Submodule.smul_of_tower_mem J (b ^ (E - e t)) (hy t)) p
  obtain ⟨u, hu, -⟩ := exists_apply_eq_add_smul (C := P) hJ' (ρ.comp (f.comp π)) (g.comp π)
    (fun p => hg (π p)) (b ^ E)
  have hφρ : ρ.comp φ = u := MvPolynomial.algHom_ext fun t => by
    rw [hu]
    simp [φ, hyρ, smul_smul, ← pow_add, Nat.sub_add_cancel (hle t)]
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨M, hM⟩ := exists_forall_pow_smul_eq_zero b (fun q : s => φ q.1) fun q => hker _ (by
    have hq : π q.1 = 0 := hs.le (Ideal.subset_span q.2)
    rw [← ρ.comp_apply, hφρ, hu]
    simp [hq])
  obtain ⟨η, hη, hηJ⟩ := exists_apply_eq_add_smul (C := P) hJ (f.comp π) φ hφJ (b ^ M)
  have hker' : RingHom.ker π.toRingHom ≤ RingHom.ker η.toRingHom := by
    rw [← hs, Ideal.span_le]
    intro q hq
    have hq₀ : π q = 0 := hs.le (Ideal.subset_span hq)
    show η q = 0
    simp [hη, hq₀, hM M le_rfl ⟨q, hq⟩]
  refine ⟨E + M, AlgHom.liftOfSurjective π hπ η hker', fun x => ?_, fun x => ?_⟩
  · obtain ⟨p, rfl⟩ := hπ x
    rw [AlgHom.liftOfSurjective_apply]
    exact hηJ p
  · obtain ⟨p, rfl⟩ := hπ x
    rw [AlgHom.liftOfSurjective_apply, hη, map_add, map_smul, map_sub, ← ρ.comp_apply φ p, hφρ, hu]
    simp [smul_smul, ← pow_add, add_comm M]

end AlgHom
