/-
Algebras that are smooth over tori near each prime.
-/
import Canon.Lemmas.RingTheory.LocalSmoothness
import Canon.Lemmas.RingTheory.TorusSmooth
import Canon.Lemmas.StatementNotions.GenusOne.TorusCoordinates

/-!
# Smoothness over one torus from tori near each prime

Let each prime of a domain `B` have a localisation that is smooth over polynomials over a torus,
which may depend on the prime.  If powers of the coordinates of a torus `Λ` in the field of
fractions are coordinates of all these tori, up to constants, then they lie in `B`, and `B` is
smooth over `Λ`.

## Main results

* `Algebra.FormallySmooth.addMonoidAlgebra`: a torus is smooth.
* `StatementNotions.GenusOne.exists_formallySmooth_of_forall_prime`: the criterion.
-/

open AddMonoidAlgebra Algebra

universe u

/-- A torus is smooth. -/
theorem Algebra.FormallySmooth.addMonoidAlgebra (k X : Type*) [CommRing k] [AddCommGroup X]
    [Module.Free ℤ X] : FormallySmooth k k[X] := by
  let b := Module.Free.chooseBasis ℤ X
  let := (MvPolynomial.aeval (R := k) fun i => (single (b i) 1 : k[X])).toAlgebra
  have : IsScalarTower k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ X) k) k[X] :=
    .of_algebraMap_eq fun r => ((MvPolynomial.aeval _).commutes r).symm
  have := StatementNotions.GenusOne.formallySmooth_addMonoidAlgebra (k := k) b
    fun i => MvPolynomial.aeval_X _ i
  exact .comp k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ X) k) k[X]

namespace StatementNotions.GenusOne

/-- **Smoothness over one torus** from smoothness over tori near each prime. -/
theorem exists_formallySmooth_of_forall_prime {k B L ι X Λ : Type*} [Field k] [CharZero k]
    [CommRing B] [Algebra k B] [EssFiniteType k B] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra k L] [IsScalarTower k B L] [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Λ]
    [Algebra k[Λ] L] [IsScalarTower k k[Λ] L] (e : Λ →+ X) (he : Function.Injective e) {l : ℕ}
    (hl : l ≠ 0)
    (h : ∀ (P : Ideal B) [P.IsPrime], ∃ (M : Submonoid B) (_ : M ≤ P.primeCompl) (T : Type u)
      (_ : CommRing T) (_ : Algebra B T) (_ : IsLocalization M T) (_ : Algebra T L)
      (_ : IsScalarTower B T L) (_ : Algebra (MvPolynomial ι k[X]) T)
      (_ : FormallySmooth (MvPolynomial ι k[X]) T) (z : Λ → k),
      (∀ c : k, algebraMap (MvPolynomial ι k[X]) T (algebraMap k _ c) =
        algebraMap B T (algebraMap k B c)) ∧
      ∀ μ, algebraMap k[Λ] L (.single μ 1) ^ l =
        z μ • algebraMap T L (algebraMap (MvPolynomial ι k[X]) T (.C (.single (e μ) 1)))) :
    IsRegularRing B ∧ IsIntegrallyClosedIn B L ∧
      ∃ (_ : Algebra k[Λ] B) (_ : IsScalarTower k[Λ] B L), FormallySmooth k[Λ] B := by
  have hBL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have : IsDomain B := hBL.isDomain (algebraMap B L)
  have : IsNoetherianRing B := EssFiniteType.isNoetherianRing k B
  -- the algebra is smooth over the field
  have hsm : FormallySmooth k B := by
    refine .of_forall_exists_localization k B fun P _ => ?_
    obtain ⟨M, hM, T, _, _, _, _, _, _, _, z, hk, hz⟩ := h P
    refine ⟨M, hM, ?_⟩
    let : Algebra k T := ((algebraMap B T).comp (algebraMap k B)).toAlgebra
    have : IsScalarTower k B T := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower k (MvPolynomial ι k[X]) T := .of_algebraMap_eq fun c => (hk c).symm
    have : FormallySmooth k k[X] := .addMonoidAlgebra k X
    have : FormallySmooth k (MvPolynomial ι k[X]) := .comp k k[X] _
    have : FormallySmooth k T := .comp k (MvPolynomial ι k[X]) T
    exact .of_equiv ((IsLocalization.algEquiv M T (Localization M)).restrictScalars k)
  have hreg : IsRegularRing B := FormallySmooth.isRegularRing k B
  have hcl : IsIntegrallyClosed B := IsRegularRing.isIntegrallyClosed B
  refine ⟨hreg, inferInstance, ?_⟩
  -- the coordinates of the second torus lie in the algebra
  have hmem (μ : Λ) : ∃ b : B, algebraMap B L b = algebraMap k[Λ] L (.single μ 1) := by
    let I : Ideal B := (LinearMap.range (Algebra.linearMap B L)).comap
      (LinearMap.toSpanSingleton B L (algebraMap k[Λ] L (.single μ 1) ^ l))
    have hI : I = ⊤ := by
      by_contra hI
      obtain ⟨P, hP, hIP⟩ := I.exists_le_maximal hI
      have := hP.isPrime
      obtain ⟨M, hM, T, _, _, _, _, _, _, _, z, hk, hz⟩ := h P
      obtain ⟨⟨b, m⟩, hbm⟩ := IsLocalization.surj M
        (algebraMap B T (algebraMap k B (z μ)) *
          algebraMap (MvPolynomial ι k[X]) T (.C (.single (e μ) 1)))
      refine hM m.2 (hIP ⟨b, ?_⟩)
      have h1 := congrArg (algebraMap T L) hbm
      rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply B T L,
        ← IsScalarTower.algebraMap_apply B T L, ← IsScalarTower.algebraMap_apply B T L,
        ← IsScalarTower.algebraMap_apply k B L, ← Algebra.smul_def, ← hz] at h1
      simp only [Algebra.linearMap_apply, LinearMap.toSpanSingleton_apply, Algebra.smul_def]
      rw [← h1, mul_comm]
    obtain ⟨b, hb⟩ : (1 : B) ∈ I := hI ▸ Submodule.mem_top
    refine IsIntegrallyClosedIn.algebraMap_eq_of_integral (R := B) (A := L) ?_
    refine .of_pow (Nat.pos_of_ne_zero hl) ?_
    have h2 : algebraMap B L b = algebraMap k[Λ] L (.single μ 1) ^ l := by simpa using hb
    exact h2 ▸ isIntegral_algebraMap
  choose b hb using hmem
  have hadd (μ ν : Λ) : b (μ + ν) = b μ * b ν := hBL (by
    rw [map_mul, hb, hb, hb, ← map_mul, single_mul_single, one_mul])
  let F : Multiplicative Λ →* B :=
    { toFun μ := b μ.toAdd
      map_one' := hBL (by rw [toAdd_one, hb, ← one_def, map_one, map_one])
      map_mul' μ ν := hadd _ _ }
  let ψ : k[Λ] →ₐ[k] B := AddMonoidAlgebra.lift k B Λ F
  have hψ : (IsScalarTower.toAlgHom k B L).comp ψ = IsScalarTower.toAlgHom k k[Λ] L :=
    AddMonoidAlgebra.algHom_ext (fun μ => by simp [ψ, F, hb]) (Subsingleton.elim _ _)
  let := ψ.toAlgebra
  have : IsScalarTower k k[Λ] B := .of_algebraMap_eq fun c => (ψ.commutes c).symm
  have hψL : IsScalarTower k[Λ] B L := .of_algebraMap_eq fun x => (DFunLike.congr_fun hψ x).symm
  refine ⟨inferInstance, hψL, ?_⟩
  have : EssFiniteType k[Λ] B := .of_comp k k[Λ] B
  refine .of_forall_exists_localization k[Λ] B fun P _ => ?_
  obtain ⟨M, hM, T, _, _, _, _, _, _, _, z, hk, hz⟩ := h P
  refine ⟨M, hM, ?_⟩
  let : Algebra k T := ((algebraMap B T).comp (algebraMap k B)).toAlgebra
  have : IsScalarTower k B T := .of_algebraMap_eq fun _ => rfl
  let : Algebra k[X] T := ((algebraMap (MvPolynomial ι k[X]) T).comp MvPolynomial.C).toAlgebra
  have : IsScalarTower k[X] (MvPolynomial ι k[X]) T := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k[X] T := .of_algebraMap_eq fun c => (hk c).symm
  let : Algebra k[Λ] T := ((algebraMap B T).comp (algebraMap k[Λ] B)).toAlgebra
  have : IsScalarTower k[Λ] B T := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k[Λ] T := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k[Λ] B T, ← IsScalarTower.algebraMap_apply k k[Λ] B]
    rfl
  have : FormallySmooth k[X] T := .comp k[X] (MvPolynomial ι k[X]) T
  have : Nontrivial T := (algebraMap T L).domain_nontrivial
  have hM0 : M ≤ nonZeroDivisors B := fun m hm =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hM hm (h0 ▸ P.zero_mem)
  have : IsFractionRing T L := IsFractionRing.isFractionRing_of_isLocalization M T L hM0
  have : FormallySmooth k[Λ] T := .of_pow_eq e he z hl fun μ => IsFractionRing.injective T L (by
    rw [map_pow, IsScalarTower.algebraMap_apply k[Λ] B T, ← IsScalarTower.algebraMap_apply B T L,
      ← IsScalarTower.algebraMap_apply k[Λ] B L, hz, Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply k B T, ← IsScalarTower.algebraMap_apply B T L,
      ← IsScalarTower.algebraMap_apply k B L]
    rfl)
  exact .of_equiv ((IsLocalization.algEquiv M T (Localization M)).restrictScalars k[Λ])

end StatementNotions.GenusOne
