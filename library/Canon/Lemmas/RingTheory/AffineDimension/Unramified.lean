/-
Zeros of functions in unramified algebras.
-/
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Unramified.Field

/-!
# Zeros in unramified algebras

If the zeros of `n` functions on a variety of dimension `m + n` are unramified over a variety `B` of
dimension `m`, they dominate `B`.

## Main results

* `Algebra.FormallyUnramified.of_isLocalization_of_adjoin`
* `Algebra.FormallyUnramified.exists_isPrime_under_eq_bot`
-/

universe u

/-- A localisation of an algebra is unramified modulo an ideal that makes the generators
constant. -/
theorem Algebra.FormallyUnramified.of_isLocalization_of_adjoin {R C O A : Type*} [CommRing R]
    [CommRing C] [Algebra R C] {S : Set C} (hC : Algebra.adjoin R S = ⊤) (M : Submonoid C)
    [CommRing O] [Algebra C O] [IsLocalization M O] [CommRing A] [Algebra R A] {f : O →+* A}
    (hf : Function.Surjective f)
    (hR : ∀ r, f (algebraMap C O (algebraMap R C r)) = algebraMap R A r)
    (hS : ∀ x ∈ S, f (algebraMap C O x) ∈ (algebraMap R A).range) :
    Algebra.FormallyUnramified R A := by
  refine iff_comp_injective.2 fun B _ _ I _ g₁ g₂ _ => ?_
  let j : C →ₐ[R] A := ⟨f.comp (algebraMap C O), hR⟩
  have h : g₁.comp j = g₂.comp j := AlgHom.ext_of_adjoin_eq_top hC fun x hx => by
    obtain ⟨r, hr⟩ := hS x hx
    exact (congrArg g₁ hr).symm.trans ((g₁.commutes r).trans
      ((g₂.commutes r).symm.trans (congrArg g₂ hr)))
  have h1 : (g₁ : A →+* B).comp f = (g₂ : A →+* B).comp f :=
    IsLocalization.ringHom_ext M (RingHom.ext fun x => AlgHom.congr_fun h x)
  exact AlgHom.ext fun a => let ⟨z, hz⟩ := hf a; hz ▸ RingHom.congr_fun h1 z

/-- **The zeros of `n` functions** on a variety dominate each variety over which they are unramified
and whose dimension is less by `n`. -/
theorem Algebra.FormallyUnramified.exists_isPrime_under_eq_bot (k : Type u) {B O A σ : Type u}
    [Field k] [CommRing B] [IsDomain B] [Algebra k B] [FiniteType k B] [CommRing O] [IsDomain O]
    [Algebra k O] [EssFiniteType k O] [CommRing A] [Nontrivial A] [Algebra k A] [Algebra B A]
    [IsScalarTower k B A] [FormallyUnramified B A] (π : O →ₐ[k] A) (hπ : Function.Surjective π)
    [Finite σ] {g : σ → O} (hg : RingHom.ker π = Ideal.span (Set.range g))
    (hd : trdeg k B + Cardinal.mk σ ≤ trdeg k O) : ∃ q : Ideal A, q.IsPrime ∧ q.under B = ⊥ := by
  have : IsNoetherianRing O := EssFiniteType.isNoetherianRing k O
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (RingHom.ker_ne_top π)
  have hp1 : p.IsPrime := hp.1.1
  let q : Ideal A := p.map π
  have hq : q.IsPrime := Ideal.map_isPrime_of_surjective hπ hp.1.2
  refine ⟨q, hq, ?_⟩
  by_contra h0
  -- the residue field is algebraic over the image of `B`
  let B' := B ⧸ q.under B
  let K := FractionRing (A ⧸ q)
  have hBK : FaithfulSMul B' K := .trans B' (A ⧸ q) K
  let _ : Algebra (FractionRing B') K := FractionRing.liftAlgebra B' K
  have : FormallyUnramified (A ⧸ q) K := .of_isLocalization (nonZeroDivisors (A ⧸ q))
  have : FormallyUnramified B K := .comp B (A ⧸ q) K
  have : FormallyUnramified B' K := .of_restrictScalars B B' K
  have : FormallyUnramified (FractionRing B') K := .of_restrictScalars B' _ K
  have : EssFiniteType k A := .of_surjective π hπ
  have : IsScalarTower k (FractionRing B') K := .of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq k B' (FractionRing B'), ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq B' (FractionRing B') K, ← IsScalarTower.algebraMap_eq k B' K]
  have : EssFiniteType (FractionRing B') K := .of_comp k _ K
  have : Algebra.IsSeparable (FractionRing B') K := isSeparable _ _
  have : Algebra.IsAlgebraic B' K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B')).2 inferInstance
  have hK : trdeg k B' = trdeg k K := by
    rw [← trdeg_add_eq k B' (A := K), trdeg_eq_zero (R := B') (A := K), add_zero]
  obtain ⟨m, hm, hm'⟩ := FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := B)
  obtain ⟨l, hl, hl'⟩ := FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := B')
  have hlm : l < m := by
    have h1 := FiniteType.height_add_ringKrullDim_quotient k (q.under B)
    rw [hm', hl'] at h1
    have h2 : (q.under B).height ≠ 0 := Ideal.height_eq_zero_iff_eq_bot.not.2 h0
    have : IsNoetherianRing B := FiniteType.isNoetherianRing k B
    have h3 := (q.under B).height_ne_top (Ideal.IsPrime.ne_top inferInstance)
    obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 h3
    rw [← he] at h1 h2
    norm_cast at h1 h2
    omega
  -- the dimension of the zeros
  let O₀ := EssFiniteType.subalgebra k O
  have : Algebra.IsAlgebraic O₀ O := IsLocalization.isAlgebraic O (EssFiniteType.submonoid k O)
  have hO : trdeg k O₀ = trdeg k O := by
    rw [← trdeg_add_eq k O₀ (A := O), trdeg_eq_zero (R := O₀) (A := O), add_zero]
  let f : O₀ →ₐ[k] K := (IsScalarTower.toAlgHom k A K).comp (π.comp O₀.val)
  have hf : RingHom.ker f = p.under O₀ := by
    ext x
    have h1 : π (x : O) ∈ q ↔ (x : O) ∈ p := by
      have h2 := (RingHom.ker_eq_comap_bot π).symm.trans_le hp.1.2
      rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective π hπ, sup_eq_left.2 h2]
    refine Iff.trans ?_ h1
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ q) K)
  have := RingHom.ker_isPrime f
  obtain ⟨n, hn, hn'⟩ := FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := O₀)
  obtain ⟨j, hj, hj'⟩ :=
    FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := O₀ ⧸ RingHom.ker f)
  have hjl : j ≤ l := by
    have h1 := trdeg_le_of_injective (Ideal.kerLiftAlg f) (Ideal.kerLiftAlg_injective f)
    rw [hj, ← hK, hl] at h1
    exact_mod_cast h1
  have h1 := FiniteType.height_add_ringKrullDim_quotient k (RingHom.ker f)
  rw [hn', hj', hf, IsLocalization.height_under (EssFiniteType.submonoid k O)] at h1
  have h2 := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range g) (hg ▸ hp)
  have h3 := (Nat.card_coe_set_eq (Set.range g)).symm.trans_le (Finite.card_range_le g)
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 (p.height_ne_top hp1.ne_top)
  rw [← hO, hn, hm, ← Nat.cast_card] at hd
  rw [← he] at h1 h2
  norm_cast at h1 h2 hd
  omega
