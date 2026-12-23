/-
Smooth surjective maps have sections after an étale covering.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Étale local sections of smooth algebras

A smooth algebra `A` over `R` whose spectrum covers that of `R` has a point in an étale covering
of `R`, when `R` contains an infinite field `k`.  Near a prime of `A` the algebra is étale over a
polynomial ring, whose spectrum it meets in an open set; as `k` is infinite that open set contains
a constant section over the prime of `R`, and the fibre over that section is the étale algebra.

## Main results

* `Algebra.Smooth.exists_etale_algHom_over_prime`: a section over an étale neighbourhood of a
  prime.
* `Algebra.Smooth.exists_etale_faithfullyFlat_algHom`: a section over an étale covering.
-/

open TensorProduct

universe u

namespace MvPolynomial

/-- A nonzero polynomial over a domain containing an infinite field takes a nonzero value at some
point of the field. -/
theorem exists_eval_algebraMap_ne_zero {k D σ : Type*} [Field k] [Infinite k] [CommRing D]
    [IsDomain D] [Algebra k D] {p : MvPolynomial σ D} (hp : p ≠ 0) :
    ∃ c : σ → k, eval (fun i ↦ algebraMap k D (c i)) p ≠ 0 := by
  by_contra! h
  refine hp (funext_set (fun _ ↦ Set.range (algebraMap k D))
    (fun _ ↦ Set.infinite_range_of_injective (algebraMap k D).injective) fun x hx ↦ ?_)
  choose c hc using fun i ↦ hx i (Set.mem_univ i)
  rw [map_zero, ← _root_.funext hc]
  exact h c

end MvPolynomial

namespace Algebra.Smooth

variable (k : Type*) [Field k] [Infinite k] {R A : Type u} [CommRing R] [Algebra k R]
  [CommRing A] [Algebra R A] [Algebra.Smooth R A]

include k in
/-- A prime of `R` under one of a smooth algebra lies under one of an étale algebra over which the
smooth algebra has a point. -/
theorem exists_etale_algHom_over_prime (q : PrimeSpectrum A) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Algebra.Etale R S ∧
      PrimeSpectrum.comap (algebraMap R A) q ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
        Nonempty (A →ₐ[R] S) := by
  set p := PrimeSpectrum.comap (algebraMap R A) q
  obtain ⟨s, hs, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth R A
  obtain ⟨f, hf, hfq⟩ : ∃ f ∈ s, f ∉ q.asIdeal := by
    by_contra! h
    exact q.isPrime.ne_top (top_unique (hs.ge.trans (Ideal.span_le.2 h)))
  let Af := Localization.Away f
  have := hstd f hf
  obtain ⟨n, g, hgC, hg⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (RingHom.isStandardSmooth_algebraMap.2 ‹Algebra.IsStandardSmooth R Af›)
  let P := MvPolynomial (Fin n) R
  let _ : Algebra P Af := g.toAlgebra
  have : Algebra.Etale P Af := hg
  have : IsScalarTower R P Af := .of_algebraMap_eq fun r ↦ (DFunLike.congr_fun hgC r).symm
  -- the open image of the chart, and a constant section through it over `p`
  obtain ⟨qf, hqf⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap A Af)) := by
    rw [PrimeSpectrum.localization_away_comap_range Af f]
    exact hfq
  have hU : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap P Af))) :=
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := P)
      (S := Af)).isOpen_range
  obtain ⟨_, ⟨h, rfl⟩, hQh, hhU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
    |>.exists_subset_of_mem_open (Set.mem_range_self qf) hU
  have hqR : PrimeSpectrum.comap (algebraMap R P) (PrimeSpectrum.comap (algebraMap P Af) qf) =
      p := by
    rw [← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq R P Af,
      IsScalarTower.algebraMap_eq R A Af, PrimeSpectrum.comap_comp_apply, hqf]
  have hne : MvPolynomial.map (Ideal.Quotient.mk p.asIdeal) h ≠ 0 := fun h0 ↦ by
    refine hQh (?_ : h ∈ (PrimeSpectrum.comap (algebraMap P Af) qf).asIdeal)
    have hmem : h ∈ p.asIdeal.map (MvPolynomial.C : R →+* P) :=
      MvPolynomial.mem_map_C_iff.2 fun m ↦ Ideal.Quotient.eq_zero_iff_mem.1
        (by rw [← MvPolynomial.coeff_map, h0, MvPolynomial.coeff_zero])
    refine Ideal.map_le_iff_le_comap.2 (le_of_eq ?_) hmem
    rw [← hqR]
    rfl
  obtain ⟨c, hc⟩ := MvPolynomial.exists_eval_algebraMap_ne_zero (k := k) hne
  let a : Fin n → R := fun i ↦ algebraMap k R (c i)
  let ev : P →+* R := MvPolynomial.eval a
  have hevh : ev h ∉ p.asIdeal := fun hmem ↦ hc <| by
    have := Ideal.Quotient.eq_zero_iff_mem.2 hmem
    rw [MvPolynomial.map_eval] at this
    exact this
  obtain ⟨q', hq'⟩ : PrimeSpectrum.comap ev p ∈
      Set.range (PrimeSpectrum.comap (algebraMap P Af)) := hhU hevh
  -- the fibre over the section
  let _ : Algebra P R := ev.toAlgebra
  have hevR : ∀ r : R, ev (algebraMap R P r) = r := fun r ↦ MvPolynomial.eval_C r
  have : IsScalarTower R P R := .of_algebraMap_eq fun r ↦ (hevR r).symm
  let S := R ⊗[P] Af
  let π : R →ₐ[P] Af ⧸ q'.asIdeal :=
    { (Ideal.Quotient.mk q'.asIdeal).comp (algebraMap R Af) with
      commutes' := fun x ↦ by
        show Ideal.Quotient.mk q'.asIdeal (algebraMap R Af (ev x)) =
          Ideal.Quotient.mk q'.asIdeal (algebraMap P Af x)
        have hx : algebraMap R P (ev x) - x ∈ (PrimeSpectrum.comap ev p).asIdeal := by
          simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hevR]
        rw [← hq', PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, map_sub,
          ← IsScalarTower.algebraMap_apply] at hx
        exact Ideal.Quotient.eq.2 hx }
  let θ : S →ₐ[P] Af ⧸ q'.asIdeal :=
    Algebra.TensorProduct.lift π (Ideal.Quotient.mkₐ P q'.asIdeal) fun _ _ ↦ Commute.all _ _
  have hprime : (RingHom.ker θ).IsPrime :=
    have := q'.isPrime
    RingHom.ker_isPrime θ.toRingHom
  refine ⟨S, inferInstance, inferInstance, inferInstance, ⟨⟨RingHom.ker θ, hprime⟩, ?_⟩, ⟨?_⟩⟩
  · refine PrimeSpectrum.ext (SetLike.ext fun r ↦ ?_)
    show θ (algebraMap R S r) = 0 ↔ r ∈ p.asIdeal
    have hθ : θ (algebraMap R S r) = Ideal.Quotient.mk q'.asIdeal (algebraMap R Af r) := by
      rw [Algebra.TensorProduct.algebraMap_apply]
      refine (Algebra.TensorProduct.lift_tmul ..).trans ?_
      rw [map_one, mul_one]
      rfl
    rw [hθ]
    rw [Ideal.Quotient.eq_zero_iff_mem, IsScalarTower.algebraMap_apply R P Af]
    have hr : algebraMap R P r ∈ (PrimeSpectrum.comap (algebraMap P Af) q').asIdeal ↔
        r ∈ p.asIdeal := by
      rw [hq', PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hevR]
    exact hr
  · refine
      { (Algebra.TensorProduct.includeRight : Af →ₐ[P] S).toRingHom.comp (algebraMap A Af) with
        commutes' := fun r ↦ ?_ }
    show (Algebra.TensorProduct.includeRight : Af →ₐ[P] S) (algebraMap A Af (algebraMap R A r)) =
      algebraMap R S r
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R P Af, AlgHom.commutes,
      IsScalarTower.algebraMap_apply P R S]
    exact congrArg (algebraMap R S) (hevR r)

include k in
/-- **Smooth surjective maps have sections after an étale covering.** -/
theorem exists_etale_faithfullyFlat_algHom
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R A))) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Algebra.Etale R S ∧
      Module.FaithfullyFlat R S ∧ Nonempty (A →ₐ[R] S) := by
  choose q hq using hsurj
  choose S iS iA hEt hp φ using fun p ↦ exists_etale_algHom_over_prime k (R := R) (q p)
  have hopen : ∀ p, IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R (S p)))) := fun p ↦
    have := hEt p
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := R)
      (S := S p)).isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen
    fun p _ ↦ Set.mem_iUnion.2 ⟨p, by
      have h := hp p
      rwa [hq] at h⟩
  refine ⟨Π p : t, S p, inferInstance, inferInstance,
    have : ∀ p : t, Algebra.Etale R (S p) := fun p ↦ hEt p
    inferInstance, ?_, ⟨AlgHom.pi fun p : t ↦ (φ p).some⟩⟩
  have : ∀ p : t, Algebra.Etale R (S p) := fun p ↦ hEt p
  refine Module.FaithfullyFlat.of_comap_surjective fun x ↦ ?_
  obtain ⟨p, hpt, y, rfl⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun p : t ↦ S p) ⟨p, hpt⟩) y, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  rfl

end Algebra.Smooth
