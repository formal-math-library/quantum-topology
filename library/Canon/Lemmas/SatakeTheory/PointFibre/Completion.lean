import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.ParameterChange
import Canon.Lemmas.LanglandsStatement.Hecke.BandCompletion
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Completions along an equation are unique

An algebra with the quotients of `S` by the powers of `f` maps in exactly one way to a complete
one, and bijectively when both are complete.  A change of base ring that keeps a parameter keeps
these quotients.

## Main results

* `SatakeTheory.PointFibre.nonempty_algHom`, `SatakeTheory.PointFibre.algHom_ext`: the map to a complete
  algebra.
* `SatakeTheory.PointFibre.bijective_algHom`: complete completions are isomorphic.
* `SatakeTheory.PointFibre.isPowerCompletion_of_isParameter`: parameters give completions.
-/

noncomputable section

open BeilinsonDrinfeldGrassmannian (IsPowerCompletion)

namespace SatakeTheory.PointFibre

variable {S T T' : Type*} [CommRing S] [CommRing T] [CommRing T'] [Algebra S T] [Algebra S T']
  {f : S}

/-- Two maps out of a completion into a separated algebra are equal. -/
theorem algHom_ext (hT : IsPowerCompletion f T)
    [IsHausdorff (Ideal.span {algebraMap S T' f}) T'] (φ ψ : T →ₐ[S] T') : φ = ψ := by
  refine AlgHom.ext fun t => sub_eq_zero.1 (IsHausdorff.haus ‹_› _ fun n => ?_)
  obtain ⟨s, hs⟩ := hT.surjective n t
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hs
  rw [eq_add_of_sub_eq' hc.symm, map_add, map_add, φ.commutes, ψ.commutes, map_mul, map_mul,
    map_pow, map_pow, φ.commutes, ψ.commutes]
  simp only [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton']
  exact ⟨φ c - ψ c, by ring⟩

/-- A completion has the quotients of the base. -/
theorem bijective_quotientMap (hT : IsPowerCompletion f T) (n : ℕ)
    (h : Ideal.span {f ^ n} ≤ (Ideal.span {algebraMap S T f ^ n}).comap (Algebra.ofId S T)) :
    Function.Bijective (Ideal.quotientMapₐ (Ideal.span {algebraMap S T f ^ n})
      (Algebra.ofId S T) h) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun a => ?_⟩
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hT.dvd n s (Ideal.Quotient.eq_zero_iff_mem.1 ha))
  · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s, hs⟩ := hT.surjective n t
    exact ⟨Ideal.Quotient.mk _ s, (Ideal.Quotient.eq.2 hs).symm⟩

/-- **A completion maps to a complete algebra.** -/
theorem nonempty_algHom (hT : IsPowerCompletion f T)
    [IsAdicComplete (Ideal.span {algebraMap S T' f}) T'] : Nonempty (T →ₐ[S] T') := by
  have hle : ∀ n, Ideal.span {f ^ n} ≤
      (Ideal.span {algebraMap S T f ^ n}).comap (Algebra.ofId S T) := by
    intro n
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Algebra.ofId_apply, map_pow]
    exact Ideal.mem_span_singleton_self _
  have hle' : ∀ n, Ideal.span {f ^ n} ≤
      (Ideal.span {algebraMap S T' f} ^ n).comap (Algebra.ofId S T') := fun n => by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
      Algebra.ofId_apply, map_pow]
    exact Ideal.mem_span_singleton_self _
  let Φ : ∀ n, T →ₐ[S] T' ⧸ Ideal.span {algebraMap S T' f} ^ n := fun n =>
    ((Ideal.quotientMapₐ _ (Algebra.ofId S T') (hle' n)).comp
      (AlgEquiv.ofBijective _ (bijective_quotientMap hT n (hle n))).symm.toAlgHom).comp
      (Ideal.Quotient.mkₐ S _)
  have hΦ : ∀ n t s, t - algebraMap S T s ∈ Ideal.span {algebraMap S T f ^ n} →
      Φ n t = Ideal.Quotient.mk _ (algebraMap S T' s) := fun n t s hs => by
    have h : (AlgEquiv.ofBijective _ (bijective_quotientMap hT n (hle n))).symm
        (Ideal.Quotient.mk _ t) = Ideal.Quotient.mk _ s :=
      (AlgEquiv.symm_apply_eq _).2 (Ideal.Quotient.eq.2 hs)
    exact congrArg (Ideal.quotientMapₐ _ (Algebra.ofId S T') (hle' n)) h
  refine ⟨IsAdicComplete.liftAlgHom _ Φ fun {m n} hmn => AlgHom.ext fun t => ?_⟩
  obtain ⟨s, hs⟩ := hT.surjective n t
  rw [AlgHom.comp_apply, hΦ n t s hs, hΦ m t s
    ((Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hmn)) hs)]
  rfl

/-- **Complete completions along one equation are isomorphic.** -/
theorem bijective_algHom (hT : IsPowerCompletion f T) (hT' : IsPowerCompletion f T')
    [IsAdicComplete (Ideal.span {algebraMap S T f}) T]
    [IsAdicComplete (Ideal.span {algebraMap S T' f}) T'] (φ : T →ₐ[S] T') :
    Function.Bijective φ := by
  obtain ⟨ψ⟩ := nonempty_algHom (T' := T) hT'
  exact (AlgEquiv.ofAlgHom φ ψ (algHom_ext hT' _ _) (algHom_ext hT _ _)).bijective

variable {R : Type*} [CommRing R] [Algebra R S] [Algebra R T] [IsScalarTower R S T]

/-- **A map that keeps a parameter gives a completion along it.** -/
theorem isPowerCompletion_of_isParameter (hf : Algebra.IsParameter R f)
    (hf' : Algebra.IsParameter R (algebraMap S T f)) : IsPowerCompletion f T where
  regular := hf'.regular
  surjective e t := by
    obtain ⟨a, c, h⟩ := (hf.isChartChange hf').exists_add_pow_mul e t
    exact ⟨a, Ideal.mem_span_singleton'.2 ⟨c, by rw [h]; ring⟩⟩
  dvd e s hs := Ideal.mem_span_singleton.2
    ((hf.isChartChange hf').pow_dvd e s (Ideal.mem_span_singleton.1 hs))

end SatakeTheory.PointFibre

end
