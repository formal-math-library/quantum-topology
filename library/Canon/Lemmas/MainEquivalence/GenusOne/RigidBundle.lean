import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Family
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.InvariantTheory.Restriction.GenericPoint
import Canon.Lemmas.MainEquivalence.Chart.Submersive

/-!
# The general members of a family with a bundle without deformations

A bundle over a curve without deformations is isomorphic to the general members of each family of
which it is a member.

## Main results

* `SatakeTheory.CoarseFunctor.IsSubmersive.exists_forall_nonempty_hom`
-/

noncomputable section

open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open RightComodule

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] {μ : H →ₗ[k] k} {E : TwoChartTorsor H C k} {T : TwoChartTorsor H C R}
  {z : R →ₐ[k] k}

/-- A bundle without deformations is constant on the infinitesimal neighbourhoods in a family. -/
theorem IsSubmersive.nonempty_hom_quotient [Algebra.Smooth k H] (hμ : IsNormalizedIntegral μ)
    (hE : IsSubmersive E) (q : Hom z T E) (n : ℕ)
    {F : TwoChartTorsor H C (R ⧸ RingHom.ker z ^ (n + 1))}
    (r : Hom (Ideal.Quotient.mkₐ k (RingHom.ker z ^ (n + 1))) T F) :
    Nonempty (Hom (Algebra.ofId k _) E F) := by
  induction n with
  | zero =>
    obtain ⟨e, -⟩ := q.exists_factor (χ := Algebra.ofId k _) (AlgHom.ext fun x ↦ by
      refine (Ideal.Quotient.eq (x := x) (y := algebraMap k R (z x))).2 ?_
      rw [zero_add, pow_one, RingHom.mem_ker, map_sub, AlgHom.commutes,
        Algebra.algebraMap_self_apply, sub_self]) r
    exact ⟨e⟩
  | succ n ih =>
    obtain ⟨F', ⟨r'⟩⟩ := T.exists_hom (Ideal.Quotient.mkₐ k (RingHom.ker z ^ (n + 1)))
    obtain ⟨f⟩ := ih r'
    have hle : RingHom.ker z ^ (n + 1 + 1) ≤ RingHom.ker z ^ (n + 1) :=
      Ideal.pow_le_pow_right (Nat.le_succ _)
    obtain ⟨p, -⟩ := r.exists_factor (χ := Ideal.Quotient.factorₐ k hle) (AlgHom.ext fun _ ↦ rfl) r'
    have hsq : RingHom.ker (Ideal.Quotient.factorₐ k hle).toRingHom ^ 2 = ⊥ := by
      rw [show RingHom.ker (Ideal.Quotient.factorₐ k hle).toRingHom = _ from
        Ideal.Quotient.factor_ker hle, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker,
        ← pow_mul]
      exact Ideal.pow_le_pow_right (by lia)
    obtain ⟨φ, g, -⟩ := hE.exists_lift hμ p (Ideal.Quotient.factor_surjective hle) hsq f
    exact ⟨g.copy (Subsingleton.elim _ _)⟩

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsDomain R] [Algebra.FiniteType k R]

/-- **The general members of a family with a member without deformations are isomorphic to it.** -/
theorem IsSubmersive.exists_forall_nonempty_hom (hμ : IsNormalizedIntegral μ) (hE : IsSubmersive E)
    (q : Hom z T E) : ∃ g : R, g ≠ 0 ∧ ∀ y : R →ₐ[k] k, y g ≠ 0 → Nonempty (Hom y T E) := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨U, ⟨c⟩⟩ := E.exists_hom (Algebra.ofId k R)
  obtain ⟨W, _, _, ι, V, u, v, hι, hV⟩ := T.exists_isom U
  have : Algebra.FiniteType k W := by
    rw [← RingHom.finiteType_algebraMap, ← ι.comp_algebraMap]
    exact hι.comp (RingHom.finiteType_algebraMap.2 ‹_›)
  have hinj : Function.Injective ι := by
    refine (RingHom.injective_iff_ker_eq_bot _).2 (eq_bot_iff.2 ?_)
    rw [← Ideal.iInf_pow_eq_bot_of_isDomain (RingHom.ker z) (RingHom.ker_ne_top _)]
    refine le_iInf fun n ↦ ?_
    obtain ⟨F, ⟨r⟩⟩ := T.exists_hom (Ideal.Quotient.mkₐ k (RingHom.ker z ^ (n + 1)))
    obtain ⟨f⟩ := hE.nonempty_hom_quotient hμ q n r
    obtain ⟨s, -⟩ := c.exists_factor (χ := Ideal.Quotient.mkₐ k (RingHom.ker z ^ (n + 1)))
      (Subsingleton.elim _ _) f
    obtain ⟨g, ⟨hg, -⟩, -⟩ := hV _ _ F r s
    intro x hx
    refine Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    rw [← Ideal.Quotient.mkₐ_eq_mk k, ← hg]
    exact (congrArg g hx).trans (map_zero g)
  obtain ⟨p, _, hp⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective (f := ι.toRingHom)
    hinj ⊥ (by simp [IsDomain.minimalPrimes_eq_singleton_bot])
  have hinj' : Function.Injective ((Ideal.Quotient.mkₐ k p).comp ι) :=
    (RingHom.injective_iff_ker_eq_bot _).2 (eq_bot_iff.2 fun x hx ↦
      hp.le (show ι x ∈ p from Ideal.Quotient.eq_zero_iff_mem.1 hx))
  obtain ⟨g, hg, h⟩ := AlgHom.exists_forall_exists_comp_eq _ hinj' (one_ne_zero (α := W ⧸ p))
  refine ⟨g, hg, fun y hy ↦ ?_⟩
  obtain ⟨ψ, hψ, -⟩ := h y hy
  obtain ⟨E', ⟨w⟩⟩ := V.exists_hom (ψ.comp (Ideal.Quotient.mkₐ k p))
  obtain ⟨e, -⟩ := ((w.comp v).comp c).exists_factor (χ := AlgHom.id k k)
    (Subsingleton.elim _ _) (Hom.id E)
  exact ⟨(e.comp (w.comp u)).copy hψ.symm⟩

end SatakeTheory.CoarseFunctor
