/-
Every stable closed set contains a closed orbit.
-/
import Canon.Lemmas.InvariantTheory.Restriction.GenericPoint
import Canon.Lemmas.ShortProofs.GoodLocus.FreeOrbit

/-!
# Closed orbits exist

An affine algebraic group acts on an affine scheme over an algebraically closed field. Every stable
closed set of points contains a closed orbit: a minimal one is the closure of each of its orbits, an
orbit contains an open dense subset of its closure, and two dense orbits meet.

## Main results

* `StatementNotions.GenusOne.exists_isClosedOrbit`.
-/

noncomputable section

open AffineGroup ShortProofs.GoodLocus

namespace StatementNotions.GenusOne

variable {k H A : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [IsDomain H]
  [Algebra.FiniteType k H] [CommRing A] [Algebra k A] {P : RightComodule k H A}

/-- The translates of a point with a closed orbit have a closed orbit. -/
theorem _root_.ShortProofs.GoodLocus.IsClosedOrbit.comp_point {hP : P.IsAlgebraCoaction}
    {x : A →ₐ[k] k} (hx : IsClosedOrbit hP x) (g : Points k H k) :
    IsClosedOrbit hP (x.comp (hP.point g.hom)) := fun χ hχ => by
  obtain ⟨h, rfl⟩ := hx χ fun a ha => hχ a <| ext_points (k := k) fun h => by
    rw [apply_orbitMap, ← AlgHom.comp_apply (x.comp _), AlgHom.comp_assoc, ← point_mul,
      AlgHom.comp_apply, ← apply_orbitMap, ha, map_zero, map_zero]
  exact ⟨g⁻¹ * h, by rw [AlgHom.comp_assoc, ← point_mul, mul_inv_cancel_left]⟩

variable [Algebra.FiniteType k A]

/-- **A stable ideal with a zero has a zero with a closed orbit.** -/
theorem exists_isClosedOrbit (hP : P.IsAlgebraCoaction) {J : Ideal A}
    (hJ : ∀ g : Points k H k, ∀ a ∈ J, hP.point g.hom a ∈ J) (hne : J ≠ ⊤) :
    ∃ x : A →ₐ[k] k, IsClosedOrbit hP x ∧ ∀ a ∈ J, x a = 0 := by
  have := Algebra.FiniteType.isNoetherianRing k A
  have hmem (m : Ideal A) (hm : m ≠ ⊤) : ∃ x : A →ₐ[k] k, ∀ a ∈ m, x a = 0 := by
    obtain ⟨n, hn, hmn⟩ := Ideal.exists_le_maximal m hm
    obtain ⟨x, hx⟩ := Unicity.exists_algHom_ker_eq (k := k) n
    exact ⟨x, fun a ha => RingHom.mem_ker.1 (hx.symm ▸ hmn ha)⟩
  obtain ⟨m, ⟨hm, hm', hJm⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 ‹IsNoetherian A A›
    {m : Ideal A | m ≠ ⊤ ∧ (∀ g : Points k H k, ∀ a ∈ m, hP.point g.hom a ∈ m) ∧ J ≤ m}
    ⟨J, hne, hJ, le_rfl⟩
  have hker {x : A →ₐ[k] k} (hx : ∀ a ∈ m, x a = 0) : RingHom.ker (orbitMap hP x) = m := by
    have hle : m ≤ RingHom.ker (orbitMap hP x) := fun a ha => RingHom.mem_ker.2 <|
      ext_points (k := k) fun g => by rw [apply_orbitMap, hx _ (hm' g a ha), map_zero]
    refine (hle.eq_of_not_lt fun hlt => hmax _ ⟨?_, fun g a ha => ?_, hJm.trans hle⟩ hlt).symm
    · exact RingHom.ker_ne_top _
    · refine RingHom.mem_ker.2 (ext_points (k := k) fun g' => ?_)
      rw [apply_orbitMap_point, RingHom.mem_ker.1 ha, map_zero, map_zero]
  obtain ⟨x, hx⟩ := hmem m hm
  refine ⟨x, fun χ hχ => ?_, fun a ha => hx a (hJm ha)⟩
  have hχm : ∀ a ∈ m, χ a = 0 := fun a ha => hχ a (RingHom.mem_ker.1 ((hker hx).symm ▸ ha))
  -- the translates of `x` contain an open dense set of zeros of `m`
  have hprime : (RingHom.ker (orbitMap hP x)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨b, hb, hlift⟩ := AlgHom.exists_forall_exists_comp_eq (Ideal.kerLiftAlg (orbitMap hP x))
    (Ideal.kerLiftAlg_injective _) (one_ne_zero (α := H))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  -- and some translate of `χ` is one of them
  obtain ⟨g, hg⟩ : ∃ g : Points k H k, χ (hP.point g.hom a) ≠ 0 := by
    by_contra! h
    refine hb (Ideal.Quotient.eq_zero_iff_mem.2 ((hker hx).trans (hker hχm).symm ▸
      RingHom.mem_ker.2 (ext_points (k := k) fun g => ?_)))
    rw [apply_orbitMap, h, map_zero]
  obtain ⟨ψ, hψ, -⟩ := hlift (Ideal.Quotient.liftₐ _ (χ.comp (hP.point g.hom)) fun a ha =>
    hχm _ (hm' g a (hker hx ▸ ha))) hg
  refine ⟨Points.of ψ * g⁻¹, ?_⟩
  have h1 : χ.comp (hP.point g.hom) = x.comp (hP.point (Points.of ψ).hom) := AlgHom.ext fun a =>
    (AlgHom.congr_fun hψ (Ideal.Quotient.mk _ a)).symm.trans (apply_orbitMap hP x (Points.of ψ) a)
  rw [point_mul, ← AlgHom.comp_assoc, ← h1, AlgHom.comp_assoc, ← point_mul, mul_inv_cancel,
    point_one, AlgHom.comp_id]

end StatementNotions.GenusOne

end
