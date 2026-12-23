import Canon.Lemmas.MainEquivalence.Covectors.GluedFrames
import Canon.Lemmas.MainEquivalence.Regular.Approximation
import Canon.Lemmas.MainEquivalence.Regular.PlaceExpansion
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount
import Canon.Lemmas.FurtherProofs.LoopAtlas.SectionOfAway
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.CurveTorsors
import Canon.MainEquivalence.BorelForm
import Canon.MainEquivalence.RationalPoint

/-!
# Bundles on a curve have forms in terms of a Borel subgroup

A torsor under a reductive group on a curve has a point over the field of functions. By the Iwasawa
decomposition and approximation, a translation by a point of a Borel subgroup over this field makes
it regular at a given place.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.nonempty_rationalPoint`: rational points.
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_isRegularAt`: one place.
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_borelForm`: all places.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra LaurentSeries TensorProduct
open AlgebraicGeometry (LoopGroup ArcGroup)
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped PowerSeries

namespace HopfAlgebra.CellDatum

variable {k H F : Type u} {ι X Y : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [AddCommGroup X] [AddCommGroup Y] [Field F] [Algebra k F]
  [IsCurveField k F] (D : CellDatum k H ι X Y) [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]
  (b : D.P.Base)

/-- A point of a torsor over a field of functions becomes regular at a place after a translation by
a point of a Borel subgroup. -/
theorem exists_act_mem_ring (x : Place k F) {B : Type u} [CommRing B] [Algebra k B]
    (Q : AffineTorsor k H B) (s : Q.A →ₐ[k] F) (hs : ∀ a, s (algebraMap B Q.A a) ∈ x.ring) :
    ∃ m ∈ D.rootSubgroup (R := F) {i | b.IsPos i}, ∃ t : Multiplicative X →* F,
      ∀ a, Q.act s (m * D.tor t) a ∈ x.ring := by
  obtain ⟨e, he⟩ := exists_laurentExpansion x
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  let j := ofPowerSeriesAlgHom k k
  have hj : Function.Injective j := HahnSeries.ofPowerSeries_injective
  let s' : B →ₐ[k] F := s.comp (IsScalarTower.toAlgHom k B Q.A)
  let φ : B →ₐ[k] k⟦X⟧ := (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp
    ((e.comp s').codRestrict j.range fun a =>
      mem_degreeGE_zero_iff.1 ((mem_ring_iff_of_order he).1 (hs a)))
  have hφ (a : B) : j (φ a) = e (s (algebraMap B Q.A a)) :=
    congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply _)
  -- a section over the disc and the loop that carries the given point to it
  obtain ⟨τ, hτ⟩ := Q.exists_section_disc φ
  obtain ⟨g, hg, -⟩ := Q.existsUnique_act_eq (e.comp s) (j.comp τ) fun a => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hτ, hφ]
  obtain ⟨m, hm, t, ht⟩ := D.exists_forall_inv_mul_mem_range (S := Unit) (ψ := fun _ => e)
    (fun r n => (exists_map_sub_mem_degreeGE ((he π hπ0).trans hπ) (r ()) n).imp fun a ha _ => ha) b
    fun _ => g
  obtain ⟨κ, hκ⟩ := ht ()
  refine ⟨m, hm, t, fun a => (mem_ring_iff_of_order he).2 (mem_degreeGE_zero_iff.2
    ⟨Q.act τ κ⁻¹ a, ?_⟩)⟩
  have h : pointsMap k H e (m * D.tor t) = g * pointsMap k H j κ⁻¹ := by
    rw [map_inv, eq_mul_inv_iff_mul_eq]
    exact (congrArg (_ * ·) hκ).trans (mul_inv_cancel_left _ _)
  have h' : e.comp (Q.act s (m * D.tor t)) = j.comp (Q.act τ κ⁻¹) := by
    rw [Q.comp_act, Q.comp_act, h, Q.act_mul, hg]
  exact (DFunLike.congr_fun h' a).symm

end HopfAlgebra.CellDatum

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} {T : TwoChartTorsor H C k}
  (s : T.RationalPoint ψ)

/-- A rational point is regular at almost all places. -/
theorem finite_setOf_not_isRegularAt [IsAlgClosed k] [IsCurveField k F] [Algebra.Smooth k H] :
    {x | ¬ s.IsRegularAt x}.Finite := by
  have h₀ : Algebra.FiniteType k T.P₀ :=
    have := C.finiteType₀
    have := T.P₀.isTorsor.finitePresentation
    .trans (S := k ⊗[k] C.A₀) inferInstance inferInstance
  have h₁ : Algebra.FiniteType k T.P₁ :=
    have := C.finiteType₁
    have := T.P₁.isTorsor.finitePresentation
    .trans (S := k ⊗[k] C.A₁) inferInstance inferInstance
  refine ((finite_setOf_exists_notMem (s.eval.comp T.ι₀.toAlgHom)).union
    (finite_setOf_exists_notMem (s.eval.comp T.ι₁.toAlgHom))).subset fun x hx ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at h
  exact hx ⟨fun _ ↦ h.1, fun _ ↦ h.2⟩

variable {ι X Y : Type*} [IsAlgClosed k] [Algebra.Smooth k H] [AddCommGroup X] [AddCommGroup Y]
  [IsCurveField k F] (D : CellDatum k H ι X Y) [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]
  (b : D.P.Base)

/-- **A rational point becomes regular at a place after a translation by a point of a Borel
subgroup.** -/
theorem exists_isRegularAt (x : Place k F) :
    ∃ m ∈ D.rootSubgroup (R := F) {i | b.IsPos i}, ∃ t : Multiplicative X →* F,
      (s.act (m * D.tor t)).IsRegularAt x := by
  have h₀ (h : ψ (C.coord k) ∈ x.ring) (a : k ⊗[k] C.A₀) : ψ (C.res₀ k a) ∈ x.ring :=
    apply_mem_ring (TwoChartCurve.finite_aeval_tensor C.finite₀ C.transcendental₀)
      (ψ.comp (C.res₀ k)) (by rwa [AlgHom.comp_apply, C.res₀_tmul_t]) a
  have hinv : ψ ↑(C.coord k)⁻¹ = (ψ (C.coord k))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have h₁ (h : (ψ (C.coord k))⁻¹ ∈ x.ring) (a : k ⊗[k] C.A₁) : ψ (C.res₁ k a) ∈ x.ring :=
    apply_mem_ring (TwoChartCurve.finite_aeval_tensor C.finite₁ C.transcendental₁)
      (ψ.comp (C.res₁ k)) (by rwa [AlgHom.comp_apply, C.res₁_tmul_s, hinv]) a
  have h₂ (h : ψ (C.coord k) ∈ x.ring) (h' : (ψ (C.coord k))⁻¹ ∈ x.ring) (a : k ⊗[k] C.A) :
      ψ a ∈ x.ring := by
    obtain ⟨n, c, hc⟩ := C.exists_pow_res₀ k a
    have hc' : ψ a = (ψ (C.coord k))⁻¹ ^ n * ψ (C.res₀ k c) := by
      rw [← hinv, ← map_pow, ← map_mul]
      exact congrArg ψ (by
        rw [show C.res₀ k c = _ from hc, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul])
    exact hc' ▸ mul_mem (pow_mem h' n) (h₀ h c)
  by_cases h : ψ (C.coord k) ∈ x.ring
  · by_cases h' : (ψ (C.coord k))⁻¹ ∈ x.ring
    · obtain ⟨m, hm, t, ht⟩ := D.exists_act_mem_ring b x T.P s.eval fun a ↦ by
        rw [s.eval_algebraMap]
        exact h₂ h h' a
      exact ⟨m, hm, t, fun _ a ↦ ht _, fun _ a ↦ ht _⟩
    · obtain ⟨m, hm, t, ht⟩ := D.exists_act_mem_ring b x T.P₀ (s.eval.comp T.ι₀.toAlgHom) fun a ↦ by
        rw [AlgHom.comp_apply, T.ι₀.map_algebraMap, s.eval_algebraMap]
        exact h₀ h a
      refine ⟨m, hm, t, fun _ a ↦ ?_, fun h ↦ absurd h h'⟩
      have h2 := ht a
      rw [← T.ι₀.act_comp] at h2
      exact h2
  · obtain ⟨m, hm, t, ht⟩ := D.exists_act_mem_ring b x T.P₁ (s.eval.comp T.ι₁.toAlgHom) fun a ↦ by
      rw [AlgHom.comp_apply, T.ι₁.map_algebraMap, s.eval_algebraMap]
      exact h₁ ((x.ring.mem_or_inv_mem _).resolve_left h) a
    refine ⟨m, hm, t, fun h' ↦ absurd h' h, fun _ a ↦ ?_⟩
    have h2 := ht a
    rw [← T.ι₁.act_comp] at h2
    exact h2

variable {D} in
/-- **A rational point gives a form of the bundle in terms of a Borel subgroup.** -/
theorem exists_borelForm :
    ∃ β : D.BorelForm F b, ∀ x, (s.act (β.point x)).IsRegularAt x := by
  classical
  choose m hm t ht using s.exists_isRegularAt D b
  have hfin := s.finite_setOf_not_isRegularAt
  let β : D.BorelForm F b :=
    { unipotent x := if s.IsRegularAt x then 1 else m x
      torus x := if s.IsRegularAt x then 1 else t x
      unipotent_mem x := by
        split_ifs
        exacts [one_mem _, hm x]
      finite_unipotent := hfin.subset fun x hx h ↦ hx (if_pos h)
      finite_torus := hfin.subset fun x hx h ↦ hx (if_pos h) }
  refine ⟨β, fun x ↦ ?_⟩
  by_cases h : s.IsRegularAt x
  · have h1 : β.point x = 1 := by
      simp [β, CellDatum.BorelForm.point, CellDatum.tor, h, torusPoint_one]
    rw [h1, IsRegularAt, show (s.act 1).eval = s.eval from T.P.act_one _]
    exact h
  · have h1 : β.point x = m x * D.tor (t x) := by simp [β, CellDatum.BorelForm.point, h]
    exact h1 ▸ ht x

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Field F] [Algebra k F]
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- **Bundles on a curve have rational points.** -/
theorem nonempty_rationalPoint (hH : IsReductive k H) (T : TwoChartTorsor H C k)
    (hψ : Function.Injective ψ) : Nonempty (T.RationalPoint ψ) := by
  have := isDedekindDomain_self_tensor k C.A
  have := C.finiteType
  obtain ⟨b, hb, ⟨s⟩⟩ := SatakeTheory.CoarseFunctor.exists_section_away k hH T.P
  let j : Localization.Away b →ₐ[k] F := IsLocalization.liftAlgHom (M := .powers b) (f := ψ) (by
    rintro ⟨_, n, rfl⟩
    exact (map_pow ψ b n ▸ pow_ne_zero n ((map_ne_zero_iff ψ hψ).2 hb)).isUnit)
  exact ⟨⟨j.comp (s.restrictScalars k), fun a ↦ by simp [j]⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor

end
