import Canon.LieSuper.DirectSum
import Canon.LieSuper.WeightSystem
import Canon.Lemmas.Jacobi.ChordDegreeSpan
import Canon.Lemmas.Jacobi.VogelDegree
import Canon.Lemmas.LieSuper.ClosedChord
import Canon.Lemmas.LieSuper.Ladder.DTwoOneWitness
import Canon.Lemmas.LieSuper.Universal.DirectSum
import Canon.Lemmas.Vassiliev.NonLie.Symbol

/-!
# Vassiliev invariants that do not come from Lie superalgebras: the knot side

Let `y` be the closed diagram obtained by inserting Vogel's element `vogelU` in the Mercedes-Benz
diagram. It is not zero, it is a combination of connected closed diagrams of degree `35` with a
trivalent vertex, so the deframing of closed diagrams fixes it, and it is a combination of
chord diagrams with `35` chords. A rational functional that does not vanish on `y`, composed with
the deframing, is the symbol of a Vassiliev invariant of knots of order at most `35`, and its
value on that combination of chord diagrams is not zero. If the character of `vogelU` vanishes
on every simple Lie superalgebra whose Killing form is not zero, every linear functional on
`U(g)` composed with the universal weight system of a direct sum `g` of simple Lie superalgebras
vanishes on `y`, so the symbol is not a combination of such functions
(`LieSuper.exists_isSymbol_notMem_span_universalWeightSystem_of_vogelCharacter`).
-/

noncomputable section

open scoped Manifold

universe u

namespace LieSuper

open Jacobi ChordDiagram Knot LieSuperalgebraB

/-- The value of the universal weight system of a metrized Lie superalgebra at a chord diagram
is, as an element of the universal enveloping superalgebra, the value of the universal weight
system on closed diagrams at the closed diagram of the chord diagram. -/
theorem coe_universalWeightSystem {K : Type*} [Field K] [CharZero K] {L : Type*}
    [AddCommGroup L] [Module K L] [FiniteDimensional K L] (g : LieSuperalgebraB K L)
    (B : LinearMap.BilinForm K L) (h : g.IsMetrized B) (D : OnCircles 1) :
    (universalWeightSystem g B h D : UniversalEnveloping g)
      = g.closedUniversalWeightSystem B (TangleSpace.of _ _ (ofChordDiagram D)) := by
  have hw : IsCode (Classical.choose D.2) := (Classical.choose_spec D.2).1
  have hD : OnCircles.mk (Classical.choose D.2) hw = D :=
    Subtype.ext (Classical.choose_spec D.2).2
  conv_rhs => rw [← hD]
  rw [closedUniversalWeightSystem_ofChordDiagram_mk h hw]
  rfl

/-- **Vassiliev invariants that do not come from Lie superalgebras, from the vanishing of the
character of `vogelU`.** Suppose that the character of Vogel's element `vogelU` vanishes on every
simple complex Lie superalgebra of finite dimension whose Killing form is not zero, with every
form that metrizes it. Then there are a natural number `n` and a complex Vassiliev invariant of
knots of order at most `n` whose symbol in order `n` is not a complex linear combination of the
functions `D ↦ ξ (φ_g D)`, where `g` is a complex Lie superalgebra of finite dimension that is
simple or a direct sum of simple ones, metrized by a form, `φ_g` is its universal weight system
and `ξ` is a linear functional on the supercentre of `U(g)`. -/
theorem exists_isSymbol_notMem_span_universalWeightSystem_of_vogelCharacter
    (hKac : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (s : LieSuperalgebraB ℂ V) (B' : LinearMap.BilinForm ℂ V), s.IsSimple → s.IsMetrized B' →
      (∃ x y : V, s.supertrace (s.bracket x ∘ₗ s.bracket y) ≠ 0) →
      s.vogelCharacter B' Lambda.vogelU = 0) :
    ∃ (n : ℕ) (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
      (f : {D : ChordDiagram.OnCircles 1 // D.order = n} → ℂ),
      Link.IsVassilievOfOrderLE n v ∧ Vassiliev.IsSymbol n v f ∧
      f ∉ Submodule.span ℂ {w | ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module ℂ L)
        (_ : FiniteDimensional ℂ L) (g : LieSuperalgebraB ℂ L) (B : LinearMap.BilinForm ℂ L)
        (h : g.IsMetrized B) (ξ : superCenter (UniversalEnveloping.part g) →ₗ[ℂ] ℂ),
        g.IsDirectSumOfSimple ∧ w = fun D => ξ (universalWeightSystem g B h D.1)} := by
  classical
  have hy0 : mercedesAct Lambda.vogelU ≠ 0 := mercedesAct_vogelU_ne_zero
  have hspan := mercedesAct_mem_span_connected Lambda.vogelU_mem_degreePart
  have hfix : closedDeframe ℚ (mercedesAct Lambda.vogelU) = mercedesAct Lambda.vogelU :=
    closedDeframe_eq_self_of_mem_span ℚ (Submodule.span_mono (by
      rintro x ⟨D, hc, hv, -, hx⟩
      exact ⟨D, hc, hv, hx⟩) hspan)
  have hdeg : mercedesAct Lambda.vogelU
      ∈ TangleSpace.degreePart ℚ (fun _ : Unit => SiteKind.circle) (33 + 2) :=
    Submodule.span_mono (by
      rintro x ⟨D, -, -, hd, hx⟩
      exact ⟨D, hd, hx⟩) hspan
  obtain ⟨c, hc⟩ := exists_finsupp_ofChordDiagram_eq ℚ hdeg
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ClosedSpace ℚ →ₗ[ℚ] ℚ, ψ (mercedesAct Lambda.vogelU) ≠ 0 := by
    by_contra hno
    exact hy0 ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun φ =>
      by_contra fun hφ => hno ⟨φ, hφ⟩)
  obtain ⟨v, hv, hsym⟩ := Vassiliev.exists_isSymbol_closedDeframe ψ (33 + 2)
  refine ⟨33 + 2, v, _, hv, hsym, fun hmem => ?_⟩
  -- the evaluation at the combination `c` of chord diagrams
  set Ev : ({D : OnCircles 1 // D.order = 33 + 2} → ℂ) →ₗ[ℂ] ℂ :=
    ∑ D ∈ c.support, ((c D : ℚ) : ℂ) • LinearMap.proj D with hEv
  have hEv_apply : ∀ F, Ev F = ∑ D ∈ c.support, ((c D : ℚ) : ℂ) * F D := fun F => by
    rw [hEv, LinearMap.sum_apply]
    rfl
  have hEvf : Ev (fun D =>
      ((ψ (closedDeframe ℚ (TangleSpace.of ℚ _ (ofChordDiagram D.1))) : ℚ) : ℂ))
        = ((ψ (mercedesAct Lambda.vogelU) : ℚ) : ℂ) := by
    rw [hEv_apply]
    conv_rhs => rw [← hfix, ← hc]
    rw [Finsupp.sum, map_sum, map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, Rat.cast_mul]
  have hker : Submodule.span ℂ {w | ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module ℂ L)
        (_ : FiniteDimensional ℂ L) (g : LieSuperalgebraB ℂ L) (B : LinearMap.BilinForm ℂ L)
        (h : g.IsMetrized B) (ξ : superCenter (UniversalEnveloping.part g) →ₗ[ℂ] ℂ),
        g.IsDirectSumOfSimple ∧ w = fun D => ξ (universalWeightSystem g B h D.1)}
      ≤ LinearMap.ker Ev := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L, _, _, _, g, B, h, ξ, hg, rfl⟩
    obtain ⟨η, hη⟩ := LinearMap.exists_extend ξ
    obtain ⟨Φ, hΦ⟩ := exists_linearMap_comp_closedUniversalWeightSystem ℚ g B η
    have hΦ0 : Φ (mercedesAct Lambda.vogelU) = 0 :=
      map_mercedesAct_eq_zero_of_isDirectSumOfSimple Lambda.vogelU hKac hg h hΦ
    have e : ∀ D : {D : OnCircles 1 // D.order = 33 + 2},
        ξ (universalWeightSystem g B h D.1)
          = Φ (TangleSpace.of ℚ _ (ofChordDiagram D.1)) := fun D => by
      rw [hΦ, ← coe_universalWeightSystem g B h, ← hη]
      rfl
    rw [SetLike.mem_coe, LinearMap.mem_ker, hEv_apply, ← hΦ0, ← hc, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [e, map_smul, Rat.smul_def]
  have h0 := LinearMap.mem_ker.mp (hker hmem)
  rw [hEvf] at h0
  exact hψ (by exact_mod_cast h0)

end LieSuper

end
