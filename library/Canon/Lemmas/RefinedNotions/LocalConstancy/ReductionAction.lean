/-
Translations of quantum observables act on the classical ones.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Stabilisation
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.Deformation
import Canon.Lemmas.RefinedNotions.LocalConstancy.Reduction
import Canon.Lemmas.RefinedNotions.LocalConstancy.ValueProbe
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Algebra
import Canon.Lemmas.FurtherNotions.ClassicalObservables.LInfinity

/-!
# Translations of quantum observables modulo `ħ`

The classical limit reduces the algebra of quantum observables to that of the classical ones.  So a
translation action on the first, with its trivialising homotopy, induces such data on the second,
and if the homotopy takes observables that vanish at the zero field to such, so does the induced
one.

## Main results

* `BVTheory.Quantisation.exists_isReduction`: the classical limit is a reduction.
* `BVTheory.Quantisation.exists_classicalAction`: the induced translation action.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace PrefactorizationAlgebra
  FurtherNotions.ClassicalObservables FurtherTheory.QuantumObservables

noncomputable section

namespace BVTheory.Quantisation

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}
  {I : Quantisation G}
  {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}
  {F' : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
  {e' : ∀ U p, (F'.obj U).X p →ₗ[ℝ] Jet (toLInfinityTheory T).bundle}

variable (T) in
/-- The linear bracket of a classical theory is its differential. -/
theorem toFieldOp_bracket_one : ((toLInfinityTheory T).bracket 1).toFieldOp = T.differential :=
  congrArg MultiOp.toFieldOp (bracket_of_lt T one_lt_two)

/-- **The classical limit is a reduction** of the algebra of quantum observables to the algebra of
classical ones. -/
theorem exists_isReduction {π : ∀ U p, (F.obj U).X p →+ Jet T.bundle}
    (hπ : I.IsReductionModHbar F e π) (hF' : (toLInfinityTheory T).IsObservablesAlgebra F' e') :
    ∃ ρ : ∀ U p, (F.obj U).X p →+ (F'.obj U).X p,
      F.IsReduction F' PowerSeries.X ρ ∧ ∀ U p a, e' U p (ρ U p a) = π U p a := by
  have hobs := fun U p a => (hπ.range_eq U p).subset ⟨a, rfl⟩
  choose f hf using fun U p a => (hF'.range_eq U p).superset (hobs U p a)
  let ρ : ∀ U p, (F.obj U).X p →+ (F'.obj U).X p := fun U p =>
    AddMonoidHom.mk' (f U p) fun a b => hF'.injective U p <| by
      rw [map_add, hf, hf, hf, map_add]
  have hρ : ∀ U p a, e' U p (ρ U p a) = π U p a := hf
  refine ⟨ρ, ⟨fun U p x => ?_, fun U p r a => hF'.injective U p ?_, fun U p a =>
    hF'.injective U p ?_, fun U p a h => (hπ.eq_zero_iff U p a).1 ?_, fun U p a =>
    hF'.injective U (p + 1) ?_, fun {U W} h p a => hF'.injective W p ?_,
    fun {U V W} hU hV h p q r hr a b => hF'.injective W r ?_, hF'.injective ⊥ 0 ?_⟩, hρ⟩
  · obtain ⟨a, ha⟩ := (hπ.range_eq U p).superset ((hF'.range_eq U p).subset ⟨x, rfl⟩)
    exact ⟨a, hF'.injective U p ((hρ U p a).trans ha)⟩
  · rw [hρ, hπ.map_smul, LinearMap.map_smul, hρ, PowerSeries.algebraMap_apply,
      PowerSeries.constantCoeff_C]
    rfl
  · rw [hρ, map_zero]
    exact (hπ.eq_zero_iff U p _).2 ⟨a, rfl⟩
  · rw [← hρ, h, map_zero]
  · rw [hρ, hF'.map_d, hρ, ceDifferential_toLInfinityTheory (hobs U p a),
      ← FurtherNotions.ClassicalObservables.differentialOf_eq T (hobs U p a)]
    exact (ClassicalTheory.differentialOf_eq (hobs U (p + 1) _) (hπ.map_d U p a)).symm
  · rw [hρ, hF'.map_extend, hρ, hπ.map_extend]
  · rw [hρ, hF'.map_mul, hρ, hρ, hπ.map_mul]
  · rw [hρ, hF'.map_one, hπ.map_one]

/-- The coefficient of lowest rank of an observable is the constant term of its classical limit. -/
theorem coeff_zero_eq {π : ∀ U p, (F.obj U).X p →+ Jet T.bundle}
    (hF : I.IsObservablesAlgebra F e mul d) (hπ : I.IsReductionModHbar F e π)
    (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p) (Φ : Parametrix G) :
    e U p a (0, 0) Φ = π U p a 0 := by
  have hO : I.IsObservable U p (e U p a).family := (hF.range_eq U p).subset ⟨a, rfl⟩
  rw [← I.limitOf_eq ((hπ.range_eq U p).subset ⟨a, rfl⟩) (hπ.isClassicalLimit U p a)]
  rw [I.isObservable_eq] at hO
  refine I.toQuantisationOf.coeff_eq_limitOf (exists_limit I.toQuantisationOf) hO
    (fun Φ Ψ => ?_) Φ
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference Φ Ψ
  refine I.toQuantisationOf.coeff_eq_of_forall_lt hO (fun b hb => ?_) hP
  rw [seriesRank_lt_iff] at hb
  simp at hb

/-- **The classical action of the translations of quantum observables**, if their trivialising
homotopy takes observables that vanish at the zero field to such. -/
theorem exists_classicalAction (hF : I.IsObservablesAlgebra F e mul d)
    (hF' : (toLInfinityTheory T).IsObservablesAlgebra F' e')
    (τ : F.TranslationAction fun U p =>
      {φ | ∃ ψ ∈ I.observablesDual (U : Set (EuclideanSpace ℝ (Fin n))) p,
        φ = fun a => ψ (e U p a)})
    (H : τ.TrivialisingHomotopy)
    (hη : ∀ l U p q (h : p + -1 = q) a,
      e U p a (0, 0) = 0 → e U q ((H.η l).app U h a) (0, 0) = 0) :
    ∃ (τ' : F'.TranslationAction (valueProbe e')) (H' : τ'.TrivialisingHomotopy),
      ∀ l U p q (h : p + -1 = q) a, e' U p a 0 = 0 → e' U q ((H'.η l).app U h a) 0 = 0 := by
  obtain ⟨π, hflat⟩ := hF.exists_isFlatDeformation
  have hlimit := fun (U : Opens (EuclideanSpace ℝ (Fin n))) p (O : QuantumSeries G)
    (hO : I.IsObservable U p O.family) => I.exists_isClassicalLimit (fun _ => G.exists_isWithin)
      U.isOpen hO
  have hπ := hflat.isReductionModHbar
  obtain ⟨ρ, hρ, hρe⟩ := exists_isReduction hπ hF'
  have hzero : ∀ U p a, e U p a (0, 0) = 0 ↔ e' U p (ρ U p a) 0 = 0 := fun U p a => by
    rw [hρe]
    obtain ⟨Φ, -⟩ := exists_within G Set.univ ⟨isOpen_univ, fun _ => trivial⟩
    have h := coeff_zero_eq hF hπ U p a
    exact ⟨fun h0 => (h Φ).symm.trans (congrFun h0 Φ), fun h0 => funext fun Ψ => (h Ψ).trans h0⟩
  have hprobe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) p, ∀ φ ∈ valueProbe e' U p,
      φ ∘ ρ U p ∈ {φ | ∃ ψ ∈ I.observablesDual (U : Set (EuclideanSpace ℝ (Fin n))) p,
        φ = fun a => ψ (e U p a)} := by
    rintro U p _ ⟨s, rfl⟩
    have hlim := fun {O : QuantumSeries G} (hO : I.IsObservable U p O.family) =>
      I.limitOf_spec hlimit (U := U) hO
    have hlimπ : ∀ a, I.limitOf (e U p a) = π U p a := fun a =>
      I.limitOf_eq ((hπ.range_eq U p).subset ⟨a, rfl⟩) (hπ.isClassicalLimit U p a)
    refine ⟨fun O => observableValue _ s (I.limitOf O), ⟨fun O hO O' hO' => ?_, fun c O hO => ?_,
      fun B hB hbd => ?_⟩, funext fun a => ?_⟩
    · exact (congrArg _ (I.limitOf_add hlimit hO hO')).trans
        (observableValue_add U.isOpen s (hlim hO).1 (hlim hO').1)
    · have hc : I.limitOf (c • O) = c • I.limitOf O :=
        I.limitOf_eq ((classicalSubmodule T.bundle _ p).smul_mem c (hlim hO).1)
          fun Φ hΦ hp k w hw => ((hlim hO).2 Φ hΦ hp k w hw).const_mul c
      exact (congrArg _ hc).trans (observableValue_smul U.isOpen s c (hlim hO).1)
    · have hBe : e U p '' (e U p ⁻¹' B) = B :=
        Set.image_preimage_eq_of_subset (hB.trans (hF.range_eq U p).superset)
      obtain ⟨C, hC⟩ := hπ.isScalarlyBounded_image U p (e U p ⁻¹' B) (hBe.symm ▸ hbd) s
      refine ⟨C, fun O hO => ?_⟩
      obtain ⟨a, rfl⟩ := (hF.range_eq U p).superset (hB hO)
      exact (congrArg (fun o => |observableValue _ s o|) (hlimπ a)).trans_le (hC _ ⟨a, hO, rfl⟩)
    · exact congrArg _ ((hρe U p a).trans (hlimπ a).symm)
  have hlift : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) p (B : Set ((F'.obj U).X p)),
      IsScalarlyBounded (fun φ : valueProbe e' U p => φ.1) B → ∃ A, IsScalarlyBounded (fun φ :
        {φ : (F.obj U).X p → ℝ | ∃ ψ ∈ I.observablesDual (U : Set (EuclideanSpace ℝ (Fin n))) p,
          φ = fun a => ψ (e U p a)} => φ.1) A ∧ ρ U p '' A = B := fun U p B hB => by
    obtain ⟨A, hA, hAB⟩ := hπ.exists_bounded_lift U p (e' U p '' B)
      (by
        rintro _ ⟨x, -, rfl⟩
        exact (hπ.range_eq U p).superset ((hF'.range_eq U p).subset ⟨x, rfl⟩))
      (isScalarlyBounded_valueProbe.1 hB)
    refine ⟨A, ?_, (hF'.injective U p).image_injective ?_⟩
    · rintro ⟨_, ψ, hψ, rfl⟩
      obtain ⟨C, hC⟩ := hψ.2.2 (e U p '' A)
        (by rintro _ ⟨a, -, rfl⟩; exact (hF.range_eq U p).subset ⟨a, rfl⟩) hA
      exact ⟨C, fun a ha => hC _ ⟨a, ha, rfl⟩⟩
    · rw [Set.image_image, ← hAB]
      exact Set.image_congr fun a _ => hρe U p a
  refine ⟨hρ.translationAction hprobe hlift (LInfinityTheory.isConvenientOn_valueProbe hF') τ,
    hρ.trivialisingHomotopy hprobe hlift _ H, fun l U p q h x hx => ?_⟩
  obtain ⟨a, rfl⟩ := hρ.surjective U p x
  show e' U q ((hρ.derivation (H.η l)).app U h (ρ U p a)) 0 = 0
  rw [hρ.derivation_apply]
  exact (hzero U q _).1 (hη l U p q h a ((hzero U p a).2 hx))

end BVTheory.Quantisation
