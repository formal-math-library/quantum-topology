import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Roots
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.WeightFunctor

/-!
# Highest vectors of deformed weight representations

A weight vector killed by the operators `E i` of a weight representation over formal power series
spans with the products of the `F i` a submodule stable under the symbols of `U_ℏ`, with weights
below its own. So series in the symbols cannot raise its weight, and the vectors killed by the
`E i` of a deformed representation are killed by those of the representation deformed.

## Main results

* `Canon.WeightRepresentation.weightScalar_adicEval_symbolAction_eq_zero`
* `Canon.FormalQuantumGroup.EnvelopingTrivialisation.E_apply_eq_zero_of_deform`
-/

noncomputable section

open PowerSeries (X)

namespace Canon

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeightRepresentation.endAlgebra
  WeightRepresentation.endAlgebra_isScalarTower

namespace WeightRepresentation

open FormalQuantumGroup

variable {k : Type u} [Field k] {I : Type w} {D : CartanDatum I} {Y : Type v} [AddCommGroup Y]
  {R : RootDatum D Y} {q : (PowerSeries k)ˣ} (W : WeightRepresentation R q) {μ : Y} {u : W.space}
  (hu : u ∈ W.weightSpace μ) (hE : ∀ i, W.E i u = 0)

include hu hE in
/-- The words in the `F i` on a highest vector span a subspace that the symbols keep. -/
theorem symbolAction_apply_mem_span (a : Free I k) :
    W.symbolAction a u ∈ Submodule.span (PowerSeries k)
      (Set.range fun w : List I => (w.map W.F).prod u) := by
  set S := Submodule.span (PowerSeries k) (Set.range fun w : List I => (w.map W.F).prod u)
  have hmem : ∀ w : List I, (w.map W.F).prod u ∈ S := fun w => Submodule.subset_span ⟨w, rfl⟩
  have hwt : ∀ w : List I, ∃ ν, (w.map W.F).prod u ∈ W.weightSpace ν := fun w => by
    induction w with
    | nil => exact ⟨μ, by simpa using hu⟩
    | cons j w ih =>
      obtain ⟨ν, h⟩ := ih
      exact ⟨ν - R.root j, by simpa using W.F_mem j ν _ h⟩
  have hstep : ∀ (T : Module.End (PowerSeries k) W.space),
      (∀ w : List I, T ((w.map W.F).prod u) ∈ S) → ∀ y ∈ S, T y ∈ S := fun T hT y hy =>
    Submodule.span_le (p := S.comap T).2 (by rintro _ ⟨w, rfl⟩; exact hT w) hy
  have hF : ∀ i, ∀ y ∈ S, W.F i y ∈ S := fun i => hstep _ fun w => by simpa using hmem (i :: w)
  have hH : ∀ i, ∀ y ∈ S, W.symbolAction (freeH i) y ∈ S := fun i => hstep _ fun w => by
    obtain ⟨ν, h⟩ := hwt w
    rw [symbolAction_H, W.weightScalar_apply _ h]
    exact S.smul_mem _ (hmem w)
  have hE' : ∀ i, ∀ y ∈ S, W.E i y ∈ S := fun i => hstep _ fun w => by
    induction w with
    | nil => simp [hE]
    | cons j w ih =>
      obtain ⟨ν, h⟩ := hwt w
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rcases eq_or_ne i j with rfl | hij
      · rw [eq_add_of_sub_eq (W.E_F_self i ν _ h)]
        exact S.add_mem (S.smul_mem _ (hmem w)) (hF i _ ih)
      · rw [← Module.End.mul_apply, W.E_F_ne i j hij, Module.End.mul_apply]
        exact hF j _ ih
  suffices ∀ y ∈ S, W.symbolAction a y ∈ S from this u (by simpa using hmem [])
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro y hy
    rw [AlgHom.commutes]
    exact S.smul_mem (PowerSeries.C r) hy
  | grade1 x =>
    obtain i | i | i := x
    · exact hH i
    · exact fun y hy => (W.symbolAction_E i).symm ▸ hE' i y hy
    · exact fun y hy => (W.symbolAction_F i).symm ▸ hF i y hy
  | mul a b ha hb => intro y hy; rw [map_mul, Module.End.mul_apply]; exact ha _ (hb y hy)
  | add a b ha hb => intro y hy; rw [map_add]; exact S.add_mem (ha y hy) (hb y hy)

include hu hE in
/-- In finite type series in the symbols do not raise the weight of a highest vector. -/
theorem weightScalar_adicEval_symbolAction_eq_zero (hD : D.IsFiniteType) {β : I →₀ ℤ}
    (hβ : ∃ i, 0 < β i) [CharZero k] {f : Y → PowerSeries k}
    (hf : ∀ ν, ν ≠ μ + R.rootHom β → f ν = 0) (v : PowerSeries (Free I k)) :
    W.weightScalar f (adicEval W.symbolAction v u) = 0 := by
  classical
  let deg : List I → I →₀ ℤ := fun w => (w.map fun j => Finsupp.single j (1 : ℤ)).sum
  have hwt : ∀ w : List I, (w.map W.F).prod u ∈ W.weightSpace (μ - R.rootHom (deg w)) := fun w => by
    induction w with
    | nil => simpa [deg] using hu
    | cons j w ih =>
      have := W.F_mem j _ _ ih
      simpa [deg, RootDatum.rootHom_single, sub_sub, add_comm] using this
  have hdeg : ∀ w i, 0 ≤ deg w i := fun w i => by
    induction w with
    | nil => simp [deg]
    | cons j w ih =>
      simp only [deg, List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply] at ih ⊢
      split_ifs <;> omega
  have hne : ∀ w, μ - R.rootHom (deg w) ≠ μ + R.rootHom β := fun w h => by
    have h0 : R.rootHom (β + deg w) = 0 := by
      rw [map_add]
      linear_combination (norm := abel) -h
    have h1 : β + deg w = 0 := Canon.SerreAlgebra.eq_of_coroot_eq hD fun i => by
      rw [← R.coroot_rootHom, h0, map_zero, map_zero]
    obtain ⟨i, hi⟩ := hβ
    have h2 := DFunLike.congr_fun h1 i
    have := hdeg w i
    simp at h2
    omega
  have hzero : ∀ a, W.weightScalar f (W.symbolAction a u) = 0 := fun a => by
    refine Submodule.span_le (p := LinearMap.ker (W.weightScalar f)).2 ?_
      (W.symbolAction_apply_mem_span hu hE a)
    rintro _ ⟨w, rfl⟩
    simp [W.weightScalar_apply _ (hwt w), hf _ (hne w)]
  refine eq_zero_of_X_pow_smul (k := k) fun N => ?_
  obtain ⟨r, hr⟩ := adicSum_spec (k := k) (fun m => W.symbolAction (PowerSeries.coeff m v)) N
  refine ⟨W.weightScalar f (r u), ?_⟩
  rw [adicEval_apply, sub_eq_iff_eq_add.1 hr]
  simp [hzero]

end WeightRepresentation

namespace FormalQuantumGroup.EnvelopingTrivialisation

open WeightRepresentation FormalQuantumGroup.Classical

variable {k : Type u} [Field k] [CharZero k] {I : Type w} [DecidableEq I] {D : CartanDatum I}
  {d : I → kˣ} (τ : EnvelopingTrivialisation D d) {Y : Type v} [AddCommGroup Y]
  {R : RootDatum D Y} (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) (hD : D.IsFiniteType)
  {q : (PowerSeries k)ˣ} (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)

/-- A weight vector killed by the deformed `E i` is killed by the `E i`. -/
theorem E_apply_eq_zero_of_deform {μ : Y} {u : V.space} (hu : u ∈ V.weightSpace μ)
    (hE : ∀ i, (τ.deform V hD hq).E i u = 0) (i : I) : V.E i u = 0 := by
  classical
  obtain ⟨v, hv⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon)
    (τ.equiv.symm (PowerSeries.C (UniversalEnvelopingAlgebra.ι k (serreGen D k (.E i)))))
  have hx : V.E i u = adicEval (τ.deform V hD hq).symbolAction v u := by
    have h : τ.restoredAction hq (τ.deform V hD hq)
        (UniversalEnvelopingAlgebra.ι k (serreGen D k (.E i))) =
        adicEval (τ.deform V hD hq).symbolAction v := by
      change formalAction hq (τ.deform V hD hq) (τ.equiv.symm (PowerSeries.C _)) = _
      rw [show τ.equiv.symm (PowerSeries.C _) = FormalQuantumGroup.mk D.a d v from hv.symm,
        formalAction, liftEval_mk]
    exact LinearMap.congr_fun (((V.envelopingAction_gen i).2.1.symm.trans
      (AlgHom.congr_fun (τ.restoredAction_deform hD hq V) _).symm).trans h) u
  have hw : V.E i u ∈ V.weightSpace (μ + R.rootHom (Finsupp.single i 1)) := by
    rw [RootDatum.rootHom_single, one_smul]
    exact V.E_mem i μ u hu
  have h0 := (τ.deform V hD hq).weightScalar_adicEval_symbolAction_eq_zero hu hE hD
    (β := Finsupp.single i 1) ⟨i, by simp⟩
    (f := fun ν => if ν = μ + R.rootHom (Finsupp.single i 1) then 1 else 0)
    (fun ν hν => if_neg hν) v
  rw [← hx] at h0
  refine Eq.trans ?_ h0
  refine ((τ.deform V hD hq).weightScalar_apply _ (hw : V.E i u ∈
    (τ.deform V hD hq).weightSpace _)).symm ▸ ?_
  simp only [if_pos]
  exact (one_smul (PowerSeries k) _).symm

/-- The images of the relators are zero. -/
theorem extend_series_rel {r : PowerSeries (Free I k)} (h : Rel d D.a r) :
    HAdic.extend τ.series r = 0 := by
  rw [← τ.equiv_mk,
    show FormalQuantumGroup.mk D.a d r = FormalQuantumGroup.mk D.a d 0 from mk_eq_mk_iff.2 (by
      rw [sub_zero]; exact HAdic.subset_closedSpan _ h), map_zero, map_zero]

/-- The coefficients of the images of `E j` and `F j` have the weights of the generators. -/
theorem coeff_series_weight (i j : I) (n : ℕ) :
    UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) *
          PowerSeries.coeff n (τ.series (freeE j)) -
        PowerSeries.coeff n (τ.series (freeE j)) *
          UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) =
        (D.a i j : k) • PowerSeries.coeff n (τ.series (freeE j)) ∧
      UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) *
          PowerSeries.coeff n (τ.series (freeF j)) -
        PowerSeries.coeff n (τ.series (freeF j)) *
          UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) =
        -(D.a i j : k) • PowerSeries.coeff n (τ.series (freeF j)) := by
  constructor
  · have h := congrArg (PowerSeries.coeff n) (τ.extend_series_rel (.H_E i j))
    simp only [HAdic.extend_apply_C, map_sub, map_mul, map_smul, τ.series_H,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_smul, map_zero,
      sub_eq_zero] at h
    exact h
  · have h := congrArg (PowerSeries.coeff n) (τ.extend_series_rel (.H_F i j))
    simp only [HAdic.extend_apply_C, map_sub, map_add, map_mul, map_smul, τ.series_H,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_smul, map_zero,
      add_eq_zero_iff_eq_neg, ← neg_smul] at h
    exact h

end FormalQuantumGroup.EnvelopingTrivialisation

end Canon

end
