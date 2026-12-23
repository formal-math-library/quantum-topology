/-
Integrable functions on the solid torus with flat end have small averages over tori far out.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Coordinates
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.End
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Piece
import Canon.Lemmas.SeibergWitten.SolidTorus.Linearisation.TorusAverage

/-!
# Averages of integrable functions

The coordinates of the end carry Lebesgue measure to the volume of the frame and are injective on
a box whose sides in the first two coordinates are the periods.  So the integral of a continuous
function over such a box is at most its integral over the manifold, and one which is nowhere
negative and integrable has arbitrarily small integrals over tori arbitrarily far out.

## Main results

* `SeibergWitten.SolidTorus.torusAverage_eq_endMap`: the tori in the coordinates of the end.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.exists_torusAverage_le`: small averages.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Function Manifold MeasureTheory Real SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.SolidTorus

/-- The integral over a torus, in the coordinates of the end. -/
theorem torusAverage_eq_endMap (s ℓ : ℝ) (G : (Fin 3 → ℝ) → ℝ) (t : ℝ) :
    torusAverage ℓ G t =
      ∫ x in (0 : ℝ)..ℓ, ∫ b in (0 : ℝ)..2 * π, G (endMap s ![x, b, t]) := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hp : Periodic (fun b => G (endMap s ![x, b, t])) (2 * π) := fun b => by
    refine congrArg G (funext fun i => ?_)
    fin_cases i <;>
      simp [endMap, endAngle, show -(b + 2 * π + s * x) = -(b + s * x) - 2 * π by ring]
  have h : ∀ a, G (torusPoint t x a) = (fun b => G (endMap s ![x, b, t])) (-(s * x) - a) :=
    fun a => congrArg G (funext fun i => by fin_cases i <;> simp [torusPoint, endMap, endAngle])
  simp only [h]
  rw [intervalIntegral.integral_comp_sub_left (fun b => G (endMap s ![x, b, t])) (-(s * x)),
    sub_zero]
  have h2 := hp.intervalIntegral_add_eq (-(s * x) - 2 * π) 0
  rwa [sub_add_cancel, zero_add] at h2

/-- The integral of a continuous function over a box, last coordinate first. -/
theorem setIntegral_box_eq_iterated {G : (Fin 3 → ℝ) → ℝ} (hG : Continuous G) {a b T T' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : T ≤ T') :
    ∫ y in {y : Fin 3 → ℝ | y 2 ∈ Ico T T' ∧ y 0 ∈ Ico 0 a ∧ y 1 ∈ Ico 0 b}, G y =
      ∫ t in T..T', ∫ x in (0 : ℝ)..a, ∫ u in (0 : ℝ)..b, G ![x, u, t] := by
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo fun _ => ℝ))
  have he : MeasurePreserving e volume volume :=
    ((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo fun _ : Fin 2 => ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
  have happ : ∀ y : Fin 3 → ℝ, e y = (y 2, y 0, y 1) := fun y => rfl
  set F : ℝ × ℝ × ℝ → ℝ := fun p => G ![p.2.1, p.2.2, p.1] with hF
  have hFG : ∀ y, F (e y) = G y := fun y => by
    refine congrArg G (funext fun i => ?_)
    fin_cases i <;> rfl
  have hFc : Continuous F := hG.comp (by fun_prop)
  have hpre : {y : Fin 3 → ℝ | y 2 ∈ Ico T T' ∧ y 0 ∈ Ico 0 a ∧ y 1 ∈ Ico 0 b} =
      e ⁻¹' (Ico T T' ×ˢ Ico 0 a ×ˢ Ico 0 b) := rfl
  rw [hpre, show (∫ y in e ⁻¹' (Ico T T' ×ˢ Ico 0 a ×ˢ Ico 0 b), G y) =
      ∫ y in e ⁻¹' (Ico T T' ×ˢ Ico 0 a ×ˢ Ico 0 b), F (e y) by simp only [hFG],
    he.setIntegral_preimage_emb e.measurableEmbedding, Measure.volume_eq_prod]
  have hi : IntegrableOn F (Ico T T' ×ˢ Ico 0 a ×ˢ Ico 0 b) (volume.prod volume) :=
    (hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      : IntegrableOn F (Icc T T' ×ˢ Icc 0 a ×ˢ Icc 0 b) volume).mono_set
      (prod_mono Ico_subset_Icc_self (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self))
  have hI : ∀ (f : ℝ → ℝ) {p q : ℝ}, p ≤ q → ∫ t in Ico p q, f t = ∫ t in p..q, f t :=
    fun f p q hpq => by
      rw [intervalIntegral.integral_of_le hpq, integral_Ico_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_prod F hi, hI _ hT]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hj : IntegrableOn (fun p : ℝ × ℝ => F (t, p)) (Ico 0 a ×ˢ Ico 0 b) (volume.prod volume) :=
    ((hFc.comp (Continuous.prodMk_right t)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
      : IntegrableOn _ (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) volume).mono_set
      (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hj, hI _ ha]
  exact intervalIntegral.integral_congr fun x _ => hI _ hb

variable {q : ℝ → ℝ} {s ℓ : ℝ}

namespace IsSolidTorusCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [BoundarylessManifold I M]
  {Φ : (Fin 3 → ℝ) → M}

/-- **Small averages.**  A continuous integrable function which is nowhere negative has
arbitrarily small integrals over tori arbitrarily far out. -/
theorem exists_torusAverage_le (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹)
    (he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ) {g : M → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g (frameVolume (pieceFrame I Φ q s))) {ε : ℝ}
    (hε : 0 < ε) (T : ℝ) : ∃ t, T ≤ t ∧ torusAverage ℓ (g ∘ Φ) t ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hℓ := hΦ.period_pos
  set T₀ := max T (log 2 + 1)
  set J := ∫ x, g x ∂frameVolume (pieceFrame I Φ q s)
  have hJ : 0 ≤ J := integral_nonneg hg0
  set m := J / ε + 1
  have hm : 0 ≤ m := by positivity
  set Ψ : (Fin 3 → ℝ) → M := Φ ∘ endMap s
  have hΨ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) I ∞ Ψ :=
    hΦ.contMDiff.comp (contDiff_endMap (n := ∞)).contMDiff
  set B := {y : Fin 3 → ℝ | y 2 ∈ Ico T₀ (T₀ + m) ∧ y 0 ∈ Ico 0 ℓ ∧ y 1 ∈ Ico 0 (2 * π)}
  have hB : MeasurableSet B :=
    ((measurable_pi_apply 2) measurableSet_Ico).inter
      (((measurable_pi_apply 0) measurableSet_Ico).inter
        ((measurable_pi_apply 1) measurableSet_Ico))
  have hBO : B ⊆ {y | log 2 < y 2} := fun y hy => by
    have := hy.1.1
    show log 2 < y 2
    linarith [le_max_right T (log 2 + 1)]
  have hinj : InjOn Ψ B := fun y hy z hz hyz => by
    obtain ⟨m₀, n₀, h⟩ := mem_endLattice.1
      ((exists_endMap_add_iff (ℓ := ℓ) (u := y) (v := z)).1 ((hΦ.eq_iff _ _).1 hyz))
    have h0 : z 0 - y 0 = m₀ * ℓ := by simpa using congrFun h 0
    have h1 : z 1 - y 1 = -(s * (m₀ * ℓ)) + 2 * π * n₀ := by simpa using congrFun h 1
    have h2 : z 2 - y 2 = 0 := by simpa using congrFun h 2
    have hm0 : m₀ = 0 := by
      refine Int.abs_lt_one_iff.1 ?_
      have : |(m₀ : ℝ) * ℓ| < 1 * ℓ := by
        rw [← h0, one_mul, abs_lt]
        constructor <;> linarith [hy.2.1.1, hy.2.1.2, hz.2.1.1, hz.2.1.2]
      rw [abs_mul, abs_of_pos hℓ] at this
      exact_mod_cast lt_of_mul_lt_mul_right this hℓ.le
    subst hm0
    have hn0 : n₀ = 0 := by
      refine Int.abs_lt_one_iff.1 ?_
      simp at h1
      have : |2 * π * (n₀ : ℝ)| < 2 * π * 1 := by
        rw [← h1, mul_one, abs_lt]
        constructor <;> linarith [hy.2.2.1, hy.2.2.2, hz.2.2.1, hz.2.2.2]
      rw [abs_mul, abs_of_pos two_pi_pos] at this
      exact_mod_cast lt_of_mul_lt_mul_left this two_pi_pos.le
    subst hn0
    simp at h0 h1
    funext i
    fin_cases i <;> simp <;> linarith
  obtain ⟨A, hAdet, hAf⟩ :=
    (hΦ.isRotatedFlatRegion_piece hqs hq (he := he) hA).exists_matrix_flatField
  have hU : ∀ y : Fin 3 → ℝ, log 2 < y 2 → 0 < pieceExhaustion Φ (Ψ y) := fun y hy => by
    rw [show Ψ y = Φ (endMap s y) from rfl, hΦ.pieceExhaustion_endMap hy.le]
    linarith
  have hle : ∫ y in B, g (Ψ y) ≤ J := by
    rw [← setIntegral_image_of_coordinateMap he (isOpen_lt continuous_const (continuous_apply 2))
      (fun y _ => hΨ.mdifferentiableAt (by simp)) hAdet
      (fun y hy i => (hΦ.mfderiv_endMap hqs hq hA (le_of_lt hy) i).trans (hAf _ (hU y hy) i))
      hB hBO hinj hg.aestronglyMeasurable]
    exact setIntegral_le_integral hgi (ae_of_all _ hg0)
  have hGc : Continuous (g ∘ Ψ) := hg.comp hΨ.continuous
  have h1 := setIntegral_box_eq_iterated hGc (T := T₀) (T' := T₀ + m) hℓ.le
    two_pi_pos.le (by linarith)
  have hGu : Continuous fun p : (ℝ × ℝ) × ℝ => g (Ψ ![p.1.2, p.2, p.1.1]) :=
    hGc.comp (by fun_prop)
  have hc₁ : Continuous fun p : ℝ × ℝ => ∫ b in (0 : ℝ)..2 * π, g (Ψ ![p.2, b, p.1]) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) b => g (Ψ ![p.2, b, p.1])) hGu _ _
  have hc : Continuous fun t => ∫ x in (0 : ℝ)..ℓ, ∫ b in (0 : ℝ)..2 * π, g (Ψ ![x, b, t]) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x => ∫ b in (0 : ℝ)..2 * π, g (Ψ ![x, b, t])) hc₁ _ _
  have h2 : m * ε ≤
      ∫ t in T₀..T₀ + m, ∫ x in (0 : ℝ)..ℓ, ∫ b in (0 : ℝ)..2 * π, g (Ψ ![x, b, t]) := by
    refine le_of_eq_of_le ?_ (intervalIntegral.integral_mono_on (f := fun _ => ε) (by linarith)
      intervalIntegrable_const (hc.intervalIntegrable _ _) fun t ht => ?_)
    · simp
    · have h := (hcon t ((le_max_left _ _).trans ht.1)).le
      rwa [torusAverage_eq_endMap s] at h
  have h3 : m * ε = J + ε := by
    simp only [m]
    field_simp
  simp only [Function.comp_apply] at h1
  rw [h1] at hle
  linarith

end IsSolidTorusCover

end SeibergWitten.SolidTorus

end
