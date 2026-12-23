/-
Tame perturbations with non-degenerate critical points for torsion classes.
-/
import Canon.Lemmas.InstantonFloer.PerturbationBanach
import Canon.Lemmas.MonopoleFloer.BlownUp.FamilySum
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteZeros
import Canon.Lemmas.MonopoleFloer.Reducible.GenericIrreducible
import Canon.Lemmas.MonopoleFloer.Reducible.IrreducibleFamily
import Canon.Lemmas.MonopoleFloer.Reducible.QuadraticPerturbation
import Canon.Lemmas.MonopoleFloer.Reducible.SimpleSpectrum
import Canon.Lemmas.MonopoleFloer.TameMultiple
import Canon.Lemmas.MonopoleFloer.Tower.Flat

/-!
# Non-degenerate critical points for torsion classes

A function of the coordinates on the torus of flat connections leaves finitely many reducible zeros
of the gradient, which are non-degenerate among the connections.  A quadratic perturbation makes the
spectra of the Dirac operators there simple and without zero.  A perturbation that vanishes to
second order at the reducible pairs makes the irreducible critical points non-degenerate.

## Main results

* `MonopoleFloer.exists_tameFamily_forall_isNondegenerate`: perturbations that vanish at the
  reducible pairs.
* `MonopoleFloer.exists_tameFamily_isNondegenerate`: the perturbations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory SeibergWitten FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q q' : Field Y → Field Y} {a b : Y → Fin 3 → ℝ}
  {φ : Y → ℍ[ℝ]}

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- Non-degeneracy among the connections depends on the gradient at the reducible pairs only. -/
theorem IsMorseZero.congr (h : IsMorseZero he u q a) (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hq : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      gradient he u q' (a, 0) = gradient he u q (a, 0)) : IsMorseZero he u q' a := by
  intro b hb hb0
  refine h b hb (hb0 ▸ funext fun y => congrArg (deriv · 0) (funext fun s => ?_))
  have h1 : (a, 0) + s • (b, 0) = ((a + s • b, 0) : Field Y) := Prod.ext rfl (by simp)
  have h2 := hq (a + s • b) (ha.add ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hb))
  exact congrFun (congrArg Prod.fst (h1 ▸ h2.symm)) y

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- A perturbation that vanishes to second order at a reducible pair does not change the Dirac
operator there. -/
theorem reducibleDirac_add_map (hq : IsSmoothMap q) (hq' : IsSmoothMap q')
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (h : fieldDerivative q' ![(0, φ)] (a, 0) = 0) :
    reducibleDirac he u (q + q') a φ = reducibleDirac he u q a φ := by
  have h1 : IsSmoothFamily fun s : ℝ => ((a, s • φ) : Field Y) :=
    ⟨ha.comp contMDiff_snd, (contMDiff_fst (I := 𝓘(ℝ, ℝ))).smul (hφ.comp contMDiff_snd)⟩
  have h2 {q : Field Y → Field Y} (hq : IsSmoothMap q) (y : Y) :=
    (contDiff_of_isSmoothFamily (hq.isSmoothFamily h1) y).2.differentiable (by simp) 0
  refine funext fun y => congrArg (diracOperator he u a φ y + ·) ?_
  have h3 : deriv (fun s : ℝ => (q' (a, s • φ)).2 y) 0 = 0 := by
    refine .trans (congrArg (deriv · 0) (funext fun s => ?_)) (congrFun (congrArg Prod.snd h) y)
    have h4 : (a, 0) + s • (0, φ) = ((a, s • φ) : Field Y) := Prod.ext (by simp) (by simp)
    exact congrArg (fun x => (q' x).2 y) h4.symm
  refine (deriv_fun_add (h2 hq y) (h2 hq' y)).trans ?_
  rw [h3, add_zero]

variable [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Non-degenerate critical points.**  Let the reducible zeros of a perturbation be non-degenerate
among the connections, and finitely many up to gauge.  Small members of a family which vanishes at
the reducible pairs make all critical points non-degenerate. -/
theorem exists_tameFamily_forall_isNondegenerate :
    ∃ Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1 × lp (fun _ : ℕ => ℝ) 1),
      (∀ ε (a : Y → Fin 3 → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → Q.map ε (a, 0) = 0) ∧
      ∀ q, IsTame he u q → (∀ a, IsReducibleZero he u q a → IsMorseZero he u q a) →
        ∀ R : Finset (Y → Fin 3 → ℝ), (∀ a ∈ R, IsReducibleZero he u q a) →
          (∀ a, IsReducibleZero he u q a → ∃ b ∈ R, ∃ g ∈ gaugeGroup Y,
            (a, 0) = gaugeField he u g (b, 0)) → ∀ r > 0, ∃ ε, ‖ε‖ < r ∧
              ∀ c, IsCriticalPoint he u (q + Q.map ε) c → IsNondegenerate he u (q + Q.map ε) c := by
  obtain ⟨Q₁, hQ0, hQ1⟩ := exists_quadratic_tameFamily (he := he) hu hu0
  obtain ⟨Q, hV, hD⟩ := exists_irreducible_tameFamily he ⟨hu, hu0⟩
  have := InstantonFloer.Closed.separableSpace_lp_one
  have := UniformSpace.secondCountable_of_separable (lp (fun _ : ℕ => ℝ) 1)
  have hV0 {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (ε) :=
    hV (a, 0) ⟨⟨ha, contMDiff_const⟩, rfl⟩ ε
  refine ⟨Q₁.prod hu hu0 Q, fun ε a ha => ?_, fun q hq hM R hR hRg r hr => ?_⟩
  · exact (congrArg₂ (· + ·) (hQ0 ε.1 a ha) (hV0 ha ε.2).1).trans (add_zero 0)
  -- simple spectra at the reducible zeros
  choose! G hG hGd hGs using fun a (ha : a ∈ R) => exists_isGδ_hasSimpleSpectrum hu hu0 hq
    (Q := Q₁) (hR a ha).1 fun φ η hφ hη => hQ1 a φ η (hR a ha).1 hφ hη
  obtain ⟨ε₁, hε₁, hεr₁⟩ := (dense_biInter_of_Gδ hG R.countable_toSet hGd).exists_mem_open
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr⟩
  have hq₁ := isTame_add hu hu0 hq (Q₁.isTame ε₁)
  -- irreducible critical points
  obtain ⟨G', -, hGd', hG'⟩ := exists_isGδ_isNondegenerate_irreducible hu hu0 hq₁ hD
  obtain ⟨ε, hε, hεr⟩ := hGd'.exists_mem_open Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr⟩
  refine ⟨(ε₁, ε), (Prod.norm_mk ε₁ ε).trans_lt
    (max_lt (by simpa using hεr₁) (by simpa using hεr)), fun c hc => ?_⟩
  rw [show q + (Q₁.prod hu hu0 Q).map (ε₁, ε) = q + Q₁.map ε₁ + Q.map ε from
    (add_assoc _ _ _).symm] at hc ⊢
  set q₁ := q + Q₁.map ε₁
  by_cases hr : c.radius = 0
  swap
  · exact hG' ε hε c hc hr
  have hq' := isTame_add hu hu0 hq₁ (Q.isTame ε)
  -- the reducible zeros do not change
  have h0 {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
      gradient he u (q₁ + Q.map ε) (a, 0) = gradient he u q (a, 0) := by
    simp [gradient, q₁, hQ0 ε₁ a ha, (hV0 ha ε).1]
  obtain ⟨a, r, φ⟩ := c
  obtain rfl : r = 0 := hr
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hz : IsReducibleZero he u q a := ⟨ha, by
    have h2 := (isStationary_blowDown hu hu0 hq' hc).gradient_eq_zero
    rwa [BlownUp.blowDown, zero_smul, h0 ha] at h2⟩
  obtain ⟨b, hb, g, hg, hab⟩ := hRg a hz
  have hs : HasSimpleSpectrum he u q₁ a := (hGs b hb ε₁ (mem_iInter₂.1 hε₁ b hb)).of_gaugeField hu
    hu0 hq₁ ha (inv_mem_gaugeGroup hg) (by rw [hab, gaugeField_inv_gaugeField hu0 hg])
  have h2 {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :=
    reducibleDirac_add_map (he := he) (u := u) hq₁.smooth (Q.isTame ε).smooth ha hη
      ((hV0 ha ε).2 (0, η) ⟨contMDiff_const, hη⟩)
  have h3 {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η)
      (h : reducibleDirac he u (q₁ + Q.map ε) a η = rate he u (q₁ + Q.map ε) ⟨a, 0, φ⟩ • η) :=
    hs _ φ η hφ hη (spinor_ne_zero hc.1) ((h2 hφ).symm.trans hc.reducibleDirac_eq)
      ((h2 hη).symm.trans h)
  exact (isNondegenerate_reducible_iff hu hu0 hq' hc).2 ⟨(hM a hz).congr ha fun a => h0,
    (h3 hφ hc.reducibleDirac_eq).1, fun η hη h => (h3 hη h).2⟩

/-- **Non-degenerate data.**  Let a perturbation be exact at the reducible pairs.  Then small
members of one family change it such that all critical points are non-degenerate, and irreducible if
the class is not torsion. -/
theorem exists_tameFamily_isNondegenerate (hq : IsTame he u q)
    {ξ : Y → Fin 3 → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    (hqξ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → q (a, 0) = exactPerturbation he ξ (a, 0)) :
    ∃ Q : TameFamily he u (ℝ × lp (fun _ : ℕ => ℝ) 1 × lp (fun _ : ℕ => ℝ) 1),
      ∀ r > 0, ∃ ε, ‖ε‖ < r ∧
        (∀ c, IsCriticalPoint he u (q + Q.map ε) c → IsNondegenerate he u (q + Q.map ε) c) ∧
        (¬ HasFlatConnection he u → IsIrreducible he u (q + Q.map ε)) := by
  obtain ⟨Q, hQ0, hQ⟩ := exists_tameFamily_forall_isNondegenerate (he := he) hu hu0
  by_cases hf : HasFlatConnection he u
  · obtain ⟨p, hp, hpt⟩ := exists_finset_isReducibleZero hξ hqξ hu hu0 hq hf
    obtain ⟨Q₀, hQ₀⟩ := hp.exists_tameFamily
    refine ⟨Q₀.prod hu hu0 Q, fun r hr => ?_⟩
    obtain ⟨hM, R, hR, hRg⟩ := hpt (r / 2) (half_pos hr).ne'
    obtain ⟨ε, hε, h⟩ := hQ _ (isTame_add hu hu0 hq (hp.smul _)) hM R hR hRg r hr
    refine ⟨(r / 2, ε), ?_, fun c hc => ?_, fun h => (h hf).elim⟩
    · rw [Prod.norm_mk, Real.norm_of_nonneg (half_pos hr).le]
      exact max_lt (half_lt_self hr) hε
    · have h1 : q + (Q₀.prod hu hu0 Q).map (r / 2, ε) = q + (r / 2) • p + Q.map ε := by
        rw [← hQ₀, add_assoc]
        rfl
      rw [h1] at hc ⊢
      exact h c hc
  · have hz (a : Y → Fin 3 → ℝ) : ¬ IsReducibleZero he u q a := fun ha => hf ⟨a + (1 : ℝ) • ξ,
      ha.1.add (by simpa using hξ), funext fun y => funext fun k => by
        have h1 := congrFun (congrFun (congrArg Prod.fst ha.2) y) k
        rw [gradient_reducible_exact (hqξ a ha.1)] at h1
        rw [starCurvature_add_smul ha.1 hξ, one_mul]
        exact h1⟩
    obtain ⟨Q₀, -⟩ := hq.exists_tameFamily
    refine ⟨Q₀.prod hu hu0 Q, fun r hr => ?_⟩
    obtain ⟨ε, hε, h⟩ := hQ q hq (fun a ha => (hz a ha).elim) ∅ (by simp)
      (fun a ha => (hz a ha).elim) r hr
    have h1 : q + (Q₀.prod hu hu0 Q).map (0, ε) = q + Q.map ε :=
      congrArg (q + ·) ((congrArg (· + Q.map ε) (map_zero Q₀.map)).trans (zero_add _))
    refine ⟨(0, ε), by simpa using hε, fun c hc => h1 ▸ h c (h1 ▸ hc), fun _ c hc hr => ?_⟩
    rw [h1] at hc
    have h2 :=
      (isStationary_blowDown hu hu0 (isTame_add hu hu0 hq (Q.isTame ε)) hc).gradient_eq_zero
    rw [BlownUp.blowDown, hr, zero_smul] at h2
    exact hz c.form ⟨hc.1.1.1, by simpa [gradient, hQ0 ε _ hc.1.1.1] using h2⟩

end MonopoleFloer
