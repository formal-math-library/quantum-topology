/-
The monopole equations of the four-manifold `ℝ × Y` and the trajectories of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.CylinderFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialFlow

/-!
# The monopole equations of the cylinder as a four-manifold

The cylinder `ℝ × Y` is a Riemannian four-manifold with a spin-c structure.  A configuration on it,
blown up without a norm, is a connection `A` with a spinor `φ` and a factor `s`.  The monopole
equations are `ρ(F_A⁺) / 2 = s² (φ φ*)₀` and `D_A⁺ φ = 0`, with the terms of the perturbation of the
slices.

## Main definition

* `MonopoleFloer.IsSpincMonopole he hu h0 q P`: the monopole equations of the four-manifold.

## Main results

* `MonopoleFloer.isSpincMonopole_iff`: they are the equations of the gradient flow, up to an
  infinitesimal gauge transformation.
* `MonopoleFloer.isTrajectory_iff_exists_isSpincMonopole`: **the trajectories** from `a` to `b`
  consist of the restrictions of solutions in temporal gauge.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Filter
open FurtherProofs FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)

/-- The connection and the spinor on the ray as a one-form and a positive spinor on the
four-manifold `ℝ × Y`. -/
def CylinderField.pair (P : CylinderField Y) : ℝ × Y → PairSpace :=
  toPath he hu h0 (fun t y => P.time t y / 2) P.fields

/-- The configuration `(A, s, φ)` on the cylinder, blown up without a norm, solves the monopole
equations of the four-manifold `ℝ × Y`: the self-dual part of the curvature and `s²` times the
square of `φ` add up to zero, and `φ` is harmonic, up to the terms of the perturbation `q` of the
slices. -/
structure IsSpincMonopole (q : Field Y → Field Y) (P : CylinderField Y) : Prop where
  isSmooth : ((MetricBundle.trivial (sliceCover he hu h0).toMetricFrame.cylinder ℝ).forms.prod
    (cylinderSpinors he hu h0).plus).IsSmooth (P.pair he hu h0)
  scale_nonneg : 0 ≤ P.scale
  exists_ne_zero : ∃ p, (P.pair he hu h0 p).snd ≠ 0
  selfDual_add_eq_zero (p : ℝ × Y) (i : Fin 3) :
    PropertyP.selfDual (fun j k => (cylinderSpinors he hu h0).curvature
      (fun z => (P.pair he hu h0 z).fst) j k p) i +
        P.scale ^ 2 * spinorSquare (P.pair he hu h0 p).snd i +
          (q ((P.fields p.1).1, P.scale • (P.fields p.1).2)).1 p.2 i / 2 = 0
  dirac_add_eq_zero (p : ℝ × Y) :
    (cylinderSpinors he hu h0).dirac (fun z => (P.pair he hu h0 z).fst)
      (fun z => (P.pair he hu h0 z).snd) p +
        toSpinor he hu h0
          (blownPerturbation q ⟨(P.fields p.1).1, P.scale, (P.fields p.1).2⟩) p.2 = 0

/-- The square of a spinor is homogeneous. -/
theorem spinorSquare_smul (s : ℝ) (p : ℍ[ℝ]) (i : Fin 3) :
    spinorSquare (s • p) i = s ^ 2 * spinorSquare p i := by
  have h : s • p * (Complex.I : ℍ[ℝ]) * star (s • p) =
      s ^ 2 • (p * (Complex.I : ℍ[ℝ]) * star p) := by
    rw [Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  simp only [spinorSquare, h]
  fin_cases i <;> simp [mul_div_assoc]

variable {q : Field Y → Field Y} {P : CylinderField Y}

/-- Smooth configurations. -/
theorem isSmooth_pair : ((MetricBundle.trivial (sliceCover he hu h0).toMetricFrame.cylinder
    ℝ).forms.prod (cylinderSpinors he hu h0).plus).IsSmooth (P.pair he hu h0) ↔
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => P.time p.1 p.2) ∧
        IsSmoothFamily P.fields := by
  rw [CylinderField.pair, isSmooth_toPath]
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun w : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] => 2 * w.1 := by fun_prop
    exact (h1.comp_contMDiff h).congr fun p => (mul_div_cancel₀ _ two_ne_zero).symm
  · exact (contDiff_fst.comp contDiff_snd).comp_contMDiff h
  · exact (contDiff_snd.comp contDiff_snd).comp_contMDiff h
  · exact (((contDiff_id.div_const (2 : ℝ)).comp_contMDiff h.1).prodMk_space
      (h.2.1.prodMk_space h.2.2))

/-- **The monopole equations of the four-manifold** are the equations of the gradient flow, up to an
infinitesimal gauge transformation. -/
theorem isSpincMonopole_iff : IsSpincMonopole he hu h0 q P ↔ IsCylinderMonopole he u q P := by
  by_cases hs : ((MetricBundle.trivial (sliceCover he hu h0).toMetricFrame.cylinder
    ℝ).forms.prod (cylinderSpinors he hu h0).plus).IsSmooth (P.pair he hu h0)
  swap
  · exact ⟨fun h => (hs h.isSmooth).elim, fun h => (hs ((isSmooth_pair he hu h0).2
      ⟨h.contMDiff_time, h.isSmoothFamily⟩)).elim⟩
  obtain ⟨hc, hw⟩ := (isSmooth_pair he hu h0).1 hs
  have hz (s : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      fun p : ℝ × Y => (P.time p.1 p.2 / 2, (P.fields p.1).1 p.2, s • (P.fields p.1).2 p.2) :=
    ((contDiff_id.div_const (2 : ℝ)).comp_contMDiff hc).prodMk_space
      (hw.1.prodMk_space ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hw.2))
  -- the equation of the curvature
  have h1 (p : ℝ × Y) (i : Fin 3) : PropertyP.selfDual (fun j k =>
      (cylinderSpinors he hu h0).curvature (fun z => (P.pair he hu h0 z).fst) j k p) i +
        P.scale ^ 2 * spinorSquare (P.pair he hu h0 p).snd i +
          (q ((P.fields p.1).1, P.scale • (P.fields p.1).2)).1 p.2 i / 2 =
      ((gaugeVelocity he u P.time P.fields p.1).1 p.2 i +
        (rayGradient he u q P.scale (P.fields p.1)).1 p.2 i) / 2 := by
    obtain ⟨r, -, hr⟩ := exists_toSpinor_eq he hu h0 p.2
    have h2 : spinorSquare (toSpinor he hu h0 (P.scale • (P.fields p.1).2) p.2) i =
        P.scale ^ 2 * spinorSquare (P.pair he hu h0 p).snd i := by
      rw [hr, Pi.smul_apply, smul_mul_assoc, spinorSquare_smul, ← hr]
      rfl
    have h3 := congrArg (fun v : PairSpace => v.fst i.succ) (congrFun (equation_toPath he hu h0
      (c := fun t y => P.time t y / 2) (z := fun t => ((P.fields t).1, P.scale • (P.fields t).2))
      (hz P.scale)) p)
    have h4 : (rayGradient he u q P.scale (P.fields p.1)).1 p.2 i =
        (gradient he u 0 ((P.fields p.1).1, P.scale • (P.fields p.1).2)).1 p.2 i +
          (q ((P.fields p.1).1, P.scale • (P.fields p.1).2)).1 p.2 i :=
      congrArg (fun x : Field Y => x.1 p.2 i) (gradient_eq_add he u q _)
    have h5 : (gaugeVelocity he u P.time P.fields p.1).1 p.2 i =
        deriv (fun t => (P.fields t).1 p.2 i) p.1 +
          (orbitDirection he u (P.fields p.1) fun y => P.time p.1 y / 2).1 p.2 i := by
      have h6 : deriv (fun t => (P.fields t).1 p.2) p.1 =
          fun k => deriv (fun t => (P.fields t).1 p.2 k) p.1 := deriv_pi fun k =>
        (contDiff_pi.1 (contDiff_of_isSmoothFamily hw p.2).1 k).differentiable (by simp) p.1
      rw [gaugeVelocity, timeDeriv_one, ← congrFun h6 i]
      rfl
    rw [← h2, h4, h5]
    refine (congrArg (· + _) h3).trans ?_
    have h6 (a b c d : ℝ) : (a + b + c) / 2 + d / 2 = (a + c + (b + d)) / 2 := by ring
    exact h6 _ _ _ _
  have h2 (p : ℝ × Y) : ∃ r : ℍ[ℝ], r ≠ 0 ∧ (P.pair he hu h0 p).snd = (P.fields p.1).2 p.2 * r ∧
    (cylinderSpinors he hu h0).dirac (fun z => (P.pair he hu h0 z).fst)
      (fun z => (P.pair he hu h0 z).snd) p +
        toSpinor he hu h0
          (blownPerturbation q ⟨(P.fields p.1).1, P.scale, (P.fields p.1).2⟩) p.2 =
      ((gaugeVelocity he u P.time P.fields p.1).2 p.2 +
        (rayGradient he u q P.scale (P.fields p.1)).2 p.2) * r := by
    obtain ⟨r, hr0, hr⟩ := exists_toSpinor_eq he hu h0 p.2
    have h1r := Unitary.mul_star_self_of_mem r.2
    refine ⟨r, fun h => by simp [h] at h1r, hr _, ?_⟩
    have h3 := congrArg WithLp.snd (congrFun (equation_toPath he hu h0
      (c := fun t y => P.time t y / 2) (z := P.fields) ((hz 1).congr fun p => by simp)) p)
    have h4 : (gaugeVelocity he u P.time P.fields p.1).2 p.2 =
        deriv (fun t => (P.fields t).2 p.2) p.1 +
          (orbitDirection he u (P.fields p.1) fun y => P.time p.1 y / 2).2 p.2 := by
      rw [gaugeVelocity, timeDeriv_one]
      rfl
    rw [hr, h4]
    refine (congrArg (· + _) (h3.trans (hr _))).trans ((add_mul _ _ _).symm.trans
      (congrArg (· * (r : ℍ[ℝ])) ?_))
    have h5 (a b c d : ℍ[ℝ]) : a + (b + 0) + c + d = a + c + (b + d) := by abel
    exact h5 _ _ _ _
  refine ⟨fun h => ⟨hc, hw, h.scale_nonneg, ?_, fun t => ?_⟩, fun h => ⟨hs, h.scale_nonneg, ?_,
    fun p i => ?_, fun p => ?_⟩⟩
  · obtain ⟨p, hp⟩ := h.exists_ne_zero
    obtain ⟨r, -, hr, -⟩ := h2 p
    exact ⟨p.1, fun h => hp (by rw [hr, h, Pi.zero_apply, zero_mul])⟩
  · refine eq_neg_of_add_eq_zero_left (Prod.ext (funext fun y => funext fun i => ?_)
      (funext fun y => ?_))
    · exact (div_eq_zero_iff.1 ((h1 (t, y) i).symm.trans
        (h.selfDual_add_eq_zero (t, y) i))).resolve_right two_ne_zero
    · obtain ⟨r, hr0, -, hr⟩ := h2 (t, y)
      exact (mul_eq_zero.1 (hr.symm.trans (h.dirac_add_eq_zero (t, y)))).resolve_right hr0
  · obtain ⟨t, ht⟩ := h.exists_ne_zero
    obtain ⟨y, hy⟩ := Function.ne_iff.1 ht
    obtain ⟨r, hr0, hr, -⟩ := h2 (t, y)
    exact ⟨(t, y), by rw [hr]; exact mul_ne_zero hy hr0⟩
  · rw [h1, h.gaugeVelocity_eq]
    simp
  · obtain ⟨r, -, -, hr⟩ := h2 p
    rw [hr, h.gaugeVelocity_eq]
    simp

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- **The trajectories from `a` to `b`** are the restrictions to the slices of the solutions in
temporal gauge of the monopole equations on the four-manifold `ℝ × Y` that tend to representatives
of `a` and of `b`. -/
theorem isTrajectory_iff_exists_isSpincMonopole (hq : IsTame he u q) {a b : CriticalClass he u q}
    {γ : ℝ → BlownUp Y} : IsTrajectory he u q a b γ ↔
      (∃ P, IsSpincMonopole he hu h0 q P ∧ P.time = 0 ∧ P.slice e = γ) ∧
        (∃ c, a.IsRepresentedBy he u q c ∧ TendsToPoint e atBot γ c) ∧
          ∃ c, b.IsRepresentedBy he u q c ∧ TendsToPoint e atTop γ c := by
  simp only [isSpincMonopole_iff]
  refine ⟨fun h => ⟨IsTrajectoryOn.exists_isCylinderMonopole hu h0 hq
    ⟨h.1, h.2.1, fun t _ => h.2.2.1 t⟩, h.2.2.2⟩, ?_⟩
  rintro ⟨⟨P, hP, hP0, rfl⟩, h⟩
  have h1 := hP.isTrajectoryOn_slice hu h0 hq hP0
  exact ⟨h1.isSmoothTangentPath, h1.isConfiguration, fun t => h1.tangentTimeDeriv_eq t trivial, h⟩

end MonopoleFloer
