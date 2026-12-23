/-
The moduli spaces of monopoles on the cylinder and the trajectories on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.Asymptotic
import Canon.Lemmas.MonopoleFloer.Moduli.CylinderFlow
import Canon.Lemmas.MonopoleFloer.Push.Paths

/-!
# Moduli spaces of monopoles on the cylinder

The points of `M(a, b)` are classes of solutions on the cylinder whose restrictions to the slices
are asymptotic to `a` and to `b` in the quotient by the gauge group.  In such a class the solutions
in temporal gauge restrict to the trajectories from `a` to `b` in one orbit of gauge transformations
that are constant in time.

## Main definition

* `MonopoleFloer.cylinderModuli he u q k a b`: the moduli space of solutions on the cylinder.

## Main result

* `MonopoleFloer.bijOn_cylinderModuli`: **the moduli space** is the set of orbits of trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open SeibergWitten
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Definition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The *moduli space* of solutions on the cylinder that are asymptotic to `a` and to `b`, with the
norm `L²_k` in the slices. -/
def cylinderModuli (q : Field Y → Field Y) (k : ℕ) (a b : CriticalClass he u q) :
    Set (Set (CylinderField Y)) :=
  {M | ∃ P : CylinderField Y, IsCylinderMonopole he u q P ∧
    (∃ c, a.IsRepresentedBy he u q c ∧ IsAsymptoticTo he u k atBot (P.slice e) c) ∧
    (∃ c, b.IsRepresentedBy he u q c ∧ IsAsymptoticTo he u k atTop (P.slice e) c) ∧
    M = {P' | P.IsEquivalent he u P'}}

variable {he u} (hu0 : ∀ y, u y ≠ 0)
include hu0

/-- Limits in the quotient do not change under gauge transformations of the points. -/
theorem IsAsymptoticTo.gauge {k : ℕ} {l : Filter ℝ} {γ : ℝ → BlownUp Y} {c : BlownUp Y}
    (h : IsAsymptoticTo he u k l γ c) {f : ℝ → Y → ℂ} (hf : ∀ t, f t ∈ gaugeGroup Y) :
    IsAsymptoticTo he u k l (fun t => (γ t).gauge he u (f t)) c := by
  obtain ⟨g, hg, h1, h2⟩ := h
  have h3 (t : ℝ) : gaugeField he u (fun y => (f t y)⁻¹ * g t y)
      (((γ t).gauge he u (f t)).form, ((γ t).gauge he u (f t)).spinor) =
        gaugeField he u (g t) ((γ t).form, (γ t).spinor) := by
    refine (gaugeField_gaugeField hu0 (mul_mem_gaugeGroup (inv_mem_gaugeGroup (hf t)) (hg t))
      (hf t) _).trans (congrArg (gaugeField he u · _) (funext fun y => ?_))
    exact mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by simp [(hf t).2 y])) _
  exact ⟨fun t y => (f t y)⁻¹ * g t y, fun t => mul_mem_gaugeGroup (inv_mem_gaugeGroup (hf t))
    (hg t), by simpa only [h3] using h1, h2⟩

/-- **Equivalent solutions in temporal gauge** differ by a gauge transformation that is constant in
time. -/
theorem CylinderField.IsEquivalent.slice_mem_gaugeOrbit {P P' : CylinderField Y}
    (h : P.IsEquivalent he u P') (h0 : P.time = 0) (h0' : P'.time = 0) :
    P'.slice e ∈ gaugeOrbit he u (P.slice e) := by
  obtain ⟨g, r, hg, hg1, hr, rfl⟩ := h
  refine ⟨g 0, CylinderField.mem_gaugeGroup_slice hg hg1 0, funext fun t => ?_⟩
  rw [CylinderField.slice_gauge hu0 hg1 hr]
  congr 1
  funext y
  have hd (t : ℝ) := (CylinderField.differentiableAt_time hg t y).hasDerivAt
  refine is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => ?_) t 0
  have h1 : ((g t y)⁻¹ * deriv (fun s => g s y) t).im = 0 := by
    have h2 := congrFun (congrFun h0' t) y
    simp only [CylinderField.gauge, h0, Pi.zero_apply] at h2
    linarith
  have h2 : ((g t y)⁻¹ * deriv (fun s => g s y) t).re = 0 := by
    have h3 := (hd t).norm_sq.unique (by simpa [hg1] using hasDerivAt_const t (1 : ℝ))
    rw [Complex.inv_eq_conj (hg1 t y), mul_comm, ← Complex.inner]
    linarith
  exact (mul_eq_zero.1 (Complex.ext h2 h1)).resolve_left
    (inv_ne_zero (norm_ne_zero_iff.1 (by simp [hg1])))

end Definition

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **Solutions in temporal gauge** are equivalent if and only if their restrictions to the slices
differ by a gauge transformation that is constant in time. -/
theorem IsCylinderMonopole.isEquivalent_iff {P P' : CylinderField Y}
    (hP : IsCylinderMonopole he u q P) (hP' : IsCylinderMonopole he u q P') (h0 : P.time = 0)
    (h0' : P'.time = 0) :
    P.IsEquivalent he u P' ↔ P'.slice e ∈ gaugeOrbit he u (P.slice e) := by
  refine ⟨fun h => h.slice_mem_gaugeOrbit hu0 h0 h0', ?_⟩
  rintro ⟨g, hg, h⟩
  have hs := hP.isTrajectoryOn_slice hu hu0 hq h0
  have hΛ := contDiff_rate hu hu0 hq hs.isSmoothTangentPath
  have hc {Q : CylinderField Y} (hQ : IsCylinderMonopole he u q Q) (hQ0 : Q.time = 0) (t : ℝ) :
      0 < (blowUp e (Q.fields t)).radius ∧
        (Q.fields t).2 = (blowUp e (Q.fields t)).radius • (blowUp e (Q.fields t)).spinor :=
    have h1 := isSmoothField_slice hQ.isSmoothFamily t
    have h2 := hQ.spinor_ne_zero hu hu0 hq hQ0 t
    ⟨(isConfiguration_blowUp he h1 h2).2, (congrArg Prod.snd (blowDown_blowUp he h1 h2)).symm⟩
  have hN := eq_mul_radialSolution hΛ.continuous (hP.hasDerivAt_radius hu hu0 hq h0)
  have hN' := eq_mul_radialSolution hΛ.continuous fun t => by
    have h1 := hP'.hasDerivAt_radius hu hu0 hq h0' t
    rwa [h, rate_gauge hu hu0 hq hg (hs.isConfiguration t).1] at h1
  have hN0 := (hc hP h0 0).1
  refine ⟨fun _ => g, (blowUp e (P'.fields 0)).radius / (blowUp e (P.fields 0)).radius,
    contMDiff_family_of_point hg.1, fun _ => hg.2, div_pos (hc hP' h0' 0).1 hN0,
    CylinderField.ext ?_ (funext fun t => ?_) ?_⟩
  · simp [CylinderField.gauge, h0, h0']
    rfl
  · have h1 := congrFun h t
    refine Prod.ext (congrArg BlownUp.form h1 :) ?_
    show (P'.fields t).2 = _ • fun y => spinorSMul (direction he u y) (g y) ((P.fields t).2 y)
    rw [(hc hP h0 t).2, (hc hP' h0' t).2, show (blowUp e (P'.fields t)).spinor = fun y =>
      spinorSMul (direction he u y) (g y) ((blowUp e (P.fields t)).spinor y) from
        congrArg BlownUp.spinor h1, hN t, hN' t]
    funext y
    simp only [Pi.smul_apply, spinorSMul_smul, smul_smul]
    rw [← mul_assoc, div_mul_cancel₀ _ hN0.ne']
  · have h1 : P'.scale * _ = P.scale * _ := congrArg BlownUp.radius (congrFun h 0)
    have h2 := (hc hP' h0' 0).1
    show P'.scale = _ * P.scale
    field_simp
    exact h1.trans (mul_comm _ _)

variable [ConnectedSpace Y] (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
include hc

/-- **The moduli space `M(a, b)`** of solutions on the cylinder, modulo gauge, is the set of orbits
of trajectories from `a` to `b` on the blow-up: a class goes to the paths to which its solutions in
temporal gauge restrict. -/
theorem bijOn_cylinderModuli {k : ℕ} (hk : 2 ≤ k) (a b : CriticalClass he u q) :
    BijOn (fun M => {γ | ∃ P ∈ M, P.time = 0 ∧ P.slice e = γ}) (cylinderModuli he u q k a b)
      {O | ∃ γ, IsTrajectory he u q a b γ ∧ O = gaugeOrbit he u γ} := by
  have hE := CylinderField.equivalence_isEquivalent (he := he) hu0
  -- the solutions in temporal gauge in the class of one of them
  have h1 {P : CylinderField Y} (h0 : P.time = 0) :
      {γ | ∃ Q ∈ {Q | P.IsEquivalent he u Q}, Q.time = 0 ∧ Q.slice e = γ} =
        gaugeOrbit he u (P.slice e) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨Q, hQ, hQ0, rfl⟩
      exact hQ.slice_mem_gaugeOrbit hu0 h0 hQ0
    · rintro _ ⟨g, hg, rfl⟩
      refine ⟨P.gauge he u (fun _ => g) 1, ⟨fun _ => g, 1, contMDiff_family_of_point hg.1,
        fun _ => hg.2, one_pos, rfl⟩, ?_, funext fun t =>
          CylinderField.slice_gauge hu0 (fun _ => hg.2) one_pos P t⟩
      simp [CylinderField.gauge, h0]
      rfl
  -- the temporal gauge of a point of the moduli space
  have h2 {M : Set (CylinderField Y)} (hM : M ∈ cylinderModuli he u q k a b) :
      ∃ P : CylinderField Y, IsCylinderMonopole he u q P ∧ P.time = 0 ∧
        M = {Q | P.IsEquivalent he u Q} ∧ IsTrajectory he u q a b (P.slice e) := by
    obtain ⟨P, hP, ⟨c, hc1, hc2⟩, ⟨c', hc1', hc2'⟩, rfl⟩ := hM
    obtain ⟨P₀, hP₀, h0, h⟩ := hP.exists_time_eq_zero hu hu0 hq
    refine ⟨P₀, hP₀, h0, (setOf_eq_setOf_iff hE).2 (hE.symm h),
      (isTrajectory_iff_isAsymptoticTo hu hu0 hq hc hk).2 ⟨hP₀.isTrajectoryOn_slice hu hu0 hq h0,
        ?_⟩⟩
    obtain ⟨g, r, hg, hg1, hr, rfl⟩ := hE.symm h
    have h3 := CylinderField.mem_gaugeGroup_slice hg hg1
    rw [show (P.gauge he u g r).slice e = fun t => (P.slice e t).gauge he u (g t) from
      funext fun t => CylinderField.slice_gauge hu0 hg1 hr P t]
    exact ⟨⟨c, hc1, hc2.gauge hu0 h3⟩, c', hc1', hc2'.gauge hu0 h3⟩
  refine ⟨fun M hM => ?_, fun M hM M' hM' h => ?_, ?_⟩
  · obtain ⟨P, -, h0, rfl, hγ⟩ := h2 hM
    exact ⟨_, hγ, h1 h0⟩
  · obtain ⟨P, hP, h0, rfl, -⟩ := h2 hM
    obtain ⟨P', hP', h0', rfl, -⟩ := h2 hM'
    refine (setOf_eq_setOf_iff hE).2 ((hP.isEquivalent_iff hu hu0 hq hP' h0 h0').2 ?_)
    rw [← h1 h0]
    exact h.superset ⟨P', hE.refl P', h0', rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨h3, h4, h5⟩ := (isTrajectory_iff_isAsymptoticTo hu hu0 hq hc hk).1 hγ
    obtain ⟨P, hP, h0, rfl⟩ := h3.exists_isCylinderMonopole hu hu0 hq
    exact ⟨_, ⟨P, hP, h4, h5, rfl⟩, h1 h0⟩

end MonopoleFloer
