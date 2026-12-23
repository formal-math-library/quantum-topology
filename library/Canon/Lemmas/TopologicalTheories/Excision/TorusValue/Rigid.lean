/-
The gauge group enlarged by the dual of a torus acts freely on the flat connections of the twisted
three-torus.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.SpinPush
import Canon.Lemmas.GaugeAnalysis.TwistedTorusHalfTurn
import Canon.Lemmas.GaugeAnalysis.TwistedUntwisted
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusGenerators

/-!
# Isomorphisms of the flat connections of the twisted three-torus

The classes dual to the torus across the third circle vanish off it, so each isomorphism of the
enlarged gauge group lifts there.  For a flat connection the rotation is constant, and its lift
commutes with the quaternions over the changes of frames along the first two circles.  So an
automorphism is the identity.  As all flat connections are isomorphic in the enlarged group, between
any two there is exactly one isomorphism, and the isomorphisms form a groupoid.

## Main results

* `FarTopology.Excision.TorusValue.exists_isTwistedIso`: all flat connections are one point.
* `FarTopology.Excision.TorusValue.actsFreely_thirdTorus`: the enlarged group acts freely.
* `FarTopology.Excision.TorusValue.isTwistedIso_div`: the isomorphisms form a groupoid.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter
open InstantonWeb InstantonWeb.FlatModel
open InstantonFloer.Admissible.TorusModel (Torus atlas metric self_mem_domain)
open GaugeAnalysis.TwistedTorus
open GaugeAnalysis.BifoldConnection
open GaugeAnalysis.Excision.TwistedTorus (turn unitJ liftsRotation_units unitJ_components)
open FarTopology.Excision.CircleModel (eq_or_neg_of_lifts)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)
open FarTopology.Excision.ParallelFrame (exists_lifts eq_of_lifts)
open Manifold.FlatTorus (proj)

noncomputable section

namespace FarTopology.Excision.TorusValue

/-- The part of the torus off the third torus and the circle. -/
def slab : Set Torus := thirdTorusᶜ \ dualCircle

/-- It is open. -/
theorem isOpen_slab : IsOpen slab :=
  (isClosed_eq (coordAngle 2).continuous continuous_const).isOpen_compl.sdiff isClosed_dualCircle

/-- It lies in the marked part. -/
theorem slab_subset : slab ⊆ univ \ (∅ ∪ dualCircle) := fun _ h => ⟨mem_univ _, fun h' =>
  h'.elim id h.2⟩

/-- **Along a loop over which a constant rotation lifts, its lift commutes with the change of
frames.** -/
theorem lift_commutes {N : Set Torus} (hN : N ⊆ univ \ (∅ ∪ dualCircle)) {τ : FrameZeroForm atlas}
    {R : End3} {g : ℍ[ℝ]} (hg : LiftsRotation g R) (hτ : ∀ i, ∀ x ∈ atlas.domain i, τ i x = R)
    (h : circleLift.IsCompatible circleLift N τ) {x y : Coord 3} (hxy : proj x = proj y)
    (P : Path x y) (hP : ∀ t, proj (P t) ∈ N) {q : ℍ[ℝ]} (hq : LiftsRotation q (twist (y - x))) :
    g * q = q * g := by
  obtain ⟨u, hu1, hu2, hu3⟩ := h
  have piece : ∀ t, ∃ p ∈ circleLift.pieces, P t ∈ p.2 := fun t =>
    exists_mem_piece fun h => (hN (hP t)).2 (Or.inr h)
  choose pc hpc hmem using piece
  have hdom : ∀ p ∈ circleLift.pieces, ∀ z ∈ p.2, z ∈ atlas.domain p.1 := fun p hp z hz =>
    ((circleLift.isOpen_piece p hp).2 z hz).1.1
  have hself : ∀ p ∈ circleLift.pieces, ∀ p' ∈ circleLift.pieces, ∀ z ∈ p.2, z ∈ p'.2 →
      circleLift.lift p p' z z = 1 ∨ circleLift.lift p p' z z = -1 := fun p hp p' hp' z hz hz' => by
    have h1 := circleLift.liftsRotation p hp p' hp' z hz z hz' rfl
    change LiftsRotation _ (twist (z - z)) at h1
    rw [sub_self, twist_zero] at h1
    exact eq_or_neg_of_lifts h1 liftsRotation_one
  let f : unitInterval → ℍ[ℝ] := fun t => u (pc t) (pc t) (P t) (P t)
  have hval : ∀ t, f t = g ∨ f t = -g := fun t => by
    have h1 := hu1 _ (hpc t) _ (hpc t) _ (hmem t) _ (hmem t) rfl (hP t)
    rw [hτ _ _ (hdom _ (hpc t) _ (hmem t))] at h1
    change LiftsRotation _ (twist (P t - P t) * R) at h1
    rw [sub_self, twist_zero, one_mul] at h1
    exact eq_or_neg_of_lifts h1 hg
  have hsame : ∀ t, ∀ p ∈ circleLift.pieces, P t ∈ p.2 → u p p (P t) (P t) = f t := by
    intro t p hp hz
    have h2 := hu2 _ (hpc t) p hp _ (hpc t) p hp _ (hmem t) _ hz _ (hmem t) _ hz rfl rfl rfl (hP t)
    rcases hself _ (hpc t) p hp _ (hmem t) hz with e | e <;> rw [e] at h2 <;> simpa using h2
  have hf : Continuous f := continuous_diagonalValue hP hN hu3 hsame
  have hone : f 1 = f 0 := isPreconnected_univ.constant_of_mapsTo
    (T := ({g, -g} : Set ℍ[ℝ])) (Set.toFinite _).isDiscrete hf.continuousOn
    (fun t _ => hval t) (mem_univ _) (mem_univ _)
  have hP01 : atlas.chart (pc 0).1 (P 0) = atlas.chart (pc 1).1 (P 1) := by
    show proj (P 0) = proj (P 1)
    rw [P.source, P.target, hxy]
  have h2 := hu2 _ (hpc 0) _ (hpc 1) _ (hpc 0) _ (hpc 1) _ (hmem 0) _ (hmem 1) _ (hmem 0) _
    (hmem 1) hP01 rfl hP01 (hP 0)
  change f 1 * _ = _ * f 0 at h2
  have hl := circleLift.liftsRotation _ (hpc 0) _ (hpc 1) _ (hmem 0) _ (hmem 1) hP01
  change LiftsRotation _ (twist (P 1 - P 0)) at hl
  rw [P.source, P.target] at hl
  rw [hone] at h2
  rcases hval 0 with e | e <;> rcases eq_or_neg_of_lifts hl hq with e' | e' <;>
    simpa [e, e', P.source, P.target] using h2

/-- A path along the axis `k` from a point to its translate. -/
def axisPath (x : Coord 3) (k : Fin 3) : Path x (x + EuclideanSpace.single k (1 : ℝ)) where
  toFun t := x + (t : ℝ) • EuclideanSpace.single k (1 : ℝ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A half is not an integer. -/
theorem half_ne (n : ℤ) : (1 / 2 : ℝ) ≠ n := fun e => by
  have h : (2 * n : ℝ) = 1 := by linarith
  have h' : 2 * n = 1 := by exact_mod_cast h
  omega

/-- A point with half-integral third coordinate and one more is over the slab. -/
theorem proj_mem_slab {x : Coord 3} (h2 : x 2 = 1 / 2) (h : x 0 = 1 / 2 ∨ x 1 = 1 / 2) :
    proj x ∈ slab := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [thirdTorus, mem_ofPred_eq, coordAngle_proj, Circle.exp_eq_one] at hx
    obtain ⟨n, hn⟩ := hx
    refine half_ne n ?_
    rw [← h2]
    have := Real.two_pi_pos.ne'
    field_simp at hn
    linarith
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := (mem_dualCircle_proj x).1 hx
    rcases h with h | h
    · exact half_ne a (h ▸ ha)
    · exact half_ne b (h ▸ hb)

/-- **An automorphism that lifts over the slab is the identity.** -/
theorem eq_one_of_isCompatible_slab {τ : FrameZeroForm atlas} (hb : bundle.IsBundleIso bundle τ)
    (hc : Carries τ (0 : FrameOneForm atlas) (0 : FrameOneForm atlas))
    (h : circleLift.IsCompatible circleLift slab τ) (i : atlas.Index) {x : Coord 3}
    (hx : x ∈ atlas.domain i) : τ i x = 1 := by
  obtain ⟨R, hR, hτ⟩ := exists_eq_const_of_carries hb hc
  obtain ⟨g, hg⟩ := exists_lifts hR
  have key : ∀ k : Fin 3, k ≠ 2 → ∀ q : ℍ[ℝ],
      LiftsRotation q (twist (EuclideanSpace.single k (1 : ℝ))) → g * q = q * g := by
    intro k hk q hq
    let z : Coord 3 := EuclideanSpace.single 2 (1 / 2 : ℝ) +
      EuclideanSpace.single (1 - k) (1 / 2 : ℝ)
    refine lift_commutes slab_subset hg hτ h (x := z)
      (Manifold.FlatTorus.proj_add_single_one _ _).symm (axisPath z k) (fun t => ?_)
      (by rwa [add_sub_cancel_left])
    refine proj_mem_slab ?_ ?_
    · fin_cases k
      · simp [axisPath, z]
      · simp [axisPath, z]
      · exact absurd rfl hk
    · fin_cases k
      · right; simp [axisPath, z]
      · left; simp [axisPath, z]
      · exact absurd rfl hk
  have e0 : twist (EuclideanSpace.single 0 (1 : ℝ)) = turn 1 0 := by
    rw [twist, diag, turn]
    congr 2
    funext k
    fin_cases k <;> simp [signs, parity]
  have e1 : twist (EuclideanSpace.single 1 (1 : ℝ)) = turn 0 1 := by
    rw [twist, diag, turn]
    congr 2
    funext k
    fin_cases k <;> simp [signs, parity]
  have h0 := key 0 (by decide) unitI (e0 ▸ liftsRotation_units.1)
  have h1 := key 1 (by decide) unitJ (e1 ▸ liftsRotation_units.2)
  have a1 := congrArg QuaternionAlgebra.imJ h0
  have a2 := congrArg QuaternionAlgebra.imK h0
  have a3 := congrArg QuaternionAlgebra.imK h1
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, unitI_re, unitI_imI, unitI_imJ, unitI_imK,
    unitJ_components] at a1 a2 a3
  have hre : g = (g.re : ℍ[ℝ]) := by
    ext
    · simp
    · simp; linarith
    · simp; linarith
    · simp; linarith
  have hn := hg.1
  rw [hre, Quaternion.norm_coe, Real.norm_eq_abs, abs_eq zero_le_one] at hn
  rw [hτ i x hx]
  rcases hn with h | h <;> rw [hre, h] at hg
  · exact eq_of_lifts (by simpa using hg) liftsRotation_one
  · exact eq_of_lifts (by simpa using hg) liftsRotation_neg_one

/-! ### Isomorphisms over the slab -/

variable {c c' c'' : MarkedConnection atlas (univ : Set Torus) dualCircle}
  {τ τ' : FrameZeroForm atlas}

/-- The rotations join the two connections and lift over the slab. -/
def IsSlabIso (c c' : MarkedConnection atlas (univ : Set Torus) dualCircle)
    (τ : FrameZeroForm atlas) : Prop :=
  c.bundle.IsBundleIso c'.bundle τ ∧ Carries τ c.form c'.form ∧
    c.spin.IsCompatible c'.spin slab τ

/-- Isomorphisms of the gauge group enlarged by the dual of the third torus lift there. -/
theorem isSlabIso_of_isTwistedIso (h : IsTwistedIso (dualClasses thirdTorus) c c' τ) :
    IsSlabIso c c' τ := by
  obtain ⟨h1, h2, s, hs, h3⟩ := h
  exact ⟨h1, h2, (h3 _ isOpen_slab slab_subset).2 fun x γ hγ => hs x γ (hγ.trans sdiff_subset)⟩

/-- So do isomorphisms of determinant one. -/
theorem isSlabIso_of_isIso (h : c.IsIso c' τ) : IsSlabIso c c' τ :=
  ⟨h.1, h.2.1, isCompatible_mono slab_subset h.2.2⟩

/-- The inverse. -/
theorem IsSlabIso.symm (h : IsSlabIso c c' τ) : IsSlabIso c' c fun i x => star (τ i x) :=
  ⟨isBundleIso_star h.1, carries_symm h.1.1 h.1.2.1 h.2.1, isCompatible_symm h.1 h.2.2⟩

/-- The composite. -/
theorem IsSlabIso.trans (h : IsSlabIso c c' τ) (h' : IsSlabIso c' c'' τ') :
    IsSlabIso c c'' fun i x => τ' i x * τ i x :=
  ⟨isBundleIso_trans h.1 h'.1, carries_trans h.1.1 h'.1.1 h.2.1 h'.2.1,
    isCompatible_trans h'.1 slab_subset h.2.2 h'.2.2⟩

/-- Every flat connection is joined to the first one over the slab. -/
theorem exists_isSlabIso
    (hc : c.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c.spin) :
    ∃ τ, IsSlabIso c circleConnection τ := by
  rcases FurtherProofs.InstantonKnot.TorusClasses.isIso_circleConnection_or hc with
    ⟨τ, h⟩ | ⟨τ, h⟩
  · exact ⟨τ, isSlabIso_of_isIso h⟩
  · exact ⟨_, (isSlabIso_of_isIso h).trans (isSlabIso_of_isTwistedIso isTwistedIso_flipped).symm⟩

/-- **A flat connection has no automorphism over the slab but the identity.** -/
theorem eq_one_of_isSlabIso
    (hc : c.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c.spin)
    (h : IsSlabIso c c τ) (i : atlas.Index) {x : Coord 3} (hx : x ∈ atlas.domain i) :
    τ i x = 1 := by
  obtain ⟨ρ, hρ⟩ := exists_isSlabIso hc
  obtain ⟨h1, h2, h3⟩ := (hρ.symm.trans h).trans hρ
  have e := eq_one_of_isCompatible_slab h1 h2 h3 i hx
  have hr := (hρ.1.2.1 i x hx).1
  have e' := congrArg (fun a => star (ρ i x) * a * ρ i x) e
  simp only [mul_assoc, hr, mul_one] at e'
  simpa only [← mul_assoc, hr, one_mul] using e'

/-- **The gauge group enlarged by the dual of the third torus acts freely** on the flat connections
of the twisted three-torus. -/
theorem actsFreely_thirdTorus :
    ActsFreely (dualClasses thirdTorus) metric ([] : Perturbation atlas univ dualCircle) :=
  fun _ _ hc h i _ hx => eq_one_of_isSlabIso hc (isSlabIso_of_isTwistedIso h) i hx

/-! ### The groupoid of isomorphisms -/

/-- The inverse of an isomorphism of an enlarged gauge group is one. -/
theorem isTwistedIso_symm {φ : AddSubgroup (signClasses Torus)} (h : IsTwistedIso φ c c' τ) :
    IsTwistedIso φ c' c fun i x => star (τ i x) := by
  obtain ⟨h1, h2, s, hs, h3⟩ := h
  refine ⟨isBundleIso_star h1, carries_symm h1.1 h1.2.1 h2, s, hs, fun N hNo hN => ?_⟩
  rw [← h3 N hNo hN]
  refine ⟨fun h => ?_, isCompatible_symm h1⟩
  simpa only [star_star] using isCompatible_symm (isBundleIso_star h1) h

/-- An isomorphism of determinant one after one of an enlarged gauge group. -/
theorem isTwistedIso_trans_isIso {φ : AddSubgroup (signClasses Torus)} (h : IsTwistedIso φ c c' τ)
    (h' : c'.IsIso c'' τ') : IsTwistedIso φ c c'' fun i x => τ' i x * τ i x := by
  obtain ⟨h1, h2, s, hs, h3⟩ := h
  refine ⟨isBundleIso_trans h1 h'.1, carries_trans h1.1 h'.1.1 h2 h'.2.1, s, hs,
    fun N hNo hN => ?_⟩
  rw [← h3 N hNo hN]
  refine ⟨fun h => ?_, fun h => isCompatible_trans h'.1 hN h (isCompatible_mono hN h'.2.2)⟩
  refine GaugeAnalysis.isCompatible_congr (isCompatible_trans (isBundleIso_star h'.1) hN h
    (isCompatible_symm h'.1 (isCompatible_mono hN h'.2.2))) fun i x hx => ?_
  rw [← mul_assoc, (h'.1.2.1 i x hx).1, one_mul]

/-- **All flat connections are one point** for the gauge group enlarged by the dual of the third
torus. -/
theorem exists_isTwistedIso
    (hc : c.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c.spin)
    (hc' : c'.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c'.spin) :
    ∃ τ, IsTwistedIso (dualClasses thirdTorus) c c' τ := by
  have key : ∀ {d d' : MarkedConnection atlas (univ : Set Torus) dualCircle},
      (∃ τ, c.IsIso d τ) → (∃ τ, c'.IsIso d' τ) →
      (∃ τ, IsTwistedIso (dualClasses thirdTorus) d d' τ) →
        ∃ τ, IsTwistedIso (dualClasses thirdTorus) c c' τ := by
    rintro d d' ⟨ρ, hρ⟩ ⟨ρ', hρ'⟩ ⟨τ, hτ⟩
    exact ⟨_, isTwistedIso_symm (isTwistedIso_trans_isIso
      (isTwistedIso_symm (isTwistedIso_trans_isIso hτ (isIso_symm hρ'))) (isIso_symm hρ))⟩
  have hself : ∀ d : MarkedConnection atlas (univ : Set Torus) dualCircle,
      IsTwistedIso (dualClasses thirdTorus) d d fun _ _ => 1 := fun d =>
    GaugeAnalysis.isTwistedIso_of_isIso _ (isIso_refl d)
  rcases FurtherProofs.InstantonKnot.TorusClasses.isIso_circleConnection_or hc with h | h <;>
    rcases FurtherProofs.InstantonKnot.TorusClasses.isIso_circleConnection_or hc' with h' | h'
  · exact key h h' ⟨_, hself _⟩
  · exact key h h' ⟨_, isTwistedIso_flipped⟩
  · exact key h h' ⟨_, isTwistedIso_symm isTwistedIso_flipped⟩
  · exact key h h' ⟨_, hself _⟩

/-- An isomorphism uses the rotations on the chart domains only. -/
theorem isTwistedIso_congr {φ : AddSubgroup (signClasses Torus)} (h : IsTwistedIso φ c c' τ)
    (he : ∀ i, ∀ x ∈ atlas.domain i, τ i x = τ' i x) : IsTwistedIso φ c c' τ' := by
  obtain ⟨h1, h2, s, hs, h3⟩ := h
  refine ⟨⟨fun i => (h1.1 i).congr fun x hx => (he i x hx).symm, fun i x hx => ?_,
    fun i j x y hx hy e => ?_⟩, fun i x hx μ => ?_, s, hs, fun N hNo hN => ?_⟩
  · exact he i x hx ▸ h1.2.1 i x hx
  · rw [← he i x hx.1, ← he j y hy.1]
    exact h1.2.2 i j x y hx hy e
  · have e : τ' i =ᶠ[𝓝 x] τ i := by
      filter_upwards [(atlas.isOpen_domain i).mem_nhds hx] with y hy
      exact (he i y hy).symm
    have h := h2 i x hx μ
    rw [he i x hx] at h
    rw [h, pderiv, pderiv, e.fderiv_eq]
  · rw [← h3 N hNo hN]
    exact ⟨fun h => GaugeAnalysis.isCompatible_congr h fun i x hx => (he i x hx).symm,
      fun h => GaugeAnalysis.isCompatible_congr h he⟩

/-- **The isomorphisms of the flat connections form a groupoid**: between two of them there is one
only. -/
theorem isTwistedIso_div
    (hc' : c'.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c'.spin)
    (hc'' : c''.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c''.spin)
    (h : IsTwistedIso (dualClasses thirdTorus) c c' τ)
    (h' : IsTwistedIso (dualClasses thirdTorus) c c'' τ') :
    IsTwistedIso (dualClasses thirdTorus) c' c'' fun i x => τ' i x * star (τ i x) := by
  obtain ⟨σ, hσ⟩ := exists_isTwistedIso hc' hc''
  refine isTwistedIso_congr hσ fun i x hx => ?_
  have h1 := eq_one_of_isSlabIso hc' (((isSlabIso_of_isTwistedIso h).symm.trans
    (isSlabIso_of_isTwistedIso h')).trans (isSlabIso_of_isTwistedIso hσ).symm) i hx
  have e := congrArg (fun a => σ i x * a) h1
  simpa only [← mul_assoc, mul_star_of_isRotation (hσ.1.2.1 i x hx), one_mul, mul_one,
    eq_comm] using e

end FarTopology.Excision.TorusValue

end
