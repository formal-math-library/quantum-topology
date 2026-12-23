/-
Limits of trajectories of monopole Floer theory near a rigid trajectory that passes a point.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelledLimits
import Canon.Lemmas.MonopoleFloer.Lines.OneMonopole
import Canon.Lemmas.MonopoleFloer.Lines.TrajectoryLabels
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvatureMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.PassageLine
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLabels

/-!
# Limits of trajectories that pass a point

A rigid trajectory for an exact one-form leads from the label `(x, k + 1)` to the label `(x, k)` and
passes a point at the time zero.  We compare the trajectories of near regular data with it: a
property of all limits in the region of the rigid trajectory holds for late data, the chains of
trajectories in this region do not break, and the rigid trajectory is the only one there for which
two means of the curvature have the same values.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.HasPathLimit`: limits up to gauge transformations.
* `FurtherProofs.MonopoleKnot.SliceDatum.PassageLine.FollowsLimits`: what holds for the limits of
  trajectories holds for late trajectories.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.PassageLine.isOnlyIn`
* `FurtherProofs.MonopoleKnot.SliceDatum.PassageLine.followsLimits`
* `FurtherProofs.MonopoleKnot.SliceDatum.PassageLine.eventually_two_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer Relation Set SeibergWitten
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The smooth paths `z n` tend to the path `v`, up to the gauge transformations `g n`. -/
structure HasPathLimit (D : SliceDatum) (z : ℕ → ℝ → MonopoleFloer.Field D.Slice)
    (g : ℕ → D.Slice → ℂ) (v : ℝ → MonopoleFloer.Field D.Slice) : Prop where
  isSmoothFamily (n : ℕ) : IsSmoothFamily (z n)
  mem_gaugeGroup (n : ℕ) : g n ∈ gaugeGroup D.Slice
  isSmoothFamily_limit : IsSmoothFamily v
  tendsToPath : TendsToPath D.frame univ
    (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z n t)) v

section HasPathLimit

variable {D : SliceDatum} {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} {g : ℕ → D.Slice → ℂ}
  {v : ℝ → MonopoleFloer.Field D.Slice} (h : D.HasPathLimit z g v)
include h

/-- Subsequences have the same limit. -/
theorem HasPathLimit.comp {θ : ℕ → ℕ} (hθ : StrictMono θ) :
    D.HasPathLimit (fun n => z (θ n)) (fun n => g (θ n)) v :=
  ⟨fun _ => h.1 _, fun _ => h.2 _, h.3, h.4.comp hθ.tendsto_atTop⟩

/-- The means of the curvature converge. -/
theorem HasPathLimit.tendsto_curvatureMeans {ι : Type*} (ρ : ι → Weight)
    {η : ι → D.Slice → Fin 3 → ℝ} {i : ι} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) :
    Tendsto (fun n => D.curvatureMeans ρ η (z n) i) atTop (𝓝 (D.curvatureMeans ρ η v i)) :=
  isPathCondition_curvatureMeans hη z v g (fun n => ⟨h.1 n, h.2 n⟩) h.3 h.4

end HasPathLimit

namespace PassageLine

variable {D : SliceDatum} {J : Type*} {A : J → ℝ}
  {lab : GradedLabel (fun l : J × ℕ => A l.1 + l.2) → Set (MonopoleFloer.Field D.Slice)} {E : ℝ}
  {p : D.Slice} {ψ : ℍ[ℝ]} {x : J} {k : ℕ} {ξ : D.Slice → Fin 3 → ℝ}
  (S : D.PassageLine lab E p ψ ξ x k)

/-- The properties of the limits of trajectories hold for late trajectories `Q n`, if these limits
are in the region of the rigid trajectory. -/
def FollowsLimits (Q : ℕ → (ℝ → MonopoleFloer.Field D.Slice) → Prop) : Prop :=
  ∀ Θ Φ : ℕ → (ℝ → MonopoleFloer.Field D.Slice) → Prop,
    (∀ ⦃χ z γ v⦄, StrictMono χ → D.HasPathLimit z γ v → (∀ n, Θ (χ n) (z n)) →
      (∃ c, ‖c‖ ≤ S.outer ∧ D.component ψ (v 0) (S.point c) = 0) ∨
        S.level ≤ D.curvatureMeans S.weight S.test v 2) →
    (∀ ⦃χ z γ l m v⦄, StrictMono χ → D.HasPathLimit z γ v →
      (∀ n, Θ (χ n) (z n) ∧ Q (χ n) (z n)) →
      D.IsLabelledFlow lab (exactPerturbation D.isLocalFrameOn ξ) E l m v → l.label = (x, k + 1) →
        m.label = (x, k) → l.degree = m.degree + 2 → ∃ n, Φ (χ n) (z n)) →
    ∀ᶠ n in atTop, ∀ z, Q n z → Θ n z → Φ n z

variable {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ} {b : ℝ → ℝ} {a η : ℝ}
  (h : D.IsClusterLabelling lab w κ b a η E) {t : ℝ} (ht : t ∈ Icc 0 1)
  (hξ : w t = exactForm D.isLocalFrameOn ξ) {c : D.Slice → Fin 3 → ℝ}
  (hc : D.perturbation = fun _ => (c, 0)) (hk : A x + (k + 1) ≤ a)
  {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  (hq : D.TendsToForm q (w t))
include S h ht hξ hc hk hq

omit S hc hk in
/-- The classes with the label of a single monopole are represented by monopoles near it. -/
private theorem exists_forall_isRepresentedBy {m : GradedLabel fun l : J × ℕ => A l.1 + l.2}
    {x : MonopoleFloer.Field D.Slice} (hx : D.IsOnlyPair lab m ξ x)
    (hn : (D.perturb (h.isTame t)).IsNondegenerate x) (ha : A m.label.1 + m.label.2 ≤ a) {K : ℤ}
    (hK : (D.perturb (h.isTame t)).HasDegree x K) : ∃ x' : ℕ → MonopoleFloer.Field D.Slice,
      Tendsto (fun i => fieldNorm D.frame 0 (x' i - x)) atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
        ∀ X : D.LabelledDatum lab a, X.perturbation = q i → ∀ c, X.label c = m.label →
          c.IsRepresentedBy (x' i) ∧ X.degree c = K - m.degree := by
  have hu0 := D.field_ne_zero
  have hexact : exactPerturbation D.isLocalFrameOn ξ = fun _ => (w t, 0) := hξ ▸ rfl
  obtain ⟨x', hx', h1⟩ := h.exists_tendsto ht hq hn hx.mem fun y hy l hl hlm => by
    obtain ⟨g, hg, rfl⟩ := hx.exists_eq (hexact ▸ hy) hl hlm
    exact ⟨_, inv_mem_gaugeGroup hg, gaugeField_inv_gaugeField hu0 hg _⟩
  refine ⟨x', hx', h1.mono fun i ⟨h1, h2, h3, h4⟩ X hX c hc => ?_⟩
  obtain ⟨y, hy, m', hm'⟩ := X.hasClusters.exists_mem (c := c) (by rwa [hc])
  obtain ⟨j, hj⟩ :=
    exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hy.isMonopole.smooth)
  obtain ⟨h5, -⟩ := X.hasClusters.eq_of_mem hy hj hm'
  obtain ⟨g, hg, rfl⟩ := h4 y (hX ▸ hy.isMonopole.toIsStationary) m' hm' (h5.symm.trans hc)
  have h6 := hy.gaugeField (inv_mem_gaugeGroup hg)
  erw [gaugeField_inv_gaugeField hu0 hg] at h6
  refine ⟨h6, (X.hasClusters.eq_of_mem h6 ?_ h1).2⟩
  rw [← hX] at h3
  exact h3 X.isTame K hK

/-- **The classes with the labels of the ends** are near the ends of the rigid trajectory. -/
theorem eventually_isNearPair {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, ∀ X : D.LabelledDatum lab a,
    X.perturbation = q n → ∀ g g', X.label g = (x, k + 1) → X.label g' = (x, k) →
      X.degree g = X.degree g' ∧ (∀ c, (X.label c = (x, k + 1) → c = g) ∧
        (X.label c = (x, k) → c = g')) ∧
      (∃ y, g.IsRepresentedBy y ∧ IsNearPair D.isLocalFrameOn D.field 0 r y S.left) ∧
        ∃ y, g'.IsRepresentedBy y ∧ IsNearPair D.isLocalFrameOn D.field 0 r y S.right := by
  have hR := S.isRigidLine
  have hN {u u' : D.Slice → Fin 3 → ℝ} (hu : u = u')
      (h1 : IsTame D.isLocalFrameOn D.field fun _ => (u, 0))
      (h2 : IsTame D.isLocalFrameOn D.field fun _ => (u', 0)) {y}
      (h3 : (D.perturb h1).IsNondegenerate y) : (D.perturb h2).IsNondegenerate y := by
    subst hu
    exact h3
  have hls := hR.isNondegenerate_left.1.smooth
  have hrs := hR.isNondegenerate_right.1.smooth
  obtain ⟨K, hK⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hls)
  obtain ⟨K', hK'⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hrs)
  have hKK : K - K' = 2 := (HasDegree.sub_eq_flow hK hK' hls hrs).trans
    ((flow_eq_of_const hc (hR.isTame 0) hls hrs).symm.trans hR.flow_eq)
  obtain ⟨x', hx', h1⟩ := exists_forall_isRepresentedBy h ht hξ hq S.isOnlyPair_left
    (hN hξ.symm _ _ hR.isNondegenerate_left) (by push_cast; exact hk)
    ((hasDegree_iff_of_const hc (h.isTame t) hls).2 hK)
  obtain ⟨y', hy', h2⟩ := exists_forall_isRepresentedBy h ht hξ hq S.isOnlyPair_right
    (hN hξ.symm _ _ hR.isNondegenerate_right) (by dsimp only; linarith)
    ((hasDegree_iff_of_const hc (h.isTame t) hrs).2 hK')
  filter_upwards [h1, h2, hx'.eventually_le_const hr, hy'.eventually_le_const hr]
    with n h1 h2 h3 h4 X hX g g' hg hg'
  obtain ⟨h5, h6⟩ := h1 X hX g hg
  obtain ⟨h7, h8⟩ := h2 X hX g' hg'
  have h9 {y y' : MonopoleFloer.Field D.Slice} (h9 : fieldNorm D.frame 0 (y - y') ≤ r) :
      IsNearPair D.isLocalFrameOn D.field 0 r y y' :=
    ⟨_, const_mem_gaugeGroup norm_one, by simpa [gaugeField_one] using h9⟩
  exact ⟨by rw [h6, h8]; linarith, fun c => ⟨fun hc => (h1 X hX c hc).1.eq h5,
    fun hc => (h2 X hX c hc).1.eq h7⟩, ⟨_, h5, h9 h3⟩, _, h7, h9 h4⟩

omit hc hk in
/-- Trajectories of near data with limits in the region of the rigid one change their labels in the
same way. -/
private theorem exists_hasPathLimit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {l m : ℕ → GradedLabel fun l : J × ℕ => A l.1 + l.2} {z : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (hz : ∀ n, D.IsLabelledFlow lab (q (φ n)) E (l n) (m n) (z n))
    (hlm : ∀ n, (l n).degree ≤ (m n).degree + 2)
    (hS : ∀ {χ : ℕ → ℕ} {γ v}, StrictMono χ → D.HasPathLimit (fun n => z (χ n)) γ v →
      (∃ c, ‖c‖ ≤ S.outer ∧ D.component ψ (v 0) (S.point c) = 0) ∨
        S.level ≤ D.curvatureMeans S.weight S.test v 2) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ γ l' m' v, D.HasPathLimit (fun n => z (χ n)) γ v ∧
      D.IsLabelledFlow lab (exactPerturbation D.isLocalFrameOn ξ) E l' m' v ∧
      ∀ n, l'.degree = m'.degree + 2 ∧ l'.label = (l (χ n)).label ∧ m'.label = (m (χ n)).label ∧
        (l (χ n)).label = ((m (χ n)).label.1, (m (χ n)).label.2 + 1) ∧
          (l (χ n)).degree = (m (χ n)).degree + 2 := by
  obtain ⟨χ, hχ, γ, l', m', v, hγ, hv, hzv, hlm'⟩ := h.exists_isLabelledFlow ht hq hφ hz
  rw [hξ] at hv
  have hzv' : D.HasPathLimit (fun n => z (χ n)) γ v :=
    ⟨fun n => (hz _).isFlowOn.1, hγ, hv.isFlowOn.1, hzv⟩
  refine ⟨χ, hχ, γ, l', m', v, hzv', hv, fun n => ?_⟩
  have hd {l m : GradedLabel fun l : J × ℕ => A l.1 + l.2} (h : l ≤ m) :
      l.degree ≤ m.degree ∧ (l.degree = m.degree → l = m) := by
    obtain rfl | h := h
    exacts [⟨le_rfl, fun _ => rfl⟩, ⟨h.2.le, fun h' => (h.2.ne h').elim⟩]
  obtain ⟨d, h1, h2⟩ := hlm' n
  have h3 := hlm (χ n)
  obtain ⟨h4, h4'⟩ := hd h1
  obtain ⟨h5, h5'⟩ := hd h2
  dsimp only at h4 h4' h5 h5'
  obtain ⟨h6, h7⟩ := S.label_eq hv (by linarith) (hS hχ hzv')
  have h8 := h4' (by linarith)
  have h9 := h5' (by linarith)
  rw [← h9, h8] at h6
  exact ⟨h7, by rw [h8], by rw [← h9], h6, by linarith⟩

variable (hκ : 0 < κ) (hη : 2 * η ≤ 1) (hE : 5 * ((a + 4) / κ) + 2 ≤ E)
include hκ hη hE

omit hq in
/-- **The rigid trajectory** is the only one in its region. -/
theorem isOnlyIn {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : TameFamily D.isLocalFrameOn D.field H) :
    S.isRigidLine.IsOnlyIn Q fun z => S.level - D.curvatureMeans S.weight S.test z 2 := by
  have hR := S.isRigidLine
  have he := D.isLocalFrameOn
  have hx := S.isOnlyPair_left.mem
  have hy := S.isOnlyPair_right.mem
  have hw : IsTame D.isLocalFrameOn D.field fun _ => (w t, 0) := h.isTame t
  have hF (y : MonopoleFloer.Field D.Slice) :
      (D.perturb (hR.isTame 0)).functional y = (D.perturb hw).functional y := by
    have hF {u u' : D.Slice → Fin 3 → ℝ} (hu : u = u') (h1 : IsTame he D.field fun _ => (u, 0))
        (h2 : IsTame he D.field fun _ => (u', 0)) :
        (D.perturb h1).functional y = (D.perturb h2).functional y := by
      subst hu
      rfl
    exact hF hξ.symm _ _
  -- the fall of the functional
  have hdrop : 8 * hR.drop S.left S.right < E := by
    have hxs : IsStationary he D.field (fun _ => (w t, 0)) S.left := by
      rw [hξ]
      exact hR.isNondegenerate_left.1.toIsStationary
    have hys : IsStationary he D.field (fun _ => (w t, 0)) S.right := by
      rw [hξ]
      exact hR.isNondegenerate_right.1.toIsStationary
    obtain ⟨i, hi⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hxs.smooth)
    obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hys.smooth)
    have h1 := h.abs_level_sub_le ht hxs (zeroPart_mem_symmOps hxs.smooth) (by simp) hi hx
    have h2 := h.abs_level_sub_le ht hys (zeroPart_mem_symmOps hys.smooth) (by simp) hj hy
    have h3 := h.neg_one_le ht hys (zeroPart_mem_symmOps hys.smooth) (by simp) hj
    have h4 : i - j = 2 := (HasDegree.sub_eq_flow hi hj hxs.smooth hys.smooth).trans
      ((flow_eq_of_const hc (hR.isTame 0) hxs.smooth hys.smooth).symm.trans hR.flow_eq)
    have h5 : hR.drop S.left S.right =
        (D.perturb hw).functional S.left - (D.perturb hw).functional S.right :=
      congrArg₂ (· - ·) (hF S.left) (hF S.right)
    have h6 : κ * (8 * hR.drop S.left S.right) ≤ 16 := by
      have h6 : (i : ℝ) - j = 2 := by exact_mod_cast h4
      have h7 : 0 < κ * Real.pi ^ 2 := by positivity
      rw [h5]
      simp only [value] at h1 h2
      push_cast at h1 h2
      nlinarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
    have h7 : 17 ≤ κ * (5 * ((a + 4) / κ)) := by
      rw [mul_left_comm, mul_div_cancel₀ _ hκ.ne']
      push_cast at h1 h2
      linarith [(abs_le.1 h2).2]
    refine lt_of_mul_lt_mul_left ?_ hκ.le
    nlinarith [mul_le_mul_of_nonneg_left hE hκ.le]
  rintro v hv hm hB hd ⟨ε, θ, x', y', z', hz, g, hg, hzv⟩
  have hK := h.keepsLabels ht (fun _ => 1) 0
  rw [hξ] at hK
  have hfun (y y' : MonopoleFloer.Field D.Slice) : hR.drop y y' =
      (D.perturb (hR.isTame 0)).functional y - (D.perturb (hR.isTame 0)).functional y' := rfl
  have h0 : 4 * (hR.drop S.left S.right - hR.drop (v (- -(1 / 2))) (v (-(1 / 2)))) < E := by
    have h0 := hd (1 / 2) (by norm_num)
    rw [hfun (v _) (v _)] at h0 ⊢
    rw [neg_neg]
    linarith
  obtain ⟨f, hf, ⟨l', hl', h1⟩, h2⟩ := hR.exists_gaugeField_mem (lab := lab) (E := E)
    (l := ⟨(x, k + 1), S.degree + 2⟩) (m := ⟨(x, k), S.degree⟩)
    (fun g hg m x hx hx' k l => h.gaugeField_mem hg hx hx') hz h.isLabelling hg hv hzv h0
    (fun _ _ => hK) hx hy
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction he D.field hu hu0
  have hfv : IsFlowOn he D.field (fun _ => exactPerturbation he ξ) univ
      fun t => gaugeField he D.field f (v t) :=
    hv.gaugeField hu hu0 hf fun _ _ x hx => apply_gaugeField_of_isTame (hR.isTame 0) hu0 hn hf hx
  have hfE (a b : ℝ) (hab : a ≤ b) : ∫ t in a..b, fieldNorm D.frame 0
      (timeDeriv 1 (fun t => gaugeField he D.field f (v t)) t) ^ 2 ≤ E := by
    simp only [timeDeriv_gaugeField he _ hv.1, fieldNorm_zero_turnField hu0 hf]
    have h3 := hd (max |a| |b|) (by linarith [abs_nonneg a, le_max_left |a| |b|])
    have h4 := integral_fieldNorm_sq_le (D := D.perturb (hR.isTame 0)) hab
      (hv.mono fun _ _ => trivial)
    have h5 := functional_le_of_isFlowOn (D := D.perturb (hR.isTame 0)) (a := -max |a| |b|) (b := a)
      (by linarith [neg_le_abs a, le_max_left |a| |b|]) (hv.mono fun _ _ => trivial)
    have h6 := functional_le_of_isFlowOn (D := D.perturb (hR.isTame 0)) (a := b) (b := max |a| |b|)
      ((le_abs_self b).trans (le_max_right |a| |b|)) (hv.mono fun _ _ => trivial)
    have h7 := functional_le_of_isFlowOn (D := D.perturb (hR.isTame 0)) hab
      (hv.mono fun _ _ => trivial)
    rw [hfun (v _) (v _)] at h3
    linarith
  obtain ⟨m', hm', h3⟩ := hK.exists_le (isBlend_const (exactPerturbation he ξ) le_rfl) hfv hfE h1
  have hT (j : Fin 3) : D.curvatureMeans S.weight S.test
      (fun t => gaugeField he D.field f (v t)) j = D.curvatureMeans S.weight S.test v j :=
    curvatureMean_gaugeField hu hu0 hf _ _ hv.1
  have h4 := h2 m' h3
  have hd {l m : GradedLabel fun l : J × ℕ => A l.1 + l.2} (h : l ≤ m) :
      l.degree ≤ m.degree ∧ (l.degree = m.degree → l = m) := by
    obtain rfl | h := h
    exacts [⟨le_rfl, fun _ => rfl⟩, ⟨h.2.le, fun h' => (h.2.ne h').elim⟩]
  have hfl : D.IsLabelledFlow lab (exactPerturbation he ξ) E l' m'
      fun t => gaugeField he D.field f (v t) := ⟨hfv, hfE, h1, h3⟩
  have h5 : S.level ≤ D.curvatureMeans S.weight S.test
      (fun t => gaugeField he D.field f (v t)) 2 := by
    rw [hT]
    exact sub_nonpos.1 hB
  obtain ⟨h6, h6'⟩ := hd hl'
  obtain ⟨h7, h7'⟩ := hd h4
  dsimp only at h6 h6' h7 h7'
  obtain ⟨-, h8⟩ := S.label_eq hfl (by linarith) (.inr h5)
  obtain ⟨g', hg', h9⟩ := (S.exists_eq hfl (by rw [h6' (by linarith)])
    (by rw [← h7' (by linarith)]) h8 h5).2 ((hT 0).trans (hm 0)) ((hT 1).trans (hm 1))
  refine ⟨_, mul_mem_gaugeGroup hf hg', fun t => ?_⟩
  rw [← h9 t, gaugeField_gaugeField hu0 hg' hf]

variable {φ : ℕ → ℕ} (hφ : StrictMono φ) {X : ℕ → D.LabelledDatum lab a}
  (hX : ∀ n, (X n).perturbation = q (φ n)) {g g' : ∀ n, (X n).toChange.datum.CriticalClass}
  (hg : ∀ n, (X n).label (g n) = (x, k + 1)) (hg' : ∀ n, (X n).label (g' n) = (x, k))
include hφ hX hg hg'

/-- **Properties of limits** in the region of the rigid trajectory hold for late trajectories. -/
theorem followsLimits :
    S.FollowsLimits fun n => (X n).toChange.datum.IsTrajectoryOfIndex (g n) (g' n) 2 := by
  intro Θ Φ hΘ hΦ
  by_contra hcon
  obtain ⟨χ, hχ, hn⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually
    (hφ.tendsto_atTop.eventually ((h.eventually_exists_labels hc hκ hη hE ht hq).and
      (S.eventually_isNearPair h ht hξ hc hk hq one_pos))))
  choose hn hl hd using hn
  push Not at hn
  choose z hz hΘz hΦz using hn
  have h1 (n : ℕ) := (hl n (X (χ n)) (hX _)).1 (hz n) (by rw [hg]; push_cast; exact hk)
  choose l m hlm hml hl1 hm1 hdeg1 using h1
  obtain ⟨χ', hχ', γ, l', m', v, hzv, hv, h2⟩ := S.exists_hasPathLimit h ht hξ hq
    (hφ.comp hχ).tendsto_atTop hlm
    (fun n => by linarith [hdeg1 n, (hd n (X (χ n)) (hX _) _ _ (hg _) (hg' _)).1])
    fun hχ' hzv => hΘ (hχ.comp hχ') hzv fun n => hΘz _
  obtain ⟨n, hn⟩ := hΦ (hχ.comp hχ') hzv (fun n => ⟨hΘz _, hz _⟩) hv
    ((h2 0).2.1.trans ((hl1 _).trans (hg _))) ((h2 0).2.2.1.trans ((hm1 _).trans (hg' _)))
    (h2 0).1
  exact hΦz _ hn

/-- **There are no breaks** in the region of the rigid trajectory. -/
theorem eventually_two_le : ∀ᶠ n in atTop, ∀ {c c' i j z},
    ReflTransGen (X n).toChange.datum.IsLower (g n, 2) (c, i + j) →
    ReflTransGen (X n).toChange.datum.IsLower (c', j) (g' n, 0) →
      (X n).toChange.datum.IsTrajectoryOfIndex c c' i z →
        S.level ≤ D.curvatureMeans S.weight S.test z 2 → 2 ≤ i := by
  by_contra hcon
  obtain ⟨χ, hχ, hn⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually
    (hφ.tendsto_atTop.eventually ((h.eventually_exists_labels hc hκ hη hE ht hq).and
      (S.eventually_isNearPair h ht hξ hc hk hq one_pos))))
  choose hn hl hd using hn
  push Not at hn
  choose c c' i j z hc hc' hz hTz hi using hn
  have hd (n : ℕ) := hd n (X (χ n)) (hX _) _ _ (hg _) (hg' _)
  have hga (n : ℕ) : A ((X n).label (g n)).1 + ((X n).label (g n)).2 ≤ a := by
    rw [hg]
    push_cast
    exact hk
  have h1 (n : ℕ) := (hl n (X (χ n)) (hX _)).2 (hc n) (hga _)
  have h2 (n : ℕ) : A ((X (χ n)).label (c n)).1 + ((X (χ n)).label (c n)).2 ≤ a := by
    obtain h | h := h1 n
    exacts [h.1 ▸ hga _, h.1.le.trans (hga _)]
  have h3 (n : ℕ) := (hl n (X (χ n)) (hX _)).1 (hz n) (h2 n)
  choose l m hlm hml hl1 hm1 hdeg1 using h3
  have h4 (n : ℕ) := (hl n (X (χ n)) (hX _)).2 (hc' n) (by
    rw [← hm1 n]
    obtain h | h := hml n
    · rw [h, hl1 n]
      exact h2 n
    · exact h.1.le.trans (by rw [hl1 n]; exact h2 n))
  have h5 (n : ℕ) : (l n).degree ≤ (m n).degree + 2 := by
    obtain h5 | h5 := h1 n <;> obtain h6 | h6 := h4 n <;> linarith [h5.2, h6.2, hdeg1 n, (hd n).1]
  obtain ⟨χ', hχ', γ, l', m', v, hzv, hv, h6⟩ := S.exists_hasPathLimit h ht hξ hq
    (hφ.comp hχ).tendsto_atTop hlm h5 fun _ hzv => .inr (ge_of_tendsto'
      (hzv.tendsto_curvatureMeans S.weight (S.contMDiff_test 2)) fun n => hTz _)
  obtain ⟨-, -, -, -, h7⟩ := h6 0
  have h8 := hdeg1 (χ' 0)
  have h9 := hd (χ' 0)
  refine (hi (χ' 0)).not_ge ?_
  obtain ⟨h10, h11⟩ | h10 := h1 (χ' 0)
  · obtain ⟨h12, h13⟩ | h12 := h4 (χ' 0)
    · have h14 : c (χ' 0) = g _ := (h9.2.1 _).1 (h10.trans (hg _))
      have h15 : c' (χ' 0) = g' _ := (h9.2.1 _).2 (h12.symm.trans (hg' _))
      rw [h14, h15] at h8
      linarith [h9.1]
    · linarith [h12.2]
  · obtain h12 | h12 := h4 (χ' 0) <;> linarith [h10.2, h12.2]

end PassageLine

end FurtherProofs.MonopoleKnot.SliceDatum
