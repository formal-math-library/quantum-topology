/-
Forms on the motions of the tuples of a disc, at the edges of the disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeVelocity

/-!
# Forms at the edges of a disc

Near an edge of a disc in a symmetric product of a surface the points of its tuples are different,
and on the edge each of them is on a circle.  We move one of them in a collar of its circle, and no
other point.  So a form on the motions of the tuples gives a form on the velocities of this point,
and it is zero on the velocities along the circle, if the form is zero on the real vectors at the
edges.

## Main definition

* `SeibergWitten.HeegaardPlug.collarMotion`: the motion of the tuple.

## Main results

* `SeibergWitten.HeegaardPlug.contDiffOn_collarMotion`: the motions along a disc are smooth.
* `SeibergWitten.HeegaardPlug.collarMotion_mem_realVectors`: on the edge they are real.
* `SeibergWitten.HeegaardPlug.exists_edgeForm`: the forms.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Metric
open Set SymmetricProductSpace Topology
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

open Classical in
/-- The motion of the tuple `s`, in the coordinates `Ψ`, when its point `P z` moves in a collar, and
no other point. -/
def collarMotion (Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ) (P : ℂ → S) (q : ℝ × ℝ)
    (s : SymmetricProductSpace S g) (z : ℂ) : ℂ →L[ℝ] (Fin g → ℂ) :=
  fderiv ℝ (fun w => Ψ (q, map (Function.update id (P z) (P w)) s)) z

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Tα Tβ : Set (SymmetricProductSpace S g)} {x y : SymmetricProductSpace S g}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p} {w δ : ℝ}
  {P : ℂ → S}

open Classical in
/-- Moving a point in a collar is moving it in a chart. -/
theorem IsCollar.hasFDerivAt_map {C : Set S} (hP : IsCollar C w δ P)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : ℂ} {r : ℝ}
    (hc : closedBall c r ⊆ φ.target) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqr : stripForm u q ∈ onePoint φ c r g) {z : ℂ} (hz : |z.im| < δ)
    (hzq : P z = φ.symm (c + coordinate φ c r (stripForm u q))) :
    ContinuousAt (fun w => map (Function.update id (P z) (P w)) (stripForm u q)) z ∧
      HasFDerivAt (fun w => Ψ (q, map (Function.update id (P z) (P w)) (stripForm u q)))
        ((pointMotion Ψ u φ c r q).comp (fderiv ℝ (φ ∘ P) z)) z := by
  obtain ⟨t, hpt, hzφ, hpr, ht⟩ := exists_points_eq_cons_coordinate hqr hzq
  have h1 : HasFDerivAt (fun w => φ (P w) - φ (P z)) (fderiv ℝ (φ ∘ P) z) z :=
    ((hP.contDiffAt_comp hφ hz hzφ).1.differentiableAt (by simp)).hasFDerivAt.sub_const _
  have hU : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have h2 : (fun w => map (Function.update id (P z) (P w)) (stripForm u q)) =ᶠ[𝓝 z]
      fun w => moveIn φ c r (φ (P w) - φ (P z)) (stripForm u q) := by
    filter_upwards [(hP.contMDiffOn.contMDiffAt (hU.mem_nhds hz)).continuousAt.eventually
      (φ.open_source.mem_nhds hzφ)] with w hw
    refine SymmetricProductSpace.ext ?_
    rw [points_moveIn hpt hzφ hpr ht, points_map, hpt, Multiset.map_cons, Function.update_self,
      add_sub_cancel, φ.left_inv hw]
    refine congrArg _ ((Multiset.map_congr rfl fun p hp => ?_).trans (Multiset.map_id t))
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact hpr.not_gt (ht _ hp hzφ)
  refine ⟨(ContinuousAt.comp_of_eq (contMDiffAt_moveIn_zero hφ hc hqr).continuousAt
    h1.continuousAt (sub_self _)).congr h2.symm, ?_⟩
  exact (HasFDerivAt.comp (g := fun z => Ψ (q, moveIn φ c r z (stripForm u q))) z (by
    rw [sub_self]
    exact hasFDerivAt_pointMotion h hξ hφ hc hq hqr) h1).congr_of_eventuallyEq
      (h2.fun_comp fun s => Ψ (q, s))

/-- The motions of a point along a disc in a collar are smooth. -/
theorem contDiffOn_collarMotion {C : Set S} (hP : IsCollar C w δ P)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hξ : IsSectionOf Φ ρ ξ u) {H : Set ℂ} {E : ℂ → ℝ × ℝ} (hE : ContDiff ℝ ∞ E)
    (hEs : MapsTo E H strip) {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F H)
    (hFu : ∀ z ∈ H, (points (stripForm u (E z))).Nodup ∧ |(F z).im| < δ ∧
      P (F z) ∈ points (stripForm u (E z))) :
    ContDiffOn ℝ ∞ (fun z => collarMotion Ψ P (E z) (stripForm u (E z)) (F z)) H := by
  intro z₀ hz₀
  obtain ⟨φ, hφ, c, r, hc, hnear⟩ :=
    hP.exists_onePoint u hE.continuous.continuousOn hEs hF.continuousOn hFu hz₀
  obtain ⟨hqr, hzφ, -⟩ := hnear.self_of_nhdsWithin hz₀
  have h1 : ContDiffWithinAt ℝ ∞ (fun z => fderiv ℝ (φ ∘ P) (F z)) H z₀ :=
    ((hP.contDiffAt_comp hφ (hFu z₀ hz₀).2.1 hzφ).1.fderiv_right
      (m := ∞) (by simp)).comp_contDiffWithinAt z₀ (hF z₀ hz₀)
  have h2 : ContDiffWithinAt ℝ ∞ (fun z => pointMotion Ψ u φ c r (E z)) H z₀ :=
    (contDiffOn_strip_pointMotion h hsm hξ hφ hc (E z₀)
      ⟨hEs hz₀, hqr⟩).comp_of_preimage_mem_nhdsWithin z₀ hE.contDiffWithinAt (by
        filter_upwards [hnear, self_mem_nhdsWithin] with z h3 hz using ⟨hEs hz, h3.1⟩)
  refine (h2.clm_comp h1).congr_of_eventuallyEq_of_mem ?_ hz₀
  filter_upwards [hnear, self_mem_nhdsWithin] with z h3 hz
  exact (hP.hasFDerivAt_map h hξ hφ hc (hEs hz) h3.1 (hFu z hz).2.1 h3.2.2).2.fderiv

/-- On an edge of a disc the motions of a point along its circle are real. -/
theorem collarMotion_mem_realVectors {b : Fin g → Circle → S} (hb : IsCurveFamily b) {i : Fin g}
    (hP : IsCollar (range (b i)) w δ P) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ strip) (hqr : CR.rep ξ q ∈ realVectors g)
    (hT : ∀ v ∈ ball (0 : Fin g → ℂ) ρ, Φ (q, v) ∈ torus (range ∘ b) ↔ v ∈ realVectors g) {z : ℂ}
    (hz : |z.im| < δ) (hz0 : z.im = 0) (hn : (points (stripForm u q)).Nodup)
    (hzq : P z ∈ points (stripForm u q)) :
    collarMotion Ψ P q (stripForm u q) z 1 ∈ realVectors g := by
  classical
  set φ := chartAt ℂ (P z)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  have hzφ : P z ∈ φ.source := mem_chart_source ℂ _
  obtain ⟨r, hr1, hc, hqr'⟩ := exists_mem_onePoint hn hzq hzφ
  obtain ⟨h1, h2⟩ := hP.hasFDerivAt_map h hξ hφ hc hq hqr' hz (by
    rw [coordinate_eq_of_mem hqr' hzq hzφ (by simpa using hr1), add_sub_cancel, φ.left_inv hzφ])
  obtain ⟨hW, hΨ⟩ := hξ.eq_inverse h hq
  -- the moved tuple
  set M : ℂ → SymmetricProductSpace S g :=
    fun w => map (Function.update id (P z) (P w)) (stripForm u q)
  have hid : Function.update id (P z) (P z) = id := Function.update_eq_self (P z) id
  have hM : M z = stripForm u q :=
    SymmetricProductSpace.ext (by rw [points_map, hid, Multiset.map_id])
  have hline : HasDerivAt (fun s : ℝ => z + s) 1 0 := ofRealCLM.hasDerivAt.const_add z
  have h3 : HasDerivAt (fun s : ℝ => Ψ (q, M (z + s))) (collarMotion Ψ P q (stripForm u q) z 1) 0 :=
    h2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hz' : z + (0 : ℝ) = z := by simp
  have h4 : ∀ᶠ s : ℝ in 𝓝 0, Ψ (q, M (z + s)) ∈ realVectors g := by
    have h5 : ContinuousAt (fun s : ℝ => (q, M (z + s))) 0 :=
      continuousAt_const.prodMk (ContinuousAt.comp_of_eq h1 hline.continuousAt hz')
    filter_upwards [h5.eventually (h.isOpen_target.mem_nhds (by
      beta_reduce
      rwa [hz', hM])),
      h3.continuousAt.eventually (isOpen_ball.mem_nhds (by
        beta_reduce
        rw [hz', hM, hΨ]
        exact hξ.mem_ball q))] with s h6 h7
    refine (hT _ h7).1 ?_
    rw [(h.right_inv _ h6).2]
    obtain ⟨a, ha, h8⟩ := hξ.2 q hq ▸ (hT _ (hξ.mem_ball q)).2 hqr
    refine ⟨Function.update id (P z) (P (z + s)) ∘ a, fun k => ?_, ?_⟩
    · change Function.update id (P z) (P (z + s)) (a k) ∈ range (b k)
      by_cases hk : a k = P z
      · obtain rfl : k = i := by
          by_contra hki
          exact disjoint_left.1 (hb.disjoint hki) (ha k) (hk ▸ (hP.mem_iff z hz).2 hz0)
        rw [hk, Function.update_self]
        exact (hP.mem_iff _ (by simpa using hz)).2 (by simpa using hz0)
      · rw [Function.update_of_ne hk]
        exact ha k
    · rw [← map_mk, h8]
  intro k
  have h5 := imCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.1 h3 k)
  exact h5.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (h4.mono fun s hs => hs k))

/-- **Forms at the edges**: a form on the motions of the tuples that is zero on the real vectors at
the edges of the strip is zero on the motions of a point along its circle. -/
theorem exists_edgeForm {a b : Fin g → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u) (hξ : IsSectionOf Φ ρ ξ u)
    {w δ κ ℓ : ℝ} {C : ℕ → ℝ} {j : Fin g ⊕ Fin g} {P : ℂ → S} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}
    (hℓ : 0 < ℓ) (hP : IsCollar (range (Sum.elim a b j)) w δ P)
    (hf : IsEdge (zeroSign j) κ ℓ C ν f) (hfu : ∀ s, ∀ r ∈ Ico 0 ℓ, |(f (s, r)).im| < δ ∧
      P (f (s, r)) ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s))) :
    ∃ ℓ' ∈ Ioc 0 ℓ, ∀ {η : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ}, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∀ t : ℝ, ∀ v ∈ realVectors g, η (0, t) v = 0 ∧ η (1, t) v = 0) →
      ∃ (K : ℝ) (m : ℂ → ℂ), ContDiffOn ℝ ∞ m {z | z.re ∈ Ioo 0 ℓ'} ∧
        (∀ z : ℂ, z.re ∈ Ioo 0 ℓ' → ‖m z‖ ≤ K ∧ ‖fderiv ℝ m z‖ ≤ K ∧ |(m z).re| ≤ K * z.re) ∧
        ∀ z : ℂ, z.re ∈ Ioo 0 ℓ' → let q : ℝ × ℝ := (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)
          (η q = 0 → m z = 0) ∧ (points (stripForm u q)).Nodup ∧
          ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ), closedBall c r ⊆ φ.target →
            stripForm u q ∈ onePoint φ c r g →
            P (f (z.im, z.re)) = φ.symm (c + coordinate φ c r (stripForm u q)) → ∀ b : ℂ,
            η q (pointMotion Ψ u φ c r q (fderiv ℝ (φ ∘ P) (f (z.im, z.re)) b)) = ⟪m z, b⟫ := by
  obtain ⟨c, i, hc, hci, hT, ℓ₁, hℓ₁, hEs, hF, hFu⟩ := exists_edgeCurves ha hb hu h hξ hℓ hf hfu
  rw [hci] at hP
  have hE := contDiff_edgePoint (zeroSign j)
  have hL := contDiffOn_collarMotion hP h hsm hξ hE hEs hF hFu
  have hH {z : ℂ} (hz : z.re ∈ Ioo 0 (ℓ₁ / 2)) : z.re ∈ Ico 0 ℓ₁ :=
    ⟨hz.1.le, hz.2.trans (half_lt_self hℓ₁.1)⟩
  refine ⟨ℓ₁ / 2, ⟨half_pos hℓ₁.1, by linarith [hℓ₁.1, hℓ₁.2]⟩, fun {η} hη hηc hηr => ?_⟩
  set l : ℂ → ℂ →L[ℝ] ℝ := fun z => (η (edgePoint (zeroSign j) z)).comp (collarMotion Ψ P
    (edgePoint (zeroSign j) z) (stripForm u (edgePoint (zeroSign j) z)) (f (z.im, z.re)))
  have hl : ContDiffOn ℝ ∞ l {z | z.re ∈ Ico 0 ℓ₁} := (hη.comp hE).contDiffOn.clm_comp hL
  set m : ℂ → ℂ := fun z => l z 1 + l z I * I
  have hm : ContDiffOn ℝ ∞ m {z | z.re ∈ Ico 0 ℓ₁} :=
    (ofRealCLM.contDiff.comp_contDiffOn (hl.clm_apply contDiffOn_const)).add
      ((ofRealCLM.contDiff.comp_contDiffOn (hl.clm_apply contDiffOn_const)).mul contDiffOn_const)
  have h0 (z : ℂ) (hz : η (edgePoint (zeroSign j) z) = 0) : m z = 0 := by
    simp [m, l, hz]
  obtain ⟨K, hK⟩ := exists_edge_bound hηc hℓ₁.1 hm h0
  refine ⟨K, m, hm.mono fun z hz => hH hz, fun z hz => ⟨(hK z hz).1, (hK z hz).2.1, ?_⟩,
    fun z hz => ⟨h0 z, (hFu z (hH hz)).1, fun φ hφ c r hc hq h1 b => ?_⟩⟩
  · set z₁ : ℂ := z.im * I
    have hz₁ : z₁.re = 0 := by simp [z₁]
    have h1 : (m z₁).re = 0 := by
      have h2 : z₁.re ∈ Ico 0 ℓ₁ := by
        rw [hz₁]
        exact ⟨le_rfl, hℓ₁.1⟩
      obtain ⟨h3, h4, h5⟩ := hT z₁ hz₁
      obtain ⟨h6, h7, h8⟩ := hFu z₁ h2
      have h9 := collarMotion_mem_realVectors hc hP h hξ (hEs h2) h4 h5 h7
        (by rw [hz₁]; exact hf.im_eq_zero _) h6 h8
      have h10 : l z₁ 1 = 0 := by
        change η (edgePoint (zeroSign j) z₁) _ = 0
        rcases h3 with h3 | h3 <;> rw [h3] at h9 ⊢
        exacts [(hηr _ _ h9).1, (hηr _ _ h9).2]
      simp [m, h10]
    calc |(m z).re| = |(m z - m z₁).re| := by rw [sub_re, h1, sub_zero]
      _ ≤ _ := (abs_re_le_norm _).trans (hK z hz).2.2
  · have h2 := (hP.hasFDerivAt_map h hξ hφ hc (hEs (hH hz)) hq (hFu z (hH hz)).2.1 h1).2.fderiv
    have h3 : η (edgePoint (zeroSign j) z) (pointMotion Ψ u φ c r (edgePoint (zeroSign j) z)
        (fderiv ℝ (φ ∘ P) (f (z.im, z.re)) b)) = l z b :=
      congrArg (fun L => η (edgePoint (zeroSign j) z) (L b)) h2.symm
    refine h3.trans ?_
    have h4 : l z b = b.re * l z 1 + b.im * l z I := by
      conv_lhs => rw [← re_add_im b]
      rw [map_add, ← smul_eq_mul b.re, ← smul_eq_mul b.im, ← map_smul, ← map_smul]
      simp
    rw [h4, Complex.inner]
    simp [m]

end SeibergWitten.HeegaardPlug
