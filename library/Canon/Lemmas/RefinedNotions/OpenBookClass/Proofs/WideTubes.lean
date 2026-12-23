/-
Two disjoint closed tubes as a sublevel, and a link tube as a higher one.
-/
import Canon.Lemmas.Knot.TubeAppend
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold3.SlamDunk.Squash
import Canon.Lemmas.RefinedNotions.OpenBookClass.InnerTube
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Basic
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.TubeBends

/-!
# Wide tubes

Two knots with disjoint closed tubes have slightly wider tubes that are the tube of a link.  A
function is regular between the union of the closed tubes and the closed tube of the link, which are
two of its sublevels, and near the closed tubes it is the level function of each.

## Main results

* `RefinedNotions.exists_wideTube`: wider tubes of one knot.
* `RefinedNotions.exists_wideLink`: the tube of the link, with the function.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open FloerAnalysis GaugeAnalysis.KnotExterior Knot FurtherProofs.ContactClass

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Below one the profile of the level function has the sublevels of the identity. -/
theorem profile_le_iff {s a : ℝ} (ha : a < 1) : profile s ≤ a ↔ s ≤ a := by
  rcases le_or_gt s 1 with h | h
  · rw [profile_of_le h]
  · refine iff_of_false ?_ (by linarith)
    have h1 := Real.smoothTransition.le_one (s - 1)
    rw [profile]
    nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {K : Knot.Link (𝓡 3) M 1}

/-- **Wider tubes.** The closed tube is the sublevel `b / (2 + b)` of the level function of the
given tube, and the whole tube lies below the level `b`. -/
theorem exists_wideTube (T : Knot.Tube K) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ T' : Knot.Tube K, (∀ p, levelFn T (T' 0 p) < b) ∧
      (∀ x, x ∈ T'.closedTube ↔ levelFn T x ≤ b / (2 + b)) ∧
      ∀ t w, ‖w‖ = 1 → T' 0 (t, w) = T 0 (t, √(1 + b / (2 + b)) • w) := by
  have hs : 0 ≤ (1 + b)⁻¹ := by positivity
  have hR : √(2 * (1 + b) / b) ≠ 0 := by positivity
  let ρ : ℂ → ℂ := fun w => radialShrink (1 + b)⁻¹ ((√(2 * (1 + b) / b) : ℝ) * w)
  have hρ : ∀ w, ‖ρ w‖ ^ 2 = 2 * (1 + b) * ‖w‖ ^ 2 / (b + 2 * ‖w‖ ^ 2) := fun w => by
    rw [← Complex.normSq_eq_norm_sq, normSq_radialShrink hs, Complex.normSq_mul,
      Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), Complex.normSq_eq_norm_sq]
    have := sq_nonneg ‖w‖
    field_simp
  have hρ0 : ∀ w, ‖ρ w‖ ^ 2 - 1 < b := fun w => by
    have := sq_nonneg ‖w‖
    rw [hρ, sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    nlinarith
  have hρ1 : ∀ w, ‖ρ w‖ ^ 2 - 1 ≤ b / (2 + b) ↔ ‖w‖ ≤ 1 := fun w => by
    have := sq_nonneg ‖w‖
    rw [hρ, sub_le_iff_le_add, div_add_one (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity), ← sq_le_one_iff₀ (norm_nonneg w)]
    have hb2 : 0 < (2 + 2 * b) * b := by positivity
    refine ⟨fun h => not_lt.1 fun h1 => ?_, fun h => ?_⟩
    · linarith [mul_pos hb2 (sub_pos.2 h1)]
    · linarith [mul_nonneg hb2.le (sub_nonneg.2 h)]
  let T' : Knot.Tube K := (T.squash (fun _ => (1 + b)⁻¹) fun _ => hs).scale _ hR
  have hT' : ∀ t w, T' 0 (t, w) = T 0 (t, ρ w) := fun t w => rfl
  have hlev : ∀ t w, levelFn T (T' 0 (t, w)) = ‖ρ w‖ ^ 2 - 1 := fun t w => by
    rw [hT', levelFn_apply, profile_of_le ((hρ0 w).le.trans hb1)]
  have hc : b / (2 + b) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  refine ⟨T', fun p => (hlev p.1 p.2).trans_lt (hρ0 p.2), fun x => ?_, fun t w hw => ?_⟩
  · rw [T'.mem_closedTube_iff_one]
    constructor
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      rw [hlev]
      exact (hρ1 w).2 hw
    · intro hx
      obtain ⟨⟨t, v⟩, rfl⟩ : x ∈ range (T 0) := by
        by_contra hn
        rw [levelFn_of_notMem T hn] at hx
        linarith
      rw [levelFn_apply, profile_le_iff hc] at hx
      have hv : ρ ((√(2 * (1 + b) / b))⁻¹ • radialGrow (1 + b)⁻¹ v) = v := by
        show radialShrink _ _ = v
        rw [← Complex.real_smul, smul_smul, mul_inv_cancel₀ hR, one_smul,
          OpenBookClass.radialShrink_radialGrow]
        rw [Complex.normSq_eq_norm_sq, inv_mul_lt_iff₀ (by positivity), mul_one]
        have : b / (2 + b) < b := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
        linarith
      exact ⟨(t, _), (hρ1 _).1 (hv.symm ▸ hx), (hT' _ _).trans (by rw [hv])⟩
  · rw [hT']
    congr 2
    show radialShrink _ _ = _
    rw [radialShrink, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity),
      Complex.normSq_eq_norm_sq, hw, ← Complex.real_smul, smul_smul]
    congr 1
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring

variable {X : BasedThreeManifold} {K C : Knot.Link (𝓡 3) X.carrier 1}

/-- The level function of a tube is regular outside the core up to the level one. -/
theorem mfderiv_levelFn_ne_zero (T : Knot.Tube K) {x : X.carrier} (h0 : 0 ≤ levelFn T x)
    (h1 : levelFn T x < 1) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFn T) x ≠ 0 := by
  obtain ⟨⟨t, w⟩, rfl⟩ : x ∈ range (T 0) := by
    by_contra hn
    exact h1.ne (levelFn_of_notMem T hn)
  rw [levelFn_apply] at h0 h1
  have hw1 : ‖w‖ ^ 2 - 1 < 1 := by
    by_contra! h
    exact h1.not_ge (not_lt.1 fun h2 => h.not_gt ((profile_le_iff h1).1 le_rfl |>.trans_lt h1))
  have hw0 : 0 ≤ ‖w‖ ^ 2 - 1 := by rwa [profile_of_le hw1.le] at h0
  intro hd
  have e : levelFn T ∘ T 0 =ᶠ[𝓝 (t, w)] fun p : ℝ × ℂ => ‖p.2‖ ^ 2 - 1 := by
    have hc : ContinuousAt (fun p : ℝ × ℂ => ‖p.2‖ ^ 2 - 1) (t, w) := by fun_prop
    filter_upwards [hc.eventually (Iio_mem_nhds hw1)] with p hp
    exact (levelFn_apply T p.1 p.2).trans (profile_of_le (le_of_lt hp))
  have h2 : fderiv ℝ (fun p : ℝ × ℂ => ‖p.2‖ ^ 2 - 1) (t, w) (0, w) = 0 := by
    rw [← mfderiv_eq_fderiv, ← e.mfderiv_eq, mfderiv_comp (t, w)
      ((contMDiff_levelFn T).mdifferentiable (by simp) _)
      ((T.contMDiff_self 0).mdifferentiable (by simp) _), hd]
    rfl
  have h3 : HasFDerivAt (fun p : ℝ × ℂ => ‖p.2‖ ^ 2 - 1)
      (2 • (innerSL ℝ w).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, w) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, w))).norm_sq.sub_const (1 : ℝ)
  rw [h3.fderiv] at h2
  have h4 : (2 : ℝ) * ‖w‖ ^ 2 = 0 := by
    rw [← h2, ← real_inner_self_eq_norm_sq]
    simp
  linarith

/-- The level function of a tube, stopped at the value `b`. -/
private theorem exists_stopped (T : Knot.Tube K) {a b : ℝ} (hab : a < b) :
    ∃ k : X.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧ (∀ x, levelFn T x ≤ a → k x = levelFn T x) ∧
      (∀ x, b ≤ levelFn T x → k x = b) ∧ ∀ x, a < levelFn T x → a < k x := by
  obtain ⟨k, hk, h1, h2, h3⟩ := exists_join (contMDiff_levelFn T) (contMDiff_levelFn T)
    (contMDiff_const (c := b)) hab fun x _ h => h
  refine ⟨k, hk, h1, h2, fun x hx => ?_⟩
  rcases le_total (levelFn T x) b with h4 | h4
  · exact hx.trans_le (h3 x hx.le h4).1
  · rwa [h2 x h4]

/-- **The tube of the link.** The function `k` is regular from the level zero, which bounds the two
closed tubes, up to the level `c`, which bounds the closed tube of the link. A point off the two
closed tubes can be kept off that of the link. -/
theorem exists_wideLink (T : Knot.Tube K) (S : Knot.Tube C)
    (hTS : Disjoint T.closedTube S.closedTube) {x₀ : X.carrier} (hT : x₀ ∉ T.closedTube)
    (hS : x₀ ∉ S.closedTube) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∃ (L : Knot.Link (𝓡 3) X.carrier 2) (U : Knot.Tube L)
      (k : X.carrier → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧
      (∀ x, 0 ≤ k x → k x ≤ c → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) ∧ U.closedTube = {x | k x ≤ c} ∧
      (∀ x, k x ≤ c ↔ levelFn T x ≤ c ∨ levelFn S x ≤ c) ∧
      (∀ x, c < levelFn T x ∨ c < levelFn S x) ∧ (∀ x, k x ≤ 0 ↔ x ∈ T.closedTube ∪ S.closedTube) ∧
      (∀ x ∈ T.closedTube, k =ᶠ[𝓝 x] levelFn T) ∧ (∀ x ∈ S.closedTube, k =ᶠ[𝓝 x] levelFn S) ∧
      x₀ ∉ U.closedTube ∧ (∀ t w, ‖w‖ = 1 → U 0 (t, w) = T 0 (t, √(1 + c) • w)) ∧
      ∀ t w, ‖w‖ = 1 → U 1 (t, w) = S 0 (t, √(1 + c) • w) := by
  rw [mem_closedTube_iff_levelFn, not_le] at hT hS
  obtain ⟨b', hb', hbx⟩ := isCompact_univ.exists_forall_le' (a := 0)
    (f := fun x => max (levelFn T x) (levelFn S x))
    ((contMDiff_levelFn T).continuous.max (contMDiff_levelFn S).continuous).continuousOn
    fun x _ => by
      by_contra! h
      obtain ⟨h1, h2⟩ := max_le_iff.1 h
      exact disjoint_left.1 hTS ((mem_closedTube_iff_levelFn x).2 h1)
        ((mem_closedTube_iff_levelFn x).2 h2)
  let b := min (min b' 1) (min (levelFn T x₀) (levelFn S x₀))
  have hb : 0 < b := lt_min (lt_min hb' one_pos) (lt_min hT hS)
  have hb1 : b ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hbb : b ≤ b' := (min_le_left _ _).trans (min_le_left _ _)
  have hsep : ∀ x, b ≤ levelFn T x ∨ b ≤ levelFn S x := fun x =>
    (le_max_iff.1 (hbx x (mem_univ x))).imp hbb.trans hbb.trans
  obtain ⟨T', hT1, hT2, hT3⟩ := exists_wideTube T hb hb1
  obtain ⟨S', hS1, hS2, hS3⟩ := exists_wideTube S hb hb1
  set c := b / (2 + b)
  have hc : 0 < c := by positivity
  have hcb : c < b := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  obtain ⟨a, hca, hab⟩ := exists_between hcb
  obtain ⟨kT, hkT, kT1, kT2, kT3⟩ := exists_stopped T hab
  obtain ⟨kS, hkS, kS1, kS2, kS3⟩ := exists_stopped S hab
  obtain ⟨L, U, hU0, hU1⟩ : ∃ (L : Knot.Link (𝓡 3) X.carrier 2) (U : Knot.Tube L),
      U 0 = T' 0 ∧ U 1 = S' 0 := by
    obtain ⟨L, U, hU0, hU1⟩ := T'.exists_append S' fun i j p q h => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at h
      rcases hsep (T' 0 p) with h1 | h1
      · exact h1.not_gt (hT1 p)
      · exact (h ▸ h1).not_gt (hS1 q)
    exact ⟨L, U, hU0 0, hU1 0⟩
  let k : X.carrier → ℝ := fun x => kT x + kS x - b
  have hk0 : ∀ x, levelFn T x < b → k x = kT x := fun x hx => by
    simp only [k, kS2 x ((hsep x).resolve_left hx.not_ge)]
    ring
  have hk1 : ∀ x, levelFn S x < b → k x = kS x := fun x hx => by
    simp only [k, kT2 x ((hsep x).resolve_right hx.not_ge)]
    ring
  -- the sublevels
  have hk : ∀ x, ∀ e ≤ a, k x ≤ e ↔ levelFn T x ≤ e ∨ levelFn S x ≤ e := fun x e he => by
    have hb2 : ¬b ≤ e := (he.trans_lt hab).not_ge
    rcases lt_or_ge (levelFn T x) b with h1 | h1
    · have h2 := (hsep x).resolve_left h1.not_ge
      rw [hk0 x h1, or_iff_left fun h => hb2 (h2.trans h)]
      rcases le_or_gt (levelFn T x) a with h3 | h3
      · rw [kT1 x h3]
      · exact iff_of_false (he.trans_lt (kT3 x h3)).not_ge (he.trans_lt h3).not_ge
    · rw [or_iff_right fun h => hb2 (h1.trans h)]
      rcases lt_or_ge (levelFn S x) b with h2 | h2
      · rw [hk1 x h2]
        rcases le_or_gt (levelFn S x) a with h3 | h3
        · rw [kS1 x h3]
        · exact iff_of_false (he.trans_lt (kS3 x h3)).not_ge (he.trans_lt h3).not_ge
      · refine iff_of_false (fun h => hb2 (le_trans ?_ h)) fun h => hb2 (h2.trans h)
        simp [k, kT2 x h1, kS2 x h2]
  have hgT : ∀ x, levelFn T x < a → k =ᶠ[𝓝 x] levelFn T := fun x hx =>
    ((contMDiff_levelFn T).continuous.continuousAt.eventually_lt_const hx).mono fun y hy =>
      (hk0 y (hy.trans hab)).trans (kT1 y hy.le)
  have hgS : ∀ x, levelFn S x < a → k =ᶠ[𝓝 x] levelFn S := fun x hx =>
    ((contMDiff_levelFn S).continuous.continuousAt.eventually_lt_const hx).mono fun y hy =>
      (hk1 y (hy.trans hab)).trans (kS1 y hy.le)
  have ha : 0 < a := hc.trans hca
  have hUk : U.closedTube = {x | k x ≤ c} := by
    ext x
    rw [mem_ofPred_eq, hk x c hca.le, ← hT2, ← hS2]
    simp only [Knot.Tube.closedTube, mem_iUnion, Fin.exists_fin_two, hU0, hU1]
    simp
  refine ⟨c, ⟨hc, hcb.trans_le hb1⟩, L, U, k, (hkT.add hkS).sub contMDiff_const,
    fun x h0 h1 => ?_, hUk, fun x => hk x c hca.le,
    fun x => (hsep x).imp hcb.trans_le hcb.trans_le, fun x => ?_,
    fun x hx => hgT x (((mem_closedTube_iff_levelFn x).1 hx).trans_lt ha),
    fun x hx => hgS x (((mem_closedTube_iff_levelFn x).1 hx).trans_lt ha), fun hx => ?_,
    fun t w hw => hU0 ▸ hT3 t w hw, fun t w hw => hU1 ▸ hS3 t w hw⟩
  · rcases (hk x c hca.le).1 h1 with h2 | h2
    · have h3 := hgT x (h2.trans_lt hca)
      rw [h3.mfderiv_eq]
      exact mfderiv_levelFn_ne_zero T (h3.eq_of_nhds ▸ h0) (h2.trans_lt (hcb.trans_le hb1))
    · have h3 := hgS x (h2.trans_lt hca)
      rw [h3.mfderiv_eq]
      exact mfderiv_levelFn_ne_zero S (h3.eq_of_nhds ▸ h0) (h2.trans_lt (hcb.trans_le hb1))
  · rw [hk x 0 ha.le, mem_union, mem_closedTube_iff_levelFn, mem_closedTube_iff_levelFn]
  · rw [hUk, mem_ofPred_eq, hk x₀ c hca.le] at hx
    have h1 : b ≤ min (levelFn T x₀) (levelFn S x₀) := min_le_right _ _
    rcases hx with hx | hx
    · exact (hcb.trans_le (h1.trans (min_le_left _ _))).not_ge hx
    · exact (hcb.trans_le (h1.trans (min_le_right _ _))).not_ge hx

end RefinedNotions

end
