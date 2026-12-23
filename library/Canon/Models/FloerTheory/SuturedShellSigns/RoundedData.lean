/-
Lemmas only: Floer data of the crossed diagram for which the rounded structure is a path.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HermitianMetric
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PulledBackPath
import Canon.Models.FloerTheory.SuturedShellSigns.RoundDiffeo
import Canon.Models.FloerTheory.SuturedShellSigns.RoundedRegions

/-!
# Data for the rounded structure

The open set is given by the far parts `|u| > 4` and small neighbourhoods of `1` and `-1` in the
bigons, with one marked point in each of the four regions.  A diffeomorphism that is the identity
there gives a path of these data.

## Main results

* `FloerTheory.SuturedShellSigns.RoundedData.exists_data`: the data.
* `FloerTheory.SuturedShellSigns.RoundedData.exists_roundedPath`: a rounded path of some data.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Sutured Sutured.Shell
open FloerTheory.SuturedShellCount
open FloerTheory.SuturedShellSigns.PointPath (entry entry_single mk_eq_single)
open FloerTheory.SuturedShellSigns.RoundedRegions (radial continuous_radial logRadius_radial
  cosArg_radial radial_self continuous_logRadius continuous_cosArg)

noncomputable section

namespace FloerTheory.SuturedShellSigns.RoundedData

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

/-- Where the structure is to be the complex structure. -/
def fixedPart (ε : ℝ) : Set Equator :=
  {q | 4 < |logRadius (q : ℂ)|} ∪ {q | |logRadius (q : ℂ)| < ε ∧ 3 / 4 < cosArg (q : ℂ) ^ 2}

theorem isOpen_fixedPart (ε : ℝ) : IsOpen (fixedPart ε) :=
  (isOpen_lt continuous_const continuous_logRadius.abs).union
    ((isOpen_lt continuous_logRadius.abs continuous_const).inter
      (isOpen_lt continuous_const (continuous_cosArg.pow 2)))

variable {ε : ℝ}

theorem mem_fixedPart_cond {q : Equator} (hq : q ∈ fixedPart ε) :
    5 ≤ logRadius (q : ℂ) ^ 2 ∨
      logRadius (q : ℂ) ^ 2 ≤ ε ^ 2 ∧ 1 / 2 ≤ cosArg (q : ℂ) ^ 2 := by
  rw [← sq_abs (logRadius (q : ℂ))]
  rcases hq with h | ⟨h1, h2⟩
  · exact Or.inl (by nlinarith [show (4 : ℝ) < |logRadius (q : ℂ)| from h])
  · exact Or.inr ⟨pow_le_pow_left₀ (abs_nonneg _) h1.le 2, by linarith⟩

theorem closure_fixedPart (hε4 : ε ≤ 1 / 4) {q : Equator} (hq : q ∈ closure (fixedPart ε)) :
    |logRadius (q : ℂ)| ≠ |cosArg (q : ℂ)| := by
  set Z : Set Equator := {q | 4 ≤ |logRadius (q : ℂ)|} ∪
    {q | |logRadius (q : ℂ)| ≤ ε ∧ 3 / 4 ≤ cosArg (q : ℂ) ^ 2}
  have hZ : IsClosed Z := (isClosed_le continuous_const continuous_logRadius.abs).union
    ((isClosed_le continuous_logRadius.abs continuous_const).inter
      (isClosed_le continuous_const (continuous_cosArg.pow 2)))
  have hsub : fixedPart ε ⊆ Z := by
    rintro p (h | ⟨h1, h2⟩)
    · exact Or.inl (show 4 ≤ |logRadius (p : ℂ)| from le_of_lt h)
    · exact Or.inr ⟨h1.le, h2.le⟩
  rcases closure_minimal hsub hZ hq with h | ⟨h1, h2⟩
  · have h' : (4 : ℝ) ≤ |logRadius (q : ℂ)| := h
    linarith [abs_cosArg_le (q : ℂ)]
  · rw [← sq_abs] at h2
    intro e
    nlinarith [abs_nonneg (logRadius (q : ℂ))]

/-- The marked points. -/
def marked : Set Equator := {centre false, centre true, expPoint (5 : ℝ), expPoint (-5 : ℝ)}

theorem logRadius_centre (s : Bool) :
    logRadius (centre s : ℂ) = 0 ∧ cosArg (centre s : ℂ) = bigonSign s := by
  rw [centre, shape, logRadius_expPoint, cosArg_expPoint, planeShape_zero]
  cases s <;> simp [SuturedShellCount.turn, bigonSign]

theorem marked_subset (hε : 0 < ε) : marked ⊆ fixedPart ε := by
  rintro q (rfl | rfl | rfl | rfl)
  on_goal 3 => refine Or.inl ?_; show 4 < |logRadius (expPoint _ : ℂ)|
  on_goal 4 => refine Or.inl ?_; show 4 < |logRadius (expPoint _ : ℂ)|
  on_goal 3 => rw [logRadius_expPoint]; norm_num
  on_goal 3 => rw [logRadius_expPoint]; norm_num
  all_goals
    refine Or.inr ⟨?_, ?_⟩
    · rw [(logRadius_centre _).1, abs_zero]; exact hε
    · rw [(logRadius_centre _).2]; norm_num [bigonSign]

theorem mem_compl_iUnion_iff {q : Equator} :
    q ∈ (⋃ k, lowerSet k ∪ upperSet k)ᶜ ↔ |logRadius (q : ℂ)| ≠ |cosArg (q : ℂ)| := by
  rw [iUnion_union_distrib]
  exact ⟨ne_of_mem_offCurves, mem_offCurves_of_ne⟩

/-- An open bigon lies in one component of the complement of the circles. -/
theorem centre_mem_component (s : Bool) {q : Equator}
    (hq : |logRadius (q : ℂ)| < bigonSign s * cosArg (q : ℂ)) :
    centre s ∈ connectedComponentIn (⋃ k, lowerSet k ∪ upperSet k)ᶜ q := by
  set B : Set Equator := {p | |logRadius (p : ℂ)| < bigonSign s * cosArg (p : ℂ)}
  have himg : (Subtype.val : Equator → ℂ) '' B = bigon (bigonSign s) := by
    ext w
    exact ⟨fun ⟨p, hp, e⟩ => e ▸ ⟨Equator.ne_zero p, hp⟩, fun ⟨hw, h⟩ => ⟨⟨w, hw⟩, h, rfl⟩⟩
  have hB : IsPreconnected B := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    show IsPreconnected ((Subtype.val : Equator → ℂ) '' B)
    rw [himg]
    cases s
    · exact isPreconnected_bigon_one
    · exact isPreconnected_bigon_neg_one
  refine hB.subset_connectedComponentIn hq (fun p hp => mem_compl_iUnion_iff.2 (ne_of_lt ?_)) ?_
  · refine lt_of_lt_of_le hp ((le_abs_self _).trans_eq ?_)
    rw [abs_mul]
    cases s <;> simp [bigonSign]
  · show |logRadius (centre s : ℂ)| < _
    rw [(logRadius_centre s).1, (logRadius_centre s).2]
    cases s <;> norm_num [bigonSign]

/-- An outer region holds a far marked point. -/
theorem outer_mem_component {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : Equator}
    (hq : |cosArg (q : ℂ)| < σ * logRadius (q : ℂ)) :
    expPoint ((5 * σ : ℝ) : ℂ) ∈ connectedComponentIn (⋃ k, lowerSet k ∪ upperSet k)ᶜ q := by
  set u := logRadius (q : ℂ)
  set c := cosArg (q : ℂ)
  have hc : |c| ≤ 1 := abs_cosArg_le _
  set R : Set Equator := radial q '' uIcc u (5 * σ)
  set L : Set Equator := range fun t : ℝ => expPoint (((5 * σ : ℝ) : ℂ) + t * Complex.I)
  have hL : IsPreconnected L := isPreconnected_range
    ((Complex.continuous_exp.comp (by fun_prop)).subtype_mk _)
  have hR : IsPreconnected R := (isPreconnected_uIcc).image _ (continuous_radial q).continuousOn
  have hmeet : radial q (5 * σ) ∈ L := by
    refine ⟨(Complex.log (radial q (5 * σ) : ℂ)).im, Subtype.ext ?_⟩
    show Complex.exp _ = _
    conv_rhs => rw [← Complex.exp_log (radial q (5 * σ)).ne_zero]
    congr 1
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
    exact (logRadius_radial q (5 * σ)).symm
  have hun : IsPreconnected (R ∪ L) := hR.union (radial q (5 * σ))
    ⟨_, right_mem_uIcc, rfl⟩ hmeet hL
  refine hun.subset_connectedComponentIn (Or.inl ⟨u, left_mem_uIcc, radial_self q⟩) ?_
    (Or.inr ⟨0, by simp⟩)
  rintro p (⟨t, ht, rfl⟩ | ⟨t, rfl⟩) <;> refine mem_compl_iUnion_iff.2 (ne_of_gt ?_)
  · rw [logRadius_radial, cosArg_radial]
    refine lt_of_lt_of_le (show |c| < σ * t from ?_) ?_
    · rcases hσ with rfl | rfl <;> rcases mem_uIcc.1 ht with h | h <;> linarith
    · rcases hσ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  · rw [logRadius_expPoint, cosArg_expPoint]
    refine (Real.abs_cos_le_one _).trans_lt ?_
    rcases hσ with rfl | rfl <;> simp

theorem meetsEveryRegion_marked : MeetsEveryRegion lowerSet upperSet marked := by
  intro q hq
  rcases lt_or_gt_of_ne (mem_compl_iUnion_iff.1 hq) with h | h
  · rcases le_total 0 (cosArg (q : ℂ)) with hc | hc
    · exact ⟨centre false, Or.inl rfl, centre_mem_component false
        (by simpa [bigonSign, abs_of_nonneg hc] using h)⟩
    · exact ⟨centre true, Or.inr (Or.inl rfl), centre_mem_component true
        (by simpa [bigonSign, abs_of_nonpos hc] using h)⟩
  · rcases le_total 0 (logRadius (q : ℂ)) with hu | hu
    · refine ⟨expPoint (5 : ℝ), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      have := outer_mem_component (σ := 1) (Or.inl rfl)
        (by simpa [abs_of_nonneg hu] using h)
      simpa using this
    · refine ⟨expPoint (-5 : ℝ), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      have := outer_mem_component (σ := -1) (Or.inr rfl)
        (by simpa [abs_of_nonpos hu] using h)
      simpa using this

/-- **The data.** -/
theorem exists_data (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper),
      T.nearDiagonal = entry ⁻¹' fixedPart ε ∧
      ∀ (p : Equator) (v w : ℂ),
        T.metric.inner p (Complex.I * v) (Complex.I * w) = T.metric.inner p v w := by
  have : LocallyCompactSpace Equator := ChartedSpace.locallyCompactSpace ℂ Equator
  have : SecondCountableTopology Equator :=
    inferInstanceAs (SecondCountableTopology ↥({0}ᶜ : Set ℂ))
  obtain ⟨g, hg⟩ := FloerAnalysis.Diag.exists_hermitianMetric (S := Equator)
  set V : Set (SymmetricProductSpace Equator 1) := entry ⁻¹' fixedPart ε
  have hV : IsOpen V :=
    (isOpen_fixedPart ε).preimage PointPath.singleDiffeo.symm.continuous
  have hmem : ∀ p : Fin 1 → Equator, SymmetricProductSpace.mk p ∈ V ↔ p 0 ∈ fixedPart ε :=
    fun p => by rw [mk_eq_single, mem_preimage, entry_single]
  have hoff : ∀ q ∈ marked, |logRadius (q : ℂ)| ≠ |cosArg (q : ℂ)| := fun q hq =>
    closure_fixedPart hε4 (subset_closure (marked_subset hε hq))
  have hcl : Disjoint (closure V) (torus lowerSet ∪ torus upperSet) := by
    refine disjoint_left.2 fun x hx hxT => ?_
    have hx' : entry x ∈ closure (fixedPart ε) :=
      Continuous.closure_preimage_subset PointPath.singleDiffeo.symm.continuous _ hx
    refine mem_compl_iUnion_iff.2 (closure_fixedPart hε4 hx') ?_
    rcases hxT with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
      rw [mk_eq_single, entry_single] <;> refine mem_iUnion.2 ⟨0, ?_⟩
    exacts [Or.inl (hp 0), Or.inr (hp 0)]
  have hinj : SymmetricProductSpace.mk '' {p : Fin 1 → Equator | ¬ Function.Injective p} ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  refine ⟨⟨marked, V, g, ⟨_, ⟨⟨?_, ?_, hV, hinj, ?_, hcl.mono_left subset_closure, hg⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hinj g⟩⟩,
    meetsEveryRegion_marked, ?_, hcl⟩, rfl, hg⟩
  · exact (((finite_singleton _).insert _).insert _).insert _
  · exact disjoint_left.2 fun q hq h => mem_compl_iUnion_iff.2 (hoff q hq) h
  · rintro _ ⟨p, ⟨k, hk⟩, rfl⟩
    rw [Subsingleton.elim (α := Fin 1) k 0] at hk
    exact (hmem p).2 (marked_subset hε hk)
  · refine ⟨(Subtype.val : Equator → ℂ) ⁻¹'
      (closedBall (0 : ℂ) (Real.exp 4) \ ball 0 (Real.exp (-4))), ?_,
      fun (p : Fin 1 → Equator) ⟨k, hk⟩ => ?_⟩
    · refine (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff ?_).2
        ((isCompact_closedBall _ _).diff isOpen_ball)
      rintro v ⟨-, hv⟩
      exact ⟨⟨v, fun h0 => hv (by
        rw [show v = 0 from h0]; exact mem_ball_self (Real.exp_pos _))⟩, rfl⟩
    · rw [Subsingleton.elim (α := Fin 1) k 0] at hk
      refine (hmem p).2 (Or.inl (show 4 < |logRadius (p 0 : ℂ)| from ?_))
      have hn : 0 < ‖((p 0 : Equator) : ℂ)‖ := norm_pos_iff.2 (Equator.ne_zero _)
      replace hk : ¬(((p 0 : Equator) : ℂ) ∈ closedBall (0 : ℂ) (Real.exp 4) ∧
        ((p 0 : Equator) : ℂ) ∉ ball (0 : ℂ) (Real.exp (-4))) := hk
      rw [mem_closedBall_zero_iff, mem_ball_zero_iff] at hk
      rw [logRadius, lt_abs, Real.lt_log_iff_exp_lt hn, lt_neg, Real.log_lt_iff_lt_exp hn]
      by_cases h : ‖((p 0 : Equator) : ℂ)‖ ≤ Real.exp 4
      · exact Or.inr (not_not.1 fun h' => hk ⟨h, h'⟩)
      · exact Or.inl (not_le.1 h)

/-- **A rounded path**: data and a diffeomorphism whose pulled-back structure is a path of
them. -/
theorem exists_roundedPath :
    ∃ (Φ : Equator ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Equator)
      (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)) (J : T.Path),
      J.1 = PointPath.pullPath Φ ∧
      (∀ w : Equator, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w : ℂ →L[ℝ] ℂ).det) ∧
      (∀ w : Equator, cosArg (Φ w : ℂ) = cosArg (w : ℂ)) ∧
      (∀ (w : Equator) (a : ℝ), a = 1 ∨ a = -1 → (logRadius (w : ℂ) = a * cosArg (w : ℂ) ↔
        Complex.normSq ((Φ w : ℂ) - a) = 2)) ∧
      ∀ w : Equator, 5 ≤ logRadius (w : ℂ) ^ 2 → Φ w = w := by
  obtain ⟨ε, Φ, hε, hε4, hdet, hcos, hround, hfix⟩ := exists_roundDiffeo
  obtain ⟨T, hT, hg⟩ := exists_data hε hε4
  have h := PointPath.isNearlySymmetricPathFor_pullPath Φ hdet (isOpen_fixedPart ε)
    (fun z hz => hfix z (mem_fixedPart_cond hz)) (g := T.metric) hg
  rw [← hT] at h
  obtain ⟨F, hD, -⟩ := T.exists_isNearlySymmetric
  exact ⟨Φ, T, ⟨PointPath.pullPath Φ, ⟨h, fun _ _ => ⟨hD, h⟩⟩, fun _ => rfl⟩, rfl, hdet, hcos,
    hround,
    fun w hw => hfix w (Or.inl hw)⟩

end FloerTheory.SuturedShellSigns.RoundedData
