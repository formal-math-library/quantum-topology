/-
Sequences of fields with bounded curvatures have conjugate subsequences.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Patching.Cocycle

/-!
# Bounded curvature leaves finitely many structures

On a framed three-manifold let fields agree outside a compact set, let the curvatures of
one-forms of them be bounded in `L²` on compact sets and let the one-forms be boundedly close
where the fields agree.  Then infinitely many of the fields are conjugate to one of them, by maps
which are trivial outside a compact set and move the one-forms boundedly in `L²` on the whole
manifold.  The proof is local: balls of charts, the inequality of Poincaré and an integer
cocycle.

## Main results

* `SeibergWitten.Cylinder.exists_infinite_conjugate`: the subsequence.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] in
/-- Small double balls of the chart at a point lie in a given neighbourhood. -/
private theorem exists_radius {U : Set M} {x : M} (hU : U ∈ 𝓝 x) :
    ∃ σ : ℝ, 0 < σ ∧ chartPatch I x (extChartAt I x x) (2 * σ) ⊆ U ∧
      Metric.closedBall (extChartAt I x x) (3 * σ) ⊆ (extChartAt I x).target := by
  have h1 : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U ∈ 𝓝 (extChartAt I x x) :=
    inter_mem ((isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x))
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv]))
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  refine ⟨r / 3, by positivity, fun y hy => ?_, ?_⟩
  · have h2 := (hrU (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.ball_subset_closedBall hy.2))).2
    rwa [mem_preimage, (extChartAt I x).left_inv hy.1] at h2
  · exact (Metric.closedBall_subset_closedBall (by linarith)).trans (hrU.trans inter_subset_left)

omit [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The centre of a ball of a chart lies in it. -/
private theorem mem_chartPatch_self (x : M) {s : ℝ} (hs : 0 < s) :
    x ∈ chartPatch I x (extChartAt I x x) s :=
  ⟨mem_extChartAt_source x, Metric.mem_ball_self hs⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The curvature of a smooth one-form is continuous. -/
private theorem continuous_curvature [CompleteSpace E] {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {a : M → Fin 3 → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (i j : Fin 3) :
    Continuous fun x => curvature he u x (a x) (fun m => frameDeriv e m a x) i j := by
  have hei : ∀ m, ContMDiff I I.tangent ∞ fun x => (⟨x, e m x⟩ : TangentBundle I M) := fun m =>
    contMDiff_totalSpace_of_isLocalFrameOn he m
  have h1 := (contMDiff_frameDeriv (hei i) hu).continuous
  have h2 := (contMDiff_frameDeriv (hei j) hu).continuous
  have h3 := hu.continuous
  have h4 := (contMDiff_frameDeriv (hei i) ha).continuous
  have h5 := (contMDiff_frameDeriv (hei j) ha).continuous
  have h6 := ha.continuous
  have h7 : ∀ k, Continuous (structureFunction he i j k) := fun k =>
    (contMDiff_structureFunction he i j k).continuous
  simp only [curvature, dotProduct, cross_apply, Fin.sum_univ_three]
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- A cover of the part outside a closed set `F ⊆ V` by finitely many small balls of charts, each
labelled by a large one, such that a small ball meeting another one has its double in the large
ball of the other, and in `V` if it meets the interior of `F`. -/
private theorem exists_patching_cover {V F : Set M} (hV : IsOpen V) (hF : IsClosed F)
    (hFV : F ⊆ V) (hK : IsCompact (interior F)ᶜ) :
    ∃ (t t' : Finset M) (s σ : M → ℝ) (lab : M → M),
      (∀ y, 0 < s y ∧ Metric.closedBall (extChartAt I y y) (3 * s y) ⊆ (extChartAt I y).target) ∧
      (∀ x, 0 < σ x ∧ Metric.closedBall (extChartAt I x x) (3 * σ x) ⊆ (extChartAt I x).target) ∧
      (∀ c : ↥t', lab c ∈ t ∧ chartPatch I (c : M) (extChartAt I (c : M) c) (2 * σ c) ⊆
        chartPatch I (lab c) (extChartAt I (lab c) (lab c)) (s (lab c))) ∧
      (interior F)ᶜ ⊆ ⋃ x ∈ t', chartPatch I x (extChartAt I x x) (σ x) ∧
      (∀ c : ↥t', (chartPatch I (c : M) (extChartAt I (c : M) c) (σ c) ∩ interior F).Nonempty →
        chartPatch I (c : M) (extChartAt I (c : M) c) (2 * σ c) ⊆ V) ∧
      ∀ c d : ↥t', (chartPatch I (c : M) (extChartAt I (c : M) c) (σ c) ∩
        chartPatch I (d : M) (extChartAt I (d : M) d) (σ d)).Nonempty →
          chartPatch I (c : M) (extChartAt I (c : M) c) (2 * σ c) ⊆
            chartPatch I (lab d) (extChartAt I (lab d) (lab d)) (s (lab d)) := by
  classical
  set p : M → E := fun x => extChartAt I x x
  -- the large balls
  choose s hs hs3 using fun y : M =>
    let ⟨σ, h1, _, h3⟩ := exists_radius (I := I) (univ_mem (f := 𝓝 y)); (⟨σ, h1, h3⟩ :
      ∃ σ : ℝ, 0 < σ ∧ Metric.closedBall (extChartAt I y y) (3 * σ) ⊆ (extChartAt I y).target)
  set B : M → ℝ → Set M := fun y r => chartPatch I y (p y) r
  set D : M → Set M := fun y => (extChartAt I y).symm '' Metric.closedBall (p y) (s y / 2)
  have hsub : ∀ y r, r ≤ 3 * s y → Metric.closedBall (p y) r ⊆ (extChartAt I y).target :=
    fun y r h => (Metric.closedBall_subset_closedBall h).trans (hs3 y)
  have hDc : ∀ y, IsCompact (D y) := fun y =>
    isCompact_image_closedBall y (hsub y _ (by linarith [hs y]))
  have hDB : ∀ y, D y ⊆ B y (s y) := by
    rintro y _ ⟨z, hz, rfl⟩
    have hzT := hsub y _ (by linarith [hs y]) hz
    refine ⟨(extChartAt I y).map_target hzT, ?_⟩
    rw [mem_preimage, (extChartAt I y).right_inv hzT]
    exact Metric.closedBall_subset_ball (by linarith [hs y]) hz
  obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover (fun y => B y (s y / 2)) fun y _ =>
    (isOpen_chartPatch y _ _).mem_nhds (mem_chartPatch_self y (half_pos (hs y)))
  have hlab : ∀ x : M, ∃ y : M, x ∈ (interior F)ᶜ → y ∈ t ∧ x ∈ B y (s y / 2) := fun x => by
    by_cases hx : x ∈ (interior F)ᶜ
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htK hx)
      exact ⟨y, fun _ => ⟨hy, hxy⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose lab hlab using hlab
  -- the small balls
  set U : M → Set M := fun x => B (lab x) (s (lab x) / 2) ∩ (if x ∈ F then V else Fᶜ) ∩
    ⋂ y ∈ t, if x ∈ D y then B y (s y) else (D y)ᶜ
  have hsmall : ∀ x : M, ∃ σ : ℝ, 0 < σ ∧ (x ∈ (interior F)ᶜ → B x (2 * σ) ⊆ U x) ∧
      Metric.closedBall (p x) (3 * σ) ⊆ (extChartAt I x).target := by
    intro x
    by_cases hx : x ∈ (interior F)ᶜ
    · have hUn : U x ∈ 𝓝 x := by
        refine inter_mem (inter_mem ((isOpen_chartPatch _ _ _).mem_nhds (hlab x hx).2) ?_) ?_
        · by_cases hxF : x ∈ F
          · rw [if_pos hxF]
            exact hV.mem_nhds (hFV hxF)
          · rw [if_neg hxF]
            exact hF.isOpen_compl.mem_nhds hxF
        · refine (biInter_finset_mem t).2 fun y _ => ?_
          by_cases hxy : x ∈ D y
          · rw [if_pos hxy]
            exact (isOpen_chartPatch _ _ _).mem_nhds (hDB y hxy)
          · rw [if_neg hxy]
            exact (hDc y).isClosed.isOpen_compl.mem_nhds hxy
      obtain ⟨σ, h1, h2, h3⟩ := exists_radius (I := I) hUn
      exact ⟨σ, h1, fun _ => h2, h3⟩
    · obtain ⟨σ, h1, -, h3⟩ := exists_radius (I := I) (univ_mem (f := 𝓝 x))
      exact ⟨σ, h1, fun h => absurd h hx, h3⟩
  choose σ hσ hσU hσ3 using hsmall
  obtain ⟨t', ht', ht'K⟩ := hK.elim_nhds_subcover (fun x => B x (σ x)) fun x _ =>
    (isOpen_chartPatch x _ _).mem_nhds (mem_chartPatch_self x (hσ x))
  have hcU : ∀ c : ↥t', B c (2 * σ c) ⊆ U c := fun c => hσU c (ht' c c.2)
  have hlabt : ∀ c : ↥t', lab c ∈ t := fun c => (hlab c (ht' c c.2)).1
  have hBB : ∀ c : ↥t', B c (σ c) ⊆ B c (2 * σ c) := fun c =>
    chartPatch_mono _ _ (by linarith [hσ (c : M)])
  refine ⟨t, t', s, σ, lab, fun y => ⟨hs y, hs3 y⟩, fun x => ⟨hσ x, hσ3 x⟩,
    fun c => ⟨hlabt c, fun x hx =>
      chartPatch_mono _ _ (by linarith [hs (lab c)]) (hcU c hx).1.1⟩, ht'K, ?_, ?_⟩
  · rintro c ⟨x, hxc, hxd⟩ y hy
    have h1 := (hcU c (hBB c hxc)).1.2
    have h2 := (hcU c hy).1.2
    by_cases hcF : (c : M) ∈ F
    · rwa [if_pos hcF] at h2
    · rw [if_neg hcF] at h1
      exact absurd (interior_subset hxd) h1
  · rintro c d ⟨x, hxc, hxd⟩ y hy
    have hxD : x ∈ D (lab d) := chartPatch_subset_image _ _ _ (hcU d (hBB d hxd)).1.1
    have h1 := mem_iInter₂.1 (hcU c (hBB c hxc)).2 (lab d) (hlabt d)
    have h2 := mem_iInter₂.1 (hcU c hy).2 (lab d) (hlabt d)
    by_cases hcD : (c : M) ∈ D (lab d)
    · rwa [if_pos hcD] at h2
    · rw [if_neg hcD] at h1
      exact absurd hxD h1

/-- **Fields with bounded curvatures have conjugate subsequences**: infinitely many of them are
conjugate to one of them, trivially outside a compact set, and the one-forms move boundedly in
`L²`. -/
theorem exists_infinite_conjugate [SigmaCompactSpace M] {V F : Set M} (hV : IsOpen V)
    (hF : IsClosed F) (hFV : F ⊆ V) (hK : IsCompact (interior F)ᶜ)
    {u : ℕ → (x : M) → TangentSpace I x}
    (hu : ∀ k, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he (u k)))
    (hu1 : ∀ k x, direction he (u k) x ⬝ᵥ direction he (u k) x = 1)
    {a : ℕ → M → Fin 3 → ℝ} (ha : ∀ k, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (a k))
    (hdir : ∀ k, ∀ x ∈ V, direction he (u k) x = direction he (u 0) x)
    (hcurv : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ k, eLpNorm (fun x (l : Fin 3) =>
      curvature he (u k) x (a k x) (fun i => frameDeriv e i (a k) x) (l + 1) (l + 2)) 2
        ((frameVolume e).restrict K) ≤ C)
    (hform : ∃ C : ℝ≥0, ∀ k,
      eLpNorm (fun x i => a k x i - a 0 x i) 2 ((frameVolume e).restrict V) ≤ C) :
    ∃ (S : Set ℕ) (j : ℕ) (L : Set M) (C : ℝ≥0), S.Infinite ∧ j ∈ S ∧ IsCompact L ∧
      ∀ k ∈ S, ∃ g : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
        (∀ x ∉ L, g x = 1) ∧
        (∀ x, imQ (direction he (u j) x) = star (g x) * imQ (direction he (u k) x) * g x) ∧
        eLpNorm (fun x i => a k x i + conjugationForm he (u k) g x i - a j x i) 2
          (frameVolume e) ≤ C := by
  classical
  obtain ⟨Cf, hCf⟩ := hform
  set p : M → E := fun x => extChartAt I x x
  obtain ⟨t, t', s, σ, lab, hst, hσt, hlab, ht'K, hmeetF, hmeetd⟩ :=
    exists_patching_cover (I := I) hV hF hFV hK
  set B : M → ℝ → Set M := fun y r => chartPatch I y (p y) r
  have hs := fun y => (hst y).1
  have hs3 := fun y => (hst y).2
  have hσ := fun x => (hσt x).1
  have hσ3 := fun x => (hσt x).2
  have hlabt : ∀ c : ↥t', lab c ∈ t := fun c => (hlab c).1
  have hBB : ∀ c : ↥t', B c (σ c) ⊆ B c (2 * σ c) := fun c =>
    chartPatch_mono _ _ (by linarith [hσ (c : M)])
  have hsub : ∀ y r, r ≤ 3 * s y → Metric.closedBall (p y) r ⊆ (extChartAt I y).target :=
    fun y r h => (Metric.closedBall_subset_closedBall h).trans (hs3 y)
  set O : Option ↥t' → Set M := fun c => c.elim (interior F) fun c => B c (σ c)
  set W : Option ↥t' → Set M := fun c => c.elim V fun c => B (lab c) (s (lab c))
  have hOW : ∀ c, O c ⊆ W c := fun c => by
    rcases c with _ | c
    · exact interior_subset.trans hFV
    · exact (hBB c).trans (hlab c).2
  have hmeet : ∀ (c : ↥t') d, (O (some c) ∩ O d).Nonempty → B c (2 * σ c) ⊆ W d := by
    rintro c (_ | d) h
    exacts [hmeetF c h, hmeetd c d h]
  -- the conjugations
  choose Cb hCb using fun y => exists_chartPatch_bounded_conjugation he y (hs y) (hs3 y)
  choose Cc hCc using fun y : M =>
    hcurv _ (isCompact_image_closedBall y (hsub y (2 * s y) (by linarith [hs y])))
  set Fk : ℕ → M → Fin 3 → ℝ := fun k x l =>
    curvature he (u k) x (a k x) (fun i => frameDeriv e i (a k) x) (l + 1) (l + 2)
  choose g hg hg1 hgu hgb using fun k y =>
    hCb y (u k) (u 0) (hu k) (hu1 k) (hu 0) (hu1 0) (a k) (a 0) (ha k) (ha 0)
  set G : ℕ → Option ↥t' → M → ℍ[ℝ] := fun k c => c.elim (fun _ => 1) fun c => g k (lab c)
  have hG : ∀ k c, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (G k c) := fun k c => by
    rcases c with _ | c
    exacts [contMDiff_const, hg k _]
  have hG1 : ∀ k c x, normSq (G k c x) = 1 := fun k c x => by
    rcases c with _ | c
    exacts [map_one _, hg1 k _ x]
  have hGu : ∀ k c, ∀ x ∈ W c,
      imQ (direction he (u 0) x) = star (G k c x) * imQ (direction he (u k) x) * G k c x := by
    intro k c x hx
    rcases c with _ | c
    · simp [G, hdir k x hx]
    · exact hgu k _ x hx
  set CG : ℝ≥0 := Cf + ∑ y ∈ t, Cb y * (2 * Cc y)
  have hCG : ∀ k c, eLpNorm
      (fun x i => a k x i + conjugationForm he (u k) (G k c) x i - a 0 x i) 2
      ((frameVolume e).restrict (W c)) ≤ CG := by
    intro k c
    rcases c with _ | c
    · refine le_trans (le_of_eq ?_) ((hCf k).trans (by exact_mod_cast le_add_right le_rfl))
      exact congrArg (eLpNorm · 2 _) (funext fun x => funext fun i => by
        simp [G, conjugationForm_one])
    · refine (hgb k (lab c)).trans (le_trans ?_ (ENNReal.coe_le_coe.2 ((Finset.single_le_sum
        (f := fun y => Cb y * (2 * Cc y)) (fun _ _ => zero_le) (hlabt c)).trans
          le_add_self)))
      rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat, two_mul (Cc (lab c) : ℝ≥0∞)]
      refine mul_le_mul' le_rfl ((eLpNorm_mono_measure _ (Measure.restrict_mono
        (chartPatch_subset_image _ _ _) le_rfl)).trans ?_)
      have hm : ∀ k, Continuous (Fk k) := fun k => continuous_pi fun l =>
        continuous_curvature (hu k) (ha k) _ _
      rw [show (fun x (l : Fin 3) =>
        curvature he (u k) x (a k x) (fun i => frameDeriv e i (a k) x) (l + 1) (l + 2) -
          curvature he (u 0) x (a 0 x) (fun i => frameDeriv e i (a 0) x) (l + 1) (l + 2)) =
            Fk k - Fk 0 from rfl]
      refine (eLpNorm_sub_le (hm k).aestronglyMeasurable (hm 0).aestronglyMeasurable
        (by norm_num)).trans (add_le_add ?_ ?_)
      exacts [hCc (lab c) k, hCc (lab c) 0]
  -- the angles
  choose Cp hCp using fun x => exists_chartPatch_phase he x (hσ x) (hσ3 x)
  set Cφ : ℝ≥0 := ∑ x ∈ t', Cp x * (1 + 2 * CG)
  have hangle : ∀ k (c : ↥t') d, ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
      (∀ x ∈ O (some c) ∩ O d,
        G k d x = G k (some c) x * phaseQuat (direction he (u 0) x) (φ x)) ∧
      eLpNorm φ 2 ((frameVolume e).restrict (O (some c) ∩ O d)) ≤ Cφ := by
    intro k c d
    by_cases hne : (O (some c) ∩ O d).Nonempty
    · have hc2 : B c (2 * σ c) ⊆ W (some c) := (hlab c).2
      obtain ⟨φ, hφ, hφe, hφb⟩ := hCp c (u k) (u 0) (hu k) (hu 0) (hu1 k) (hu1 0)
        (G k (some c)) (G k d) (hG k _) (hG k _) (hG1 k _) (hG1 k _)
        (fun x hx => hGu k _ x (hc2 hx)) (fun x hx => hGu k _ x (hmeet c d hne hx))
      refine ⟨φ, hφ, fun x hx => (hφe x hx.1).1, ?_⟩
      refine ((eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans
        hφb).trans (le_trans ?_ (ENNReal.coe_le_coe.2 (Finset.single_le_sum
          (f := fun x => Cp x * (1 + 2 * CG)) (fun _ _ => zero_le) c.2)))
      rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one, ENNReal.coe_ofNat,
        two_mul (CG : ℝ≥0∞)]
      refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
      have hm : ∀ d, Continuous fun x i =>
          a k x i + conjugationForm he (u k) (G k d) x i - a 0 x i := fun d =>
        (((ha k).add (contMDiff_conjugationForm (hu k) (hG k d))).sub (ha 0)).continuous
      refine le_trans (le_of_eq ?_) ((eLpNorm_sub_le (hm d).aestronglyMeasurable
        (hm (some c)).aestronglyMeasurable (by norm_num)).trans (add_le_add
          ((eLpNorm_mono_measure _ (Measure.restrict_mono ((hBB c).trans (hmeet c d hne))
            le_rfl)).trans (hCG k d))
          ((eLpNorm_mono_measure _ (Measure.restrict_mono ((hBB c).trans hc2) le_rfl)).trans
            (hCG k (some c)))))
      exact congrArg (eLpNorm · 2 _) (funext fun x => funext fun i => by
        simp only [Pi.sub_apply]
        ring)
    · refine ⟨fun _ => 0, contMDiff_const, fun x hx => absurd ⟨x, hx⟩ hne, ?_⟩
      simp
  choose Φ hΦ hΦe hΦb using hangle
  set φ : ℕ → Option ↥t' → Option ↥t' → M → ℝ := fun k c d =>
    c.elim (d.elim (fun _ => 0) fun d x => -Φ k d none x) fun c => Φ k c d
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ O
    (fun c => by rcases c with _ | c; exacts [isOpen_interior, isOpen_chartPatch _ _ _])
    (fun x _ => by
      by_cases hx : x ∈ interior F
      · exact mem_iUnion.2 ⟨none, hx⟩
      · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht'K hx)
        exact mem_iUnion.2 ⟨some ⟨y, hy⟩, hxy⟩)
  have hσc : ∀ c : ↥t', IsCompact ((extChartAt I (c : M)).symm ''
      Metric.closedBall (p c) (σ c)) := fun c => isCompact_image_closedBall _
    ((Metric.closedBall_subset_closedBall (by linarith [hσ (c : M)])).trans (hσ3 c))
  have hρc : ∀ c : ↥t', IsCompact (tsupport (ρ (some c))) := fun c =>
    (hσc c).of_isClosed_subset (isClosed_tsupport _)
      ((hρ (some c)).trans (chartPatch_subset_image _ _ _))
  obtain ⟨S, j, C, hS, hj, hk⟩ := exists_infinite_conjugate_of_cover hu hu1 ha ρ
    (O := O) (fun c => by rcases c with _ | c; exacts [isOpen_interior, isOpen_chartPatch _ _ _])
    hρ hρc hG hG1 (fun k x => rfl) (fun k c x hx => hGu k c x (hOW c hx))
    (φ := φ) (fun k c d => by
      rcases c with _ | c
      · rcases d with _ | d
        exacts [contMDiff_const, (hΦ k d none).neg]
      · exact hΦ k c d)
    (fun k x => rfl)
    (fun k c d x hx => by
      rcases c with _ | c
      · rcases d with _ | d
        · simp [φ]
        · rw [hΦe k d none x ⟨hx.2, hx.1⟩, mul_assoc]
          simp only [φ, Option.elim_none, Option.elim_some]
          rw [← phaseQuat_add (hu1 0 x), add_neg_cancel, phaseQuat_zero, mul_one]
      · exact hΦe k c d x hx)
    (C := CG + Cφ) (fun k c => ((eLpNorm_mono_measure _
      (Measure.restrict_mono (hOW c) le_rfl)).trans (hCG k c)).trans
        (by exact_mod_cast le_add_right le_rfl))
    (fun k c d => by
      refine le_trans ?_ (ENNReal.coe_le_coe.2 (le_add_self : Cφ ≤ CG + Cφ))
      rcases c with _ | c
      · rcases d with _ | d
        · simp [φ]
        · rw [inter_comm]
          exact le_trans (le_of_eq (eLpNorm_neg _ _ _)) (hΦb k d none)
      · exact hΦb k c d)
  refine ⟨S, j, ⋃ c : ↥t', tsupport (ρ (some c)), C, hS, hj, isCompact_iUnion hρc, fun k hk' => ?_⟩
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := hk k hk'
  exact ⟨g, h1, h2, fun x hx => h3 x fun c hc => hx (mem_iUnion.2 ⟨c, hc⟩), h4, h5⟩

end SeibergWitten.Cylinder

end
