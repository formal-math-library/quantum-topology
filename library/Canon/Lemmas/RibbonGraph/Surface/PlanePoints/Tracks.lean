/-
The morphisms of skein categories of the plane traced by moving configurations of framed points.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Family
import Canon.Lemmas.RibbonGraph.Surface.IsotopyMotion
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FrameMotion
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PieceIsotopy
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Strands

/-!
# Tracks of moving configurations

Finitely many framed points of the plane with distinct positions that move smoothly, standing
still near the two ends of the time, trace a diagram. Its morphism of the skein category of the
plane depends on the motion only up to smooth homotopies with fixed ends; tracks compose, and
the track of points that stand still is the identity.

## Main definitions

* `RibbonGraphB.IsFramePath`: the motions.
* `RibbonGraphB.framedPoints`: the points, coloured and outgoing.
* `RibbonGraphB.SkeinCat.frameTrack`: the morphism of a motion.

## Main statements

* `RibbonGraphB.SkeinCat.homMk_eq_frameTrack`: it is the morphism of every diagram with the
  figure of the strands.
* `RibbonGraphB.SkeinCat.frameTrack_eq_of_homotopy`: homotopic motions have the same track.
* `RibbonGraphB.SkeinCat.frameTrack_comp`, `frameTrack_eq_id`: composition and identities.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {n : ℕ}

/-- Finitely many moving framed points of the plane: at the times in `[0, 1]` the vectors are not
zero and the positions are distinct, and near the ends the points stand still. -/
structure IsFramePath (x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (x i)
  snd_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (x i t).2 ≠ 0
  injective : ∀ t ∈ Icc (0 : ℝ) 1, Injective fun i => (x i t).1
  bottom : ∀ i, ∀ᶠ t in 𝓝 0, x i t = x i 0
  top : ∀ i, ∀ᶠ t in 𝓝 1, x i t = x i 1

/-- A scale at which moving squares at the points stay apart. -/
theorem IsFramePath.exists_scale {x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsFramePath x) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ
      (Metric.closedBall ((1 / 2, 1 / 2) : ℝ × ℝ) 1 ×ˢ
        Metric.closedBall ((1 / 2, 1 / 2) : ℝ × ℝ) 1), ∀ i j, i ≠ j →
      planeFrame ((x i z.1).1, c • (x i z.1).2) z.2.1 ≠
        planeFrame ((x j z.1).1, c • (x j z.1).2) z.2.2 := by
  -- a scale at which the moving squares stay apart
  have hscale : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ
      (Metric.closedBall ((1 / 2, 1 / 2) : ℝ × ℝ) 1 ×ˢ
        Metric.closedBall ((1 / 2, 1 / 2) : ℝ × ℝ) 1), ∀ i j, i ≠ j →
      planeFrame ((x i z.1).1, c • (x i z.1).2) z.2.1 ≠
        planeFrame ((x j z.1).1, c • (x j z.1).2) z.2.2 := by
    refine (isCompact_Icc.prod ((isCompact_closedBall _ 1).prod
      (isCompact_closedBall _ 1))).eventually_forall_of_forall_eventually fun z hz => ?_
    have hc1 : ∀ i, Continuous fun q : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        planeFrame ((x i q.2.1).1, q.1 • (x i q.2.1).2) q.2.2.1 := fun i => by
      have := (hx.contDiff i).continuous
      exact contDiff_uncurry_planeFrame.continuous.comp
        (f := fun q : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
          (((x i q.2.1).1, q.1 • (x i q.2.1).2), q.2.2.1)) (by fun_prop)
    have hc2 : ∀ i, Continuous fun q : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        planeFrame ((x i q.2.1).1, q.1 • (x i q.2.1).2) q.2.2.2 := fun i => by
      have := (hx.contDiff i).continuous
      exact contDiff_uncurry_planeFrame.continuous.comp
        (f := fun q : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
          (((x i q.2.1).1, q.1 • (x i q.2.1).2), q.2.2.2)) (by fun_prop)
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun q h => absurd hij h
    · refine (((hc1 i).prodMk (hc2 j)).continuousAt.eventually
        ((isClosed_diagonal.isOpen_compl).mem_nhds ?_)).mono fun q h _ => h
      simp only [mem_compl_iff, mem_diagonal_iff, zero_smul, planeFrame_zero]
      exact fun h => hij (hx.injective _ hz.1 h)
  obtain ⟨c, hcs, hc⟩ := ((hscale.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Ioi (0 : ℝ))).exists
  exact ⟨c, (mem_Ioi.1 hc).ne', hcs⟩

/-- A time that runs from `0` to `1`, standing still near the ends, and changes no path. -/
theorem IsFramePath.exists_time {x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsFramePath x) :
    ∃ τ : ℝ → ℝ, IsLevelChange τ id 0 1 ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (fun s => x i (τ s)) =ᶠ[𝓝 t] x i := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 ∧
      ∀ i, ∀ s, |s| ≤ δ → x i s = x i 0 ∧ x i (1 - s) = x i 1 := by
    refine ((eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num)).filter_mono
      nhdsWithin_le_nhds).and (Filter.eventually_all.2 fun i => ?_)
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), x i s = x i 0 ∧ x i (1 - s) = x i 1 :=
      (hx.bottom i).and ((((continuous_const.sub continuous_id).tendsto' (0 : ℝ) 1 (sub_zero 1)) :
        Tendsto (fun s : ℝ => 1 - s) (𝓝 0) (𝓝 1)).eventually (hx.top i))
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 h1
    exact ((eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds).mono fun δ hδ s hs =>
      hball (by simpa [Real.dist_eq] using hs.trans_lt hδ)
  obtain ⟨δ, ⟨hδ4, hδx⟩, hδ : δ ∈ Ioi (0 : ℝ)⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [mem_Ioi] at hδ
  set S : ℝ → ℝ := fun h => h * Real.smoothTransition ((2 * h - δ) / δ) with hS
  have hSlow : ∀ h, h ≤ δ / 2 → S h = 0 := fun h hh => by
    rw [hS]
    simp only [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show 2 * h - δ ≤ 0 by linarith) hδ.le), mul_zero]
  have hShigh : ∀ h, δ ≤ h → S h = h := fun h hh => by
    rw [hS]
    simp only [Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hδ).2 (show 1 * δ ≤ 2 * h - δ by linarith)), mul_one]
  have hS0 : ∀ h, 0 ≤ S h := fun h => by
    rcases le_total h 0 with hh | hh
    · exact (hSlow h (by linarith)).ge
    · exact mul_nonneg hh (Real.smoothTransition.nonneg _)
  have hSle : ∀ h, 0 ≤ h → S h ≤ h := fun h hh =>
    mul_le_of_le_one_right hh (Real.smoothTransition.le_one _)
  have hSs : ContDiff ℝ ∞ S :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const δ))
  set τ : ℝ → ℝ := fun h => if h ≤ 1 / 2 then S h else 1 - S (1 - h) with hτ
  have hmid : ∀ h, δ ≤ h → h ≤ 1 - δ → τ h = h := fun h h1 h2 => by
    rw [hτ]
    dsimp only
    split_ifs
    · exact hShigh h h1
    · rw [hShigh (1 - h) (by linarith)]
      ring
  have hτs : ContDiff ℝ ∞ τ := by
    refine contDiff_iff_contDiffAt.2 fun h => ?_
    rcases lt_trichotomy h (1 / 2) with hh | hh | hh
    · exact hSs.contDiffAt.congr_of_eventuallyEq
        ((eventually_lt_nhds hh).mono fun s hs => if_pos hs.le)
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show δ < h by linarith) (show h < 1 - δ by linarith)] with s hs
      exact hmid s hs.1.le hs.2.le
    · exact (contDiff_const.sub (hSs.comp (contDiff_const.sub contDiff_id))).contDiffAt
        |>.congr_of_eventuallyEq ((eventually_gt_nhds hh).mono fun s hs => if_neg hs.not_ge)
  have hτI : ∀ h, τ h ∈ Icc (0 : ℝ) 1 := fun h => by
    rw [hτ]
    dsimp only
    split_ifs with hh
    · refine ⟨hS0 h, ?_⟩
      rcases le_total h 0 with h0 | h0
      · rw [hSlow h (by linarith)]
        exact zero_le_one
      · linarith [hSle h h0]
    · refine ⟨?_, by linarith [hS0 (1 - h)]⟩
      rcases le_total (1 - h) 0 with h0 | h0
      · rw [hSlow _ (by linarith), sub_zero]
        exact zero_le_one
      · linarith [hSle _ h0]
  have hL : IsLevelChange τ id 0 1 :=
    { contDiff_time := hτs
      contDiff_height := contDiff_id
      time_mem := hτI
      deriv_height_pos := fun h => by simp
      height_zero := rfl
      height_one := rfl
      time_bottom := (eventually_lt_nhds (show (0 : ℝ) < δ / 2 by linarith)).mono fun h hh => by
        rw [hτ]
        dsimp only
        rw [if_pos (by linarith), hSlow h hh.le]
      time_top := (eventually_gt_nhds (show 1 - δ / 2 < (1 : ℝ) by linarith)).mono fun h hh => by
        rw [hτ]
        dsimp only
        rw [if_neg (by linarith), hSlow (1 - h) (by linarith), sub_zero] }
  have hxτ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (fun s => x i (τ s)) =ᶠ[𝓝 t] x i := fun i t ht => by
    filter_upwards [Ioo_mem_nhds (show -δ < t by linarith [ht.1])
      (show t < 1 + δ by linarith [ht.2])] with s hs
    rcases lt_or_ge s δ with h1 | h1
    · have e : τ s = S s := if_pos (by linarith)
      have h2 : |S s| ≤ δ := by
        rw [abs_of_nonneg (hS0 s)]
        rcases le_total s 0 with h0 | h0
        · rw [hSlow s (by linarith)]
          exact hδ.le
        · linarith [hSle s h0]
      rw [e, (hδx i _ h2).1, (hδx i s (abs_le.2 ⟨hs.1.le, h1.le⟩)).1]
    rcases le_or_gt s (1 - δ) with h2 | h2
    · rw [hmid s h1 h2]
    · have e : τ s = 1 - S (1 - s) := if_neg (by linarith)
      have h3 : |S (1 - s)| ≤ δ := by
        rw [abs_of_nonneg (hS0 _)]
        rcases le_total (1 - s) 0 with h0 | h0
        · rw [hSlow _ (by linarith)]
          exact hδ.le
        · linarith [hSle _ h0]
      have h4 := (hδx i (1 - s) (abs_le.2 ⟨by linarith [hs.2], by linarith⟩)).2
      rw [sub_sub_cancel] at h4
      rw [e, (hδx i _ h3).2, h4]
  exact ⟨τ, hL, hxτ⟩

variable {C : Type u}

/-- Coloured outgoing points at frames. -/
def framedPoints (x : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (a : Fin n → C) :
    Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool) :=
  range fun i => ((⟨(x i).1, (x i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a i, true)

variable [Category.{v} C]

/-- Paths that agree near every time of `[0, 1]` trace the same strand. -/
theorem frameStrand_congr {u u' : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, u =ᶠ[𝓝 t] u') (a : C) : frameStrand u a = frameStrand u' a := by
  refine SurfaceFigure.across_congr _ ?_ fun w hw => (notMem_empty w hw).elim
  rintro _ ⟨b, -, t, ht, x, -, y, -, w, rfl⟩
  refine ((continuousAt_snd.tendsto (x := ((b.1.proj, t) : (ℝ × ℝ) × ℝ))).eventually (h t ht)).mono
    fun q hq => ?_
  simp [levelMap, hq]

/-- The squares of a strand are none and its points are those of the path. -/
theorem fst_eq_of_mem_frameStrand {u : ℝ → (ℝ × ℝ) × (ℝ × ℝ)} {a : C}
    {z : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (frameStrand u a).1) :
    ∃ t ∈ Icc (0 : ℝ) 1, z.1 = ((u t).1, t) := by
  obtain ⟨_, ⟨b, hb, t, ht, x, -, y, -, w, rfl⟩, rfl⟩ := hz
  obtain rfl := mem_singleton_iff.1 hb
  exact ⟨t, ht, Prod.ext (planeFrame_centre _) rfl⟩

theorem frameStrand_snd (u : ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (a : C) : (frameStrand u a).2 = ∅ :=
  image_empty _

/-- The vertical ribbons over framed points are their standing strands. -/
theorem cylinder_eq_iSup_frameStrand {A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    {x : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {a : Fin n → C} (hA : A.pts = framedPoints x a) :
    A.cylinder = ⨆ i, frameStrand (fun _ => x i) (a i) := by
  have hne : ∀ i, (x i).2 ≠ 0 := fun i =>
    A.framing_ne_zero ((⟨(x i).1, (x i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a i, true)
      (by rw [hA]; exact mem_range_self i)
  have hid : levelMap (fun _ : ℝ => (id : ℝ × ℝ → ℝ × ℝ)) id id = id := funext fun _ => rfl
  have h : ∀ i, (SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ))
      (⟨(x i).1, (x i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) trivial (hne i) (a i)
        true).cylinder = frameStrand (fun _ => x i) (a i) := fun i => by
    rw [← cylinder_single_across_eq_frameStrand
      (f := fun _ : ℝ => (id : ℝ × ℝ → ℝ × ℝ)) contMDiff_snd (c := id) contDiff_id
      (contDiff_const (c := x i)) (U := (⊤ : Opens (ℝ × ℝ)))
      (ξ := (⟨(x i).1, (x i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) trivial (hne i) (a i)
      (fun _ => rfl) (fun _ => by rw [mfderiv_id]; rfl), hid,
      SurfaceFigure.across_eq_mapSpace]
    exact (SurfaceFigure.mapSpace_id _).symm
  simp only [← h]
  refine Prod.ext ?_ (by rw [Prod.snd_iSup]; exact (iSup_eq_bot.2 fun _ => rfl).symm)
  rw [Prod.fst_iSup, iSup_eq_iUnion]
  ext z
  simp only [SurfaceBoundary.cylinder, SurfaceBoundary.single, hA, framedPoints, mem_iUnion,
    mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rest⟩
    exact ⟨i, _, rfl, rest⟩
  · rintro ⟨i, b, rfl, rest⟩
    exact ⟨_, ⟨i, rfl⟩, rest⟩

variable [MonoidalCategory C] [RightRigidCategory C]
  {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
  {x y z : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} {a : Fin n → C}

/-- **Motions trace diagrams.** -/
theorem IsFramePath.exists_diagram (hx : IsFramePath x)
    (hA : A.pts = framedPoints (x · 0) a) (hB : B.pts = framedPoints (x · 1) a) :
    ∃ S : SurfaceDiagram (⊤ : Opens (ℝ × ℝ)) A B, S.figure = ⨆ i, frameStrand (x i) (a i) := by
  obtain ⟨c, hc0, hcs⟩ := hx.exists_scale
  set η : Fin n → ℝ → ℝ × ℝ → ℝ × ℝ := fun i t => planeFrame ((x i t).1, c • (x i t).2) with hη
  have hηs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => η i q.1 q.2 := fun i => by
    have := hx.contDiff i
    exact contDiff_uncurry_planeFrame.comp
      (f := fun q : ℝ × (ℝ × ℝ) => (((x i q.1).1, c • (x i q.1).2), q.2)) (by fun_prop)
  have hball : openSquare ⊆ Metric.closedBall ((1 / 2, 1 / 2) : ℝ × ℝ) 1 := by
    rintro q ⟨⟨h0, h1⟩, h2, h3⟩
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq]
    exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hiso : IsEmbeddingIsotopy (piecesMap η) (pieceDomain n) (⊤ : Opens (ℝ × ℝ)) :=
    isEmbeddingIsotopy_piecesMap hηs (fun _ _ _ _ _ => trivial)
      (fun t ht i => (injective_planeFrame (smul_ne_zero hc0 (hx.snd_ne_zero t ht i))).injOn)
      (fun t ht i q _ => by
        have h := det_mfderiv_planeFrame_pos
          (u := ((x i t).1, c • (x i t).2)) (smul_ne_zero hc0 (hx.snd_ne_zero t ht i)) q
        rwa [mfderiv_eq_fderiv] at h)
      fun t ht i j hij => Set.disjoint_left.2 fun _ ⟨p, hp, hpe⟩ ⟨q, hq, hqe⟩ =>
        hcs (t, p, q) ⟨ht, hball hp, hball hq⟩ i j hij (hpe.trans hqe.symm)
  -- the configuration in the pieces
  set b : Fin n → ℝ × ℝ := fun i => pieceUnshift i (1 / 2, 1 / 2) with hb
  have hbp : ∀ i : Fin n, b i ∈ pieceOpens i := fun i =>
    pieceUnshift_mem i (p := (1 / 2, 1 / 2))
      (show ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 by norm_num)
  let X := SurfaceBoundary.juxtaposeFamily (fun i : Fin n => pieceOpens_le_domain i)
    (pairwise_disjoint_pieceOpens n) fun i : Fin n => SurfaceBoundary.single (pieceOpens i)
      (⟨b i, (c⁻¹, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (hbp i)
      (fun h => inv_ne_zero hc0 (congrArg Prod.fst h :)) (a i) true
  have hpt : ∀ t i, piecesMap η t (b i) = (x i t).1 := fun t i => by
    rw [piecesMap_eq t (hbp i), hb, pieceShift_pieceUnshift, hη]
    exact planeFrame_centre _
  have hvec : ∀ t i, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (piecesMap η t) (b i) :
      ℝ × ℝ →L[ℝ] ℝ × ℝ) (c⁻¹, 0) = (x i t).2 := fun t i => by
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (c⁻¹, 0))
      ((mfderiv_piecesMap hηs t (hbp i)).trans (hasFDerivAt_planeFrame _ _).fderiv)).trans ?_
    refine Prod.ext ?_ ?_ <;> simp <;> field_simp
  have himg : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      {E : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C},
      E.pts = framedPoints (x · t) a → hiso.image ht X = E := fun {t} ht E hE => by
    refine SurfaceBoundary.ext_pts ?_
    show (fun e => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (piecesMap η t) e.1, e.2)) ''
      (⋃ i, {((⟨b i, (c⁻¹, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a i, true)}) = _
    rw [hE, image_iUnion, iUnion_congr fun i => image_singleton]
    exact (iUnion_singleton_eq_range _).trans (congrArg range (funext fun i =>
      Prod.ext (TotalSpace.ext (hpt t i) (heq_of_eq (hvec t i))) rfl))
  -- a time that changes nothing
  obtain ⟨τ, hL, hxτ⟩ := hx.exists_time
  rw [← himg (left_mem_Icc.2 zero_le_one) hA, ← himg (right_mem_Icc.2 zero_le_one) hB]
  refine ⟨(SurfaceDiagram.verticals X).mapLevel hiso hL, ?_⟩
  rw [SurfaceDiagram.figure_mapLevel, SurfaceDiagram.isVertical_verticals X,
    SurfaceBoundary.cylinder_juxtaposeFamily, SurfaceFigure.across_iSup]
  refine iSup_congr fun i => ?_
  rw [cylinder_single_across_eq_frameStrand (f := piecesMap η) hiso.contMDiff
    hL.contDiff_time (u := fun s => x i (τ s)) ((hx.contDiff i).comp hL.contDiff_time)
    (U := pieceOpens i) (ξ := (⟨b i, (c⁻¹, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
    (hbp i) (fun h => inv_ne_zero hc0 (congrArg Prod.fst h :)) (a i)
    (fun s => hpt (τ s) i) fun s => hvec (τ s) i]
  exact frameStrand_congr (hxτ i) (a i)

namespace SkeinCat

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The track of a motion between boundaries with its framed points. -/
def frameTrack (hx : IsFramePath x) (hA : A.pts = framedPoints (x · 0) a)
    (hB : B.pts = framedPoints (x · 1) a) : obj k θ A ⟶ obj k θ B :=
  homMk k θ (hx.exists_diagram hA hB).choose

/-- The track is the morphism of every diagram with the figure of the strands. -/
theorem homMk_eq_frameTrack (hx : IsFramePath x) (hA : A.pts = framedPoints (x · 0) a)
    (hB : B.pts = framedPoints (x · 1) a) {S : SurfaceDiagram (⊤ : Opens (ℝ × ℝ)) A B}
    (hS : S.figure = ⨆ i, frameStrand (x i) (a i)) : homMk k θ S = frameTrack k θ hx hA hB :=
  homMk_eq_of_figure_eq k θ ((hx.exists_diagram hA hB).choose_spec.trans hS.symm)

/-- Motions with the same strands have the same track. -/
theorem frameTrack_congr (hx : IsFramePath x) (hA : A.pts = framedPoints (x · 0) a)
    (hB : B.pts = framedPoints (x · 1) a) (hy : IsFramePath y)
    (hA' : A.pts = framedPoints (y · 0) a) (hB' : B.pts = framedPoints (y · 1) a)
    (h : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, x i =ᶠ[𝓝 t] y i) :
    frameTrack k θ hx hA hB = frameTrack k θ hy hA' hB' :=
  homMk_eq_frameTrack k θ hy hA' hB' ((hx.exists_diagram hA hB).choose_spec.trans
    (iSup_congr fun i => frameStrand_congr (h i) _))

/-- Points that stand still trace the identity. -/
theorem frameTrack_eq_id (hx : IsFramePath x) (hA : A.pts = framedPoints (x · 0) a)
    (hA' : A.pts = framedPoints (x · 1) a) (h : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, x i =ᶠ[𝓝 t] fun _ =>
      x i 0) : frameTrack k θ hx hA hA' = 𝟙 (obj k θ A) := by
  refine homMk_eq_id k θ ((hx.exists_diagram hA hA').choose_spec.trans ?_)
  rw [cylinder_eq_iSup_frameStrand hA]
  exact iSup_congr fun i => frameStrand_congr (h i) _

/-- **Tracks compose.** -/
theorem frameTrack_comp (hx : IsFramePath x) (hy : IsFramePath y) (hz : IsFramePath z)
    (hA : A.pts = framedPoints (x · 0) a) (hB : B.pts = framedPoints (x · 1) a)
    (hB' : B.pts = framedPoints (y · 0) a) (hD : D.pts = framedPoints (y · 1) a)
    (hA' : A.pts = framedPoints (z · 0) a) (hD' : D.pts = framedPoints (z · 1) a)
    (h₁ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, x i =ᶠ[𝓝 t] fun s => z i (s / 2))
    (h₂ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, y i =ᶠ[𝓝 t] fun s => z i ((1 + s) / 2)) :
    frameTrack k θ hx hA hB ≫ frameTrack k θ hy hB' hD = frameTrack k θ hz hA' hD' := by
  have key : (hz.exists_diagram hA' hD').choose.figure =
      (hx.exists_diagram hA hB).choose.figure.mapSpace (surfaceSqueeze false) ⊔
        (hy.exists_diagram hB' hD).choose.figure.mapSpace (surfaceSqueeze true) := by
    rw [(hz.exists_diagram hA' hD').choose_spec, (hx.exists_diagram hA hB).choose_spec,
      (hy.exists_diagram hB' hD).choose_spec, ← SurfaceFigure.across_eq_mapSpace,
      ← SurfaceFigure.across_eq_mapSpace, SurfaceFigure.across_iSup, SurfaceFigure.across_iSup,
      ← iSup_sup_eq]
    refine iSup_congr fun i => ?_
    rw [frameStrand_congr (h₁ i) (a i), frameStrand_congr (h₂ i) (a i),
      SurfaceFigure.across_eq_mapSpace, SurfaceFigure.across_eq_mapSpace]
    exact frameStrand_eq_sup_halves (hz.contDiff i) (a i)
  exact homMk_comp_homMk k θ ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

/-- **Homotopic motions have the same track.** The homotopy is smooth and near the ends of the
time it does not move. -/
theorem frameTrack_eq_of_homotopy (w : ℝ → Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ))
    (hw : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => w q.1 i q.2)
    (hwp : ∀ σ ∈ Icc (0 : ℝ) 1, IsFramePath (w σ))
    (hbot : ∀ i, ∀ᶠ t in 𝓝 0, ∀ σ ∈ Icc (0 : ℝ) 1, w σ i t = w 0 i t)
    (htop : ∀ i, ∀ᶠ t in 𝓝 1, ∀ σ ∈ Icc (0 : ℝ) 1, w σ i t = w 0 i t)
    (hA : A.pts = framedPoints (w 0 · 0) a) (hB : B.pts = framedPoints (w 0 · 1) a)
    (hA' : A.pts = framedPoints (w 1 · 0) a) (hB' : B.pts = framedPoints (w 1 · 1) a) :
    frameTrack k θ (hwp 0 (left_mem_Icc.2 zero_le_one)) hA hB =
      frameTrack k θ (hwp 1 (right_mem_Icc.2 zero_le_one)) hA' hB' := by
  classical
  have h₀ := hwp 0 (left_mem_Icc.2 zero_le_one)
  set S₀ := (h₀.exists_diagram hA hB).choose
  have hS₀ : S₀.figure = ⨆ i, frameStrand (w 0 i) (a i) := (h₀.exists_diagram hA hB).choose_spec
  set σ' : ℝ → ℝ := Real.smoothTransition with hσ'
  have hσI : ∀ σ, σ' σ ∈ Icc (0 : ℝ) 1 := fun σ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hσ0 : σ' 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ' 1 = 1 := Real.smoothTransition.one
  -- the cells around the moving points
  set cell : Fin n → Set ((ℝ × ℝ) × ℝ) := fun i => {q | (w 0 i q.2).2 ≠ 0 ∧
    ∀ j, j ≠ i → dist q.1 (w 0 i q.2).1 < dist q.1 (w 0 j q.2).1} with hcell
  have hc0 : ∀ i, Continuous fun q : (ℝ × ℝ) × ℝ => w 0 i q.2 := fun i =>
    (h₀.contDiff i).continuous.comp continuous_snd
  have hcellO : ∀ i, IsOpen (cell i) := fun i => by
    rw [hcell]
    refine IsOpen.inter (isOpen_ne_fun (hc0 i).snd continuous_const) ?_
    show IsOpen {q : (ℝ × ℝ) × ℝ |
      ∀ j, j ≠ i → dist q.1 (w 0 i q.2).1 < dist q.1 (w 0 j q.2).1}
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun j => ?_
    by_cases hji : j ≠ i
    · simp only [iInter_eq_if, if_pos hji]
      exact isOpen_lt (continuous_fst.dist (hc0 i).fst) (continuous_fst.dist (hc0 j).fst)
    · simp only [iInter_eq_if, if_neg hji]
      exact isOpen_univ
  have huniq : ∀ {q i j}, q ∈ cell i → q ∈ cell j → i = j := fun {q i j} hi hj => by
    by_contra hij
    exact lt_asymm (hi.2 j (Ne.symm hij)) (hj.2 i hij)
  set F : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun σ q =>
    if h : ∃ i, q ∈ cell i then
      (planeFrame (planeFrameRatio (w (σ' σ) h.choose q.2) (w 0 h.choose q.2)) q.1, q.2)
    else q with hF
  have hFe : ∀ σ {q i}, q ∈ cell i →
      F σ q = (planeFrame (planeFrameRatio (w (σ' σ) i q.2) (w 0 i q.2)) q.1, q.2) :=
    fun σ q i hq => by
      have h : ∃ i, q ∈ cell i := ⟨i, hq⟩
      simp only [hF]
      rw [dif_pos h, huniq h.choose_spec hq]
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (((w 0 i t).1, t) : (ℝ × ℝ) × ℝ) ∈ cell i :=
    fun i t ht => ⟨h₀.snd_ne_zero t ht i, fun j hji => by
      rw [dist_self]
      exact dist_pos.2 fun e => hji (h₀.injective t ht e).symm⟩
  have hpts : ∀ q ∈ S₀.support, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = ((w 0 i t).1, t) := fun q hq => by
    rw [S₀.support_eq_figure, hS₀] at hq
    rcases hq with ⟨z, hz, rfl⟩ | hq
    · rw [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨i, hi⟩ := hz
      exact ⟨i, fst_eq_of_mem_frameStrand hi⟩
    · obtain ⟨q', hq', -⟩ := mem_iUnion₂.1 hq
      rw [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion] at hq'
      obtain ⟨i, hi⟩ := hq'
      rw [frameStrand_snd] at hi
      exact hi.elim
  set W := ⋃ i, cell i with hW
  have hSW : S₀.support ⊆ W := fun q hq => by
    obtain ⟨i, t, ht, rfl⟩ := hpts q hq
    exact mem_iUnion.2 ⟨i, hmem i t ht⟩
  have hratio : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) × ℝ =>
      planeFrameRatio (w (σ' q.1) i q.2.2) (w 0 i q.2.2)) {q | (w 0 i q.2.2).2 ≠ 0} := fun i => by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) × ℝ => w (σ' q.1) i q.2.2 :=
      (hw i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        (contDiff_snd.comp contDiff_snd))
    have h2 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) × ℝ => w 0 i q.2.2 :=
      (hw i).comp (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))
    have hd : ∀ q ∈ {q : ℝ × (ℝ × ℝ) × ℝ | (w 0 i q.2.2).2 ≠ 0},
        (w 0 i q.2.2).2.1 * (w 0 i q.2.2).2.1 + (w 0 i q.2.2).2.2 * (w 0 i q.2.2).2.2 ≠ 0 :=
      fun q hq => (normSq_pos_of_ne_zero hq).ne'
    have hq1 : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) × ℝ =>
        ((w (σ' q.1) i q.2.2).2.1 * (w 0 i q.2.2).2.1 +
          (w (σ' q.1) i q.2.2).2.2 * (w 0 i q.2.2).2.2) /
        ((w 0 i q.2.2).2.1 * (w 0 i q.2.2).2.1 + (w 0 i q.2.2).2.2 * (w 0 i q.2.2).2.2))
        {q | (w 0 i q.2.2).2 ≠ 0} :=
      ContDiffOn.div (ContDiff.contDiffOn (by fun_prop)) (ContDiff.contDiffOn (by fun_prop)) hd
    have hq2 : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) × ℝ =>
        ((w (σ' q.1) i q.2.2).2.2 * (w 0 i q.2.2).2.1 -
          (w (σ' q.1) i q.2.2).2.1 * (w 0 i q.2.2).2.2) /
        ((w 0 i q.2.2).2.1 * (w 0 i q.2.2).2.1 + (w 0 i q.2.2).2.2 * (w 0 i q.2.2).2.2))
        {q | (w 0 i q.2.2).2 ≠ 0} :=
      ContDiffOn.div (ContDiff.contDiffOn (by fun_prop)) (ContDiff.contDiffOn (by fun_prop)) hd
    unfold planeFrameRatio
    fun_prop
  have hFs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × (ℝ × ℝ) × ℝ => F q.1 q.2) (univ ×ˢ W) := by
    suffices h : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) × ℝ => F q.1 q.2) (univ ×ˢ W) by
      rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      erw [chartedSpaceSelf_prod]
      exact h.contMDiffOn
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hq.2 : q.2 ∈ W)
    have hloc : (fun q : ℝ × (ℝ × ℝ) × ℝ => F q.1 q.2) =ᶠ[𝓝 q] fun q =>
        (planeFrame (planeFrameRatio (w (σ' q.1) i q.2.2) (w 0 i q.2.2)) q.2.1, q.2.2) :=
      eventually_of_mem (((hcellO i).preimage continuous_snd).mem_nhds hi) fun q' hq' =>
        hFe q'.1 hq'
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ hloc)
    refine ContDiffAt.prodMk ?_ (contDiff_snd.comp contDiff_snd).contDiffAt
    exact contDiff_uncurry_planeFrame.contDiffAt.comp q (((hratio i).contDiffAt
      ((isOpen_ne_fun ((hc0 i).comp continuous_snd).snd continuous_const).mem_nhds hi.1)).prodMk
        (contDiff_fst.comp contDiff_snd).contDiffAt)
  have hF0 : ∀ q ∈ W, F 0 q = q := fun q hq => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    rw [hFe 0 hi, hσ0, planeFrame_ratio_self hi.1]
    rfl
  have hpt : ∀ σ i, ∀ t ∈ Icc (0 : ℝ) 1,
      F σ ((w 0 i t).1, t) = ((w (σ' σ) i t).1, t) := fun σ i t ht => by
    rw [hFe σ (hmem i t ht)]
    refine Prod.ext ?_ rfl
    show planeFrame _ (w 0 i t).1 = _
    conv_lhs => arg 2; rw [← planeFrame_centre (w 0 i t)]
    rw [planeFrame_ratio (h₀.snd_ne_zero t ht i), planeFrame_centre]
  have hfig : ∀ σ, S₀.figure.mapSpace (F σ) = ⨆ i, frameStrand (w (σ' σ) i) (a i) := fun σ => by
    rw [hS₀, ← SurfaceFigure.across_eq_mapSpace, SurfaceFigure.across_iSup]
    refine iSup_congr fun i => ?_
    have hlm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (levelMap (fun t => planeFrame (w 0 i t)) id id) :=
      contMDiff_levelMap (contDiff_uncurry_planeFrame.contMDiff.comp
        (((h₀.contDiff i).contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd))
        contDiff_id contDiff_id
    rw [frameStrand, SurfaceFigure.across_comp _ ?_ fun z _ => hlm.mdifferentiableAt (by simp)]
    · refine SurfaceFigure.across_congr _ ?_ fun q hq => (notMem_empty q hq).elim
      rintro _ ⟨b, hb, t, ht, _, -, _, -, _, rfl⟩
      obtain rfl := mem_singleton_iff.1 hb
      have hm : levelMap (fun t => planeFrame (w 0 i t)) id id
          (((1 / 2, 1 / 2) : ℝ × ℝ), t) ∈ cell i := by
        rw [levelMap, planeFrame_centre]
        exact hmem i t ht
      filter_upwards [(hlm.continuous.tendsto _).eventually ((hcellO i).mem_nhds hm)] with q hq
      rw [hFe σ hq]
      refine Prod.ext ?_ rfl
      exact planeFrame_ratio hq.1 q.1
    · rintro _ ⟨b, hb, t, ht, _, -, _, -, _, rfl⟩
      obtain rfl := mem_singleton_iff.1 hb
      have hm : levelMap (fun t => planeFrame (w 0 i t)) id id
          (((1 / 2, 1 / 2) : ℝ × ℝ), t) ∈ W := by
        rw [levelMap, planeFrame_centre]
        exact mem_iUnion.2 ⟨i, hmem i t ht⟩
      exact ((hFs.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun q hq => ⟨mem_univ σ, hq⟩).contMDiffAt
          ((isOpen_iUnion hcellO).mem_nhds hm)).mdifferentiableAt (by simp)
  have hend : ∀ σ i, w (σ' σ) i 0 = w 0 i 0 ∧ w (σ' σ) i 1 = w 0 i 1 := fun σ i =>
    ⟨(hbot i).self_of_nhds _ (hσI σ), (htop i).self_of_nhds _ (hσI σ)⟩
  obtain ⟨E, hE, hEfig⟩ := S₀.exists_isomorphic_of_family (isOpen_iUnion hcellO) hSW hFs hF0
    (fun σ _ => by
      refine ⟨fun q hq q' hq' e => ?_, ?_⟩
      · obtain ⟨i, t, ht, rfl⟩ := hpts q hq
        obtain ⟨j, s, hs, rfl⟩ := hpts q' hq'
        rw [hpt σ i t ht, hpt σ j s hs] at e
        obtain rfl : t = s := (congrArg Prod.snd e :)
        rw [(hwp _ (hσI σ)).injective t ht (congrArg Prod.fst e :)]
      · obtain ⟨E, hE⟩ := (hwp _ (hσI σ)).exists_diagram (A := A) (B := B) (a := a)
          (by rw [hA]; exact congrArg range (funext fun i => congrArg (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
            ((⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a i, true)) (hend σ i).1.symm))
          (by rw [hB]; exact congrArg range (funext fun i => congrArg (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
            ((⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a i, true)) (hend σ i).2.symm))
        exact ⟨E, hE.trans (hfig σ).symm⟩)
    (fun top b hb => by
      have key : ∀ {T : ℝ}, T ∈ Icc (0 : ℝ) 1 → ∀ i,
          (∀ᶠ t in 𝓝 T, ∀ σ ∈ Icc (0 : ℝ) 1, w σ i t = w 0 i t) →
          ∀ᶠ q in 𝓝 (((w 0 i T).1, T) : (ℝ × ℝ) × ℝ), ∀ σ, F σ q = q := fun {T} hT i hev => by
        filter_upwards [(hcellO i).mem_nhds (hmem i T hT),
          (continuousAt_snd.tendsto (x := (((w 0 i T).1, T) : (ℝ × ℝ) × ℝ))).eventually hev]
          with q hq hq' σ
        rw [hFe σ hq, hq' _ (hσI σ), planeFrame_ratio_self hq.1]
        rfl
      cases top
      · have hb' : b ∈ A.pts := hb
        rw [hA] at hb'
        obtain ⟨i, rfl⟩ := hb'
        exact key (left_mem_Icc.2 zero_le_one) i (hbot i)
      · have hb' : b ∈ B.pts := hb
        rw [hB] at hb'
        obtain ⟨i, rfl⟩ := hb'
        exact key (right_mem_Icc.2 zero_le_one) i (htop i))
  exact (homMk_eq_of_isomorphic k θ hE.isomorphic).trans (homMk_eq_frameTrack k θ _ hA' hB'
    (by rw [hEfig, hfig 1, hσ1]))

end SkeinCat

end RibbonGraphB

end
