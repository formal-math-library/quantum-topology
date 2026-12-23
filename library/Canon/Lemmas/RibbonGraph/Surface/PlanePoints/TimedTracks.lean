/-
Tracks of framed points moved along changes of time.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.RibbonGraph.Surface.LevelMotion
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.InPlanes
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Tracks

/-!
# Tracks along times

A smooth motion of framed points of the plane, run along a time that stands still near the ends,
traces a track that depends only on the two ends of the time, and these tracks compose. For
motions in several copies of the plane, the tracks placed inside disjoint embedded planes form
the diagram of the images of all strands.

## Main definitions

* `RibbonGraphB.timeBetween`, `RibbonGraphB.timeTwice`: times between two and three moments.
* `RibbonGraphB.framedBoundary`: the boundary of coloured framed points.

## Main statements

* `RibbonGraphB.SkeinCat.frameTrack_time_congr`, `frameTrack_time_comp`, `frameTrack_time_eq_id`.
* `RibbonGraphB.SkeinCat.exists_inPlanes_map_frameTrack`: tracks inside planes.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- A time that runs from `a` to `b` in the middle third. -/
def timeBetween (a b h : ℝ) : ℝ :=
  a + (b - a) * smoothStep (1 / 3) (2 / 3) h

/-- A time that runs from `a` to `b` in the lower half and from `b` to `d` in the upper one. -/
def timeTwice (a b d h : ℝ) : ℝ :=
  a + (b - a) * smoothStep (1 / 3) (2 / 3) (2 * h) +
    (d - b) * smoothStep (1 / 3) (2 / 3) (2 * h - 1)

theorem timeTwice_half (a b d : ℝ) {h : ℝ} (hh : h ≤ 4 / 3) :
    timeTwice a b d (h / 2) = timeBetween a b h := by
  rw [timeTwice, show 2 * (h / 2) = h by ring,
    smoothStep_of_le (t := h - 1) (by norm_num) (by linarith)]
  simp [timeBetween]

theorem timeTwice_half_add (a b d : ℝ) {h : ℝ} (hh : -1 / 3 ≤ h) :
    timeTwice a b d ((1 + h) / 2) = timeBetween b d h := by
  rw [timeTwice, show 2 * ((1 + h) / 2) = 1 + h by ring,
    smoothStep_of_ge (t := 1 + h) (by norm_num) (by linarith), show 1 + h - 1 = h by ring,
    timeBetween]
  ring

theorem timeBetween_mem {a b : ℝ} (hab : a ≤ b) (h : ℝ) : timeBetween a b h ∈ Icc a b := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) h
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) h
  constructor <;> unfold timeBetween <;> nlinarith

theorem isLevelChange_timeTwice {a b d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hd : d ∈ Icc (0 : ℝ) 1) : IsLevelChange (timeTwice a b d) id a d where
  contDiff_time := (contDiff_const.add (contDiff_const.mul ((contDiff_smoothStep _ _).comp
    (contDiff_const.mul contDiff_id)))).add (contDiff_const.mul ((contDiff_smoothStep _ _).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  contDiff_height := contDiff_id
  time_mem h := by
    rcases le_total h (2 / 3) with hh | hh
    · rw [show h = 2 * h / 2 by ring, timeTwice_half a b d (by linarith), timeBetween]
      exact convex_Icc (0 : ℝ) 1 |>.add_smul_sub_mem ha hb
        ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩ |> fun e => by
          simpa [smul_eq_mul, mul_comm] using e
    · rw [show h = (1 + (2 * h - 1)) / 2 by ring, timeTwice_half_add a b d (by linarith),
        timeBetween]
      exact convex_Icc (0 : ℝ) 1 |>.add_smul_sub_mem hb hd
        ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩ |> fun e => by
          simpa [smul_eq_mul, mul_comm] using e
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 1 / 6 by norm_num)).mono fun h hh => by
    rw [timeTwice, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith)]
    ring
  time_top := (eventually_gt_nhds (show (5 / 6 : ℝ) < 1 by norm_num)).mono fun h hh => by
    rw [timeTwice, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_ge (by norm_num) (by linarith)]
    ring

theorem isLevelChange_timeBetween {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsLevelChange (timeBetween a b) id a b where
  contDiff_time := contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))
  contDiff_height := contDiff_id
  time_mem h := by
    simpa [timeBetween, smul_eq_mul, mul_comm] using convex_Icc (0 : ℝ) 1 |>.add_smul_sub_mem ha hb
      ⟨smoothStep_nonneg (1 / 3) (2 / 3) h, smoothStep_le_one _ _ _⟩
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)).mono fun h hh => by
    rw [timeBetween, smoothStep_of_le (by norm_num) hh.le]
    ring
  time_top := (eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)).mono fun h hh => by
    rw [timeBetween, smoothStep_of_ge (by norm_num) hh.le]
    ring

variable {n : ℕ} {x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)}

/-- A smooth motion along a time is a motion that stands still near the ends. -/
theorem isFramePath_comp_time (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, (x i τ).2 ≠ 0)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, Function.Injective fun i => (x i τ).1) {c : ℝ → ℝ} {a b : ℝ}
    (hc : IsLevelChange c id a b) : IsFramePath fun i h => x i (c h) where
  contDiff i := (hx i).comp hc.contDiff_time
  snd_ne_zero h _ i := hne _ (hc.time_mem h) i
  injective h _ := hinj _ (hc.time_mem h)
  bottom i := hc.time_bottom.mono fun h e => by
    simp only [e, hc.time_bottom.self_of_nhds]
  top i := hc.time_top.mono fun h e => by
    simp only [e, hc.time_top.self_of_nhds]

variable {C : Type u}

/-- The boundary of coloured outgoing points at frames with different positions. -/
def framedBoundary {p : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (hne : ∀ i, (p i).2 ≠ 0)
    (hinj : Function.Injective fun i => (p i).1) (X : Fin n → C) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C where
  pts := framedPoints p X
  finite := finite_range _
  mem_surface _ _ := trivial
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    exact hne i
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    obtain rfl : i = j := hinj h
    rfl

namespace SkeinCat

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C} {X : Fin n → C}
  {c c' e : ℝ → ℝ} {a b d : ℝ}

section Times

variable (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, (x i τ).2 ≠ 0)
  (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, Function.Injective fun i => (x i τ).1)

/-- **The track depends only on the ends of the time.** -/
theorem frameTrack_time_congr (hc : IsLevelChange c id a b) (hc' : IsLevelChange c' id a b)
    (hA : A.pts = framedPoints (fun i => x i (c 0)) X)
    (hB : B.pts = framedPoints (fun i => x i (c 1)) X)
    (hA' : A.pts = framedPoints (fun i => x i (c' 0)) X)
    (hB' : B.pts = framedPoints (fun i => x i (c' 1)) X) :
    frameTrack k θ (isFramePath_comp_time hx hne hinj hc) hA hB =
      frameTrack k θ (isFramePath_comp_time hx hne hinj hc') hA' hB' := by
  let W : ℝ → Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun σ i h => x i ((1 - σ) * c h + σ * c' h)
  have hW0 : W 0 = fun i h => x i (c h) := by simp [W]
  have hW1 : W 1 = fun i h => x i (c' h) := by simp [W]
  have hWp : ∀ σ ∈ Icc (0 : ℝ) 1, IsFramePath (W σ) := fun σ hσ =>
    isFramePath_comp_time hx hne hinj
      (show IsLevelChange (fun h => (1 - σ) * c h + σ * c' h) id a b from by
        refine ⟨(hc.interpolate hc' hσ).contDiff_time, contDiff_id,
          (hc.interpolate hc' hσ).time_mem, fun h => by simp, rfl, rfl,
          (hc.interpolate hc' hσ).time_bottom, (hc.interpolate hc' hσ).time_top⟩)
  have key := frameTrack_eq_of_homotopy k θ W (fun i => by
      have := hx i
      have := hc.contDiff_time
      have := hc'.contDiff_time
      exact (hx i).comp (by fun_prop))
    hWp
    (fun i => (hc.time_bottom.and hc'.time_bottom).mono fun h e σ _ => by
      simp only [W, e.1, e.2]
      congr 1
      ring)
    (fun i => (hc.time_top.and hc'.time_top).mono fun h e σ _ => by
      simp only [W, e.1, e.2]
      congr 1
      ring)
    (A := A) (B := B) (a := X) (hW0 ▸ hA) (hW0 ▸ hB) (hW1 ▸ hA') (hW1 ▸ hB')
  exact ((frameTrack_congr k θ _ hA hB _ _ _ fun i t _ =>
      Eventually.of_forall fun h => (congrFun (congrFun hW0 i) h).symm).trans key).trans
    (frameTrack_congr k θ _ _ _ _ hA' hB' fun i t _ =>
      Eventually.of_forall fun h => congrFun (congrFun hW1 i) h)

/-- A time from a moment to itself gives the identity. -/
theorem frameTrack_time_eq_id (hc : IsLevelChange c id a a)
    (hA : A.pts = framedPoints (fun i => x i (c 0)) X)
    (hA' : A.pts = framedPoints (fun i => x i (c 1)) X) :
    frameTrack k θ (isFramePath_comp_time hx hne hinj hc) hA hA' = 𝟙 (obj k θ A) := by
  have ha : a ∈ Icc (0 : ℝ) 1 := hc.time_bottom.self_of_nhds ▸ hc.time_mem 0
  have h0 : A.pts = framedPoints (fun i => x i a) X := by
    rw [hA, hc.time_bottom.self_of_nhds]
  rw [frameTrack_time_congr k θ hx hne hinj hc (isLevelChange_const ha) hA hA' h0 h0]
  exact frameTrack_eq_id k θ _ _ _ fun i t _ => Eventually.of_forall fun _ => rfl

/-- **Tracks compose along times.** -/
theorem frameTrack_time_comp (hc : IsLevelChange c id a b) (hc' : IsLevelChange c' id b d)
    (he : IsLevelChange e id a d)
    (hA : A.pts = framedPoints (fun i => x i (c 0)) X)
    (hB : B.pts = framedPoints (fun i => x i (c 1)) X)
    (hB' : B.pts = framedPoints (fun i => x i (c' 0)) X)
    (hD : D.pts = framedPoints (fun i => x i (c' 1)) X)
    (hA' : A.pts = framedPoints (fun i => x i (e 0)) X)
    (hD' : D.pts = framedPoints (fun i => x i (e 1)) X) :
    frameTrack k θ (isFramePath_comp_time hx hne hinj hc) hA hB ≫
        frameTrack k θ (isFramePath_comp_time hx hne hinj hc') hB' hD =
      frameTrack k θ (isFramePath_comp_time hx hne hinj he) hA' hD' := by
  have ha : a ∈ Icc (0 : ℝ) 1 := hc.time_bottom.self_of_nhds ▸ hc.time_mem 0
  have hb : b ∈ Icc (0 : ℝ) 1 := hc'.time_bottom.self_of_nhds ▸ hc'.time_mem 0
  have hd : d ∈ Icc (0 : ℝ) 1 := hc'.time_top.self_of_nhds ▸ hc'.time_mem 1
  have h₁ := isLevelChange_timeBetween ha hb
  have h₂ := isLevelChange_timeBetween hb hd
  have h₃ := isLevelChange_timeTwice ha hb hd
  rw [frameTrack_time_congr k θ hx hne hinj hc h₁ hA hB
      (by rw [hA, hc.time_bottom.self_of_nhds, h₁.time_bottom.self_of_nhds])
      (by rw [hB, hc.time_top.self_of_nhds, h₁.time_top.self_of_nhds]),
    frameTrack_time_congr k θ hx hne hinj hc' h₂ hB' hD
      (by rw [hB', hc'.time_bottom.self_of_nhds, h₂.time_bottom.self_of_nhds])
      (by rw [hD, hc'.time_top.self_of_nhds, h₂.time_top.self_of_nhds]),
    frameTrack_time_congr k θ hx hne hinj he h₃ hA' hD'
      (by rw [hA', he.time_bottom.self_of_nhds, h₃.time_bottom.self_of_nhds])
      (by rw [hD', he.time_top.self_of_nhds, h₃.time_top.self_of_nhds])]
  refine frameTrack_comp k θ _ _ _ _ _ _ _ _ _ (fun i t ht => ?_) fun i t ht => ?_
  · filter_upwards [eventually_le_nhds (show t < 4 / 3 by linarith [ht.2])] with h hh
    rw [timeTwice_half a b d hh]
  · filter_upwards [eventually_ge_nhds (show -1 / 3 < t by linarith [ht.1])] with h hh
    rw [timeTwice_half_add a b d hh]

/-- Points already still near the ends trace the same track along every time. -/
theorem frameTrack_time_eq_self (hp : IsFramePath x) (hc : IsLevelChange c id 0 1)
    (hA : A.pts = framedPoints (fun i => x i (c 0)) X)
    (hB : B.pts = framedPoints (fun i => x i (c 1)) X)
    (hA' : A.pts = framedPoints (x · 0) X) (hB' : B.pts = framedPoints (x · 1) X) :
    frameTrack k θ (isFramePath_comp_time hx hne hinj hc) hA hB =
      frameTrack k θ hp hA' hB' := by
  obtain ⟨τ, hτ, hxτ⟩ := hp.exists_time
  rw [frameTrack_time_congr k θ hx hne hinj hc hτ hA hB
    (by rw [hA', hτ.time_bottom.self_of_nhds]) (by rw [hB', hτ.time_top.self_of_nhds])]
  exact frameTrack_congr k θ _ _ _ hp hA' hB' hxτ

end Times

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens N} {r s : ℕ}
  {φ : Fin r → PlaneEmbedding N} (hφ : PlaneEmbedding.PairwiseDisjoint φ)
  (hle : ∀ i, (φ i).range ≤ U) (t : Fin s → Fin r)

/-- The objects of framed points grouped by planes give the points of all of them. -/
theorem pts_inPlanes_framedPoints {p : Fin s → (ℝ × ℝ) × (ℝ × ℝ)} {Y : Fin s → C}
    {P : Fin r → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    (hP : ∀ j, (P j).pts = framedPoints (fun m => p (planeFibre t j m).1)
      fun m => Y (planeFibre t j m).1) :
    (boundary k θ ((inPlanes k θ hφ hle).obj fun j => obj k θ (P j))).pts =
      range fun i => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ (t i)).toFun
        (⟨(p i).1, (p i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), Y i, true) := by
  rw [pts_inPlanes_obj]
  simp only [boundary_obj, hP, framedPoints, ← range_comp]
  ext z
  simp only [mem_iUnion, mem_range, comp_apply]
  constructor
  · rintro ⟨j, m, rfl⟩
    exact ⟨(planeFibre t j m).1, by rw [(planeFibre t j m).2]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨t i, (planeFibre t (t i)).symm ⟨i, rfl⟩, ?_⟩
    exact congrArg (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ (t i)).toFun
      (⟨(p a).1, (p a).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), Y a, true))
      (congrArg Subtype.val ((planeFibre t (t i)).apply_symm_apply ⟨i, rfl⟩))

/-- **Tracks inside planes** give the images of their strands. -/
theorem exists_inPlanes_map_frameTrack {y : Fin s → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} {Y : Fin s → C}
    {P Q : Fin r → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    (hy : ∀ j, IsFramePath fun m => y (planeFibre t j m).1)
    (hP : ∀ j, (P j).pts = framedPoints (fun m => y (planeFibre t j m).1 0)
      fun m => Y (planeFibre t j m).1)
    (hQ : ∀ j, (Q j).pts = framedPoints (fun m => y (planeFibre t j m).1 1)
      fun m => Y (planeFibre t j m).1) :
    ∃ T : SurfaceDiagram U (boundary k θ ((inPlanes k θ hφ hle).obj fun j => obj k θ (P j)))
        (boundary k θ ((inPlanes k θ hφ hle).obj fun j => obj k θ (Q j))),
      (inPlanes k θ hφ hle).map (fun j => frameTrack k θ (hy j) (hP j) (hQ j)) = homMk k θ T ∧
        T.figure = ⨆ i, (frameStrand (y i) (Y i)).map (φ (t i)).toFun := by
  obtain ⟨T, hT, hTf⟩ := exists_inPlanes_map_eq_homMk k θ hφ hle
    (A := fun j => obj k θ (P j)) (B := fun j => obj k θ (Q j))
    (fun j => frameTrack k θ (hy j) (hP j) (hQ j))
    (fun j => ((hy j).exists_diagram (hP j) (hQ j)).choose) fun _ => rfl
  refine ⟨T, hT, hTf.trans ?_⟩
  have hS := fun j => ((hy j).exists_diagram (hP j) (hQ j)).choose_spec
  refine le_antisymm (iSup_le fun j => ?_) (iSup_le fun i => ?_)
  · refine (congrArg (SurfaceFigure.map (φ j).toFun) (hS j)).le.trans ?_
    rw [SurfaceFigure.map_iSup]
    refine iSup_le fun m => le_iSup_of_le (planeFibre t j m).1 (le_of_eq ?_)
    rw [(planeFibre t j m).2]
  · refine le_iSup_of_le (t i) (le_trans ?_
      (congrArg (SurfaceFigure.map (φ (t i)).toFun) (hS (t i))).ge)
    rw [SurfaceFigure.map_iSup]
    refine le_iSup_of_le ((planeFibre t (t i)).symm ⟨i, rfl⟩) (le_of_eq ?_)
    simp

end SkeinCat

end RibbonGraphB

end
