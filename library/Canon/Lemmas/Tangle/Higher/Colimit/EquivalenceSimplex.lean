import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceMoved
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceOfFrames

/-!
# The moved family of tangles

The moved family of bordisms of a thin family of tangles carries the frames of the tangles along,
moved by the shifting derivative and detoured through spare coordinates once the points have
arrived, so it is a family of tangles.

## Main definitions and results

* `HigherTangle.Bridge.movedTang`: the moved family of tangles.
* `HigherTangle.Bridge.complPath_movedTang`: the complements of its planes.
-/

open ContinuousLinearMap Filter Topology Module ProjectionPath
open scoped ContDiff

namespace HigherTangle.Bridge

open HigherBord

variable {M k l q : ℕ} {K : Fin (M + k) → ℕ}

/-- The frames at the beginning span the vertical planes. -/
theorem range_planeFrame_zero (σ : TangSimplex 0 M k K l) (x : σ.M) :
    (σ.planeFrame x 0).range = verticalPlane σ.M x.1 := by
  have hle : verticalPlane σ.M x.1 ≤ (σ.planeFrame x 0).range := by
    rintro w hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [← RangeProjection.range_proj (σ.injective_planeFrame x 0), σ.proj_planeFrame]
    exact ⟨euclid 0 (M + k) u, by
      simp [TangSimplex.complPath, σ.framing_zero_apply x.2 hu]⟩
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [σ.finrank_verticalPlane x.2, ← RangeProjection.range_proj (σ.injective_planeFrame x 0),
    RangeProjection.finrank_range_proj (σ.injective_planeFrame x 0), finrank_euclideanSpace_fin]

/-- The factors of the shifting derivative at a point. -/
noncomputable def moveFactor (x : Total 0 (M + k) l) (i : ℕ) : ℝ :=
  deriv (squash ∘ squash) (extendZero M (headTotal x).1 i)

/-- The factors depend continuously on the point. -/
theorem continuous_moveFactor (i : ℕ) :
    Continuous fun x : Total 0 (M + k) l => moveFactor (M := M) (k := k) x i := by
  refine ((contDiff_squash.comp contDiff_squash).continuous_deriv (by simp)).comp ?_
  by_cases hi : i < M
  · simp only [extendZero, dif_pos hi]
    exact (continuous_apply _).comp (continuous_fst.comp continuous_headTotal)
  · simp only [extendZero, dif_neg hi]
    exact continuous_const

/-- The time of the points is continuous. -/
theorem continuous_moveTime (c : Fin (l + 1) → ℝ) : Continuous (moveTime c) := by
  obtain ⟨τ, hτ, hτs⟩ := isSmooth_moveTime c
  exact (hτ.continuous.comp continuous_subtype_val).congr hτs

/-- The time of the frames is continuous. -/
theorem continuous_frameTime (c : Fin (l + 1) → ℝ) : Continuous (frameTime c) := by
  refine Continuous.subtype_mk (Real.smoothTransition.continuous.comp ?_) _
  exact continuous_finsetSum _ fun j _ =>
    (((continuous_apply j).comp continuous_subtype_val).mul continuous_const)

/-- The moved frames along a family of tangles. -/
noncomputable def simplexFrame (hkq : k ≤ q) (hqM : q ≤ M) (σ : TangSimplex 0 M k K l)
    (c : Fin (l + 1) → ℝ) (x : σ.M) (τ : unitInterval) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  movedFrame hkq hqM σ (moveTime c x.1.2.2) (moveFactor x.1) (frameTime c x.1.2.2) x τ

variable {σ : TangSimplex 0 M k K l} (h : IsThin σ q) (c : Fin (l + 1) → ℝ)
  (hkq : k ≤ q) (hqM : q ≤ M) (hK : ∀ i : Fin M, q ≤ (i : ℕ) → K (Fin.castAdd k i) = 1)

/-- The moved frames along a family are continuous. -/
theorem continuous_simplexFrame :
    Continuous fun p : σ.M × unitInterval => simplexFrame hkq hqM σ c p.1 p.2 := by
  have hs : Continuous fun x : σ.M => x.1.2.2 :=
    (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have ht : Continuous fun x : σ.M => moveTime c x.1.2.2 := (continuous_moveTime c).comp hs
  have hd : ∀ i, Continuous fun x : σ.M => moveFactor x.1 i := fun i =>
    (continuous_moveFactor i).comp continuous_subtype_val
  have hu : Continuous fun x : σ.M => frameTime c x.1.2.2 := (continuous_frameTime c).comp hs
  exact continuous_movedFrame hkq hqM σ (t := fun x : σ.M => moveTime c x.1.2.2)
    (d := fun x : σ.M => moveFactor x.1) (u := fun x : σ.M => frameTime c x.1.2.2) ht hd hu

include h in
/-- The moved frames along a thin family are injective. -/
theorem injective_simplexFrame (x : σ.M) (τ : unitInterval) :
    Function.Injective (simplexFrame hkq hqM σ c x τ) :=
  injective_movedFrame hkq hqM h (fun _ => deriv_squash_squash_pos _) (moveTime_mem c _)
    (fun hu => moveTime_eq_one_of_frameTime_ne_zero c _ hu) x τ

include hK in
/-- The point of the family under a point of the moved family. -/
noncomputable def movedSource (y : (movedBord h c hqM hK).M) : σ.M :=
  ⟨((movedBord_M h c hqM hK).subset y.2).choose,
    ((movedBord_M h c hqM hK).subset y.2).choose_spec.1⟩

/-- The moved point of the source is the point. -/
theorem movedPoint_movedSource (y : (movedBord h c hqM hK).M) :
    movedPoint q σ c (movedSource h c hqM hK y).1 = y.1 :=
  ((movedBord_M h c hqM hK).subset y.2).choose_spec.2

/-- The source of a moved point. -/
theorem movedSource_movedPoint (x : σ.M) (y : (movedBord h c hqM hK).M)
    (hy : y.1 = movedPoint q σ c x.1) : movedSource h c hqM hK y = x :=
  Subtype.ext (injOn_movedPoint h c hqM (movedSource h c hqM hK y).2 x.2
    ((movedPoint_movedSource h c hqM hK y).trans hy))

/-- The source depends continuously on the point. -/
theorem continuous_movedSource : Continuous (movedSource h c hqM hK) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (continuous_iff_continuousAt.2 fun y => ?_)
  intro W hW
  set x := movedSource h c hqM hK y with hx
  have hW' : joinTotal ⁻¹' W ∈ 𝓝 (headTotal x.1) :=
    continuous_joinTotal.continuousAt.preimage_mem_nhds (by rwa [joinTotal_headTotal])
  have hev := σ.isFamily_headTotal.eventually_mem_image_move (movedHead q σ c)
    (fun z hz => by
      obtain ⟨G, h1, h2, h3, -⟩ := exists_movedHead_local h c hz
      exact ⟨G, h1, h2, h3⟩)
    (injOn_movedHead h c hqM) ⟨x.1, x.2, rfl⟩ hW'
  have hy : headTotal y.1 = (movedHead q σ c (headTotal x.1), (headTotal x.1).2) := by
    rw [← movedPoint_movedSource h c hqM hK y, movedPoint, headTotal_joinTotal]
  rw [← hy] at hev
  refine mem_map.2 ?_
  filter_upwards [(continuous_headTotal.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
    hev] with y' hy'
  obtain ⟨z, ⟨⟨x', hx', hzx⟩, hzW⟩, hz⟩ := hy'
    ⟨headTotal (movedSource h c hqM hK y').1, ⟨_, (movedSource h c hqM hK y').2, rfl⟩, by
      rw [Function.comp_apply, ← movedPoint_movedSource h c hqM hK y', movedPoint,
        headTotal_joinTotal]⟩
  subst hzx
  have hsrc := movedSource_movedPoint h c hqM hK ⟨x', hx'⟩ y' (by
    rw [movedPoint]
    exact ((congrArg joinTotal hz).trans (joinTotal_headTotal y'.1)).symm)
  rw [Set.mem_preimage, joinTotal_headTotal] at hzW
  rw [Set.mem_preimage, Function.comp_apply, hsrc]
  exact hzW

/-- The frames of the moved family. -/
noncomputable def movedFrames (y : (movedBord h c hqM hK).M) (τ : unitInterval) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  simplexFrame hkq hqM σ c (movedSource h c hqM hK y) τ

/-- **The moved family of tangles.** -/
noncomputable def movedTang : TangSimplex 0 M k K l :=
  ofFrames (movedBord h c hqM hK) (movedFrames h c hkq hqM hK)
    (fun y τ => injective_simplexFrame h c hkq hqM _ τ)
    (Continuous.comp
      (g := fun p : σ.M × unitInterval => simplexFrame hkq hqM σ c p.1 p.2)
      (f := fun p : (movedBord h c hqM hK).M × unitInterval => (movedSource h c hqM hK p.1, p.2))
      (continuous_simplexFrame c hkq hqM)
      (((continuous_movedSource h c hqM hK).comp continuous_fst).prodMk continuous_snd))
    (fun y => by
      have e := verticalPlane_movedBord h c hqM hK (movedSource h c hqM hK y).2
      rw [movedPoint_movedSource] at e
      rw [e, movedFrames, simplexFrame, movedFrame, square_at_zero,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, range_planeFrame_zero]
      rfl)
    (fun y => by
      rw [movedFrames, simplexFrame, movedFrame_at_one])

/-- The points of the moved family of tangles. -/
theorem movedTang_M : (movedTang h c hkq hqM hK).M = movedPoint q σ c '' σ.M :=
  movedBord_M h c hqM hK

/-- The intervals of the moved family of tangles. -/
theorem movedTang_I : (movedTang h c hkq hqM hK).I = movedIntervals σ c :=
  rfl

/-- **The complements of the planes of the moved family.** -/
theorem complPath_movedTang (x : σ.M) (y : (movedTang h c hkq hqM hK).M)
    (hy : y.1 = movedPoint q σ c x.1) (τ : unitInterval) :
    (movedTang h c hkq hqM hK).complPath y τ =
      RangeProjection.proj (simplexFrame hkq hqM σ c x τ) := by
  refine (complPath_ofFrames (movedBord h c hqM hK) (movedFrames h c hkq hqM hK) _ _ _ _ y τ).trans
    ?_
  exact congrArg (fun z => RangeProjection.proj (simplexFrame hkq hqM σ c z τ))
    (movedSource_movedPoint h c hqM hK x y hy)

end HigherTangle.Bridge
