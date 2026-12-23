/-
The path of a long neck against the joined paths of stabilised diagrams.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SteepDatum
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPath

/-!
# The path of a long neck and joined paths

A stabilised diagram has a path of structures built from a path `J` of the old diagram: where one
point lies on the torus it is `J`, scaled by a function of the radius of that point, times `i`, and
it is `i` elsewhere (`FloerAnalysis.IsJoinedPath`).  The invariance proof uses the path
`FurtherProofs.RationalSurgery.FloerAnalysis.Stab.stabPath` on its model of the stabilised
surface.  The model is the connected sum, and the path of the proof is a joined path changed by a
twist: the two agree exactly at the tuples whose twist commutes with `i`.

## Main definitions

* `Links5.unitChart`: a chart with the disc of radius four as its image, divided by `15/4`.
* `Links5.oldPart`, `Links5.newPart`: the two summands in the model.

## Main results

* `Links5.isPlumbing_modelSurface`: the model is the connected sum in the divided charts.
* `Links5.isJoinedPath_neckBasePath`: the path without the twist is a joined path when its cut-off
  is a function of the radius; `Links5.exists_radialCutoff`: it can be one.
* `Links5.stabPath_eq_neckBasePath_iff`: where the twist does not change the path.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff

noncomputable section

namespace Links5

/-- A chart divided by `15/4`: a chart with the disc of radius four as its image becomes one whose
image contains the closed unit disc. -/
def unitChart {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph Y ℂ) :
    OpenPartialHomeomorph Y ℂ :=
  e.trans (Homeomorph.mulLeft₀ (4 / 15 : ℂ) (by norm_num)).toOpenPartialHomeomorph

section Chart

variable {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph Y ℂ)

/-- The value of the divided chart. -/
theorem unitChart_apply (y : Y) : unitChart e y = 4 / 15 * e y := rfl

/-- Dividing a chart does not change its domain. -/
theorem unitChart_source : (unitChart e).source = e.source := by
  simp [unitChart]

/-- The inverse of the divided chart. -/
theorem unitChart_symm_apply (w : ℂ) : (unitChart e).symm w = e.symm (15 / 4 * w) := by
  change e.symm ((4 / 15 : ℂ)⁻¹ * w) = _
  norm_num

/-- A closed disc in the divided chart is one in the chart. -/
theorem unitChart_symm_image_closedBall (r : ℝ) :
    (unitChart e).symm '' closedBall 0 r = e.symm '' closedBall 0 (15 / 4 * r) := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨15 / 4 * w, ?_, (unitChart_symm_apply e w).symm⟩
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_mul]
    norm_num
    linarith
  · rintro ⟨w, hw, rfl⟩
    refine ⟨4 / 15 * w, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_mul]
      norm_num
      linarith
    · rw [unitChart_symm_apply, ← mul_assoc]
      norm_num

/-- The disc bounded by the middle circle of the neck has radius one in the given chart. -/
theorem unitChart_symm_image_middle :
    (unitChart e).symm '' closedBall 0 (Real.sqrt ((4 / 15) ^ 2)) = e.symm '' closedBall 0 1 := by
  rw [unitChart_symm_image_closedBall, Real.sqrt_sq (by norm_num)]
  norm_num

variable {e}

/-- The divided chart has the closed unit disc in its image. -/
theorem closedBall_subset_unitChart_target (he : e.target = ball 0 4) :
    closedBall 0 1 ⊆ (unitChart e).target := by
  intro w hw
  have h : ((4 / 15 : ℂ)⁻¹ * w) ∈ e.target := by
    rw [mem_closedBall_zero_iff] at hw
    rw [he, mem_ball_zero_iff, norm_mul]
    norm_num
    linarith
  exact ⟨mem_univ _, h⟩

/-- A point is in a closed disc of a coordinate exactly when its coordinate is small. -/
theorem mem_disc_iff (he : e.target = ball 0 4) {r : ℝ} (hr : r < 4) {y : Y} :
    y ∈ e.symm '' closedBall 0 r ↔ y ∈ e.source ∧ ‖e y‖ ≤ r := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : w ∈ e.target := he ▸ closedBall_subset_ball hr hw
    exact ⟨e.map_target hw', by rwa [e.right_inv hw', ← mem_closedBall_zero_iff]⟩
  · rintro ⟨hy, hle⟩
    exact ⟨e y, mem_closedBall_zero_iff.2 hle, e.left_inv hy⟩

end Chart

/-- The neck parameter of the model surface. -/
theorem neckParameter_mem_Ioo : ((4 / 15) ^ 2 : ℝ) ∈ Ioo (0 : ℝ) (1 / 4) := by
  constructor <;> norm_num

section Plumbing

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

/-- The piece of the old surface off the closed disc of radius `4/15`. -/
def oldPart (hc : (c.coord 0).target = ball 0 4) : OpenPartialHomeomorph X (ModelSurface c) :=
  (oldMap c).restrOpen ((c.coord 0).symm '' closedBall 0 (4 / 15))ᶜ
    (isClosed_disc hc (by norm_num)).isOpen_compl

/-- The piece of the torus off the closed disc of radius `4/15`. -/
def newPart : OpenPartialHomeomorph AngleTorus (ModelSurface c) :=
  (newMap c).restrOpen ((torusCoordinates.coord 0).symm '' closedBall 0 (4 / 15))ᶜ
    (isClosed_disc torusCoordinates_target (by norm_num)).isOpen_compl

variable (hc : (c.coord 0).target = ball 0 4)

/-- The domain of the piece of the old surface. -/
theorem oldPart_source :
    (oldPart c hc).source = ((c.coord 0).symm '' closedBall 0 (4 / 15))ᶜ := by
  rw [oldPart, OpenPartialHomeomorph.restrOpen_source, oldMap_source]
  exact inter_eq_right.2 (compl_subset_compl.2
    (image_mono (closedBall_subset_closedBall (by norm_num))))

omit [RiemannSurface X] in
include hc in
/-- The domain of the piece of the torus. -/
theorem newPart_source :
    (newPart c).source = ((torusCoordinates.coord 0).symm '' closedBall 0 (4 / 15))ᶜ := by
  rw [newPart, OpenPartialHomeomorph.restrOpen_source, newMap_source c hc]
  exact inter_eq_right.2 (compl_subset_compl.2
    (image_mono (closedBall_subset_closedBall (by norm_num))))

include hc in
/-- The two pieces cover the model surface. -/
theorem oldPart_target_union_newPart_target :
    (oldPart c hc).target ∪ (newPart c).target = univ := by
  have ht := torusCoordinates_target
  refine eq_univ_of_forall fun p => ?_
  rcases mem_oldMap_target_or c p with hp | hp
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (oldMap c).source, oldMap c x = p :=
      ⟨_, (oldMap c).map_target hp, (oldMap c).right_inv hp⟩
    by_cases hd : x ∈ (c.coord 0).symm '' closedBall 0 (4 / 15)
    · obtain ⟨hxc, hle⟩ := (mem_disc_iff hc (by norm_num)).1 hd
      obtain ⟨y, hy, hyx⟩ : ∃ y ∈ (newMap c).source, newMap c y = oldMap c x :=
        ⟨_, (newMap c).map_target (oldMap_mem_newMap_target c hx hxc),
          (newMap c).right_inv (oldMap_mem_newMap_target c hx hxc)⟩
      obtain ⟨-, h0, -, hval⟩ := coord_of_oldMap_eq_newMap c hx hy hyx.symm
      refine Or.inr (hyx ▸ (newPart c).map_source ?_)
      rw [newPart_source c hc]
      intro hyd
      have hle' := ((mem_disc_iff ht (by norm_num)).1 hyd).2
      rw [hval, norm_inv, inv_le_comm₀ (norm_pos_iff.2 h0) (by norm_num)] at hle'
      norm_num at hle'
      linarith
    · exact Or.inl ((oldPart c hc).map_source (oldPart_source c hc ▸ hd))
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (newMap c).source, newMap c y = p :=
      ⟨_, (newMap c).map_target hp, (newMap c).right_inv hp⟩
    by_cases hd : y ∈ (torusCoordinates.coord 0).symm '' closedBall 0 (4 / 15)
    · obtain ⟨hyt, hle⟩ := (mem_disc_iff ht (by norm_num)).1 hd
      have hbig : 1 / 4 < ‖torusCoordinates.coord 0 y‖ := by
        rw [newMap_source c hc] at hy
        exact lt_of_not_ge fun h => hy ((mem_disc_iff ht (by norm_num)).2 ⟨hyt, h⟩)
      have hu0 : 0 < ‖torusCoordinates.coord 0 y‖ := by linarith
      set u := torusCoordinates.coord 0 y with hu
      have hut : u⁻¹ ∈ (c.coord 0).target := by
        rw [hc, mem_ball_zero_iff, norm_inv, inv_lt_comm₀ hu0 (by norm_num)]
        norm_num
        linarith
      have hlarge : 15 / 4 ≤ ‖u⁻¹‖ := by
        rw [norm_inv, le_inv_comm₀ (by norm_num) hu0]
        norm_num
        linarith
      have hxs : (c.coord 0).symm u⁻¹ ∈ (oldPart c hc).source := by
        rw [oldPart_source]
        intro hxd
        have := ((mem_disc_iff hc (by norm_num)).1 hxd).2
        rw [(c.coord 0).right_inv hut] at this
        norm_num at this hlarge
        linarith
      refine Or.inl ?_
      have h := oldMap_eq_newMap c hxs.1 ((c.coord 0).map_target hut)
      rw [(c.coord 0).right_inv hut, inv_inv, hu, (torusCoordinates.coord 0).left_inv hyt] at h
      exact h ▸ (oldPart c hc).map_source hxs
    · exact Or.inr ((newPart c).map_source (newPart_source c hc ▸ hd))

/-- **The model surface is a plumbing**: the surface sewn from `X` and the torus is their connected
sum in the divided coordinates, with neck parameter `(4/15)²`. -/
theorem isPlumbing_modelSurface :
    IsPlumbing (unitChart (c.coord 0)) (unitChart (torusCoordinates.coord 0)) ((4 / 15) ^ 2)
      (oldPart c hc) (newPart c) := by
  have hr : (15 / 4 * (4 / 15) ^ 2 : ℝ) = 4 / 15 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, oldPart_target_union_newPart_target c hc, ?_⟩
  · rw [oldPart_source, unitChart_symm_image_closedBall, hr]
  · rw [newPart_source c hc, unitChart_symm_image_closedBall, hr]
  · exact ((contMDiffOn_oldMap c).1.mono inter_subset_left).mdifferentiableOn (by simp)
  · exact ((contMDiffOn_newMap c).1.mono inter_subset_left).mdifferentiableOn (by simp)
  · intro x hx y hy
    constructor
    · intro h
      obtain ⟨h1, h2, h3, h4⟩ := coord_of_oldMap_eq_newMap c hx.1 hy.1 h
      refine ⟨by rwa [unitChart_source], by rwa [unitChart_source], ?_, ?_⟩
      · rw [newPart_source c hc] at hy
        have hlt : 4 / 15 < ‖torusCoordinates.coord 0 y‖ := lt_of_not_ge fun h =>
          hy ((mem_disc_iff torusCoordinates_target (by norm_num)).2 ⟨h3, h⟩)
        rw [h4, norm_inv, lt_inv_comm₀ (by norm_num) (norm_pos_iff.2 h2)] at hlt
        rw [unitChart_apply, norm_mul]
        norm_num at hlt ⊢
        linarith
      · rw [unitChart_apply, unitChart_apply, h4]
        field_simp
        norm_num
    · rintro ⟨h1, h2, -, h4⟩
      rw [unitChart_source] at h1 h2
      rw [unitChart_apply, unitChart_apply] at h4
      have h5 : torusCoordinates.coord 0 y = (c.coord 0 x)⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        push_cast at h4
        linear_combination (225 / 16 : ℂ) * h4
      have h6 := oldMap_eq_newMap c hx.1 h1
      rw [← h5, (torusCoordinates.coord 0).left_inv h2] at h6
      exact h6

end Plumbing

section Pieces

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {f F : OpenPartialHomeomorph S S'} {W W' : Set S'} (hW : IsOpen W) (hW' : IsOpen W')
  (hd : Disjoint f.target W) (hd' : Disjoint F.target W')
  (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
  (hF : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω F F.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω F.symm F.target)
  (hfF : (f : S → S') = F) {χ : S' → ℝ}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

include hf hF hfF in
/-- **The pieces of a split path do not matter** where the path is `i` at the tuples with a point
off one of the old pieces and the cut-off is zero off one of the new ones. -/
theorem splitPath_eq_splitPath {s : ℝ}
    (hJ : ∀ x : SymmetricProductSpace S d, (∃ a ∈ points x, a ∉ f.source ∩ F.source) →
      ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    (hχ : ∀ e ∉ W ∩ W', χ e = 0) (y : SymmetricProductSpace S' (d + 1)) (v : Fin (d + 1) → ℂ) :
    splitPath f hW hd χ J s y v = splitPath F hW' hd' χ J s y v := by
  have hglue : gluePoint (d := d) f = gluePoint F := by
    funext q
    refine SymmetricProductSpace.ext ?_
    rw [points_gluePoint, points_gluePoint, hfF]
  have hI : ∀ q : SymmetricProductSpace S d × S',
      ¬ ((∀ a ∈ points q.1, a ∈ f.source ∩ F.source) ∧ q.2 ∈ W ∩ W') →
      Scaling.scaleToI (χ q.2) (Scaling.modelMap (J s q.1)) = Scaling.mulI (Fin d → ℂ) := by
    intro q hq
    by_cases h : q.2 ∈ W ∩ W'
    · have hx : ∃ a ∈ points q.1, a ∉ f.source ∩ F.source := by
        by_contra hn
        push Not at hn
        exact hq ⟨hn, h⟩
      rw [show Scaling.modelMap (J s q.1) = Scaling.mulI (Fin d → ℂ) from
        ContinuousLinearMap.ext (hJ _ hx), Scaling.scaleToI_mulI]
    · rw [hχ _ h, Scaling.scaleToI_zero]
  by_cases hy : ∃ q : SymmetricProductSpace S d × S',
      ((∀ a ∈ points q.1, a ∈ f.source ∩ F.source) ∧ q.2 ∈ W ∩ W') ∧ gluePoint f q = y
  · obtain ⟨q, ⟨hq₁, hq₂⟩, rfl⟩ := hy
    have h1 : q ∈ (splitChart f hW hd).source :=
      (mem_splitChart_source _ _ _).2 ⟨fun a ha => (hq₁ a ha).1, hq₂.1⟩
    have h2 : q ∈ (splitChart F hW' hd').source :=
      (mem_splitChart_source _ _ _).2 ⟨fun a ha => (hq₁ a ha).2, hq₂.2⟩
    obtain ⟨u, rfl⟩ := (bijective_mfderiv_gluePoint hf.1 hf.2 hd (q := q)
      (splitChart_source f hW hd ▸ h1)).2 v
    have e1 := splitPath_apply (χ := χ) (J := J) f hW hd hf.1 hf.2 s h1 u.1 u.2
    have e2 := splitPath_apply (χ := χ) (J := J) F hW' hd' hF.1 hF.2 s h2 u.1 u.2
    rw [splitDeriv, coe_splitChart, ← hglue] at e2
    exact e1.trans e2.symm
  · have h1 : splitPath f hW hd χ J s y v = Complex.I • v :=
      splitPath_apply_of_eq f hW hd hf.1 hf.2 (fun ht => hI ((splitChart f hW hd).symm y)
        fun hq => hy ⟨_, hq, (splitChart f hW hd).right_inv ht⟩) v
    have h2 : splitPath F hW' hd' χ J s y v = Complex.I • v :=
      splitPath_apply_of_eq F hW' hd' hF.1 hF.2 (fun ht => hI ((splitChart F hW' hd').symm y)
        fun hq => hy ⟨_, hq, hglue ▸ (splitChart F hW' hd').right_inv ht⟩) v
    exact h1.trans h2.symm

end Pieces

section Path

open FloerTheory.StageEdges FurtherTheory.FloerNaturality.Placement
open FurtherProofs.RationalSurgery.FloerAnalysis.Stab (neckBasePath wideCore_subset
  isCompact_wideCore contMDiff_torusFunction torusFunction)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  [CompactSpace X] {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4) {d : ℕ}
  {χ : AngleTorus → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
  (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0)
  {V : Set (SymmetricProductSpace X d)}
  (hV : SymmetricProductSpace.mk '' {p : Fin d → X | ¬ Function.Injective p} ⊆ V)
  (hVc : ∀ x : SymmetricProductSpace X d, (∃ a ∈ points x, a ∈ (c.coord 0).source) → x ∈ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : ∀ (p : X) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
  {J : ℝ → ∀ x : SymmetricProductSpace X d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)

include hc hχ hχI hχ0 hV hVc hg hJ in
/-- **The split path of a long neck is a joined path**, when its cut-off is a function of the
radius: it is built from the path `J` scaled by this function. -/
theorem isJoinedPath_neckBasePath {ψ : ℝ → ℝ}
    (hψ : ∀ y, χ y = ψ (neckRadius (unitChart (torusCoordinates.coord 0)) y)) :
    IsJoinedPath (unitChart (c.coord 0)) (unitChart (torusCoordinates.coord 0)) ((4 / 15) ^ 2)
      (fun r => Scaling.scaledPath (fun _ _ => ψ r) J) (oldPart c hc) (newPart c)
      (neckBasePath c χ J) := by
  have hz := closedBall_subset_unitChart_target hc
  have hw := closedBall_subset_unitChart_target torusCoordinates_target
  have hε := neckParameter_mem_Ioo
  have h := isPlumbing_modelSurface c hc
  obtain ⟨hχs, hχz⟩ := contMDiff_torusFunction hc hχ hχ0
  have hχI' : ∀ z, torusFunction c χ z ∈ Icc (0 : ℝ) 1 := fun z => by
    rw [torusFunction]
    split_ifs
    exacts [hχI _, ⟨le_rfl, zero_le_one⟩]
  have hbase : IsAlmostComplexPath 𝓘(ℝ, Fin (d + 1) → ℂ) (neckBasePath c χ J) :=
    isAlmostComplexPath_splitPath _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
      (isCompact_wideCore hc) (wideCore_subset c) (isCompact_torusCore c hc)
      (torusCore_subset_band c hc) hV (fun x ⟨a, ha, han⟩ => hVc x ⟨a, ha, by
        obtain ⟨w, hw, rfl⟩ := not_not.1 han
        exact (c.coord 0).map_target (hc ▸ ball_subset_ball (by norm_num) hw)⟩) hg hJ hχs hχI' hχz
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, neckBasePath c χ J s =
      splitPath (outerPart (oldPart c hc) hz hε) (isOpen_torusSide hw hε h)
        (disjoint_outerPart_torusSide hz hε h) (torusFunction c χ) J s := by
    intro s hs
    refine funext fun y => ContinuousLinearMap.ext (splitPath_eq_splitPath _ _ _ _
      (contMDiffOn_oldPiece c) (contMDiffOn_outerPart hz hε h) rfl ?_ ?_ y)
    · rintro x ⟨a, ha, han⟩
      refine hJ.2.1 s hs x (hVc x ⟨a, ha, ?_⟩)
      obtain ⟨w, hw', rfl⟩ : a ∈ (c.coord 0).symm '' closedBall 0 1 := by
        by_contra hn
        refine han ⟨?_, ?_⟩
        · rw [oldPiece_source]
          exact fun h' => hn (image_mono (closedBall_subset_closedBall (by norm_num)) h')
        · rwa [outerPart_source hz hε h, unitChart_symm_image_middle]
      exact (c.coord 0).map_target (hc ▸ closedBall_subset_ball (by norm_num) hw')
    · intro e he
      refine hχz e fun hcore => he ⟨torusCore_subset_band c hc hcore, ?_⟩
      obtain ⟨y, hy, rfl⟩ := hcore
      refine ⟨y, ?_, rfl⟩
      rw [unitChart_symm_image_middle]
      exact fun h' => hy (image_mono (closedBall_subset_ball (by norm_num)) h')
  have hjoin := isJoinedPath_splitPath hz hw hε h (χ := torusFunction c χ) (σ := ψ) (J := J)
    (fun y hy => by
      rw [← hψ, torusFunction]
      exact (if_pos ((newMap c).map_source hy.1)).trans (congrArg χ ((newMap c).left_inv hy.1)))
    (GenericPaths.isAlmostComplexPath_congr heq hbase)
  exact ⟨hbase, fun s hs => heq s hs ▸ hjoin.2 s hs⟩

end Path

section Cutoff

open FloerTheory.StageEdges
open FurtherProofs.RationalSurgery.FloerAnalysis.Stab (disjoint_torusCoord_source_crossNbhd
  crossNbhd)

/-- The divided chart of the torus is a holomorphic chart. -/
theorem unitChart_torus_mem_maximalAtlas :
    unitChart (torusCoordinates.coord 0) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω AngleTorus :=
  StructureGroupoid.trans_mem_maximalAtlas (torusCoordinates.coord_mem 0)
    (mem_groupoid_of_pregroupoid.2
      ⟨(contDiff_const.mul contDiff_id).contDiffOn, (contDiff_const.mul contDiff_id).contDiffOn⟩)

/-- **The cut-off of the proof can be a function of the radius**, zero up to `1/2` and one from
`1` on. -/
theorem exists_radialCutoff : ∃ ψ : ℝ → ℝ, (∀ r ≤ 1 / 2, ψ r = 0) ∧ (∀ r, 1 ≤ r → ψ r = 1) ∧
    ∃ χ : AngleTorus → ℝ,
      (∀ e, χ e = ψ (neckRadius (unitChart (torusCoordinates.coord 0)) e)) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ e, χ e ∈ Icc (0 : ℝ) 1) ∧
      (∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0) ∧
      ∀ e ∈ crossNbhd (3 / 2), χ e = 1 := by
  have hlt : radiusStep (14 / 15) < 1 := Real.smoothTransition.lt_one_of_lt_one (by norm_num)
  set a := radiusStep (14 / 15) with ha
  have hpos : 0 < 1 - a := by linarith
  set φ : ℝ → ℝ := fun x => Real.smoothTransition ((x - a) / (1 - a)) with hφ
  have hφ0 : ∀ x ≤ a, φ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)
  have hψ0 : ∀ r ≤ 14 / 15, φ (radiusStep r) = 0 := fun r hr =>
    hφ0 _ (Real.smoothTransition.monotone (by linarith))
  have hψ1 : ∀ r, 1 ≤ r → φ (radiusStep r) = 1 := fun r hr => by
    rw [radiusStep_of_one_le hr]
    exact Real.smoothTransition.one_of_one_le (div_self hpos.ne').ge
  refine ⟨fun r => φ (radiusStep r), fun r hr => hψ0 r (by linarith), hψ1, _, fun _ => rfl, ?_,
    fun e => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, fun e he => ?_⟩
  · refine ContMDiff.comp (g := φ) (ContDiff.contMDiff ?_) (contMDiff_radiusStep_neckRadius
      (closedBall_subset_unitChart_target torusCoordinates_target) unitChart_torus_mem_maximalAtlas)
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  · rintro _ ⟨t, ht, rfl⟩
    rw [mem_ball_zero_iff] at ht
    refine hψ0 _ ?_
    rw [neckRadius, unitChart_symm_image_closedBall, if_pos ⟨t, by simpa using by linarith, rfl⟩,
      unitChart_apply, (torusCoordinates.coord 0).right_inv (torusCoordinates_target ▸
        mem_ball_zero_iff.2 (by linarith)), norm_mul]
    norm_num
    linarith
  · refine hψ1 _ (le_of_eq ?_)
    rw [neckRadius, if_neg]
    rw [unitChart_symm_image_closedBall]
    rintro ⟨t, ht, rfl⟩
    exact disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num))
      ((torusCoordinates.coord 0).map_target (torusCoordinates_target ▸
        closedBall_subset_ball (by norm_num) ht)) he

end Cutoff

section Twist

open FurtherProofs.RationalSurgery.FloerAnalysis.Stab (neckBasePath stabPath neckTwist IsNeckZone
  neckZoneChart neckZoneDeriv neckNearDiagonal stabPath_apply contMDiffOn_neckAnnulus
  contMDiffOn_puncturedPiece)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c c₀ : BoundaryCoordinates X 1} {r B l : ℝ} {β : ℂ → ℝ} {d : ℕ}
  {χ₃ : SymmetricProductSpace X d → ℝ} {κ : AngleTorus → ℝ} {K₃ : Set (SymmetricProductSpace X d)}
  (h : IsNeckZone c c₀ r B l β χ₃ κ K₃) {χ : AngleTorus → ℝ}
  {J : ℝ → ∀ x : SymmetricProductSpace X (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x}
  {V : Set (SymmetricProductSpace X (d + 1))}
  (hV : ∀ x : SymmetricProductSpace X (d + 1),
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (neckNearDiagonal c V) g
    (neckBasePath c χ J))

include h hV hJ in
/-- At a tuple of the zone the path of the proof is the split path exactly when the twist commutes
with `i`. -/
theorem stabPath_neckZoneChart_eq_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : SymmetricProductSpace X d × (ℂ × AngleTorus)} (hq : q ∈ (neckZoneChart c c₀ r).source) :
    stabPath c c₀ r χ χ₃ κ l β J s (neckZoneChart c c₀ r q) =
        neckBasePath c χ J s (neckZoneChart c c₀ r q) ↔
      Scaling.mulI (ℂ × ℂ) * neckTwist χ₃ κ l β q =
        neckTwist χ₃ κ l β q * Scaling.mulI (ℂ × ℂ) := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  obtain ⟨hφ, hφ'⟩ := contMDiffOn_neckAnnulus c₀ r
  obtain ⟨hτ, hτ'⟩ := contMDiffOn_puncturedPiece c
  set N := neckTwist χ₃ κ l β q
  have hN : IsUnit (1 + N) := isUnit_one_add_of_norm_le (h.norm_neckTwist_le hq).1
  have hinv := chartDeriv_inverse (contMDiffOn_zoneChart _ _ _ _ _ _ _ hf hf' hφ' hτ)
    (contMDiffOn_zoneChart_symm _ _ _ _ _ _ _ hf hf' hφ hτ') hq
  have hbase : ∀ u : (Fin d → ℂ) × (ℂ × ℂ), neckBasePath c χ J s (neckZoneChart c c₀ r q)
      (neckZoneDeriv c c₀ r q u) = neckZoneDeriv c c₀ r q (Complex.I • u) := fun u => by
    rw [zoneDeriv_smul_I _ _ _ _ _ _ _ hf hf' hφ' hτ hq]
    exact hJ.2.1 s hs _ (h.mapsTo_neckNearDiagonal hV hq) _
  have hstab : ∀ u : (Fin d → ℂ) × (ℂ × ℂ),
      stabPath c c₀ r χ χ₃ κ l β J s (neckZoneChart c c₀ r q) (neckZoneDeriv c c₀ r q u) =
        neckZoneDeriv c c₀ r q (Complex.I • u.1, conjI N u.2) :=
    fun u => stabPath_apply c c₀ r χ χ₃ κ l β J s hq u.1 u.2
  constructor
  · intro he
    have hconj : conjI N = Scaling.mulI (ℂ × ℂ) := ContinuousLinearMap.ext fun u => by
      have hu := (hstab (0, u)).symm.trans ((ContinuousLinearMap.ext_iff.1 he _).trans
        (hbase (0, u)))
      exact congrArg Prod.snd ((hinv.1 _).symm.trans ((congrArg _ hu).trans (hinv.1 _)))
    have := one_add_mul_conjI hN
    rw [hconj, add_mul, mul_add, one_mul, mul_one] at this
    exact (add_left_cancel this).symm
  · intro hcomm
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← hinv.2 v]
    refine (hstab _).trans (Eq.trans ?_ (hbase _).symm)
    rw [conjI_of_commute hN hcomm]
    rfl

include h hV hJ in
/-- **The path of the proof is the split path** exactly at the tuples where its twist, if there is
one, commutes with `i`. -/
theorem stabPath_eq_neckBasePath_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (y : SymmetricProductSpace (ModelSurface c) (d + 1 + 1)) :
    stabPath c c₀ r χ χ₃ κ l β J s y = neckBasePath c χ J s y ↔
      ∀ q ∈ (neckZoneChart c c₀ r).source, neckZoneChart c c₀ r q = y →
        Scaling.mulI (ℂ × ℂ) * neckTwist χ₃ κ l β q =
          neckTwist χ₃ κ l β q * Scaling.mulI (ℂ × ℂ) := by
  constructor
  · rintro he q hq rfl
    exact (stabPath_neckZoneChart_eq_iff h hV hJ hs hq).1 he
  · intro hcomm
    by_cases hy : y ∈ (neckZoneChart (m := d) c c₀ r).target
    · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (neckZoneChart c c₀ r).source, neckZoneChart c c₀ r q = y :=
        ⟨_, (neckZoneChart c c₀ r).map_target hy, (neckZoneChart c c₀ r).right_inv hy⟩
      exact (stabPath_neckZoneChart_eq_iff h hV hJ hs hq).2 (hcomm q hq rfl)
    · refine ContinuousLinearMap.ext fun v => h.stabPath_eq_base hV hJ hs ?_ v
      rintro ⟨q, hq, rfl⟩
      exact hy ((neckZoneChart c c₀ r).map_source (h.zoneCore_subset hq))

end Twist

end Links5
