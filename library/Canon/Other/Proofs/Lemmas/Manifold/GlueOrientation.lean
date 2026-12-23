import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Assoc
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Congr
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Orientations of glued manifolds

Let `c₁`, `c₂` be collars, the first preserving and the second reversing one orientation of
`Y × [0, ∞)`. Then the glued manifold has an orientation for which both inclusions preserve
orientations away from the seam. The comparison maps between glued manifolds (functoriality,
associativity, absorption of cylinders) preserve orientations.
-/

noncomputable section

open Module Set Function Filter
open scoped Manifold Topology ContDiff

namespace Canon.Manifold

/-- The coordinate of the half line moved by one near `1`: `s - 1` for `s ≤ 2` and `s` for
`5 ≤ s`. -/
def seamShift (z : EuclideanHalfSpace 1) : ℝ :=
  stretchDiffeomorph.symm (halfLineCoord z)

theorem seamShift_pos {z : EuclideanHalfSpace 1} (hz : 1 < halfLineCoord z) : 0 < seamShift z :=
  stretch_symm_pos hz

theorem seamShift_neg {z : EuclideanHalfSpace 1} (hz : halfLineCoord z < 1) : seamShift z < 0 := by
  rw [seamShift, stretchDiffeomorph_symm_of_le (by linarith)]
  linarith

theorem isLocalDiffeomorphAt_seamShift {z : EuclideanHalfSpace 1} (hz : 0 < halfLineCoord z) :
    IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) ∞ seamShift z :=
  IsLocalDiffeomorphAt.comp 𝓘(ℝ) ℝ (isLocalDiffeomorphAt_halfLineCoord hz)
    (stretchDiffeomorph.symm.isLocalDiffeomorph _)

theorem isLocalDiffeomorphAt_mk_neg_seamShift {z : EuclideanHalfSpace 1}
    (hz₀ : 0 < halfLineCoord z) (hz : halfLineCoord z < 1) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (fun w => halfLineMk (-seamShift w)) z :=
  IsLocalDiffeomorphAt.comp (𝓡∂ 1) (EuclideanHalfSpace 1)
    (IsLocalDiffeomorphAt.comp 𝓘(ℝ) ℝ (isLocalDiffeomorphAt_seamShift hz₀)
      ((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph _))
    (isLocalDiffeomorphAt_halfLineMk (neg_pos.2 (seamShift_neg hz)))

theorem isLocalDiffeomorphAt_mk_seamShift {z : EuclideanHalfSpace 1} (hz : 1 < halfLineCoord z) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (fun w => halfLineMk (seamShift w)) z :=
  IsLocalDiffeomorphAt.comp (𝓡∂ 1) (EuclideanHalfSpace 1)
    (isLocalDiffeomorphAt_seamShift (by linarith))
    (isLocalDiffeomorphAt_halfLineMk (seamShift_pos hz))

/-- At its fixed point the reflection of the unit interval in the half line has differential
`-1`. -/
theorem differential_mk_neg_seamShift_half :
    differential (𝓡∂ 1) (𝓡∂ 1) (fun w => halfLineMk (-seamShift w)) (halfLineMk (1 / 2)) =
      -ContinuousLinearMap.id ℝ _ := by
  set z := halfLineMk (1 / 2) with hz_def
  set ν : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 := fun w => halfLineMk (-seamShift w)
  have hz : halfLineCoord z = 1 / 2 := by simp [hz_def]
  have hν : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ ν z :=
    isLocalDiffeomorphAt_mk_neg_seamShift (by rw [hz]; norm_num) (by rw [hz]; norm_num)
  have hfix : ν z = z := by
    apply halfLineCoord_injective
    simp only [ν, halfLineCoord_mk, seamShift, hz]
    rw [stretchDiffeomorph_symm_of_le (by norm_num)]
    norm_num
  have hc : ∀ w, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord w := fun w =>
    (contMDiff_halfLineCoord (n := 1)).mdifferentiable one_ne_zero w
  have he : halfLineCoord ∘ ν =ᶠ[𝓝 z] (fun r : ℝ => 1 - r) ∘ halfLineCoord := by
    filter_upwards [(isOpen_lt continuous_halfLineCoord continuous_const).mem_nhds
      (show halfLineCoord z < 1 by rw [hz]; norm_num)] with w hw
    simp only [comp_apply, ν, halfLineCoord_mk]
    rw [max_eq_left (neg_nonneg.2 (seamShift_neg hw).le), seamShift,
      stretchDiffeomorph_symm_of_le (by linarith)]
    ring
  have hd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ => 1 - r) (halfLineCoord z) :=
    ((differentiable_const (1 : ℝ)).sub differentiable_id).differentiableAt.mdifferentiableAt
  have hd' : differential 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ => 1 - r) (halfLineCoord z) =
      -ContinuousLinearMap.id ℝ ℝ := by
    rw [differential, mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id _).const_sub 1).fderiv
  have hl : differential (𝓡∂ 1) 𝓘(ℝ) (halfLineCoord ∘ ν) z =
      (differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord z).comp (differential (𝓡∂ 1) (𝓡∂ 1) ν z) := by
    rw [differential_comp (hc _) (hν.mdifferentiableAt (by simp)), hfix]
  have hr : differential (𝓡∂ 1) 𝓘(ℝ) (halfLineCoord ∘ ν) z =
      (-ContinuousLinearMap.id ℝ ℝ).comp (differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord z) := by
    rw [← hd', ← differential_comp hd (hc z), differential, differential, he.mfderiv_eq]
  ext1 v
  apply (bijective_differential (n := ∞)
    (isLocalDiffeomorphAt_halfLineCoord (show 0 < halfLineCoord z by rw [hz]; norm_num))
    (by simp)).injective
  have := congrArg (fun A => A v) (hl.symm.trans hr)
  simpa using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y]

theorem isPreconnected_fibre {s : Set ℝ} (hs : IsPreconnected s) (y : Y) :
    IsPreconnected ((fun r => (y, halfLineMk r)) '' s) :=
  hs.image _ (continuous_const.prodMk continuous_halfLineMk).continuousOn

/-- The reflection of `Y × (0, 1)` reverses every orientation. -/
theorem preservesOrientationAt_neg_seamShift
    (oC : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y × EuclideanHalfSpace 1)) {y : Y}
    {z : EuclideanHalfSpace 1} (hz₀ : 0 < halfLineCoord z) (hz : halfLineCoord z < 1) :
    PreservesOrientationAt oC (-oC) (fun p : Y × EuclideanHalfSpace 1 =>
      (p.1, halfLineMk (-seamShift p.2))) (y, z) := by
  set ρ : Y × EuclideanHalfSpace 1 → Y × EuclideanHalfSpace 1 :=
    Prod.map id (fun w => halfLineMk (-seamShift w)) with hρ_def
  change PreservesOrientationAt oC (-oC) ρ (y, z)
  have hρ : ∀ p : Y × EuclideanHalfSpace 1, 0 < halfLineCoord p.2 → halfLineCoord p.2 < 1 →
      IsLocalDiffeomorphAt (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ ρ p := fun p h₀ h₁ =>
    ((Diffeomorph.refl J Y ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorphAt_mk_neg_seamShift h₀ h₁)
  have hmem : ∀ p ∈ (fun r => (y, halfLineMk r)) '' Ioo 0 1,
      0 < halfLineCoord p.2 ∧ halfLineCoord p.2 < 1 := by
    rintro _ ⟨r, hr, rfl⟩
    simpa [max_eq_left hr.1.le] using hr
  refine PreservesOrientationAt.of_isPreconnected (x := (y, halfLineMk (1 / 2)))
    (isPreconnected_fibre isPreconnected_Ioo y)
    (fun p hp => ((hρ p (hmem p hp).1 (hmem p hp).2).contMDiffAt).of_le (by simp))
    (fun p hp => bijective_differential (hρ p (hmem p hp).1 (hmem p hp).2) (by simp))
    ⟨1 / 2, by norm_num, rfl⟩ ?_ ⟨halfLineCoord z, ⟨hz₀, hz⟩, by simp⟩
  have hp : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (fun w => halfLineMk (-seamShift w))
      (halfLineMk (1 / 2)) :=
    isLocalDiffeomorphAt_mk_neg_seamShift (by simp) (by norm_num [halfLineCoord_mk])
  have hfix : halfLineMk (-seamShift (halfLineMk (1 / 2))) = halfLineMk (1 / 2) := by
    rw [seamShift, halfLineCoord_mk, max_eq_left (by norm_num),
      stretchDiffeomorph_symm_of_le (by norm_num)]
    norm_num
  have hD : (differential (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ρ
      (y, halfLineMk (1 / 2))).toLinearMap =
      (LinearMap.id : E →ₗ[ℝ] E).prodMap
        (-(LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _)) := by
    rw [differential, hρ_def, mfderiv_prodMap mdifferentiableAt_id
      (hp.mdifferentiableAt (by simp)), mfderiv_id]
    have := differential_mk_neg_seamShift_half
    rw [differential] at this
    rw [this]
    rfl
  unfold PreservesOrientationAt
  rw [show ρ (y, halfLineMk (1 / 2)) = (y, halfLineMk (1 / 2)) from Prod.ext rfl hfix, hD]
  refine (preservesOrientation_or_neg ?_ _ _).resolve_left fun hcon => ?_
  · exact bijective_id.prodMap (neg_involutive).bijective
  · rw [preservesOrientation_self_iff_det_pos, LinearMap.det_prodMap, LinearMap.det_id,
      ← neg_one_smul ℝ (LinearMap.id (M := EuclideanSpace ℝ (Fin 1))), LinearMap.det_smul,
      finrank_euclideanSpace_fin, LinearMap.det_id] at hcon
    norm_num at hcon

variable {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]

/-- The orientation pushed forward from a point is preserved at that point. -/
private theorem preservesOrientation_push_of_eq {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) M] [IsManifold (J.prod (𝓡∂ 1)) 1 M]
    [TopologicalSpace N] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) N] {f : M → N}
    (o : ManifoldOrientation (J.prod (𝓡∂ 1)) M) {x x' : M} (h : x' = x)
    (hb : Bijective (differential (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) f x')) :
    PreservesOrientation (differential (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) f x).toLinearMap
      (o.orient x) (pushOrientation (LinearEquiv.ofBijective
        (differential (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) f x').toLinearMap hb) (o.orient x')) := by
  subst h
  exact preservesOrientation_push _ _

omit [FiniteDimensional ℝ E] [IsManifold J ∞ Y] in
/-- A local diffeomorphism is open at its point. -/
private theorem nhds_le_map {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) M] [TopologicalSpace N]
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) N] {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ f x) :
    𝓝 (f x) ≤ map f (𝓝 x) := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  rw [Filter.map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hx) hΦ), hΦ hx]
  exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hx).ge

namespace CollarGluing

variable (G : CollarGluing J Y W₁ W₂)

/-- The seam, read in the half line with its zero moved to `1`. -/
def shiftedSeam (p : Y × EuclideanHalfSpace 1) : G.Space := G.seam (p.1, seamShift p.2)

omit [FiniteDimensional ℝ E] in
theorem shiftedSeam_one (y : Y) : G.shiftedSeam (y, halfLineMk 1) = G.seam (y, 0) := by
  simp [shiftedSeam, seamShift, stretchDiffeomorph_symm_of_le one_le_two]

omit [FiniteDimensional ℝ E] in
theorem isLocalDiffeomorphAt_shiftedSeam {p : Y × EuclideanHalfSpace 1}
    (hp : 0 < halfLineCoord p.2) :
    IsLocalDiffeomorphAt (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ G.shiftedSeam p :=
  IsLocalDiffeomorphAt.comp (J.prod (𝓡∂ 1)) G.Space
    (((Diffeomorph.refl J Y ∞).isLocalDiffeomorph p.1).prodMap (isLocalDiffeomorphAt_seamShift hp))
    (G.isLocalDiffeomorph_seam _)

omit [FiniteDimensional ℝ E] in
theorem collar₁_mem_away₁ {p : Y × EuclideanHalfSpace 1} (hp : 0 < halfLineCoord p.2) :
    G.collar₁ p ∈ G.away₁ := fun ⟨y, hy⟩ => by
  rw [← congrArg Prod.snd (G.injective₁ hy), halfLineCoord_zero] at hp
  exact lt_irrefl _ hp

omit [FiniteDimensional ℝ E] in
theorem collar₂_mem_away₂ {p : Y × EuclideanHalfSpace 1} (hp : 0 < halfLineCoord p.2) :
    G.collar₂ p ∈ G.away₂ := fun ⟨y, hy⟩ => by
  rw [← congrArg Prod.snd (G.injective₂ hy), halfLineCoord_zero] at hp
  exact lt_irrefl _ hp

variable (oC : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y × EuclideanHalfSpace 1))
  (o₁ : ManifoldOrientation (J.prod (𝓡∂ 1)) W₁) (o₂ : ManifoldOrientation (J.prod (𝓡∂ 1)) W₂)

open scoped Classical in
/-- The orientations of the glued space pushed forward from the two pieces and, on the seam,
from the opposite of the orientation of `Y × [0, ∞)`. -/
def glueOrient (z : G.Space) :
    Orientation ℝ (E × EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (E × EuclideanSpace ℝ (Fin 1)))) :=
  if h₁ : ∃ w ∈ G.away₁, G.inl w = z then
    pushOrientation (LinearEquiv.ofBijective _
      (bijective_differential (G.isLocalDiffeomorphAt_inl h₁.choose_spec.1) (by simp)))
      (o₁.orient h₁.choose)
  else if h₂ : ∃ w ∈ G.away₂, G.inr w = z then
    pushOrientation (LinearEquiv.ofBijective _
      (bijective_differential (G.isLocalDiffeomorphAt_inr h₂.choose_spec.1) (by simp)))
      (o₂.orient h₂.choose)
  else
    have h₃ : ∃ y, G.seam (y, 0) = z := ((G.exists_away_or_zero z).resolve_left h₁).resolve_left h₂
    pushOrientation (LinearEquiv.ofBijective _
      (bijective_differential (G.isLocalDiffeomorphAt_shiftedSeam
        (p := (h₃.choose, halfLineMk 1)) (by simp)) (by simp)))
      ((-oC).orient (h₃.choose, halfLineMk 1))

theorem glueOrient_inl {w : W₁} (hw : w ∈ G.away₁) :
    PreservesOrientation (differential (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) G.inl w).toLinearMap
      (o₁.orient w) (G.glueOrient oC o₁ o₂ (G.inl w)) := by
  have h : ∃ w' ∈ G.away₁, G.inl w' = G.inl w := ⟨w, hw, rfl⟩
  rw [glueOrient, dif_pos h]
  exact preservesOrientation_push_of_eq o₁ (G.inl_injective h.choose_spec.2) _

theorem glueOrient_inr {w : W₂} (hw : w ∈ G.away₂) :
    PreservesOrientation (differential (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) G.inr w).toLinearMap
      (o₂.orient w) (G.glueOrient oC o₁ o₂ (G.inr w)) := by
  have h₁ : ¬∃ w' ∈ G.away₁, G.inl w' = G.inr w := fun ⟨_, hw', he⟩ => G.inl_ne_inr hw' he
  have h : ∃ w' ∈ G.away₂, G.inr w' = G.inr w := ⟨w, hw, rfl⟩
  rw [glueOrient, dif_neg h₁, dif_pos h]
  exact preservesOrientation_push_of_eq o₂ (G.inr_injective h.choose_spec.2) _

theorem glueOrient_shiftedSeam_one (y : Y) :
    PreservesOrientation (differential (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) G.shiftedSeam
      (y, halfLineMk 1)).toLinearMap ((-oC).orient (y, halfLineMk 1))
      (G.glueOrient oC o₁ o₂ (G.seam (y, 0))) := by
  have h₁ : ¬∃ w ∈ G.away₁, G.inl w = G.seam (y, 0) := fun ⟨_, hw, he⟩ =>
    hw ⟨y, by simpa [halfLineMk_of_nonpos] using (G.seam_eq_inl he.symm).2⟩
  have h₂ : ¬∃ w ∈ G.away₂, G.inr w = G.seam (y, 0) := fun ⟨_, hw, he⟩ =>
    hw ⟨y, by simpa [halfLineMk_of_nonpos] using (G.seam_eq_inr he.symm).2⟩
  have h₃ : ∃ y', G.seam (y', 0) = G.seam (y, 0) := ⟨y, rfl⟩
  have he : (h₃.choose, halfLineMk 1) = (y, halfLineMk (1 : ℝ)) :=
    congrArg (fun q => (q.1, halfLineMk (1 : ℝ))) (G.seam_injective h₃.choose_spec)
  have hb := bijective_differential
    (G.isLocalDiffeomorphAt_shiftedSeam (p := (h₃.choose, halfLineMk 1)) (by simp)) (by simp)
  have key := preservesOrientation_push_of_eq (-oC) (f := G.shiftedSeam) he hb
  rw [glueOrient, dif_neg h₁, dif_neg h₂]
  exact key

variable {oC o₁ o₂}

theorem preserves_shiftedSeam (hc₁ : IsOrientationPreserving oC o₁ G.collar₁)
    (hc₂ : IsOrientationReversing oC o₂ G.collar₂) {p : Y × EuclideanHalfSpace 1}
    (hp : 0 < halfLineCoord p.2) :
    PreservesOrientation (differential (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) G.shiftedSeam p).toLinearMap
      ((-oC).orient p) (G.glueOrient oC o₁ o₂ (G.shiftedSeam p)) := by
  obtain ⟨y, z⟩ := p
  have hid := (Diffeomorph.refl J Y ∞).isLocalDiffeomorph
  rcases lt_trichotomy (halfLineCoord z) 1 with hz | hz | hz
  · set m : Y × EuclideanHalfSpace 1 → W₁ :=
      G.collar₁ ∘ fun q => (q.1, halfLineMk (-seamShift q.2))
    have hflip := (hid y).prodMap (isLocalDiffeomorphAt_mk_neg_seamShift hp hz)
    have hmd : IsLocalDiffeomorphAt (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ m (y, z) :=
      IsLocalDiffeomorphAt.comp (J.prod (𝓡∂ 1)) W₁ hflip (G.isLocalDiffeomorph₁ _)
    have haway : m (y, z) ∈ G.away₁ := by
      refine G.collar₁_mem_away₁ ?_
      simpa [(seamShift_neg hz).le] using seamShift_neg hz
    have hm : PreservesOrientationAt (-oC) o₁ m (y, z) := by
      refine PreservesOrientationAt.comp (o' := oC) (hc₁ _) ?_
        (G.isLocalDiffeomorph₁.mdifferentiable (by simp) _) (hflip.mdifferentiableAt (by simp))
      exact preservesOrientationAt_neg_left_iff.2 (preservesOrientationAt_neg_seamShift oC hp hz)
    have he : G.shiftedSeam =ᶠ[𝓝 (y, z)] G.inl ∘ m := by
      filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_snd)
        continuous_const).mem_nhds (show halfLineCoord (y, z).2 < 1 from hz)] with q hq
      exact G.seam_of_nonpos (seamShift_neg hq).le
    unfold differential
    rw [he.mfderiv_eq, he.self_of_nhds]
    show PreservesOrientation (differential _ _ (G.inl ∘ m) _).toLinearMap _ _
    rw [differential_comp ((G.isLocalDiffeomorphAt_inl haway).mdifferentiableAt (by simp))
      (hmd.mdifferentiableAt (by simp))]
    exact PreservesOrientation.comp hm (G.glueOrient_inl oC o₁ o₂ haway)
  · obtain rfl : z = halfLineMk 1 := by rw [← hz, halfLineMk_coord]
    rw [G.shiftedSeam_one]
    exact G.glueOrient_shiftedSeam_one oC o₁ o₂ y
  · set m : Y × EuclideanHalfSpace 1 → W₂ :=
      G.collar₂ ∘ fun q => (q.1, halfLineMk (seamShift q.2))
    have hmem : ∀ q ∈ (fun r => (y, halfLineMk r)) '' Ioi 1, 1 < halfLineCoord q.2 := by
      rintro _ ⟨r, hr, rfl⟩
      simpa [max_eq_left (show (0 : ℝ) ≤ r by linarith [mem_Ioi.1 hr])] using hr
    have hmd : ∀ q : Y × EuclideanHalfSpace 1, 1 < halfLineCoord q.2 →
        IsLocalDiffeomorphAt (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ m q := fun q hq =>
      IsLocalDiffeomorphAt.comp (J.prod (𝓡∂ 1)) W₂
        ((hid q.1).prodMap (isLocalDiffeomorphAt_mk_seamShift hq)) (G.isLocalDiffeomorph₂ _)
    have haway : m (y, z) ∈ G.away₂ := by
      refine G.collar₂_mem_away₂ ?_
      simpa [(seamShift_pos hz).le] using seamShift_pos hz
    have hm : PreservesOrientationAt (-oC) o₂ m (y, z) := by
      refine PreservesOrientationAt.of_isPreconnected (x := (y, halfLineMk 6))
        (isPreconnected_fibre isPreconnected_Ioi y)
        (fun q hq => (hmd q (hmem q hq)).contMDiffAt.of_le (by simp))
        (fun q hq => bijective_differential (hmd q (hmem q hq)) (by simp))
        ⟨6, by norm_num, rfl⟩ ?_ ⟨halfLineCoord z, hz, by simp⟩
      refine PreservesOrientationAt.congr (f := G.collar₂)
        (preservesOrientationAt_neg_left_iff.2 (hc₂ _)) ?_
      filter_upwards [(isOpen_lt continuous_const
        (continuous_halfLineCoord.comp continuous_snd)).mem_nhds
        (show 5 < halfLineCoord (y, halfLineMk (6 : ℝ)).2 by norm_num)] with q hq
      simp only [m, comp_apply, seamShift] at hq ⊢
      rw [stretchDiffeomorph_symm_of_ge hq.le, halfLineMk_coord]
    have he : G.shiftedSeam =ᶠ[𝓝 (y, z)] G.inr ∘ m := by
      filter_upwards [(isOpen_lt continuous_const (continuous_halfLineCoord.comp
        continuous_snd)).mem_nhds (show 1 < halfLineCoord (y, z).2 from hz)] with q hq
      exact G.seam_of_nonneg (seamShift_pos hq).le
    unfold differential
    rw [he.mfderiv_eq, he.self_of_nhds]
    show PreservesOrientation (differential _ _ (G.inr ∘ m) _).toLinearMap _ _
    rw [differential_comp ((G.isLocalDiffeomorphAt_inr haway).mdifferentiableAt (by simp))
      ((hmd _ hz).mdifferentiableAt (by simp))]
    exact PreservesOrientation.comp hm (G.glueOrient_inr oC o₁ o₂ haway)

/-- The orientations pushed forward from the pieces and the seam are locally constant. -/
theorem eventually_preserves_glueOrient (hc₁ : IsOrientationPreserving oC o₁ G.collar₁)
    (hc₂ : IsOrientationReversing oC o₂ G.collar₂) (z : G.Space) :
    ∀ᶠ z' in 𝓝 z, PreservesOrientation
      (tangentCoordChange (J.prod (𝓡∂ 1)) z' z z').toLinearMap
      (G.glueOrient oC o₁ o₂ z') (G.glueOrient oC o₁ o₂ z) := by
  rcases G.exists_away_or_zero z with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
  · exact o₁.eventually_preserves_of_map _
      ((G.isLocalDiffeomorphAt_inl hw).contMDiffAt.of_le (by simp))
      (nhds_le_map (G.isLocalDiffeomorphAt_inl hw))
      (eventually_of_mem (G.away₁.isOpen.mem_nhds hw) fun v hv => G.glueOrient_inl oC o₁ o₂ hv)
  · exact o₂.eventually_preserves_of_map _
      ((G.isLocalDiffeomorphAt_inr hw).contMDiffAt.of_le (by simp))
      (nhds_le_map (G.isLocalDiffeomorphAt_inr hw))
      (eventually_of_mem (G.away₂.isOpen.mem_nhds hw) fun v hv => G.glueOrient_inr oC o₁ o₂ hv)
  · have hd := G.isLocalDiffeomorphAt_shiftedSeam (p := (y, halfLineMk 1)) (by simp)
    rw [← G.shiftedSeam_one]
    refine (-oC).eventually_preserves_of_map _ (hd.contMDiffAt.of_le (by simp)) (nhds_le_map hd) ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_halfLineCoord.comp
      continuous_snd)).mem_nhds (show 0 < halfLineCoord (y, halfLineMk (1 : ℝ)).2 by simp)]
      with q hq
    exact G.preserves_shiftedSeam hc₁ hc₂ hq

/-- The orientation of two oriented manifolds glued along collars, the first collar preserving
and the second reversing a given orientation of `Y × [0, ∞)`: the one for which both inclusions
preserve orientations off the seam.
-/
def orientation (hc₁ : IsOrientationPreserving oC o₁ G.collar₁)
    (hc₂ : IsOrientationReversing oC o₂ G.collar₂) :
    ManifoldOrientation (J.prod (𝓡∂ 1)) G.Space where
  orient := G.glueOrient oC o₁ o₂
  eventually_preserves := G.eventually_preserves_glueOrient hc₁ hc₂

variable {hc₁ : IsOrientationPreserving oC o₁ G.collar₁}
  {hc₂ : IsOrientationReversing oC o₂ G.collar₂}

theorem preservesOrientationAt_inl {w : W₁} (hw : w ∈ G.away₁) :
    PreservesOrientationAt o₁ (G.orientation hc₁ hc₂) G.inl w :=
  G.glueOrient_inl oC o₁ o₂ hw

theorem preservesOrientationAt_inr {w : W₂} (hw : w ∈ G.away₂) :
    PreservesOrientationAt o₂ (G.orientation hc₁ hc₂) G.inr w :=
  G.glueOrient_inr oC o₁ o₂ hw

omit [FiniteDimensional ℝ E] in
/-- Every point of the seam is a limit of points of the first manifold away from it. -/
theorem mem_closure_inl_away (y : Y) : G.seam (y, 0) ∈ closure (G.inl '' G.away₁) := by
  have ht : Tendsto (fun r : ℝ => G.seam (y, r)) (𝓝[<] 0) (𝓝 (G.seam (y, 0))) :=
    ((G.continuous_seam.comp (continuous_const.prodMk continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun r hr => ?_)
  have hr' : r < 0 := hr
  exact ⟨_, G.collar₁_mem_away₁ (by simpa [hr'.le] using hr'), (G.seam_of_nonpos hr'.le).symm⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold K ∞ Z]
  {oZ : ManifoldOrientation K Z}

/-- A local diffeomorphism out of a glued space preserves orientations if it does on the two
manifolds away from the seam. -/
theorem isOrientationPreserving_of_away {F : G.Space → Z}
    (hF : IsLocalDiffeomorph (J.prod (𝓡∂ 1)) K ∞ F)
    (h₁ : ∀ w ∈ G.away₁, PreservesOrientationAt o₁ oZ (F ∘ G.inl) w)
    (h₂ : ∀ w ∈ G.away₂, PreservesOrientationAt o₂ oZ (F ∘ G.inr) w) :
    IsOrientationPreserving (G.orientation hc₁ hc₂) oZ F := by
  refine isOrientationPreserving_of_dense (s := G.inl '' G.away₁ ∪ G.inr '' G.away₂) (fun z => ?_)
    (hF.contMDiff.of_le (by simp)) (fun z => bijective_differential (hF z) (by simp)) ?_
  · rcases G.exists_away_or_zero z with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
    · exact subset_closure (.inl ⟨w, hw, rfl⟩)
    · exact subset_closure (.inr ⟨w, hw, rfl⟩)
    · exact closure_mono subset_union_left (G.mem_closure_inl_away y)
  · rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact (G.preservesOrientationAt_inl hw).of_comp_right (h₁ w hw)
        (hF.mdifferentiable (by simp) _)
        ((G.isLocalDiffeomorphAt_inl hw).mdifferentiableAt (by simp))
    · exact (G.preservesOrientationAt_inr hw).of_comp_right (h₂ w hw)
        (hF.mdifferentiable (by simp) _)
        ((G.isLocalDiffeomorphAt_inr hw).mdifferentiableAt (by simp))

end CollarGluing

/-! ### Absorption -/

variable {W Z : Type*} [TopologicalSpace W] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W] [TopologicalSpace Z]
  [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) Z] [IsManifold (J.prod (𝓡∂ 1)) ∞ Z]
  {oW : ManifoldOrientation (J.prod (𝓡∂ 1)) W} {oZ : ManifoldOrientation (J.prod (𝓡∂ 1)) Z}

omit [IsManifold J ∞ Y] in
/-- Absorbing a cylinder preserves orientations if the inclusion of the manifold does. -/
theorem IsCylinderGluing.isOrientationPreserving_absorbMap [CompactSpace Y] [T2Space W]
    {c : Y × EuclideanHalfSpace 1 → W} {j : W → Z} {σ : Y × ℝ → Z}
    {k : Y × Icc (0 : ℝ) 1 → Z} (h : IsCylinderGluing J (J.prod (𝓡∂ 1)) c j σ k)
    (hj : ∀ x, (∀ y, c (y, 0) ≠ x) → PreservesOrientationAt oW oZ j x) :
    IsOrientationPreserving oW oZ (absorbMap c j σ k) := by
  intro x
  have hΨ := h.isLocalDiffeomorph_absorbMap
  have hcont : Continuous c := h.isLocalDiffeomorph_collar.isLocalHomeomorph.continuous
  have hclosed : IsClosed (c '' {p | halfLineCoord p.2 ≤ 5}) := by
    refine (IsCompact.image ?_ hcont).isClosed
    refine ((isCompact_univ (X := Y)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 5)).image
      continuous_halfLineMk)).of_isClosed_subset
      (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const) ?_
    exact fun p hp => ⟨mem_univ _, _, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩
  have hfar : ∀ w, w ∉ c '' {p | halfLineCoord p.2 ≤ 5} →
      PreservesOrientationAt oW oZ (absorbMap c j σ k) w := fun w hw =>
    (hj w fun y hy => hw ⟨(y, 0), by simp, hy⟩).congr
      (eventually_of_mem (hclosed.isOpen_compl.mem_nhds hw) fun v hv => h.absorbMap_eq_left hv)
  by_cases hx : ∃ p, c p = x
  · obtain ⟨⟨y, s⟩, rfl⟩ := hx
    refine PreservesOrientationAt.of_isPreconnected (x := c (y, halfLineMk 6))
      (isPreconnected_range (f := fun s => c (y, s))
        (hcont.comp (continuous_const.prodMk continuous_id)))
      (fun w _ => (hΨ w).contMDiffAt.of_le (by simp))
      (fun w _ => bijective_differential (hΨ w) (by simp))
      (mem_range_self (halfLineMk 6)) (hfar _ ?_) (mem_range_self s)
    rintro ⟨p, hp, he⟩
    rw [h.collar_injective he] at hp
    norm_num [halfLineCoord_mk] at hp
  · exact hfar x fun hw => hx ⟨_, hw.choose_spec.2⟩

namespace CollarGluing

variable {oC : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y × EuclideanHalfSpace 1)}
  {oI : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y × Icc (0 : ℝ) 1)}

/-- Absorbing a cylinder glued at its bottom preserves orientations. -/
theorem isOrientationPreserving_absorbMap_inl [CompactSpace Y] [T2Space W]
    {G : CollarGluing J Y W (Y × Icc (0 : ℝ) 1)} (hG : G.collar₂ = cylinderCollarBot Y)
    {hc₁ : IsOrientationPreserving oC oW G.collar₁}
    {hc₂ : IsOrientationReversing oC oI G.collar₂} :
    IsOrientationPreserving oW (G.orientation hc₁ hc₂)
      (absorbMap G.collar₁ G.inl G.seam G.inr) :=
  (G.isCylinderGluing_inl hG).isOrientationPreserving_absorbMap
    fun _ hw => G.preservesOrientationAt_inl fun ⟨y, hy⟩ => hw y hy

/-- Absorbing a cylinder glued at its top preserves orientations. -/
theorem isOrientationPreserving_absorbMap_inr [CompactSpace Y] [T2Space W]
    {G : CollarGluing J Y (Y × Icc (0 : ℝ) 1) W} (hG : G.collar₁ = cylinderCollarTop Y)
    {hc₁ : IsOrientationPreserving oC oI G.collar₁}
    {hc₂ : IsOrientationReversing oC oW G.collar₂} :
    IsOrientationPreserving oW (G.orientation hc₁ hc₂)
      (absorbMap G.collar₂ G.inr (fun q => G.seam (q.1, -q.2))
        (fun p => G.inl (p.1, intervalFlip p.2))) :=
  (G.isCylinderGluing_inr hG).isOrientationPreserving_absorbMap
    fun _ hw => G.preservesOrientationAt_inr fun ⟨y, hy⟩ => hw y hy

/-! ### Functoriality and associativity -/

variable {V₁ : Type*} [TopologicalSpace V₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) V₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ V₁]
  {V₂ : Type*} [TopologicalSpace V₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) V₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ V₂]
  {oC' : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y × EuclideanHalfSpace 1)}
  {o₁ : ManifoldOrientation (J.prod (𝓡∂ 1)) W₁} {o₂ : ManifoldOrientation (J.prod (𝓡∂ 1)) W₂}
  {o₁' : ManifoldOrientation (J.prod (𝓡∂ 1)) V₁} {o₂' : ManifoldOrientation (J.prod (𝓡∂ 1)) V₂}

/-- The diffeomorphism of glued spaces induced by orientation-preserving diffeomorphisms
preserves orientations. -/
theorem isOrientationPreserving_congr {G : CollarGluing J Y W₁ W₂} {G' : CollarGluing J Y V₁ V₂}
    {φ : W₁ ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ V₁}
    {ψ : W₂ ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ V₂}
    (h₁ : ∀ y, ∀ᶠ p in 𝓝 (y, 0), φ (G.collar₁ p) = G'.collar₁ p)
    (h₂ : ∀ y, ∀ᶠ p in 𝓝 (y, 0), ψ (G.collar₂ p) = G'.collar₂ p)
    {hc₁ : IsOrientationPreserving oC o₁ G.collar₁}
    {hc₂ : IsOrientationReversing oC o₂ G.collar₂}
    {hc₁' : IsOrientationPreserving oC' o₁' G'.collar₁}
    {hc₂' : IsOrientationReversing oC' o₂' G'.collar₂}
    (hφ : IsOrientationPreserving o₁ o₁' φ) (hψ : IsOrientationPreserving o₂ o₂' ψ) :
    IsOrientationPreserving (G.orientation hc₁ hc₂) (G'.orientation hc₁' hc₂') (congr h₁ h₂) := by
  refine G.isOrientationPreserving_of_away (congr h₁ h₂).isLocalDiffeomorph
    (fun w hw => ?_) fun w hw => ?_
  · have hw' : φ w ∈ G'.away₁ := fun ⟨y, hy⟩ =>
      hw ⟨y, φ.injective ((h₁ y).self_of_nhds.trans hy)⟩
    exact (G'.preservesOrientationAt_inl hw').comp (hφ w)
      ((G'.isLocalDiffeomorphAt_inl hw').mdifferentiableAt (by simp))
      (φ.mdifferentiable (by simp) w)
  · have hw' : ψ w ∈ G'.away₂ := fun ⟨y, hy⟩ =>
      hw ⟨y, ψ.injective ((h₂ y).self_of_nhds.trans hy)⟩
    exact (G'.preservesOrientationAt_inr hw').comp (hψ w)
      ((G'.isLocalDiffeomorphAt_inr hw').mdifferentiableAt (by simp))
      (ψ.mdifferentiable (by simp) w)

variable {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H Y'] [IsManifold J ∞ Y']
  {W₃ : Type*} [TopologicalSpace W₃] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₃]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₃]
  {oD oD' : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y' × EuclideanHalfSpace 1)}
  {o₃ : ManifoldOrientation (J.prod (𝓡∂ 1)) W₃}

/-- The associativity diffeomorphism preserves orientations. -/
theorem AssocData.isOrientationPreserving_diffeomorph
    {G₁ : CollarGluing J Y W₁ W₂} {G₂ : CollarGluing J Y' W₂ W₃}
    {G : CollarGluing J Y' G₁.Space W₃} {G' : CollarGluing J Y W₁ G₂.Space}
    (h : AssocData G₁ G₂ G G')
    {a₁ : IsOrientationPreserving oC o₁ G₁.collar₁} {a₂ : IsOrientationReversing oC o₂ G₁.collar₂}
    {b₁ : IsOrientationPreserving oD o₂ G₂.collar₁} {b₂ : IsOrientationReversing oD o₃ G₂.collar₂}
    {d₁ : IsOrientationPreserving oD' (G₁.orientation a₁ a₂) G.collar₁}
    {d₂ : IsOrientationReversing oD' o₃ G.collar₂}
    {e₁ : IsOrientationPreserving oC' o₁ G'.collar₁}
    {e₂ : IsOrientationReversing oC' (G₂.orientation b₁ b₂) G'.collar₂} :
    IsOrientationPreserving (G.orientation d₁ d₂) (G'.orientation e₁ e₂) h.diffeomorph := by
  refine G.isOrientationPreserving_of_away h.diffeomorph.isLocalDiffeomorph
    (fun q hq => ?_) fun w hw => ?_
  · have hd : ∀ q' ∈ G.away₁, IsLocalDiffeomorphAt (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞
        (h.diffeomorph ∘ G.inl) q' := fun q' hq' =>
      IsLocalDiffeomorphAt.comp (J.prod (𝓡∂ 1)) G'.Space (G.isLocalDiffeomorphAt_inl hq')
        (h.diffeomorph.isLocalDiffeomorph _)
    have key : ∀ q' ∈ G.away₁, q' ∈ G₁.inl '' G₁.away₁ ∪ G₁.inr '' G₁.away₂ →
        PreservesOrientationAt (G₁.orientation a₁ a₂) (G'.orientation e₁ e₂)
          (h.diffeomorph ∘ G.inl) q' := by
      rintro q' hq' (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · have hw' : w ∈ G'.away₁ := fun ⟨y, hy⟩ => hw ⟨y, (h.right₁ (y, 0)).symm.trans hy⟩
        refine (G₁.preservesOrientationAt_inl hw).of_comp_right ?_
          ((hd _ hq').mdifferentiableAt (by simp))
          ((G₁.isLocalDiffeomorphAt_inl hw).mdifferentiableAt (by simp))
        exact (G'.preservesOrientationAt_inl hw').congr (Eventually.of_forall fun _ => rfl)
      · have h₂ : w ∈ G₂.away₁ := fun ⟨z, hz⟩ =>
          hq' ⟨z, (h.left₁ (z, 0)).trans (congrArg G₁.inr hz)⟩
        have h' : G₂.inl w ∈ G'.away₂ := fun ⟨y, hy⟩ =>
          hw ⟨y, G₂.inl_injective ((h.right₂ (y, 0)).symm.trans hy)⟩
        refine (G₁.preservesOrientationAt_inr hw).of_comp_right ?_
          ((hd _ hq').mdifferentiableAt (by simp))
          ((G₁.isLocalDiffeomorphAt_inr hw).mdifferentiableAt (by simp))
        exact ((G'.preservesOrientationAt_inr h').comp (G₂.preservesOrientationAt_inl h₂)
          ((G'.isLocalDiffeomorphAt_inr h').mdifferentiableAt (by simp))
          ((G₂.isLocalDiffeomorphAt_inl h₂).mdifferentiableAt (by simp))).congr
          (Eventually.of_forall fun _ => rfl)
    rcases G₁.exists_away_or_zero q with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
    · exact key _ hq (.inl ⟨w, hw, rfl⟩)
    · exact key _ hq (.inr ⟨w, hw, rfl⟩)
    · refine PreservesOrientationAt.of_frequently ((hd _ hq).contMDiffAt.of_le (by simp))
        (bijective_differential (hd _ hq) (by simp)) ?_
      refine ((mem_closure_iff_frequently.1 (G₁.mem_closure_inl_away y)).and_eventually
        (G.away₁.isOpen.mem_nhds hq)).mono ?_
      exact fun q' hq' => key q' hq'.2 (.inl hq'.1)
  · have h₂ : w ∈ G₂.away₂ := fun ⟨z, hz⟩ => hw ⟨z, (h.left₂ (z, 0)).trans hz⟩
    have h' : G₂.inr w ∈ G'.away₂ := fun ⟨y, hy⟩ =>
      G₂.inr_ne_inl h₂ (hy.symm.trans (h.right₂ (y, 0)))
    exact ((G'.preservesOrientationAt_inr h').comp (G₂.preservesOrientationAt_inr h₂)
      ((G'.isLocalDiffeomorphAt_inr h').mdifferentiableAt (by simp))
      ((G₂.isLocalDiffeomorphAt_inr h₂).mdifferentiableAt (by simp))).congr
      (Eventually.of_forall fun _ => rfl)

end CollarGluing

end Canon.Manifold
