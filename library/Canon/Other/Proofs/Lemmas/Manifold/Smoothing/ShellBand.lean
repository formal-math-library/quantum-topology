import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.ProductCircle
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ShellLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology

/-!
# The band of the zeros of a shell level

The zeros of a shell level over the closed middle band are a compact surface whose interior lies
over the open middle. A squeeze of the first coordinate carries the image of the shell onto the
image of its open middle, with the values of the level.

## Main results

* `Canon.Smoothing.IsShellLevel.isCompact_bandZeros`;
* `Canon.Smoothing.IsShellLevel.isTopologicalManifoldWithBoundary_bandZeros`;
* `Canon.Smoothing.IsShellLevel.exists_squeeze`: the squeeze, homotopic to the identity along
  the levels.
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff unitInterval

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The open middle of the shell. -/
def shellMiddle : Set E3 := {x | |x 0| < 2} ∩ shellCylinder

theorem isOpen_abs_lt (a : ℝ) : IsOpen {x : E3 | |x 0| < a} :=
  isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const

variable {N : Type*} [TopologicalSpace N] {e : E3 → N} {H : N → ℝ}

/-- The zeros over the closed middle band. -/
def bandZeros (e : E3 → N) (H : N → ℝ) : Set N :=
  {y ∈ shellZeros e H | |shellInverse e y 0| ≤ 2}

variable (he : IsOpenEmbedding (shellCylinder.domRestrict e))
include he

theorem isOpen_image_middle : IsOpen (e '' shellMiddle) :=
  isOpen_image_shell he (isOpen_abs_lt 2)

theorem mem_image_middle_iff {y : N} :
    y ∈ e '' shellMiddle ↔ y ∈ e '' shellCylinder ∧ |shellInverse e y 0| < 2 := by
  constructor
  · rintro ⟨x, ⟨hx2, hx⟩, rfl⟩
    exact ⟨mem_image_of_mem e hx, by rwa [shellInverse_apply he hx]⟩
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    rw [shellInverse_apply he hx] at h
    exact ⟨x, ⟨h, hx⟩, rfl⟩

theorem zeros_middle_subset_bandZeros :
    {y | y ∈ e '' shellMiddle ∧ H y = 0} ⊆ bandZeros e H := by
  rintro y ⟨hy, h0⟩
  obtain ⟨hy1, hy2⟩ := (mem_image_middle_iff he).1 hy
  exact ⟨⟨hy1, h0⟩, hy2.le⟩

theorem mem_middle_of_mem_bandZeros {y : N} (hy : y ∈ bandZeros e H)
    (h2 : |shellInverse e y 0| < 2) : y ∈ e '' shellMiddle :=
  (mem_image_middle_iff he).2 ⟨hy.1.1, h2⟩

variable [ChartedSpace E3 N]

/-- The zeros over the band are compact. -/
theorem IsShellLevel.isCompact_bandZeros [T2Space N] (h : IsShellLevel e H) :
    IsCompact (bandZeros e H) := by
  obtain ⟨δ, hδ, hends⟩ := h.ends
  set K : Set E3 := (fun p : ℝ × ℝ × Circle => shellPoint p.1 p.2.1 p.2.2) ''
    (Icc (-2) 2 ×ˢ (Icc (1 + δ) (2 - δ) ×ˢ univ))
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)).image continuous_shellPoint
  have hKs : K ⊆ shellCylinder := by
    rintro _ ⟨⟨t, r, z⟩, ⟨-, ⟨h1, h2⟩, -⟩, rfl⟩
    exact shellPoint_mem z (by linarith) (by linarith)
  have hsub : bandZeros e H = e '' K ∩ H ⁻¹' {0} := by
    ext y
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, h0⟩, h2⟩
      rw [shellInverse_apply he hx] at h2
      refine ⟨⟨x, ⟨(x 0, cylinderRadius x, shellAngle x), ⟨abs_le.1 h2, ⟨?_, ?_⟩, mem_univ _⟩,
        shellPoint_coords (pos_of_mem_shellCylinder hx)⟩, rfl⟩, h0⟩
      · exact (le_of_not_ge fun hle => ((hends x hx).1 hle).ne h0)
      · exact (le_of_not_ge fun hle => ((hends x hx).2 hle).ne' h0)
    · rintro ⟨⟨x, hxK, rfl⟩, h0⟩
      refine ⟨⟨mem_image_of_mem e (hKs hxK), h0⟩, ?_⟩
      rw [shellInverse_apply he (hKs hxK)]
      obtain ⟨⟨t, r, z⟩, ⟨ht, -⟩, rfl⟩ := hxK
      rw [shellPoint_apply_zero]
      exact abs_le.2 ht
  rw [hsub]
  exact (isCompact_image_shell he hK hKs).of_isClosed_subset
    ((h.smooth.continuousOn.mono (image_mono hKs)).preimage_isClosed_of_isClosed
      (isCompact_image_shell he hK hKs).isClosed isClosed_singleton) inter_subset_left

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SecondCountableTopology N]

omit [T2Space N] [SecondCountableTopology N] in
/-- The zeros over the band are a surface at each point over the open middle, which is interior. -/
theorem IsShellLevel.mem_manifoldInterior_bandZeros (h : IsShellLevel e H) (y : bandZeros e H)
    (hy : |shellInverse e y 0| < 2) : y ∈ manifoldInterior 2 (bandZeros e H) := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have hW := isOpen_image_middle he
  have hyW := mem_middle_of_mem_bandZeros he y.2 hy
  have hHW : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H (e '' shellMiddle) :=
    h.smooth.mono (image_mono inter_subset_right)
  obtain ⟨v, hv⟩ : ∃ v : E3, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v ≠ (0 : ℝ) := by
    by_contra! hall
    exact h.regular y y.2.1.1 y.2.1.2 (ContinuousLinearMap.ext hall)
  have hbd : (𝓡∂ 3).boundary N = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  obtain ⟨d, -, hyd, hdW, hd⟩ := exists_levelChart hW (contMDiffOn_spaceHalfCharts hHW) hyW
    ⟨_, fun hb => absurd hb (by simp [hbd]),
      fun h0 => hv ((mfderiv_spaceHalfCharts_apply hW hHW hyW v).trans h0)⟩
  obtain ⟨c, hcs, hc⟩ := exists_halfPlaneChart y d fun z hz => by
    rw [hd z hz]
    exact ⟨fun hzb => hzb.1.2, fun h0 => zeros_middle_subset_bandZeros he ⟨hdW hz, h0⟩⟩
  refine not_not.1 fun hb => ?_
  have hyc : y ∈ c.source := hcs ▸ hyd
  have h0 := mem_manifoldBoundary_halfSpace_iff.1
    ((OpenPartialHomeomorph.mem_manifoldBoundary_iff c hyc).1 hb)
  rw [hc y hyc] at h0
  have h1 := mem_boundary_iff_chart_zero d hyd
  rw [hbd] at h1
  exact h1.2 (by simpa [planeCoordinates] using h0)

/-- The zeros over the band are a compact surface with boundary. -/
theorem IsShellLevel.isTopologicalManifoldWithBoundary_bandZeros (h : IsShellLevel e H) :
    IsTopologicalManifoldWithBoundary 2 (bandZeros e H) := by
  obtain ⟨τ, hτ1, hτ2, hslab⟩ := h.slab
  refine ⟨inferInstance, inferInstance, fun y => ?_⟩
  rcases y.2.2.lt_or_eq with hy | hy
  · exact exists_halfSpace_chart_of_mem_manifoldInterior
      (h.mem_manifoldInterior_bandZeros he y hy)
  -- near the ends the zeros are a product
  have : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
  have hP : IsTopologicalManifoldWithBoundary 2 (Icc (-2 : ℝ) 2 × Circle) :=
    (isTopologicalManifoldWithBoundary_of_chartedSpace (M := Icc (-2 : ℝ) 2)
      (n := 1)).prod_circle
  let O : Set (bandZeros e H) := {z | τ < |shellInverse e z 0|}
  have hinv : Continuous fun z : bandZeros e H => shellInverse e z :=
    (continuousOn_shellInverse he).comp_continuous continuous_subtype_val fun z => z.2.1.1
  have hO : IsOpen O :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp hinv).abs
  let f : O → Icc (-2 : ℝ) 2 × Circle := fun z =>
    (⟨shellInverse e z.1 0, abs_le.1 z.1.2.2⟩, shellAngle (shellInverse e z.1))
  have hfc : Continuous f := by
    refine Continuous.prodMk (((PiLp.continuous_apply 2 _ 0).comp
      (hinv.comp continuous_subtype_val)).subtype_mk _) ?_
    exact continuousOn_shellAngle.comp_continuous (hinv.comp continuous_subtype_val) fun z =>
      pos_of_mem_shellCylinder (shellInverse_mem z.1.2.1.1).1
  set P : Set (Icc (-2 : ℝ) 2 × Circle) := {p | τ < |(p.1 : ℝ)|}
  have hP' : IsOpen P := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst).abs
  have hg : ∀ p : P, e (shellPoint p.1.1 (3 / 2) p.1.2) ∈ bandZeros e H ∧
      shellInverse e (e (shellPoint p.1.1 (3 / 2) p.1.2)) = shellPoint p.1.1 (3 / 2) p.1.2 :=
    fun p => by
    have hm : shellPoint (p.1.1 : ℝ) (3 / 2) p.1.2 ∈ shellCylinder :=
      shellPoint_mem _ (by norm_num) (by norm_num)
    have hi := shellInverse_apply he hm
    refine ⟨⟨⟨mem_image_of_mem e hm, ?_⟩, ?_⟩, hi⟩
    · rw [hslab _ hm (by rw [shellPoint_apply_zero]; exact le_of_lt p.2),
        cylinderRadius_shellPoint (by norm_num), sub_self]
    · rw [hi, shellPoint_apply_zero]
      exact abs_le.2 p.1.1.2
  let F : O ≃ₜ P :=
    { toFun := fun z => ⟨f z, z.2⟩
      invFun := fun p => ⟨⟨_, (hg p).1⟩, by
        show τ < |shellInverse e _ 0|
        rw [(hg p).2, shellPoint_apply_zero]
        exact p.2⟩
      left_inv := fun z => by
        obtain ⟨⟨x, hx, hxe⟩, h0⟩ := z.1.2.1
        have hi : shellInverse e z.1 = x := hxe ▸ shellInverse_apply he hx
        have hx0 : τ ≤ |x 0| := hi ▸ le_of_lt z.2
        refine Subtype.ext (Subtype.ext ?_)
        show e (shellPoint (shellInverse e z.1 0) (3 / 2) (shellAngle (shellInverse e z.1))) = z.1
        rw [hi, ← hxe]
        rw [← hxe, hslab x hx hx0, sub_eq_zero] at h0
        rw [← h0, shellPoint_coords (pos_of_mem_shellCylinder hx)]
      right_inv := fun p => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
        · show shellInverse e _ 0 = _
          rw [(hg p).2, shellPoint_apply_zero]
        · show shellAngle (shellInverse e _) = _
          rw [(hg p).2, shellAngle_shellPoint (by norm_num)]
      continuous_toFun := hfc.subtype_mk _
      continuous_invFun := by
        refine (Continuous.subtype_mk ?_ _).subtype_mk _
        exact (continuousOn_shell he).comp_continuous (continuous_shellPoint.comp
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))))
          fun p => shellPoint_mem _ (by norm_num) (by norm_num) }
  obtain ⟨c, hc⟩ := (hP.of_isOpenEmbedding
    (hP'.isOpenEmbedding_subtypeVal.comp F.isOpenEmbedding)).exists_chart
      ⟨y, show τ < |shellInverse e y 0| by rw [hy]; exact hτ2⟩
  have : Nonempty O := ⟨⟨y, show τ < |shellInverse e y 0| by rw [hy]; exact hτ2⟩⟩
  set Y : O := ⟨y, show τ < |shellInverse e y 0| by rw [hy]; exact hτ2⟩
  have hY : (hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm (Y : _) = Y :=
    hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv _
  exact ⟨(hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans c, by
    refine ⟨?_, ?_⟩
    · simp [O, hy, hτ2]
    · simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
      exact hY.symm ▸ hc⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SecondCountableTopology N] in
/-- The image of the shell is squeezed onto that of its middle, keeping the values of the level,
and the squeeze restricted to the middle is joined to the identity there through maps that keep
them too. -/
theorem IsShellLevel.exists_squeeze (h : IsShellLevel e H) :
    ∃ (Φ : e '' shellCylinder ≃ₜ e '' shellMiddle)
      (K : C(I × e '' shellMiddle, e '' shellMiddle)),
      (∀ y, H (Φ y : N) = H y) ∧ (∀ y, K (0, y) = y) ∧
      (∀ y : e '' shellMiddle, (K (1, y) : N) = Φ ⟨y, image_mono inter_subset_right y.2⟩) ∧
      ∀ q, H (K q : N) = H (q.2 : N) := by
  obtain ⟨τ, hτ1, hτ2, hslab⟩ := h.slab
  have hτ0 : 0 ≤ τ := by linarith
  let m : ℝ → E3 → E3 := fun s x => x + (s - x 0) • EuclideanSpace.single 0 1
  have hm0 : ∀ s x, m s x 0 = s := fun s x => by simp [m]
  have hmr : ∀ s x, cylinderRadius (m s x) = cylinderRadius x := fun s x => by
    simp [m, cylinderRadius]
  have hms : ∀ s {x}, x ∈ shellCylinder → m s x ∈ shellCylinder := fun s x hx => by
    show 1 < cylinderRadius _ ∧ cylinderRadius _ < 2
    rwa [hmr]
  have hmid : ∀ x, m (x 0) x = x := fun x => by simp [m]
  have hmm : ∀ s s' x, m s (m s' x) = m s x := fun s s' x => by
    ext i
    fin_cases i <;> simp [m]
  have hmc : Continuous fun p : ℝ × E3 => m p.1 p.2 := by unfold m; fun_prop
  have hval : ∀ {x}, x ∈ shellCylinder → ∀ s, (|x 0| ≤ τ → s = x 0) → (τ ≤ |x 0| → τ ≤ |s|) →
      H (e (m s x)) = H (e x) := fun {x} hx s h1 h2 => by
    rcases le_total |x 0| τ with hle | hle
    · rw [h1 hle, hmid]
    · rw [hslab _ (hms s hx) (by rw [hm0]; exact h2 hle), hslab x hx hle, hmr]
  have hin : ∀ y : e '' shellCylinder, shellInverse e y ∈ shellCylinder := fun y =>
    (shellInverse_mem y.2).1
  have hic : Continuous fun y : e '' shellCylinder => shellInverse e y :=
    (continuousOn_shellInverse he).comp_continuous continuous_subtype_val fun y => y.2
  have hinW : ∀ y : e '' shellMiddle,
      shellInverse e y ∈ shellCylinder ∧ |shellInverse e y 0| < 2 :=
    fun y => ⟨(shellInverse_mem ((mem_image_middle_iff he).1 y.2).1).1,
      ((mem_image_middle_iff he).1 y.2).2⟩
  have hicW : Continuous fun y : e '' shellMiddle => shellInverse e y :=
    (continuousOn_shellInverse he).comp_continuous continuous_subtype_val fun y =>
      ((mem_image_middle_iff he).1 y.2).1
  let Φ : e '' shellCylinder ≃ₜ e '' shellMiddle :=
    { toFun := fun y => ⟨e (m (squeezeTime τ (shellInverse e y 0)) (shellInverse e y)),
        mem_image_of_mem e ⟨by
          show |m _ _ 0| < 2
          rw [hm0]
          exact abs_squeezeTime_lt hτ0 hτ2 _, hms _ (hin y)⟩⟩
      invFun := fun y => ⟨e (m (expandTime τ (shellInverse e y 0)) (shellInverse e y)),
        mem_image_of_mem e (hms _ (hinW y).1)⟩
      left_inv := fun y => Subtype.ext (by
        simp only [shellInverse_apply he (hms _ (hin y)), hm0, hmm,
          expandTime_squeezeTime hτ0 hτ2, hmid]
        exact (shellInverse_mem y.2).2)
      right_inv := fun y => Subtype.ext (by
        simp only [shellInverse_apply he (hms _ (hinW y).1), hm0, hmm,
          squeezeTime_expandTime hτ0 hτ2 (hinW y).2, hmid]
        exact (shellInverse_mem ((mem_image_middle_iff he).1 y.2).1).2)
      continuous_toFun := Continuous.subtype_mk ((continuousOn_shell he).comp_continuous
        (hmc.comp ((continuous_squeezeTime.comp ((PiLp.continuous_apply 2 _ 0).comp hic)).prodMk
          hic)) fun y => hms _ (hin y)) _
      continuous_invFun := Continuous.subtype_mk ((continuousOn_shell he).comp_continuous
        (hmc.comp (((continuousOn_expandTime hτ2).comp_continuous
          ((PiLp.continuous_apply 2 _ 0).comp hicW) fun y => abs_lt.1 (hinW y).2).prodMk
            hicW)) fun y => hms _ (hinW y).1) _ }
  let w : I × e '' shellMiddle → ℝ := fun q =>
    (1 - (q.1 : ℝ)) * shellInverse e q.2 0 + q.1 * squeezeTime τ (shellInverse e q.2 0)
  have hw2 : ∀ q, |w q| < 2 := fun q => abs_lt.2 (convex_Ioo (-2 : ℝ) 2 (abs_lt.1 (hinW q.2).2)
    (abs_lt.1 (abs_squeezeTime_lt hτ0 hτ2 _)) (sub_nonneg.2 q.1.2.2) q.1.2.1
      (sub_add_cancel _ _))
  let K : C(I × e '' shellMiddle, e '' shellMiddle) :=
    ⟨fun q => ⟨e (m (w q) (shellInverse e q.2)), mem_image_of_mem e ⟨by
      show |m _ _ 0| < 2
      rw [hm0]
      exact hw2 q, hms _ (hinW q.2).1⟩⟩,
    Continuous.subtype_mk ((continuousOn_shell he).comp_continuous (hmc.comp (Continuous.prodMk
      (by
        have h0 : Continuous fun q : I × e '' shellMiddle => shellInverse e q.2 0 :=
          (PiLp.continuous_apply 2 _ 0).comp (hicW.comp continuous_snd)
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul h0).add
          ((continuous_subtype_val.comp continuous_fst).mul (continuous_squeezeTime.comp h0)))
      (hicW.comp continuous_snd))) fun q => hms _ (hinW q.2).1) _⟩
  refine ⟨Φ, K, fun y => ?_, fun y => Subtype.ext ?_, fun y => ?_, fun q => ?_⟩
  · refine (hval (hin y) _ (fun hle => squeezeTime_of_le hle)
      fun hle => le_abs_squeezeTime hτ0 hτ2 hle).trans ?_
    rw [(shellInverse_mem y.2).2]
  · simp [K, w, hmid, (shellInverse_mem ((mem_image_middle_iff he).1 y.2).1).2]
  · simp [K, w, Φ]
  · refine (hval (hinW q.2).1 _ (fun hle => ?_) fun hle => ?_).trans ?_
    · simp only [w, squeezeTime_of_le hle]
      ring
    · rcases le_abs.1 hle with h' | h'
      · have h1 := (squeezeTime_mem hτ0 hτ2 h').1
        refine le_trans ?_ (le_abs_self _)
        simp only [w]
        nlinarith [q.1.2.1, q.1.2.2]
      · have h1 := (squeezeTime_mem hτ0 hτ2 h').1
        rw [squeezeTime_neg hτ0] at h1
        refine le_trans ?_ (neg_le_abs _)
        simp only [w]
        nlinarith [q.1.2.1, q.1.2.2]
    · rw [(shellInverse_mem ((mem_image_middle_iff he).1 q.2.2).1).2]

end Canon.Smoothing
