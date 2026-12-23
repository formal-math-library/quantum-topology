/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Local
import Canon.Lemmas.Skein.Wall.ExchangePicture

/-!
# Vertical shears read in a wall chart

Let `ψ` be a chart of a surface in which a wall is the line `x₀ = 0` (`Skein.IsOrientedWallDisc`)
and `f` a change of heights (`Skein.IsHeightChange`), so that `ψ × f` carries the standard box of
the thickened plane into the thickened surface.  A smooth function `δ` of the plane, bounded by
`1` and vanishing outside the square of half-side `5/2`, gives a change of heights over the
surface (`Skein.KRel.IsFibreHeightChange`) which, read in the chart, translates the heights near
`0` over the point `x` by `δ x`, and which fixes every point outside the image of the standard
box and every vertical line over a point where `δ` vanishes.  Applied to a tangle which is a
union of vertical ribbons in the box, it moves the ribbons up and down without changing their
shadows: this is how the pictures of the moves at a wall are brought to their normal form.

## Main statements

* `Skein.contDiffAt_invFun_of_isHeightChange`: the inverse of a change of heights is smooth.
* `Skein.exists_shearFamily_of_isHeightChange`: the shears of a window of heights, read through
  a change of heights.
* `Skein.IsOrientedWallDisc.exists_contMDiff_extend`: a smooth function of the plane with
  support in the square of half-side `5/2`, read in a wall chart and extended by zero, is a
  smooth function on the surface.
* `Skein.IsOrientedWallDisc.exists_isFibreHeightChange_shift`: the change of heights of the
  thickened surface which is the translation by `δ` in the chart.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein

/-! ### Shears of the heights read through a change of heights -/

/-- The inverse of a change of heights is smooth at every value, and the values form a
neighbourhood of each of them. -/
theorem contDiffAt_invFun_of_isHeightChange {f : ℝ → ℝ} (hf : IsHeightChange f) (z : ℝ) :
    ContDiffAt ℝ ∞ (invFun f) (f z) ∧ range f ∈ 𝓝 (f z) := by
  have hinj : Injective f := (strictMono_of_deriv_pos hf.2).injective
  have hd : HasDerivAt f (deriv f z) z := (hf.1.differentiable (by simp) z).hasDerivAt
  have hne : deriv f z ≠ 0 := (hf.2 z).ne'
  have hc : ContDiffAt ℝ ∞ f z := hf.1.contDiffAt
  have hf' := hd.hasFDerivAt_equiv hne
  have hinv := hc.to_localInverse hf' (by simp)
  have hright : ∀ᶠ y in 𝓝 (f z), f (hc.localInverse hf' (by simp) y) = y :=
    (hc.hasStrictFDerivAt' hf' (by simp)).eventually_right_inverse
  refine ⟨hinv.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hright] with y hy
    have h1 : invFun f (f (hc.localInverse hf' (by simp) y)) = hc.localInverse hf' (by simp) y :=
      leftInverse_invFun hinj _
    rw [hy] at h1
    exact h1
  · filter_upwards [hright] with y hy
    exact ⟨_, hy⟩

/-- **Shears of the heights read through a change of heights.**  For a change of heights `f`
there is a smooth family `G α` of functions of the height, with positive derivative for
`|α| ≤ 1`, which in the coordinate `z` of `f` is the shift `z ↦ z + α` on the heights `|z| ≤ 1`
whose half-way point `z + α / 2` also has `|z + α / 2| ≤ 1`, and which does not change the
heights outside `f '' [-2, 2]`; `G 0` is the identity. -/
theorem exists_shearFamily_of_isHeightChange {f : ℝ → ℝ} (hf : IsHeightChange f) :
    ∃ G : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) ∧
      (∀ α, |α| ≤ 1 → ∀ w, 0 < deriv (G α) w) ∧ (∀ w, G 0 w = w) ∧
      (∀ α z, |α| ≤ 1 → |z| ≤ 1 → |z + α / 2| ≤ 1 → G α (f z) = f (z + α)) ∧
      ∀ α w, w ∉ f '' Icc (-2) 2 → G α w = w := by
  obtain ⟨F, hF, hFpos, hFshift, hFfar, hF0⟩ := KRel.exists_shearFamily 0 (L := 2) two_pos
  have hinj : Injective f := (strictMono_of_deriv_pos hf.2).injective
  -- the double step and the conjugated family
  set F₂ : ℝ → ℝ → ℝ := fun α z => F (α / 2) (F (α / 2) z) with hF₂
  set G : ℝ → ℝ → ℝ := fun α => extend f (fun z => f (F₂ α z)) id with hG
  have hGf : ∀ α z, G α (f z) = f (F₂ α z) := fun α z => hinj.extend_apply _ _ _
  have hGout : ∀ α w, w ∉ range f → G α w = w := fun α w hw =>
    extend_apply' _ _ _ fun ⟨a, ha⟩ => hw ⟨a, ha⟩
  have hF₂far : ∀ α z, 2 ≤ |z| → F₂ α z = z := by
    intro α z hz
    have h1 : F (α / 2) z = z := hFfar _ _ (by simpa using hz)
    simp only [hF₂, h1]
  have hGfar : ∀ α w, w ∉ f '' Icc (-2) 2 → G α w = w := by
    intro α w hw
    by_cases hr : w ∈ range f
    · obtain ⟨z, rfl⟩ := hr
      have hz : 2 ≤ |z| := by
        by_contra hlt
        exact hw ⟨z, abs_le.1 (not_le.1 hlt).le, rfl⟩
      rw [hGf, hF₂far α z hz]
    · exact hGout α w hr
  have hF₂s : ContDiff ℝ ∞ fun p : ℝ × ℝ => F₂ p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 / 2, F (p.1 / 2) p.2) :=
      (contDiff_fst.div_const 2).prodMk (hF.comp ((contDiff_fst.div_const 2).prodMk contDiff_snd))
    exact hF.comp h1
  have hclosed : IsClosed (f '' Icc (-2) 2) :=
    (isCompact_Icc.image hf.1.continuous).isClosed
  -- smoothness
  have hGs : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2 := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hr : p.2 ∈ range f
    · obtain ⟨z, hz⟩ := hr
      obtain ⟨hinv, hnhds⟩ := contDiffAt_invFun_of_isHeightChange hf z
      rw [hz] at hinv hnhds
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => f (F₂ q.1 (invFun f q.2))) p :=
        hf.1.contDiffAt.comp p (hF₂s.contDiffAt.comp p
          (contDiffAt_fst.prodMk (hinv.comp p contDiffAt_snd)))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hnhds] with q hq
      have h2 : f (invFun f q.2) = q.2 := invFun_eq hq
      show G q.1 q.2 = f (F₂ q.1 (invFun f q.2))
      rw [← hGf, h2]
    · have hp : p.2 ∉ f '' Icc (-2) 2 := fun ⟨z, _, hz⟩ => hr ⟨z, hz⟩
      refine (contDiffAt_snd (𝕜 := ℝ) (n := ∞)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hclosed.isOpen_compl.mem_nhds hp)] with q hq
      exact hGfar q.1 q.2 hq
  have hGd : ∀ α, Differentiable ℝ (G α) := fun α =>
    (hGs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hFd : ∀ α, Differentiable ℝ (F α) := fun α =>
    (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hfd : Differentiable ℝ f := hf.1.differentiable (by simp)
  refine ⟨G, hGs, fun α hα w => ?_, fun w => ?_, fun α z hα hz hz' => ?_, hGfar⟩
  · have hα2 : 4 * |α / 2| ≤ 2 := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    by_cases hr : w ∈ range f
    · obtain ⟨z, rfl⟩ := hr
      have h1 : deriv (G α ∘ f) z = deriv (G α) (f z) * deriv f z :=
        deriv_comp z (hGd α _) (hfd z)
      have h2 : G α ∘ f = f ∘ (F (α / 2) ∘ F (α / 2)) := by
        funext z'
        exact hGf α z'
      have h3 : deriv (f ∘ (F (α / 2) ∘ F (α / 2))) z =
          deriv f (F (α / 2) (F (α / 2) z)) *
            (deriv (F (α / 2)) (F (α / 2) z) * deriv (F (α / 2)) z) := by
        rw [deriv_comp z (hfd _) ((hFd _ _).comp z (hFd _ z)),
          deriv_comp z (hFd _ _) (hFd _ z)]
        rfl
      rw [h2, h3] at h1
      have h4 : 0 < deriv (G α) (f z) * deriv f z := by
        rw [← h1]
        exact mul_pos (hf.2 _) (mul_pos (hFpos _ hα2 _) (hFpos _ hα2 _))
      exact (pos_iff_pos_of_mul_pos h4).2 (hf.2 z)
    · have hp : w ∉ f '' Icc (-2) 2 := fun ⟨z, _, hz⟩ => hr ⟨z, hz⟩
      have h1 : G α =ᶠ[𝓝 w] id := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hp] with w' hw'
        exact hGfar α w' hw'
      rw [h1.deriv_eq, deriv_id]
      exact one_pos
  · by_cases hr : w ∈ range f
    · obtain ⟨z, rfl⟩ := hr
      rw [hGf]
      simp only [hF₂, zero_div, hF0]
    · exact hGout 0 w hr
  · have hα2 : 4 * |α / 2| ≤ 2 := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    rw [hGf]
    simp only [hF₂]
    have h1 : F (α / 2) z = z + α / 2 := hFshift _ _ hα2 (by simpa using hz)
    rw [h1, hFshift _ _ hα2 (by simpa using hz')]
    congr 1
    ring

/-! ### Functions and changes of heights from a wall chart -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W : Set S} {ψ : EuclideanSpace ℝ (Fin 2) → S}

/-- The closed squares of the plane about the origin are compact. -/
theorem isCompact_wallSquare (r : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | ∀ k, |x k| ≤ r} := by
  have h1 : IsCompact (Set.pi univ fun _ : Fin 2 => Icc (-r) r) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have e : {x : EuclideanSpace ℝ (Fin 2) | ∀ k, |x k| ≤ r} =
      WithLp.toLp 2 '' Set.pi univ fun _ : Fin 2 => Icc (-r) r := by
    ext z
    constructor
    · intro h
      exact ⟨z.ofLp, fun k _ => abs_le.1 (h k), rfl⟩
    · rintro ⟨w, hw, rfl⟩ k
      exact abs_le.2 (hw k (mem_univ k))
  rw [e]
  exact h1.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))

/-- **Functions from a wall chart.**  A smooth function `δ` of the plane which vanishes outside
the square of half-side `5/2`, read in a wall chart `ψ` and extended by zero outside the image
of the standard square, is a smooth function on the surface. -/
theorem IsOrientedWallDisc.exists_contMDiff_extend [T2Space S] (hψ : IsOrientedWallDisc o W ψ)
    {δ : EuclideanSpace ℝ (Fin 2) → ℝ} (hδ : ContDiff ℝ ∞ δ)
    (hsupp : ∀ x, δ x ≠ 0 → ∀ k, |x k| ≤ 5 / 2) :
    ∃ a : S → ℝ, ContMDiff I 𝓘(ℝ) ∞ a ∧ (∀ x ∈ wallDisc, a (ψ x) = δ x) ∧
      ∀ y, y ∉ ψ '' wallDisc → a y = 0 := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ k, |x k| ≤ 5 / 2} with hKdef
  have hK : IsCompact K := isCompact_wallSquare (5 / 2)
  set U : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ k, |x k| < 3} with hUdef
  have hU : IsOpen U := by
    have h1 : U = ⋂ k, {x : EuclideanSpace ℝ (Fin 2) | |x k| < 3} := by
      ext x
      simp [hUdef]
    rw [h1]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj k).continuous) continuous_const
  have hKU : K ⊆ U := fun x hx k => lt_of_le_of_lt (hx k) (by norm_num)
  have hUW : U ⊆ wallDisc := fun x hx k => (hx k).le
  set a : S → ℝ := fun y => if h : ∃ x ∈ wallDisc, ψ x = y then δ h.choose else 0 with hadef
  have ha : ∀ x ∈ wallDisc, a (ψ x) = δ x := by
    intro x hx
    have h : ∃ x' ∈ wallDisc, ψ x' = ψ x := ⟨x, hx, rfl⟩
    simp only [hadef, dif_pos h]
    rw [hψ.2.2.1 h.choose_spec.1 hx h.choose_spec.2]
  have ha0 : ∀ y, y ∉ ψ '' wallDisc → a y = 0 := by
    intro y hy
    have h : ¬∃ x ∈ wallDisc, ψ x = y := fun ⟨x, hx, hxy⟩ => hy ⟨x, hx, hxy⟩
    simp only [hadef, dif_neg h]
  refine ⟨a, fun y => ?_, ha, ha0⟩
  by_cases hy : y ∈ ψ '' K
  · obtain ⟨x₀, hx₀, rfl⟩ := hy
    have hbij : Function.Bijective (mfderiv (𝓡 2) I ψ x₀) :=
      ⟨injective_mfderiv_of_preservesAt (hψ.2.1 x₀),
        surjective_mfderiv_of_preservesAt (hψ.2.1 x₀)⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
      (by simp) (BoundarylessManifold.isInteriorPoint (x := x₀))
      (Eventually.of_forall fun y => hψ.1 y) hbij
    have hinvs : ContMDiffOn I (𝓡 2) ∞ Φ.symm Φ.target := Φ.contMDiffOn_invFun
    have hopen : IsOpen (Φ.target ∩ Φ.symm ⁻¹' U) :=
      hinvs.continuousOn.isOpen_inter_preimage Φ.open_target hU
    have hx₀' : Φ.symm (ψ x₀) = x₀ := by
      rw [hΦ hxΦ]
      exact Φ.toPartialEquiv.left_inv hxΦ
    have hmemt : ψ x₀ ∈ Φ.target := by
      rw [hΦ hxΦ]
      exact Φ.toPartialEquiv.map_source hxΦ
    have hmem : ψ x₀ ∈ Φ.target ∩ Φ.symm ⁻¹' U := by
      refine ⟨hmemt, ?_⟩
      rw [mem_preimage, hx₀']
      exact hKU hx₀
    have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => δ (Φ.symm y)) (ψ x₀) :=
      hδ.contMDiff.contMDiffAt.comp _ (hinvs.contMDiffAt (Φ.open_target.mem_nhds hmemt))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with y hy
    have hs : Φ.symm y ∈ Φ.source := Φ.toPartialEquiv.map_target hy.1
    have hy' : ψ (Φ.symm y) = y := by
      rw [hΦ hs]
      exact Φ.toPartialEquiv.right_inv hy.1
    have h2 := ha (Φ.symm y) (hUW hy.2)
    rw [hy'] at h2
    exact h2
  · have hcl : IsClosed (ψ '' K) := (hK.image hψ.1.continuous).isClosed
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hy] with y' hy'
    by_cases h : y' ∈ ψ '' wallDisc
    · obtain ⟨x, hx, rfl⟩ := h
      rw [ha x hx]
      by_contra hne
      exact hy' ⟨x, hsupp x hne, rfl⟩
    · exact ha0 y' h

/-- **The vertical shear of a wall chart.**  Let `ψ` be a wall chart, `f` a change of heights
and `δ` a smooth function of the plane, bounded by `1`, which vanishes outside the square of
half-side `5/2`.  There is a change of heights `Φ` over the surface which, in the coordinates
`(x, z) ↦ (ψ x, f z)`, translates by `δ x` the heights `|z| ≤ 1` whose half-way point
`z + δ x / 2` also has `|z + δ x / 2| ≤ 1`; which does not change the heights over the points
of the chart at which `δ` vanishes, nor over the points outside the image of the standard
square; and which does not change the heights outside `f '' [-2, 2]`.  In particular it fixes
every point outside the image of the standard box. -/
theorem IsOrientedWallDisc.exists_isFibreHeightChange_shift [T2Space S]
    (hψ : IsOrientedWallDisc o W ψ) {f : ℝ → ℝ} (hf : IsHeightChange f)
    {δ : EuclideanSpace ℝ (Fin 2) → ℝ} (hδ : ContDiff ℝ ∞ δ)
    (hsupp : ∀ x, δ x ≠ 0 → ∀ k, |x k| ≤ 5 / 2) (hbd : ∀ x, |δ x| ≤ 1) :
    ∃ Φ : S → ℝ → ℝ, KRel.IsFibreHeightChange I Φ ∧
      (∀ x ∈ wallDisc, ∀ z, |z| ≤ 1 → |z + δ x / 2| ≤ 1 → Φ (ψ x) (f z) = f (z + δ x)) ∧
      (∀ x ∈ wallDisc, δ x = 0 → ∀ w, Φ (ψ x) w = w) ∧
      (∀ y, y ∉ ψ '' wallDisc → ∀ w, Φ y w = w) ∧
      ∀ y w, w ∉ f '' Icc (-2) 2 → Φ y w = w := by
  obtain ⟨G, hGs, hGpos, hG0, hGshift, hGfar⟩ := exists_shearFamily_of_isHeightChange hf
  obtain ⟨a, has, ha, ha0⟩ := hψ.exists_contMDiff_extend hδ hsupp
  have habd : ∀ y, |a y| ≤ 1 := by
    intro y
    by_cases h : y ∈ ψ '' wallDisc
    · obtain ⟨x, hx, rfl⟩ := h
      rw [ha x hx]
      exact hbd x
    · rw [ha0 y h, abs_zero]
      exact zero_le_one
  have hbdy : ∀ y ∈ I.boundary S, a y = 0 := by
    intro y hy
    refine ha0 y ?_
    rintro ⟨x, -, rfl⟩
    exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := S)).le_bot
      ⟨hψ.isInteriorPoint x, hy⟩
  refine ⟨fun y w => G (a y) w,
    KRel.isFibreHeightChange_of_shearFamily (L := 4) hGs (fun α hα => hGpos α (by linarith))
      hG0 has hbdy (fun y => by linarith [habd y]), fun x hx z hz hz' => ?_,
    fun x hx h0 w => ?_, fun y hy w => ?_, fun y w hw => hGfar _ w hw⟩
  · show G (a (ψ x)) (f z) = f (z + δ x)
    rw [ha x hx]
    exact hGshift _ z (hbd x) hz hz'
  · show G (a (ψ x)) w = w
    rw [ha x hx, h0]
    exact hG0 w
  · show G (a y) w = w
    rw [ha0 y hy]
    exact hG0 w

end Skein
