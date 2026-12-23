/-
The boxes of a ribbon graph of thickened pieces and their differentials.
-/
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph
import Canon.DGGPR.DecoratedCobordism

/-!
# The boxes of a ribbon graph in a cobordism

The pieces of a `FieldTheoryResults.SurgeryHQFT.RibbonGraph` are orientation-preserving embeddings of a
neighbourhood of a box.  This file reads off their differentials and, at the ends of an arc, those
of the arc from those of the coupon.

## Main results

* `ShortProofs.SurgeryHQFT.IsBoxEmbedding.injective_mfderiv`: the differential is injective.
* `ShortProofs.SurgeryHQFT.mfderiv_arc_start`, `ShortProofs.SurgeryHQFT.mfderiv_arc_end`: the
  differential of an arc at its ends.
-/

open Set Filter FieldTheoryResults.SurgeryHQFT RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {W : HQFT.Cobordism.{0} 2} {e : ℝ × ℝ × ℝ → W.W}

/-- The box embedding is smooth at the points of the box. -/
theorem IsBoxEmbedding.contMDiffAt (he : IsBoxEmbedding W e) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ e p := by
  obtain ⟨U, hU, hb, hs, -⟩ := he
  exact hs.contMDiffAt (hU.mem_nhds (hb hp))

/-- The box embedding is differentiable at the points of the box. -/
theorem IsBoxEmbedding.mdifferentiableAt (he : IsBoxEmbedding W e) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e p :=
  (IsBoxEmbedding.contMDiffAt he hp).mdifferentiableAt (by simp)

/-- The box lies in the interior. -/
theorem IsBoxEmbedding.mem_interior (he : IsBoxEmbedding W e) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    e p ∈ (𝓡∂ (2 + 1)).interior W.W := by
  obtain ⟨U, -, hb, -, -, hm, -⟩ := he
  exact hm (hb hp)

/-- The box embedding is injective on the box. -/
theorem IsBoxEmbedding.injOn (he : IsBoxEmbedding W e) : InjOn e box := by
  obtain ⟨U, -, hb, -, hi, -⟩ := he
  exact hi.mono hb

/-- The box embedding preserves orientations on the box. -/
theorem IsBoxEmbedding.preservesAt (he : IsBoxEmbedding W e) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation.toOrientation e p := by
  obtain ⟨U, -, hb, -, -, -, ho⟩ := he
  exact ho p (hb hp)

/-- The differential of a box embedding is injective on the box. -/
theorem IsBoxEmbedding.injective_mfderiv (he : IsBoxEmbedding W e) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ box) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e p) := by
  obtain ⟨A, hA, -⟩ := IsBoxEmbedding.preservesAt he hp
  intro v w h
  rw [← hA v, ← hA w] at h
  exact A.injective h

/-- The differential of a composite with a map between normed spaces. -/
theorem mfderiv_comp_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
    {f : ℝ × ℝ × ℝ → M} {g : F → ℝ × ℝ × ℝ} {g' : F →L[ℝ] ℝ × ℝ × ℝ} {y : F} {p : ℝ × ℝ × ℝ}
    (hg : HasFDerivAt g g' y) (hgy : g y = p)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p) (v : F) :
    (mfderiv 𝓘(ℝ, F) (𝓡∂ (2 + 1)) (f ∘ g) y v : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p (g' v) := by
  subst hgy
  have h := mfderiv_comp y hf hg.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg.fderiv] at h
  exact congrArg (fun L : F →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L v) h

/-- Two maps that agree along two straight segments have the same differential along them. -/
theorem mfderiv_eq_of_lines {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] {f f' : ℝ × ℝ × ℝ → M} {p q a b : ℝ × ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p)
    (hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f' q)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (p + t • a) = f' (q + t • b)) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p a : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f' q b := by
  have hline : ∀ r c : ℝ × ℝ × ℝ, HasFDerivAt (fun t : ℝ => r + t • c)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight c) 0 := fun r c =>
    (((ContinuousLinearMap.id ℝ ℝ).smulRight c).hasFDerivAt).const_add r
  have h₁ := mfderiv_comp_fderiv (hline p a) (by simp) hf (1 : ℝ)
  have h₂ := mfderiv_comp_fderiv (hline q b) (by simp) hf' (1 : ℝ)
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] at h₁ h₂
  rw [← h₁, ← h₂]
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1)
    (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ (2 + 1)) h)

/-- The place of the middle of an arc on a base of a coupon is strictly inside. -/
theorem portPlace_half_mem_Ioo {n : ℕ} (i : Fin n) : portPlace n i (1 / 2) ∈ Ioo (0 : ℝ) 1 := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  unfold portPlace
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- The places of the middles of the arcs on a base increase with their numbers. -/
theorem strictMono_portPlace_half (n : ℕ) :
    StrictMono fun i : Fin n => portPlace n i (1 / 2) := by
  intro i j h
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos i
  have h' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
  simp only [portPlace]
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- The middle of a coupon base at a port is in the box. -/
theorem port_mem_box {n : ℕ} (i : Fin n) (top : Bool) :
    (portPlace n i (1 / 2), level top, (0 : ℝ)) ∈ box := by
  have h := portPlace_half_mem_Ioo i
  refine ⟨⟨h.1.le, h.2.le⟩, ?_, by norm_num⟩
  cases top <;> simp [level]

/-- The middle line of an arc is in the box. -/
theorem midline_mem_box {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ((1 / 2 : ℝ), s, (0 : ℝ)) ∈ box :=
  ⟨⟨by norm_num, by norm_num⟩, hs, by norm_num⟩

/-- The square of a coupon is in the box. -/
theorem square_mem_box {q : ℝ × ℝ} (hq : q ∈ unitSquare) : (q.1, q.2, (0 : ℝ)) ∈ box :=
  ⟨hq.1, hq.2, by norm_num⟩

variable (Γ : RibbonGraph W) (a : Γ.Arc)

/-- An arc starts at its port on the bottom base of its coupon. -/
theorem arc_start_apply :
    Γ.arc a (1 / 2, 1, 0) = Γ.coupon a.1 (portPlace (Γ.size a.1) a.2 (1 / 2), 0, 0) := by
  obtain ⟨δ, hδ, H⟩ := Γ.arc_start a
  simpa using H (1 / 2) (by norm_num) 0 (by norm_num) 0 (by simpa using hδ)

/-- An arc ends at its port on the top base of its coupon. -/
theorem arc_end_apply :
    Γ.arc a (1 / 2, 0, 0) =
      Γ.coupon (Γ.perm a).1 (portPlace (Γ.size (Γ.perm a).1) (Γ.perm a).2 (1 / 2), 1, 0) := by
  obtain ⟨δ, hδ, H⟩ := Γ.arc_end a
  simpa using H (1 / 2) (by norm_num) 0 (by norm_num) 0 (by simpa using hδ)

/-- The differential of an arc at its start: a third of the coupon lengthwise, the same along the
framing. -/
theorem mfderiv_arc_start (α β : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, 1, 0) (0, α, β) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon a.1)
        (portPlace (Γ.size a.1) a.2 (1 / 2), 0, 0) (0, 3 * α, β) := by
  refine mfderiv_eq_of_lines
    (IsBoxEmbedding.mdifferentiableAt (Γ.isBoxEmbedding_arc a) (midline_mem_box (by norm_num)))
    (IsBoxEmbedding.mdifferentiableAt (Γ.isBoxEmbedding_coupon _)
      (by simpa [level] using port_mem_box a.2 false)) ?_
  obtain ⟨δ, hδ, H⟩ := Γ.arc_start a
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, |t * α| < δ :=
    ((continuous_id.mul continuous_const).abs.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hδ)
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, |t * β| < 1 :=
    ((continuous_id.mul continuous_const).abs.tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds one_pos)
  filter_upwards [h₁, h₂] with t ht₁ ht₂
  have hz : t * β ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.1 ht₂).1.le, (abs_lt.1 ht₂).2.le⟩
  simpa [Prod.smul_mk, mul_left_comm] using H (1 / 2) (by norm_num) (t * β) hz (t * α) ht₁

/-- The differential of an arc at its end: a third of the coupon lengthwise, the same along the
framing. -/
theorem mfderiv_arc_end (α β : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, 0, 0) (0, α, β) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon (Γ.perm a).1)
        (portPlace (Γ.size (Γ.perm a).1) (Γ.perm a).2 (1 / 2), 1, 0) (0, 3 * α, β) := by
  refine mfderiv_eq_of_lines
    (IsBoxEmbedding.mdifferentiableAt (Γ.isBoxEmbedding_arc a) (midline_mem_box (by norm_num)))
    (IsBoxEmbedding.mdifferentiableAt (Γ.isBoxEmbedding_coupon _)
      (by simpa [level] using port_mem_box (Γ.perm a).2 true)) ?_
  obtain ⟨δ, hδ, H⟩ := Γ.arc_end a
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, |t * α| < δ :=
    ((continuous_id.mul continuous_const).abs.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hδ)
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, |t * β| < 1 :=
    ((continuous_id.mul continuous_const).abs.tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds one_pos)
  filter_upwards [h₁, h₂] with t ht₁ ht₂
  have hz : t * β ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.1 ht₂).1.le, (abs_lt.1 ht₂).2.le⟩
  simpa [Prod.smul_mk, mul_left_comm] using H (1 / 2) (by norm_num) (t * β) hz (t * α) ht₁

end ShortProofs.SurgeryHQFT

end
