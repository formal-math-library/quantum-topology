/-
The ribbon diagram traced out by a smooth isotopy of a surface on a boundary, and the morphism
of the skein category that it gives.
-/
import Canon.RibbonGraph.Surface.Traced
import Canon.Lemmas.RibbonGraph.Surface.Verticals
import Canon.Lemmas.RibbonGraph.Surface.FigureEq
import Canon.Lemmas.RibbonGraph.Surface.BoundaryMap
import Canon.Lemmas.RibbonGraph.Surface.PlaneMaps

/-!
# The ribbon diagram traced out by an isotopy

For a smooth family `σ` of maps of a surface, injective with injective differentials on an open
subset `U` that they send into itself, the strands traced on the points of a boundary `m` over
`U` are the ribbons of the diagram `RibbonGraphB.SurfaceDiagram.trace`. Its figure is
`RibbonGraphB.SkeinCat.traced.figure`, so `RibbonGraphB.SkeinCat.traced` is the morphism of
every diagram with that figure. The family that stands still traces the vertical ribbons, whose
morphism is the identity. The retractions `(x, y) ↦ (x, (1 - t / 2) * y)` of the open square in
its second coordinate satisfy the hypotheses on the family.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ℝ × ℝ) M]

namespace SkeinCat

/-- The figure of the strands traced by the family `σ` on the points of the boundary `m`, in
the form of `RibbonGraphB.SurfaceDiagram.figure`: over each point of `m` the points of its
strand at the heights in `[0, 1]`, each with the positive multiples of the velocity of the
strand, taken upwards for a point of direction `+` and downwards for a point of direction `-`,
with the positive multiples of the framing vector up to multiples of the velocity, and with the
colour of the point. There are no squares. -/
def traced.figure {U : Opens M} (σ : ℝ → M → M) (m : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    SurfaceFigure M C :=
  ({z | ∃ a ∈ m.pts, ∃ s ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = (traced.strand σ a.1.proj s,
      (x * outward a.2.2) • spaceDeriv (traced.strand σ a.1.proj) s 1,
      y • traced.framing σ a.1 s + w • spaceDeriv (traced.strand σ a.1.proj) s 1, a.2.1)},
    ∅)


/-- The time of the traced tangle is `0` at the heights up to `1 / 3`. -/
theorem traced.time_of_le {s : ℝ} (hs : s ≤ 1 / 3) : traced.time s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The time of the traced tangle is `1` at the heights from `2 / 3` on. -/
theorem traced.time_of_ge {s : ℝ} (hs : 2 / 3 ≤ s) : traced.time s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The time of the traced tangle is `0` exactly at the heights up to `1 / 3`. -/
theorem traced.time_eq_zero_iff {s : ℝ} : traced.time s = 0 ↔ s ≤ 1 / 3 := by
  unfold traced.time
  rw [Real.smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

/-- The time of the traced tangle is `1` exactly at the heights from `2 / 3` on. -/
theorem traced.time_eq_one_iff {s : ℝ} : traced.time s = 1 ↔ 2 / 3 ≤ s := by
  unfold traced.time
  rw [Real.smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

/-- The time of the traced tangle does not decrease with the height. -/
theorem traced.monotone_time : Monotone traced.time := fun s s' h =>
  Real.smoothTransition.monotone (by linarith)

end SkeinCat

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M}

open SkeinCat in
/-- The figure of the diagram traced out by an isotopy is the figure of the traced strands. -/
theorem SurfaceDiagram.figure_trace (σ : ℝ → M → M)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, σ t p ∈ U) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p))
    (m : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    (SurfaceDiagram.trace σ hσ hU hinj hd m).figure = traced.figure σ m := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceDiagram.figure, SurfaceDiagram.trace, traced.figure, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨(m.enum r).1, (m.enum r).2, s, hs, a, ha, b, hb, c, rfl⟩
    · rintro ⟨a', ha', s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨r, hr⟩ : ∃ r, (m.enum r).1 = a' :=
        ⟨_, congrArg Subtype.val (m.enum.apply_symm_apply ⟨a', ha'⟩)⟩
      subst hr
      exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  · ext w
    simp only [SurfaceDiagram.figure, traced.figure, mem_range, mem_empty_iff_false, iff_false]
    rintro ⟨c, -⟩
    exact c.elim0

namespace SkeinCat

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  (σ : ℝ → M → M) (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, σ t p ∈ U)
  (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U)
  (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p))
  (m : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)

/-- The traced tangle is the morphism of every diagram that has the traced strands: which of
these diagrams is taken does not matter. -/
theorem traced_eq_homMk_of_figure [T2Space M]
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2))
    (T : SurfaceDiagram U
      (m.map (σ 0) U (hU 0 (left_mem_Icc.2 zero_le_one))
        (hinj 0 (left_mem_Icc.2 zero_le_one)) (hd 0 (left_mem_Icc.2 zero_le_one)))
      (m.map (σ 1) U (hU 1 (right_mem_Icc.2 zero_le_one))
        (hinj 1 (right_mem_Icc.2 zero_le_one)) (hd 1 (right_mem_Icc.2 zero_le_one))))
    (h : T.figure = traced.figure σ m) : traced k θ σ hσ hU hinj hd m = homMk k θ T :=
  homMk_eq_of_figure_eq k θ (h.trans (SurfaceDiagram.figure_trace σ hσ hU hinj hd m).symm)

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [Preadditive C] in
/-- The strands traced by a family that stands still are the vertical ribbons over the image of
the boundary. -/
theorem traced.figure_const (f : M → M) (hV : ∀ p ∈ U, f p ∈ U) (hf : InjOn f U)
    (hdf : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    traced.figure (fun _ => f) m = (m.map f U hV hf hdf).cylinder := by
  have e : ∀ (p : M) (s : ℝ), spaceDeriv (traced.strand (fun _ => f) p) s 1 = (0, 0, 1) := by
    intro p s
    unfold spaceDeriv traced.strand
    rw [mfderiv_const]
    exact Prod.ext rfl (Prod.ext rfl (by simp))
  refine Prod.ext ?_ rfl
  ext z
  simp only [traced.figure, SurfaceBoundary.cylinder, mem_ofPred_eq, e]
  constructor
  · rintro ⟨a, ha, s, hs, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨a, ha, rfl⟩, s, hs, x, hx, y, hy, w, ?_⟩
    simp [traced.strand, traced.framing, tangentMap]
  · rintro ⟨_, ⟨a, ha, rfl⟩, s, hs, x, hx, y, hy, w, rfl⟩
    refine ⟨a, ha, s, hs, x, hx, y, hy, w, ?_⟩
    simp [traced.strand, traced.framing, tangentMap]

/-- The tangle traced out by the family that stands still at a map `f` is the identity of the
image of the object under `f`. -/
theorem traced_const [T2Space M] (f : M → M)
    (hfs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ U) (hf : InjOn f U)
    (hdf : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    traced k θ (fun _ => f) (hfs.comp contMDiff_snd) (fun _ _ => hV) (fun _ _ => hf)
        (fun _ _ => hdf) m =
      𝟙 (obj k θ (m.map f U hV hf hdf)) :=
  (traced_eq_homMk_of_figure k θ (fun _ => f) (fun _ _ => hV) (fun _ _ => hf)
    (fun _ _ => hdf) m (hfs.comp contMDiff_snd) (SurfaceDiagram.verticals (m.map f U hV hf hdf))
    ((SurfaceDiagram.isVertical_verticals _).trans
      (traced.figure_const m f hV hf hdf).symm)).trans
    (homMk_eq_id k θ (SurfaceDiagram.isVertical_verticals _))

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [Preadditive C] in
/-- The traced strands depend only on the family at the times in `[0, 1]`. -/
theorem traced.figure_congr {σ σ' : ℝ → M → M} (h : ∀ t ∈ Icc (0 : ℝ) 1, σ t = σ' t) :
    traced.figure σ m = traced.figure σ' m := by
  have e : ∀ s, σ (traced.time s) = σ' (traced.time s) := fun s => h _ (traced.time_mem_Icc s)
  have e1 : ∀ p, traced.strand σ p = traced.strand σ' p := by
    intro p
    funext s
    unfold traced.strand
    rw [e]
  have e2 : ∀ ξ, traced.framing σ ξ = traced.framing σ' ξ := by
    intro ξ
    funext s
    unfold traced.framing
    rw [e]
  unfold traced.figure
  simp only [e1, e2]

omit [BraidedCategory C] [Preadditive C] in
/-- The points of the ribbons of a diagram over a surface form a compact set. -/
theorem _root_.RibbonGraphB.SurfaceDiagram.isCompact_points_figure
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U A B) :
    IsCompact ((fun z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => z.1) '' T.figure.1) := by
  have e : (fun z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => z.1) '' T.figure.1 =
      ⋃ r, T.strand r '' Icc (0 : ℝ) 1 := by
    ext q
    simp only [SurfaceDiagram.figure, mem_image, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨r, s, hs, a, -, b, -, c, rfl⟩, rfl⟩
      exact ⟨r, s, hs, rfl⟩
    · rintro ⟨r, s, hs, rfl⟩
      exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  rw [e]
  refine isCompact_iUnion fun r => isCompact_Icc.image ?_
  exact ((T.strand_contMDiff r).1.continuous.prodMk (T.strand_contMDiff r).2.continuous :)

omit [BraidedCategory C] [Preadditive C] in
/-- If a diagram has the strands traced on a boundary, the points of these strands form a
compact set. -/
theorem traced.isCompact_points_of_figure_eq {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (T : SurfaceDiagram U A B) (h : T.figure = traced.figure σ m) :
    IsCompact {q : M × ℝ | ∃ a ∈ m.pts, ∃ s ∈ Icc (0 : ℝ) 1, q = traced.strand σ a.1.proj s} := by
  have e : {q : M × ℝ | ∃ a ∈ m.pts, ∃ s ∈ Icc (0 : ℝ) 1, q = traced.strand σ a.1.proj s} =
      (fun z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => z.1) '' T.figure.1 := by
    rw [h]
    ext q
    simp only [traced.figure, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, s, hs, rfl⟩
      exact ⟨_, ⟨a, ha, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, s, hs, x, -, y, -, w, rfl⟩, rfl⟩
      exact ⟨a, ha, s, hs, rfl⟩
  rw [e]
  exact T.isCompact_points_figure

/-- At a time `t ∈ [0, 1]` the retraction `(x, y) ↦ (x, (1 - t / 2) * y)` sends the open square
into itself. -/
theorem retraction_mem_openSquare {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ openSquareOpens) : (q.1, (1 - t / 2) * q.2) ∈ openSquareOpens :=
  mul_snd_mem_openSquare (by linarith [ht.2]) (by linarith [ht.1]) hq

/-- At a time `t ∈ [0, 1]` the retraction `(x, y) ↦ (x, (1 - t / 2) * y)` is injective. -/
theorem injective_retraction {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (fun q : ℝ × ℝ => (q.1, (1 - t / 2) * q.2)) :=
  injective_mul_snd_plane (by linarith [ht.2])

/-- At a time `t ∈ [0, 1]` the differential of the retraction `(x, y) ↦ (x, (1 - t / 2) * y)`
is injective. -/
theorem injective_mfderiv_retraction {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × ℝ => (q.1, (1 - t / 2) * q.2)) p) :=
  injective_mfderiv_mul_snd_plane (by linarith [ht.2]) p

/-- The retractions `(x, y) ↦ (x, (1 - t / 2) * y)` form a smooth family of maps of the
plane. -/
theorem contMDiff_retraction :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × ℝ × ℝ => (fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2)) z.1 z.2) :=
  (contMDiff_plane_family_iff (σ := fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2))).2
    (by fun_prop)

/-- At a time `t ∈ [0, 1]` the retraction `(x, y) ↦ (x, (1 - t / 2) * y + t / 2)` sends the
open square into itself. -/
theorem upperRetraction_mem_openSquare {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ openSquareOpens) : (q.1, (1 - t / 2) * q.2 + t / 2) ∈ openSquareOpens :=
  mul_snd_add_mem_openSquare (by linarith [ht.2]) (by linarith [ht.1]) (by linarith) hq

/-- At a time `t ∈ [0, 1]` the retraction `(x, y) ↦ (x, (1 - t / 2) * y + t / 2)` is
injective. -/
theorem injective_upperRetraction {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (fun q : ℝ × ℝ => (q.1, (1 - t / 2) * q.2 + t / 2)) :=
  injective_mul_snd_add_plane (by linarith [ht.2]) _

/-- At a time `t ∈ [0, 1]` the differential of the retraction
`(x, y) ↦ (x, (1 - t / 2) * y + t / 2)` is injective. -/
theorem injective_mfderiv_upperRetraction {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × ℝ => (q.1, (1 - t / 2) * q.2 + t / 2)) p) :=
  injective_mfderiv_mul_snd_add_plane (by linarith [ht.2]) _ p

/-- The retractions `(x, y) ↦ (x, (1 - t / 2) * y + t / 2)` form a smooth family of maps of the
plane. -/
theorem contMDiff_upperRetraction :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × ℝ × ℝ =>
        (fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2 + t / 2)) z.1 z.2) :=
  (contMDiff_plane_family_iff
    (σ := fun (t : ℝ) (q : ℝ × ℝ) => (q.1, (1 - t / 2) * q.2 + t / 2))).2 (by fun_prop)

end SkeinCat

end RibbonGraphB
