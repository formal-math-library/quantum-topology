/-
The ribbons over the standard curve around a boundary puncture: corner arcs and twisted corner
arcs of a chart as tangles with one rectangle.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcPeel
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.ThreeEdgesCorner
import Canon.Lemmas.Skein.VerticalArcLift
import Canon.Skein.ReducedStated

/-!
# The ribbons over the standard curve around a boundary puncture

Let `ψ` be an orientation-preserving chart of an oriented surface `S` at a boundary puncture
(`Skein.IsOrientedCorner`).  The image under `ψ` of the arc of parabola
`t ↦ (t (1 - t), 2 t - 1)`, `t ∈ [0, 1]`, is an embedded arc of `S` from the boundary edge that
leaves the puncture to the boundary edge that arrives at it, and every vertical ribbon over it
whose two ends lie at heights far enough apart is a boundary tangle with one rectangle.  With
the heights going up from `0` to `1` it is the image of the standard corner arc; with the heights
going down from `1` to `0` it is the image of the standard trivial arc, the *twisted* corner arc.
The class of a corner arc of `ψ` in the stated skein algebra depends only on `ψ` and on the
states, not on the change of heights.

## Main statements

* `Skein.IsOrientedCorner.injOn_arch`: the standard curve around the puncture is an embedded
  arc.
* `Skein.IsOrientedCorner.isTangleParam_verticalBand_arch`: the vertical ribbons over it are
  boundary tangles, with `Skein.IsOrientedCorner.isTangleParam_arch` and
  `Skein.IsOrientedCorner.isTangleParam_arch_return` for the corner arc and the twisted one.
* `Skein.arcTangle_arch_return_bands`, `Skein.arcTangle_arch_return_ends`: the twisted ribbon is
  the image of the standard trivial arc.
* `Skein.StatedSkein.mk_eq_mk_arcTangle_arch_of_cornerArc`: the class of a corner arc does not
  depend on the change of heights.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open PuncturedHalfPlane

/-- The arc of parabola `t ↦ (t (1 - t), 2 t - 1)` starts at the boundary point `(0, -1)`. -/
theorem arch_zero_eq_halfPlanePt : arch (fun t => 2 * t - 1) 0 = halfPlanePt 0 (-1) := by
  refine ext_val ?_ ?_
  · rw [arch_val_zero, halfPlanePt_val_zero]
    norm_num
  · rw [arch_val_one, halfPlanePt_val_one]
    norm_num

/-- The arc of parabola `t ↦ (t (1 - t), 2 t - 1)` ends at the boundary point `(0, 1)`. -/
theorem arch_one_eq_halfPlanePt : arch (fun t => 2 * t - 1) 1 = halfPlanePt 0 1 := by
  refine ext_val ?_ ?_
  · rw [arch_val_zero, halfPlanePt_val_zero]
    norm_num
  · rw [arch_val_one, halfPlanePt_val_one]
    norm_num

/-- The points of the arc of parabola `t ↦ (t (1 - t), 2 t - 1)`, `t ∈ [0, 1]`, lie in the
standard half-disc. -/
theorem arch_mem_standardHalfDisc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arch (fun t => 2 * t - 1) t ∈ standardHalfDisc := by
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  intro k
  fin_cases k
  · change |(arch (fun t => 2 * t - 1) t).val 0| ≤ 3
    rw [arch_val_zero, max_eq_left h0, abs_of_nonneg h0]
    nlinarith [ht.1, ht.2]
  · change |(arch (fun t => 2 * t - 1) t).val 1| ≤ 3
    rw [arch_val_one, abs_le]
    constructor <;> linarith [ht.1, ht.2]

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S}

omit [FiniteDimensional ℝ E] in
/-- **A half-line of the boundary at a puncture goes into one boundary component.**  Let `ψ` be
an orientation-preserving chart at a boundary puncture.  The images of the boundary points
`(0, a)` of the half-plane, for `a` in a connected set of real numbers without `0`, lie in one
connected component of the boundary of the surface. -/
theorem IsOrientedCorner.connectedComponentIn_boundary_eq (hψ : IsOrientedCorner o ψ)
    {J : Set ℝ} (hJ : IsPreconnected J) (h0 : (0 : ℝ) ∉ J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 a)) =
      connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 b)) := by
  have hc : Continuous fun c : ℝ => halfPlanePt 0 c :=
    continuous_halfPlanePt.comp (continuous_const.prodMk continuous_id)
  have hne : ∀ c ∈ J, halfPlanePt 0 c ∈ ({0}ᶜ : Set (EuclideanHalfSpace 2)) := by
    intro c hc h
    have e1 : (halfPlanePt 0 c).val 1 = 0 := by
      rw [mem_singleton_iff.1 h]
      rfl
    rw [halfPlanePt_val_one] at e1
    exact h0 (e1 ▸ hc)
  have hpre : IsPreconnected ((fun c : ℝ => ψ (halfPlanePt 0 c)) '' J) :=
    hJ.image _ (hψ.1.continuousOn.comp hc.continuousOn hne)
  have hsub : (fun c : ℝ => ψ (halfPlanePt 0 c)) '' J ⊆ I.boundary S := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hψ.2.2.2.1 _ (hne c hc)).2 (by rw [halfPlanePt_val_zero, max_self])
  exact connectedComponentIn_eq
    (hpre.subset_connectedComponentIn ⟨a, ha, rfl⟩ hsub ⟨b, hb, rfl⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- If the images under `ψ` of the boundary points `(0, -1)` and `(0, 1)` of the half-plane lie
in different components of the boundary, so do the end points of the image under `ψ` of the arc
of parabola `t ↦ (t (1 - t), 2 t - 1)`. -/
theorem connectedComponentIn_arch_ne
    (hne : connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 (-1))) ≠
      connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 1))) :
    connectedComponentIn (I.boundary S) ((fun t => ψ (arch (fun t => 2 * t - 1) t)) 0) ≠
      connectedComponentIn (I.boundary S) ((fun t => ψ (arch (fun t => 2 * t - 1) t)) 1) := by
  change connectedComponentIn (I.boundary S) (ψ (arch (fun t => 2 * t - 1) 0)) ≠
    connectedComponentIn (I.boundary S) (ψ (arch (fun t => 2 * t - 1) 1))
  rw [arch_zero_eq_halfPlanePt, arch_one_eq_halfPlanePt]
  exact hne

omit [FiniteDimensional ℝ E] in
/-- **The standard curve around a puncture is an embedded arc.**  The image under an
orientation-preserving chart at a boundary puncture of the arc of parabola
`t ↦ (t (1 - t), 2 t - 1)`, `t ∈ [0, 1]`, has no double point. -/
theorem IsOrientedCorner.injOn_arch (hψ : IsOrientedCorner o ψ) :
    InjOn (fun t => ψ (arch (fun t => 2 * t - 1) t)) (Icc 0 1) := by
  intro t ht t' ht' e
  have h1 := hψ.2.2.1.injective
    (a₁ := ⟨arch (fun t => 2 * t - 1) t, arch_mem_standardHalfDisc ht, arch_ne_zero t⟩)
    (a₂ := ⟨arch (fun t => 2 * t - 1) t', arch_mem_standardHalfDisc ht', arch_ne_zero t'⟩) e
  have h2 : arch (fun t => 2 * t - 1) t = arch (fun t => 2 * t - 1) t' :=
    congrArg Subtype.val h1
  have h3 : (arch (fun t => 2 * t - 1) t).val 1 = (arch (fun t => 2 * t - 1) t').val 1 := by
    rw [h2]
  rw [arch_val_one, arch_val_one] at h3
  linarith

omit [FiniteDimensional ℝ E] in
/-- **The vertical ribbons over the standard curve around a puncture.**  Let `ψ` be an
orientation-preserving chart of the oriented surface `S` at a boundary puncture.  The vertical
ribbon of half-width `ρ` over the image under `ψ` of the arc of parabola
`t ↦ (t (1 - t), 2 t - 1)`, with a smooth height function `η` whose values at the two ends are
further apart than `2 ρ`, is a boundary tangle of `S`. -/
theorem IsOrientedCorner.isTangleParam_verticalBand_arch (hψ : IsOrientedCorner o ψ) {η : ℝ → ℝ}
    {ρ : ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hρ : 0 < ρ) (hht : 2 * ρ < |η 0 - η 1|) :
    IsTangleParam I (I.boundary S) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) η ρ) := by
  have ha := VerticalArcTangle.contMDiffOn_curve isTangleParam_returnArc
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      (ψ (arch (fun t => 2 * t - 1) t) ∈ I.boundary S ↔ t = 0 ∨ t = 1) := by
    intro t ht
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    rw [hψ.2.2.2.1 _ (arch_ne_zero t), arch_val_zero, max_eq_left h0]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h) <;> rw [h] <;> ring
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine isTangleParam_verticalArc _ (hψ.1.comp ha fun t _ => arch_ne_zero t) (fun t ht hz => ?_)
    hη hρ hψ.injOn_arch hbd ((hbd 0 h0).2 (Or.inl rfl)) ((hbd 1 h1).2 (Or.inr rfl))
    (fun _ => hht)
  have hne := arch_ne_zero t
  have hdψ : MDifferentiableAt (𝓡∂ 2) I ψ (arch (fun t => 2 * t - 1) t) :=
    ((hψ.1 _ hne).contMDiffAt (isOpen_compl_zero.mem_nhds hne)).mdifferentiableAt (by simp)
  have hda : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch (fun t => 2 * t - 1)) (Icc 0 1) t :=
    (ha t ht).mdifferentiableWithinAt (by simp)
  have hcomp := mfderiv_comp_mfderivWithin t hdψ hda
    ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
  obtain ⟨A, hA, -⟩ := hψ.2.1 _ hne
  refine VerticalArcTangle.mfderivWithin_curve_ne_zero isTangleParam_returnArc ht ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 : mfderiv (𝓡∂ 2) I ψ (arch (fun t => 2 * t - 1) t)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch (fun t => 2 * t - 1)) (Icc 0 1) t v) = 0 := by
    have h3 := congrArg (fun L => L v) (hcomp.symm.trans hz)
    exact h3
  rw [← hA] at h2
  exact A.injective (h2.trans (map_zero A).symm)

omit [FiniteDimensional ℝ E] in
/-- **The corner arc of a chart at a boundary puncture.**  The vertical ribbon of half-width
`1 / 4` over the image under `ψ` of the arc of parabola `t ↦ (t (1 - t), 2 t - 1)`, with heights
going up from `0` to `1`, is a boundary tangle: the image under `ψ` of the standard corner
arc. -/
theorem IsOrientedCorner.isTangleParam_arch (hψ : IsOrientedCorner o ψ) :
    IsTangleParam I (I.boundary S) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => t) (1 / 4)) :=
  hψ.isTangleParam_verticalBand_arch contDiffOn_id (by norm_num) (by norm_num)

omit [FiniteDimensional ℝ E] in
/-- **The twisted corner arc of a chart at a boundary puncture.**  The vertical ribbon of
half-width `1 / 4` over the image under `ψ` of the arc of parabola `t ↦ (t (1 - t), 2 t - 1)`,
with heights going down from `1` to `0`, is a boundary tangle: the image under `ψ` of the
standard trivial arc. -/
theorem IsOrientedCorner.isTangleParam_arch_return (hψ : IsOrientedCorner o ψ) :
    IsTangleParam I (I.boundary S) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => 1 + (0 - 1) * t)
        (1 / 4)) :=
  hψ.isTangleParam_verticalBand_arch (by fun_prop) (by norm_num) (by norm_num)

end Chart

/-! ### The twisted ribbon is the image of the standard trivial arc -/

section Twisted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S} {L : Type*}
  {ψ : EuclideanHalfSpace 2 → S}

/-- The bands of the vertical ribbon of half-width `1 / 4` over the image under `ψ` of the arc of
parabola `t ↦ (t (1 - t), 2 t - 1)`, with heights going down from `1` to `0`: the image of the
standard trivial arc under `ψ`, heights being kept. -/
theorem arcTangle_arch_return_bands
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => 1 + (0 - 1) * t)
        (1 / 4)))
    (μ ν : L) : (arcTangle h μ ν).1.1 = Prod.map ψ id '' returnArc := by
  have e : verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => 1 + (0 - 1) * t)
      (1 / 4) = Prod.map ψ (id : ℝ → ℝ) ∘
        verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4) := rfl
  rw [arcTangle_bands, e, image_comp, ← arcTangle_bands isTangleParam_returnArc μ ν]
  exact congrArg _ (returnTangle_bands μ ν)

/-- The ends of the vertical ribbon over the image under `ψ` of the arc of parabola, with
heights going down from `1` to `0`: the image of the higher end of the standard trivial arc,
over `ψ (0, -1)`, has the label `μ`, and the image of its lower end, over `ψ (0, 1)`, has the
label `ν`. -/
theorem arcTangle_arch_return_ends
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => 1 + (0 - 1) * t)
        (1 / 4)))
    (μ ν : L) :
    (arcTangle h μ ν).1.2 = addEnds (fun _ => ∅) (Prod.map ψ id '' upperEnd)
      (Prod.map ψ id '' lowerEnd) μ ν := by
  funext l
  have h1 : (arcTangle h μ ν).1.2 l = Prod.map ψ (id : ℝ → ℝ) '' (returnTangle μ ν).1.2 l :=
    TangleStack.bandEnds_comp (Prod.map ψ (id : ℝ → ℝ))
      (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t)
        (1 / 4)) (fun _ b => bif b then ν else μ) l
  rw [h1]
  ext q
  simp only [addEnds, mem_union, mem_ofPred_eq, mem_empty_iff_false, false_or, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (mem_returnTangle_ends μ ν l p).1 hp with ⟨hu, hl⟩ | ⟨hu, hl⟩
    · exact Or.inl ⟨⟨p, hu, rfl⟩, hl⟩
    · exact Or.inr ⟨⟨p, hu, rfl⟩, hl⟩
  · rintro (⟨⟨p, hu, rfl⟩, hl⟩ | ⟨⟨p, hu, rfl⟩, hl⟩)
    · exact ⟨p, (mem_returnTangle_ends μ ν l p).2 (Or.inl ⟨hu, hl⟩), rfl⟩
    · exact ⟨p, (mem_returnTangle_ends μ ν l p).2 (Or.inr ⟨hu, hl⟩), rfl⟩

end Twisted

/-! ### The classes of the corner arcs of a chart -/

section Class

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S}
  (R : Type*) [CommRing R] (r : Rˣ)

/-- **The class of a corner arc depends only on the chart.**  A corner arc of the chart `ψ` at
a boundary puncture, for any change of heights, has the class of the image under `ψ` of the
standard corner arc with the same states: a change of heights moves a stated tangle within its
isotopy class. -/
theorem StatedSkein.mk_eq_mk_arcTangle_arch_of_cornerArc
    (h : IsTangleParam I (I.boundary S) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => t) (1 / 4)))
    {f : ℝ → ℝ} (hf : IsHeightChange f) {T : StatedTangle I (I.boundary S) ℤˣ} {μ ν : ℤˣ}
    (hT : T.1.1 = Prod.map ψ f '' cornerArc)
    (hT' : T.1.2 = addEnds (fun _ => ∅) (Prod.map ψ f '' cornerStart)
      (Prod.map ψ f '' cornerEnd) μ ν) :
    StatedSkein.mk o R r T = StatedSkein.mk o R r (arcTangle h μ ν) := by
  have e : ∀ A : Set (EuclideanHalfSpace 2 × ℝ),
      Prod.map (id : S → S) f '' (Prod.map ψ (id : ℝ → ℝ) '' A) = Prod.map ψ f '' A := by
    intro A
    rw [image_image]
    rfl
  refine (StatedSkein.mk_eq_of_isotopic
    (StatedTangle.isotopicB_of_heightChange (T := arcTangle h μ ν) hf.1 hf.2 ?_)).symm
  refine Prod.ext ?_ (funext fun l => ?_)
  · rw [hT, arcTangle_arch_bands, e]
  · change T.1.2 l = Prod.map (id : S → S) f '' (arcTangle h μ ν).1.2 l
    rw [hT', arcTangle_arch_ends, image_addEnds, e, e]
    simp only [image_empty]

end Class

end Skein
