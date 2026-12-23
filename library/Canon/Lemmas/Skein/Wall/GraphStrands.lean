/-
Two graph strands at the boundary of a stated tangle: a parametrisation in normal form.
-/
import Canon.Lemmas.Skein.Wall.StandardPicture
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# Graph strands at the boundary

A *graph ribbon* in the thickened half-plane is the vertical ribbon of half-width `1/4` over the
graph `x₁ = Y x₀` of a smooth function, with the middle heights `Z x₀`.  The two standard
strands `Skein.endStrands` are two graph ribbons over constant functions; in general the graphs
of two graph ribbons may cross, at points where the middle heights differ by more than `1/2`.

A stated tangle which inside the image of the standard half-ball under a chart `ψ` at the
boundary and a change of heights `f` consists of two graph ribbons has a parametrisation in
which two arcs leave two of their ends along the two ribbons, with constant speed in the
coordinate `x₀` and with the vertical transversals of the ribbons.  This generalises
`Skein.KRel.exists_param_standard_strands`.

## Main definitions and results

* `Skein.KRel.graphRibbon Y Z`, `Skein.KRel.graphRibbonEnd y z`: a graph ribbon and the end of a
  graph ribbon on the boundary.
* `Skein.KRel.graphStrand ψ f Y Z`: the graph ribbon as a rectangle in the picture of `ψ`, `f`.
* `Skein.KRel.exists_param_graphStrands`: the parametrisation in normal form.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KRel

/-- The vertical ribbon of half-width `1/4` over the graph `x₁ = Y x₀` in the thickened
half-plane, with the middle heights `Z x₀`. -/
def graphRibbon (Y Z : ℝ → ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | q.1.1 1 = Y (q.1.1 0) ∧ |q.2 - Z (q.1.1 0)| ≤ 1 / 4}

/-- The end of a graph ribbon on the boundary: the vertical segment of heights `z ± 1/4` over
the boundary point `(0, y)`. -/
def graphRibbonEnd (y z : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | q.1.1 0 = 0 ∧ q.1.1 1 = y ∧ |q.2 - z| ≤ 1 / 4}

/-- The graph ribbon over `x₁ = Y x₀` with the middle heights `Z x₀`, as a rectangle in the
thickened half-plane: `(x, s) ↦ ((3 x, Y (3 x)), Z (3 x) + s / 4)`. -/
def modelGraphStrand (Y Z : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (halfPlanePt (3 * p.1) (Y (3 * p.1)), Z (3 * p.1) + p.2 / 4)

/-- The graph ribbon over `x₁ = Y x₀` with the middle heights `Z x₀`, as a rectangle in the
picture of the chart `ψ` and the change of heights `f`. -/
def graphStrand {S : Type*} (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (Y Z : ℝ → ℝ)
    (p : ℝ × ℝ) : S × ℝ :=
  Prod.map ψ f (modelGraphStrand Y Z p)

section Model

variable {Y Z : ℝ → ℝ}

theorem modelGraphStrand_eq_band (Y Z : ℝ → ℝ) :
    modelGraphStrand Y Z = HalfPlaneBand.band (fun p : ℝ × ℝ => 3 * p.1)
      (fun p => Y (3 * p.1)) (fun p => Z (3 * p.1) + p.2 / 4) := by
  funext p
  rw [modelGraphStrand, halfPlanePt_eq_pt]
  rfl

/-- The first coordinate of a point of a model graph strand. -/
theorem modelGraphStrand_val_zero (Y Z : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (modelGraphStrand Y Z p).1.val 0 = 3 * p.1 := by
  rw [modelGraphStrand, halfPlanePt_val_zero, max_eq_left (by linarith [hp.1.1])]

/-- The points of a model graph strand lie on the graph ribbon. -/
theorem modelGraphStrand_mem_graphRibbon (Y Z : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    modelGraphStrand Y Z p ∈ graphRibbon Y Z := by
  have h0 : (modelGraphStrand Y Z p).1.val 0 = 3 * p.1 := modelGraphStrand_val_zero Y Z hp
  refine ⟨?_, ?_⟩
  · change (modelGraphStrand Y Z p).1.val 1 = Y ((modelGraphStrand Y Z p).1.val 0)
    rw [h0]
    rfl
  · change |Z (3 * p.1) + p.2 / 4 - Z ((modelGraphStrand Y Z p).1.val 0)| ≤ 1 / 4
    rw [h0, add_sub_cancel_left, abs_le]
    constructor <;> linarith [hp.2.1, hp.2.2]

/-- The points of a model graph strand lie in the half-ball. -/
theorem modelGraphStrand_mem_standardHalfBall (hYb : ∀ x ∈ Icc (0 : ℝ) 3, |Y x| < 3)
    (hZb : ∀ x ∈ Icc (0 : ℝ) 3, |Z x| < 11 / 4) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    modelGraphStrand Y Z p ∈ standardHalfBall := by
  have hx : 3 * p.1 ∈ Icc (0 : ℝ) 3 := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hz := abs_lt.1 (hZb _ hx)
  exact ⟨halfPlanePt_mem_standardHalfDisc hx.2 (hYb _ hx).le,
    ⟨by change -3 ≤ Z (3 * p.1) + p.2 / 4; linarith [hp.2.1, hz.1],
      by change Z (3 * p.1) + p.2 / 4 ≤ 3; linarith [hp.2.2, hz.2]⟩⟩

/-- A point of a graph ribbon over `x₀ ≤ 3` is a point of the model graph strand. -/
theorem exists_modelGraphStrand_eq {q : EuclideanHalfSpace 2 × ℝ} (hq : q ∈ graphRibbon Y Z)
    (hq3 : q.1.val 0 ≤ 3) : ∃ p ∈ bandRect, modelGraphStrand Y Z p = q := by
  have hq0 : 0 ≤ q.1.val 0 := q.1.property
  obtain ⟨hqY, hqZ⟩ := hq
  have hqZ' := abs_le.1 hqZ
  have hmul : 3 * (q.1.val 0 / 3) = q.1.val 0 := by ring
  refine ⟨(q.1.val 0 / 3, 4 * (q.2 - Z (q.1.val 0))),
    ⟨⟨by positivity, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
  change (halfPlanePt (3 * (q.1.val 0 / 3)) (Y (3 * (q.1.val 0 / 3))),
    Z (3 * (q.1.val 0 / 3)) + 4 * (q.2 - Z (q.1.val 0)) / 4) = q
  rw [hmul]
  refine Prod.ext (halfPlane_ext ?_ ?_) ?_
  · rw [halfPlanePt_val_zero, max_eq_left hq0]
  · rw [halfPlanePt_val_one]
    exact hqY.symm
  · change Z (q.1.val 0) + 4 * (q.2 - Z (q.1.val 0)) / 4 = q.2
    ring

/-- A graph ribbon over continuous functions is closed. -/
theorem isClosed_graphRibbon (hY : Continuous Y) (hZ : Continuous Z) :
    IsClosed (graphRibbon Y Z) := by
  have hc0 : Continuous fun q : EuclideanHalfSpace 2 × ℝ => q.1.val 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have hc1 : Continuous fun q : EuclideanHalfSpace 2 × ℝ => q.1.val 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  exact (isClosed_eq hc1 (hY.comp hc0)).inter
    (isClosed_le (continuous_snd.sub (hZ.comp hc0)).abs continuous_const)

/-- Two graph ribbons whose middle heights differ by more than `1/2` where the graphs meet are
disjoint. -/
theorem notMem_graphRibbon_of_mem {Y' Z' : ℝ → ℝ}
    (hdisj : ∀ x ∈ Icc (0 : ℝ) 3, Y x = Y' x → 1 / 2 < |Z x - Z' x|)
    {q : EuclideanHalfSpace 2 × ℝ} (hq3 : q.1.val 0 ≤ 3) (hq : q ∈ graphRibbon Y Z) :
    q ∉ graphRibbon Y' Z' := by
  intro hq'
  have hlt := hdisj (q.1.val 0) ⟨q.1.property, hq3⟩ (hq.1.symm.trans hq'.1)
  have h1 := abs_le.1 hq.2
  have h2 := abs_le.1 hq'.2
  rw [lt_abs] at hlt
  rcases hlt with hlt | hlt <;> linarith

/-- A model graph strand is smooth on the rectangle. -/
theorem contMDiffOn_modelGraphStrand (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (modelGraphStrand Y Z) bandRect := by
  rw [modelGraphStrand_eq_band]
  refine HalfPlaneBand.contMDiffOn_band (contDiff_const.mul contDiff_fst).contDiffOn
    (hY.comp (contDiff_const.mul contDiff_fst)).contDiffOn ?_ fun q hq => by linarith [hq.1.1]
  exact ((hZ.comp (contDiff_const.mul contDiff_fst)).add
    (contDiff_snd.div_const 4)).contDiffOn

/-- The differential of a model graph strand is injective. -/
theorem injective_mfderivWithin_modelGraphStrand (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelGraphStrand Y Z)
      bandRect p) := by
  rw [modelGraphStrand_eq_band]
  have hx : HasFDerivAt (fun q : ℝ × ℝ => 3 * q.1)
      ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul 3
  have hYd : HasDerivAt Y (deriv Y (3 * p.1)) (3 * p.1) :=
    (hY.differentiable (by simp) _).hasDerivAt
  have hZd : HasDerivAt Z (deriv Z (3 * p.1)) (3 * p.1) :=
    (hZ.differentiable (by simp) _).hasDerivAt
  have hy : HasFDerivAt (fun q : ℝ × ℝ => Y (3 * q.1))
      (deriv Y (3 * p.1) • ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hYd.comp_hasFDerivAt p hx
  have hz1 : HasFDerivAt (fun q : ℝ × ℝ => Z (3 * q.1))
      (deriv Z (3 * p.1) • ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hZd.comp_hasFDerivAt p hx
  have hz2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 / 4)
      ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_snd (p := p)).const_mul (4 : ℝ)⁻¹
  refine HalfPlaneBand.injective_mfderivWithin_band hp
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_bandRect p hp))
    hx.hasFDerivWithinAt hy.hasFDerivWithinAt (hz1.add hz2).hasFDerivWithinAt
    (fun q hq => by linarith [hq.1.1]) fun v h1 _ h3 => ?_
  have hv1 : v.1 = 0 := by
    have : (3 : ℝ) * v.1 = 0 := h1
    linarith
  have hv2 : v.2 = 0 := by
    have : deriv Z (3 * p.1) * (3 * v.1) + (4 : ℝ)⁻¹ * v.2 = 0 := h3
    rw [hv1] at this
    linarith
  exact Prod.ext hv1 hv2

end Model

/-- The end `t = 0` of a graph strand is run through upwards. -/
theorem strictMonoOn_graphStrand_end {S : Type*} {f : ℝ → ℝ} (hf : IsHeightChange f)
    (ψ : EuclideanHalfSpace 2 → S) (Y Z : ℝ → ℝ) :
    StrictMonoOn (fun s => (graphStrand ψ f Y Z (0, s)).2) (Icc (-1 : ℝ) 1) := by
  intro s _ s' _ hlt
  exact strictMono_of_isHeightChange hf (by simp only; linarith)

section Strand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {Y Z : ℝ → ℝ}

/-- A graph strand is smooth on the rectangle. -/
theorem contMDiffOn_graphStrand (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (graphStrand ψ f Y Z) bandRect :=
  (contMDiff_prodMap hψ hf).comp_contMDiffOn (contMDiffOn_modelGraphStrand hY hZ)

/-- The differential of a graph strand is injective. -/
theorem injective_mfderivWithin_graphStrand (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (graphStrand ψ f Y Z) bandRect p) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_bandRect p hp)
  have hcomp := mfderiv_comp_mfderivWithin p
    ((contMDiff_prodMap hψ hf).mdifferentiableAt (by simp) (x := modelGraphStrand Y Z p))
    ((contMDiffOn_modelGraphStrand hY hZ p hp).mdifferentiableWithinAt (by simp)) hu
  have hstr : graphStrand ψ f Y Z = Prod.map ψ f ∘ modelGraphStrand Y Z := rfl
  rw [hstr, hcomp]
  exact (bijective_mfderiv_prodMap hψ hf _).injective.comp
    (injective_mfderivWithin_modelGraphStrand hY hZ hp)

/-- A graph strand inside the half-ball is embedded. -/
theorem injOn_graphStrand (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (hYb : ∀ x ∈ Icc (0 : ℝ) 3, |Y x| < 3) (hZb : ∀ x ∈ Icc (0 : ℝ) 3, |Z x| < 11 / 4) :
    InjOn (graphStrand ψ f Y Z) bandRect := by
  intro p hp p' hp' h
  have h1 : modelGraphStrand Y Z p = modelGraphStrand Y Z p' :=
    injOn_prodMap hψ hf (modelGraphStrand_mem_standardHalfBall hYb hZb hp)
      (modelGraphStrand_mem_standardHalfBall hYb hZb hp') h
  have h2 := congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.val 0) h1
  simp only [modelGraphStrand_val_zero Y Z hp, modelGraphStrand_val_zero Y Z hp'] at h2
  have h3 : p.1 = p'.1 := by linarith
  have h4 : Z (3 * p.1) + p.2 / 4 = Z (3 * p'.1) + p'.2 / 4 := congrArg Prod.snd h1
  rw [h3] at h4
  exact Prod.ext h3 (by linarith)

/-- A point of a graph strand lies on the boundary exactly when it lies on the end `t = 0`. -/
theorem graphStrand_mem_boundary_iff (hψ : IsOrientedHalfDisc o ψ) (Y Z : ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) :
    graphStrand ψ f Y Z p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  constructor
  · rintro ⟨h, -⟩
    have h1 := (hψ.2.2.2 _).1 h
    rw [halfPlanePt_val_zero, max_eq_left (by linarith [hp.1.1])] at h1
    linarith
  · intro h
    refine ⟨(hψ.2.2.2 _).2 ?_, mem_univ _⟩
    rw [halfPlanePt_val_zero, h, mul_zero, max_self]

/-- Two graph strands whose middle heights differ by more than `1/2` where the graphs meet are
disjoint. -/
theorem graphStrand_ne_graphStrand (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    {Y' Z' : ℝ → ℝ} (hYb : ∀ x ∈ Icc (0 : ℝ) 3, |Y x| < 3)
    (hZb : ∀ x ∈ Icc (0 : ℝ) 3, |Z x| < 11 / 4) (hYb' : ∀ x ∈ Icc (0 : ℝ) 3, |Y' x| < 3)
    (hZb' : ∀ x ∈ Icc (0 : ℝ) 3, |Z' x| < 11 / 4)
    (hdisj : ∀ x ∈ Icc (0 : ℝ) 3, Y x = Y' x → 1 / 2 < |Z x - Z' x|) {p p' : ℝ × ℝ}
    (hp : p ∈ bandRect) (hp' : p' ∈ bandRect) :
    graphStrand ψ f Y Z p ≠ graphStrand ψ f Y' Z' p' := by
  intro h
  have h1 : modelGraphStrand Y Z p = modelGraphStrand Y' Z' p' :=
    injOn_prodMap hψ hf (modelGraphStrand_mem_standardHalfBall hYb hZb hp)
      (modelGraphStrand_mem_standardHalfBall hYb' hZb' hp') h
  refine notMem_graphRibbon_of_mem hdisj ?_ (modelGraphStrand_mem_graphRibbon Y Z hp)
    (h1 ▸ modelGraphStrand_mem_graphRibbon Y' Z' hp')
  rw [modelGraphStrand_val_zero Y Z hp]
  linarith [hp.1.2]

variable {B : Set (S × ℝ)} {R : Set (EuclideanHalfSpace 2 × ℝ)}

omit [IsManifold I ∞ S] [ChartedSpace H S] [TopologicalSpace S] in
/-- A graph strand of a picture lies in the set of the picture. -/
theorem graphStrand_image_subset (hYb : ∀ x ∈ Icc (0 : ℝ) 3, |Y x| < 3)
    (hZb : ∀ x ∈ Icc (0 : ℝ) 3, |Z x| < 11 / 4)
    (hB : B ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' ((graphRibbon Y Z ∪ R) ∩ standardHalfBall)) :
    graphStrand ψ f Y Z '' bandRect ⊆ B := by
  rintro _ ⟨p, hp, rfl⟩
  have : Prod.map ψ f (modelGraphStrand Y Z p) ∈ B ∩ Prod.map ψ f '' standardHalfBall := by
    rw [hB]
    exact mem_image_of_mem _ ⟨Or.inl (modelGraphStrand_mem_graphRibbon Y Z hp),
      modelGraphStrand_mem_standardHalfBall hYb hZb hp⟩
  exact this.1

variable [FiniteDimensional ℝ E]

/-- Near a point of a graph strand off its two ends the set of the picture is the strand, when
the rest `R` of the picture is closed and does not meet the graph ribbon. -/
theorem exists_nhds_inter_subset_graphStrand (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (hYb : ∀ x ∈ Icc (0 : ℝ) 3, |Y x| < 3)
    (hZb : ∀ x ∈ Icc (0 : ℝ) 3, |Z x| < 11 / 4) (hR : IsClosed R)
    (hdisj : ∀ q ∈ graphRibbon Y Z, q.1.val 0 ≤ 3 → q ∉ R)
    (hB : B ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' ((graphRibbon Y Z ∪ R) ∩ standardHalfBall))
    {p : ℝ × ℝ} (hp : p ∈ bandRect) (h0 : 0 < p.1) (h1 : p.1 < 1) :
    ∃ V ∈ 𝓝 (graphStrand ψ f Y Z p), V ∩ B ⊆ graphStrand ψ f Y Z '' bandRect := by
  set q₀ := modelGraphStrand Y Z p with hq₀
  have hq₀0 : q₀.1.val 0 = 3 * p.1 := modelGraphStrand_val_zero Y Z hp
  have hx : 3 * p.1 ∈ Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  set U : Set (EuclideanHalfSpace 2 × ℝ) :=
    {q | q.1.val 0 < 3 ∧ |q.1.val 1| < 3 ∧ |q.2| < 3} ∩ Rᶜ with hU
  have hc0 : Continuous fun q : EuclideanHalfSpace 2 × ℝ => q.1.val 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have hc1 : Continuous fun q : EuclideanHalfSpace 2 × ℝ => q.1.val 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have hUo : IsOpen U :=
    ((isOpen_lt hc0 continuous_const).inter
      ((isOpen_lt hc1.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const))).inter hR.isOpen_compl
  have hq₀U : q₀ ∈ U := by
    refine ⟨⟨by rw [hq₀0]; linarith, ?_, ?_⟩, hdisj q₀
      (modelGraphStrand_mem_graphRibbon Y Z hp) (by rw [hq₀0]; linarith)⟩
    · exact hYb _ hx
    · have hz := abs_lt.1 (hZb _ hx)
      exact abs_lt.2 ⟨by change -3 < Z (3 * p.1) + p.2 / 4; linarith [hp.2.1],
        by change Z (3 * p.1) + p.2 / 4 < 3; linarith [hp.2.2]⟩
  refine ⟨Prod.map ψ f '' U, ?_, ?_⟩
  · have hm := map_prodMap_nhds_eq hψ hf (q := q₀) (by rw [hq₀0]; linarith)
    change Prod.map ψ f '' U ∈ 𝓝 (Prod.map ψ f q₀)
    rw [← hm]
    exact Filter.image_mem_map (hUo.mem_nhds hq₀U)
  · rintro _ ⟨⟨q, ⟨⟨hq0, hq1, hq2⟩, hqR⟩, rfl⟩, hqB⟩
    have hq00 : 0 ≤ q.1.val 0 := q.1.property
    have hqHB : q ∈ standardHalfBall := by
      refine ⟨fun k => ?_, ⟨by linarith [(abs_lt.1 hq2).1], by linarith [(abs_lt.1 hq2).2]⟩⟩
      fin_cases k
      · change |q.1.val 0| ≤ 3
        rw [abs_of_nonneg hq00]
        exact hq0.le
      · exact hq1.le
    have hmem : Prod.map ψ f q ∈ Prod.map ψ f '' ((graphRibbon Y Z ∪ R) ∩ standardHalfBall) := by
      rw [← hB]
      exact ⟨hqB, mem_image_of_mem _ hqHB⟩
    obtain ⟨q', ⟨hq'e, hq'H⟩, he⟩ := hmem
    have hqq : q' = q := injOn_prodMap hψ hf hq'H hqHB he
    rw [hqq] at hq'e
    rcases hq'e with hq'e | hq'e
    · obtain ⟨p', hp', hpq⟩ := exists_modelGraphStrand_eq hq'e hq0.le
      exact ⟨p', hp', by rw [← hpq]; rfl⟩
    · exact absurd hq'e hqR

variable {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

omit [FiniteDimensional ℝ E] in
/-- A graph strand of a boundary tangle lies in one of its rectangles. -/
theorem exists_arc_of_graphStrand [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hsub : graphStrand ψ f Y Z '' bandRect ⊆ bandSystemSet c a)
    (hp : IsTangleParam I X c a) :
    ∃ j, graphStrand ψ f Y Z '' bandRect ⊆ a j '' bandRect := by
  have h00 : ((0, 0) : ℝ × ℝ) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, zero_le_one⟩⟩
  have hmem : graphStrand ψ f Y Z (0, 0) ∈ graphStrand ψ f Y Z '' bandRect :=
    mem_image_of_mem _ h00
  obtain ⟨j, t, ht, s, hs, hts⟩ := hp.exists_end_of_mem_boundary (hsub hmem)
    ((graphStrand_mem_boundary_iff hψ Y Z h00).2 rfl)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine ⟨j, fun y hy => ?_⟩
  have hpre : IsPreconnected (graphStrand ψ f Y Z '' bandRect) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _
      (contMDiffOn_graphStrand hψ hf hY hZ).continuousOn
  exact hp.mem_arc_of_joined ⟨(t, s), ⟨ht01, hs⟩, hts⟩
    (Joined.of_isPreconnected hpre hsub hmem hy)

/-- **Normal form for two graph strands.**  A stated tangle which inside the half-ball of the
chart `ψ × f` is two graph ribbons (disjoint: where the graphs meet the middle heights differ by
more than `1/2`) has a parametrisation in which two arcs leave two of their ends along the two
ribbons at the speed `20`, with the vertical transversals, as far as `x₀ ≤ 5/2`. -/
theorem exists_param_graphStrands [T2Space S] {L : Type*} (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {Y Z : Fin 2 → ℝ → ℝ} (hY : ∀ k, ContDiff ℝ ∞ (Y k))
    (hZ : ∀ k, ContDiff ℝ ∞ (Z k)) (hYb : ∀ k, ∀ x ∈ Icc (0 : ℝ) 3, |Y k x| < 3)
    (hZb : ∀ k, ∀ x ∈ Icc (0 : ℝ) 3, |Z k x| < 11 / 4)
    (hdisj : ∀ x ∈ Icc (0 : ℝ) 3, Y 0 x = Y 1 x → 1 / 2 < |Z 0 x - Z 1 x|)
    {T : StatedTangle I (I.boundary S) L}
    (hT : T.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
      ((graphRibbon (Y 0) (Z 0) ∪ graphRibbon (Y 1) (Z 1)) ∩ standardHalfBall)) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (σ : Fin m → Bool → L) (hp : IsTangleParam I (I.boundary S) c a) (j : Fin 2 → Fin m)
      (e : Fin 2 → Bool), T = StatedTangle.ofParam hp σ ∧ Injective (fun k => (j k, e k)) ∧
      ∀ k, ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1, a (j k) (fromEnd (e k) τ, s) =
        halfChart ψ f ((20 * τ, Y k (20 * τ)), Z k (20 * τ) + s / 4) := by
  obtain ⟨n, m, c, a, σ, hp, hB, he⟩ := T.2
  rw [hB] at hT
  have hT' : bandSystemSet c a ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
      ((graphRibbon (Y 1) (Z 1) ∪ graphRibbon (Y 0) (Z 0)) ∩ standardHalfBall) := by
    rw [union_comm]
    exact hT
  have hdisj' : ∀ x ∈ Icc (0 : ℝ) 3, Y 1 x = Y 0 x → 1 / 2 < |Z 1 x - Z 0 x| :=
    fun x hx hxy => by rw [abs_sub_comm]; exact hdisj x hx hxy.symm
  have hmul : ∀ τ : ℝ, 3 * (8 * (5 / 6) * τ) = 20 * τ := fun τ => by ring
  -- the strand `0`
  obtain ⟨j₀, hj₀⟩ := exists_arc_of_graphStrand hψ hf (hY 0) (hZ 0)
    (graphStrand_image_subset (hYb 0) (hZb 0) hT) hp
  obtain ⟨a₁, σ₁, -, hp₁, hset₁, hends₁, -, -, hnf₁, -⟩ := exists_arc_normalForm_end hp σ j₀
    (contMDiffOn_graphStrand hψ hf (hY 0) (hZ 0)) (injOn_graphStrand hψ hf (hYb 0) (hZb 0))
    (fun p hpR => injective_mfderivWithin_graphStrand hψ hf (hY 0) (hZ 0) hpR) hj₀
    (fun p hpR => graphStrand_mem_boundary_iff hψ (Y 0) (Z 0) hpR)
    (strictMonoOn_graphStrand_end hf ψ (Y 0) (Z 0))
    (fun p hpR h0 h1 => by
      obtain ⟨V, hV, hVsub⟩ := exists_nhds_inter_subset_graphStrand hψ hf (hYb 0) (hZb 0)
        (isClosed_graphRibbon (hY 1).continuous (hZ 1).continuous)
        (fun q hq hq3 => notMem_graphRibbon_of_mem hdisj hq3 hq) hT hpR h0 h1
      refine ⟨V, hV, fun y hy => hVsub ⟨hy.1, ?_⟩⟩
      obtain ⟨q, hq, rfl⟩ := hy.2
      exact HalfPlaneBand.arc_mem_bandSystemSet c a j₀ hq)
    (ρ := 5 / 6) (by norm_num) (by norm_num)
  -- the strand `1`
  have hT₁ : bandSystemSet c a₁ ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
      ((graphRibbon (Y 1) (Z 1) ∪ graphRibbon (Y 0) (Z 0)) ∩ standardHalfBall) := by
    rw [hset₁]
    exact hT'
  obtain ⟨j₁, hj₁⟩ := exists_arc_of_graphStrand hψ hf (hY 1) (hZ 1)
    (graphStrand_image_subset (hYb 1) (hZb 1) hT₁) hp₁
  obtain ⟨a₂, σ₂, e₂, hp₂, hset₂, hends₂, hoth₂, hend₂, hnf₂, hkeep₂⟩ :=
    exists_arc_normalForm_end hp₁ σ₁ j₁
    (contMDiffOn_graphStrand hψ hf (hY 1) (hZ 1)) (injOn_graphStrand hψ hf (hYb 1) (hZb 1))
    (fun p hpR => injective_mfderivWithin_graphStrand hψ hf (hY 1) (hZ 1) hpR) hj₁
    (fun p hpR => graphStrand_mem_boundary_iff hψ (Y 1) (Z 1) hpR)
    (strictMonoOn_graphStrand_end hf ψ (Y 1) (Z 1))
    (fun p hpR h0 h1 => by
      obtain ⟨V, hV, hVsub⟩ := exists_nhds_inter_subset_graphStrand hψ hf (hYb 1) (hZb 1)
        (isClosed_graphRibbon (hY 0).continuous (hZ 0).continuous)
        (fun q hq hq3 => notMem_graphRibbon_of_mem hdisj' hq3 hq) hT₁ hpR h0 h1
      refine ⟨V, hV, fun y hy => hVsub ⟨hy.1, ?_⟩⟩
      obtain ⟨q, hq, rfl⟩ := hy.2
      exact HalfPlaneBand.arc_mem_bandSystemSet c a₁ j₁ hq)
    (ρ := 5 / 6) (by norm_num) (by norm_num)
  have hTeq : T = StatedTangle.ofParam hp₂ σ₂ :=
    Subtype.ext (Prod.ext (hB.trans (hset₁.symm.trans hset₂.symm))
      (he.trans (hends₁.symm.trans hends₂.symm)))
  have hτ8 : ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ((8 * (5 / 6) * τ : ℝ)) ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hone : ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
      a₂ j₁ (fromEnd false τ, s) =
        halfChart ψ f ((20 * τ, Y 1 (20 * τ)), Z 1 (20 * τ) + s / 4) := by
    intro τ hτ s hs
    change a₂ j₁ (τ, s) = _
    rw [hnf₂ τ hτ s hs]
    change (ψ (halfPlanePt (3 * (8 * (5 / 6) * τ)) (Y 1 (3 * (8 * (5 / 6) * τ)))),
      f (Z 1 (3 * (8 * (5 / 6) * τ)) + s / 4)) = _
    rw [hmul]
    rfl
  have hzero : ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
      a₁ j₀ (τ, s) = halfChart ψ f ((20 * τ, Y 0 (20 * τ)), Z 0 (20 * τ) + s / 4) := by
    intro τ hτ s hs
    rw [hnf₁ τ hτ s hs]
    change (ψ (halfPlanePt (3 * (8 * (5 / 6) * τ)) (Y 0 (3 * (8 * (5 / 6) * τ)))),
      f (Z 0 (3 * (8 * (5 / 6) * τ)) + s / 4)) = _
    rw [hmul]
    rfl
  by_cases hj : j₀ = j₁
  · -- both strands on one arc: the strand `1` leaves its other end
    subst hj
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) := ⟨le_rfl, by norm_num⟩
    have he₂ : e₂ = true := by
      by_contra hne
      have hfalse : e₂ = false := by simpa using hne
      obtain ⟨s₁, hs₁, hs₁e⟩ := hend₂
      rw [hfalse] at hs₁e
      have h2 : a₁ j₀ (fromEnd false 0, s₁) = graphStrand ψ f (Y 0) (Z 0) (0, s₁) := by
        change a₁ j₀ (0, s₁) = _
        rw [hnf₁ 0 h0mem s₁ hs₁, mul_zero]
      rw [h2] at hs₁e
      exact graphStrand_ne_graphStrand hψ hf (hYb 1) (hZb 1) (hYb 0) (hZb 0) hdisj'
        ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, zero_le_one⟩⟩ ⟨⟨le_rfl, zero_le_one⟩, hs₁⟩ hs₁e
    refine ⟨n, m, c, a₂, σ₂, hp₂, ![j₀, j₀], ![true, false], hTeq, ?_,
      Fin.forall_fin_two.2 ⟨fun τ hτ s hs => ?_, hone⟩⟩
    · intro k k' hkk
      have h2 : (![true, false] : Fin 2 → Bool) k = ![true, false] k' :=
        congrArg Prod.snd hkk
      fin_cases k <;> fin_cases k' <;> simp at h2 ⊢
    · have hmem : ((1 - τ, s) : ℝ × ℝ) ∈ bandRect :=
        ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, hs⟩
      have hback : a₁ j₀ (fromEnd e₂ (1 - τ), s) = a₁ j₀ (τ, s) := by
        rw [he₂]
        change a₁ j₀ (1 - (1 - τ), s) = _
        rw [sub_sub_cancel]
      have hkeep := hkeep₂ (1 - τ, s) hmem (by change (1 : ℝ) / 2 ≤ 1 - τ; linarith [hτ.2])
      rw [hback] at hkeep
      change a₂ j₀ (1 - τ, s) = _
      rw [hkeep ?_, hzero τ hτ s hs]
      rw [hnf₁ τ hτ s hs]
      rintro ⟨p', hp', hpe⟩
      exact graphStrand_ne_graphStrand hψ hf (hYb 1) (hZb 1) (hYb 0) (hZb 0) hdisj' hp'
        ⟨hτ8 τ hτ, hs⟩ hpe
  · refine ⟨n, m, c, a₂, σ₂, hp₂, ![j₀, j₁], ![false, false], hTeq, ?_,
      Fin.forall_fin_two.2 ⟨fun τ hτ s hs => ?_, hone⟩⟩
    · intro k k' hkk
      have h2 : (![j₀, j₁] : Fin 2 → Fin m) k = ![j₀, j₁] k' := congrArg Prod.fst hkk
      fin_cases k <;> fin_cases k'
      · rfl
      · exact absurd h2 hj
      · exact absurd h2.symm hj
      · rfl
    · change a₂ j₀ (τ, s) = _
      rw [hoth₂ j₀ hj, hzero τ hτ s hs]

end Strand

end KRel

end Skein
