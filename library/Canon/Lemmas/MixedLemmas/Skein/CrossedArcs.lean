/-
Two flat bands of the thickened half-plane about arcs of parabola that cross.
-/
import Canon.Lemmas.Skein.HalfPlaneMoebius
import Canon.Lemmas.Surface.HalfPlanesGluing
import Canon.Lemmas.SurfaceDiagram.Parabolas
import Canon.Lemmas.MixedLemmas.Skein.CrossingAxes
import Canon.Lemmas.MixedLemmas.Skein.LoopBand
import Canon.Skein.Relative
import Canon.Skein.Stated

/-!
# Bands about two crossing arcs

The arcs of parabola `x₀ = 1 - x₁²` and `x₀ = 1 - (x₁ - 1)²` of the half-plane cross at the point
`(3/4, 1/2)`.  They are the centre lines of the projections of two flat bands, which lie on the
graphs of two functions in the thickened half-plane.

## Main definitions and results

* `MixedLemmas.Skein.CrossedArcs.arcCoords`, `MixedLemmas.Skein.CrossedArcs.orientedCoords`:
  coordinates in which the two arcs are the axes; the second ones preserve the orientation
  (`preservesAt_orientedCoords`).
* `MixedLemmas.Skein.CrossedArcs.arcBand c ζ`: the band about the arc `x₀ = 1 - (x₁ - c)²` on the
  graph of `ζ`.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.SurfaceDiagram _root_.Skein.SurfaceDiagram.Parabolas

noncomputable section

namespace MixedLemmas.Skein.CrossedArcs

/-! ### Coordinates at the crossing -/

/-- The coordinates `x₀ + x₁² - 1` and `x₀ + (x₁ - 1)² - 1` of the open half-plane. -/
def arcCoords : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)) :=
  halfPlaneChart (crossMap.toOpenPartialHomeomorphOfImageEq _ isOpen_setOf_zero_lt_apply_zero _ rfl)
    fun _ hx => hx

/-- The same coordinates in the other order. -/
def orientedCoords : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)) :=
  arcCoords.transHomeomorph (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv.toHomeomorph

/-- The coordinates are smooth. -/
theorem isSmoothChart_arcCoords : IsSmoothChart (𝓡 2) arcCoords :=
  isSmoothChart_halfPlaneChart _ _ contDiff_crossMap.contDiffOn contDiff_crossMap_symm.contDiffOn

/-- The coordinates in the other order are smooth. -/
theorem isSmoothChart_orientedCoords : IsSmoothChart (𝓡 2) orientedCoords :=
  isSmoothChart_arcCoords.transLinear _

/-- The arcs are the zero sets of the two coordinates. -/
theorem mem_arc_iff (q : EuclideanHalfSpace 2) :
    (q ∈ arc 0 ↔ arcCoords q 0 = 0) ∧ (q ∈ arc 1 ↔ arcCoords q 1 = 0) := by
  constructor
  · show q.1 0 = 1 - (q.1 1 - 0) ^ 2 ↔ q.1 0 + q.1 1 ^ 2 - 1 = 0
    constructor <;> intro h <;> linarith
  · show q.1 0 = 1 - (q.1 1 - 1) ^ 2 ↔ q.1 0 + (q.1 1 - 1) ^ 2 - 1 = 0
    constructor <;> intro h <;> linarith

/-- The coordinates are defined at the crossing. -/
theorem c₀_mem_source : c₀ ∈ arcCoords.source :=
  show (0 : ℝ) < 3 / 4 by norm_num

/-- The crossing is the origin. -/
theorem arcCoords_c₀ : arcCoords c₀ = 0 := by
  ext k
  fin_cases k
  exacts [(mem_arc_iff c₀).1.1 c₀_mem_arc_zero, (mem_arc_iff c₀).2.1 c₀_mem_arc_one]

/-- The crossing is the origin also for the other order. -/
theorem orientedCoords_c₀ : orientedCoords c₀ = 0 := by
  ext k
  fin_cases k
  exacts [(mem_arc_iff c₀).2.1 c₀_mem_arc_one, (mem_arc_iff c₀).1.1 c₀_mem_arc_zero]

/-- The coordinates in the other order preserve the orientation at the crossing. -/
theorem preservesAt_orientedCoords :
    _root_.Skein.halfPlaneOrientation.PreservesAt (Manifold.Orientation.euclidean 2) orientedCoords
      c₀ := by
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun k => EuclideanSpace.proj k
  have hp : ∀ k, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x k) (p k) c₀.1 := fun k =>
    (p k).hasFDerivAt
  have e1 : (c₀.1 1 : ℝ) = 1 / 2 := rfl
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 0 + (x 1 - 1) ^ 2 - 1)
      (p 0 - p 1) c₀.1 :=
    (((hp 0).add (((hp 1).sub_const 1).pow 2)).sub_const 1).congr_fderiv (by
      rw [e1, show 2 • ((1 : ℝ) / 2 - 1) ^ (2 - 1) = -1 by norm_num, neg_one_smul, sub_eq_add_neg])
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 0 + x 1 ^ 2 - 1) (p 0 + p 1) c₀.1 :=
    (((hp 0).add ((hp 1).pow 2)).sub_const 1).congr_fderiv (by
      rw [e1]
      norm_num)
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) =>
      (!₂[x 0 + (x 1 - 1) ^ 2 - 1, x 0 + x 1 ^ 2 - 1] : EuclideanSpace ℝ (Fin 2)))
      (HalfPlaneBand.planeMap (p 0 - p 1) (p 0 + p 1)) c₀.1 := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    exacts [h0.hasFDerivWithinAt, h1.hasFDerivWithinAt]
  have h2 : HasMFDerivAt (𝓡∂ 2) (𝓡 2) ((fun x : EuclideanSpace ℝ (Fin 2) =>
      (!₂[x 0 + (x 1 - 1) ^ 2 - 1, x 0 + x 1 ^ 2 - 1] : EuclideanSpace ℝ (Fin 2))) ∘
        Surface.HalfPlanes.incl 2) c₀ _ :=
    HasMFDerivAt.comp c₀ h.hasMFDerivAt (Surface.HalfPlanes.hasMFDerivAt_incl 2 c₀)
  have h3 : (fun x : EuclideanSpace ℝ (Fin 2) =>
      (!₂[x 0 + (x 1 - 1) ^ 2 - 1, x 0 + x 1 ^ 2 - 1] : EuclideanSpace ℝ (Fin 2))) ∘
        Surface.HalfPlanes.incl 2 = orientedCoords := by
    funext q
    ext k
    fin_cases k <;> rfl
  rw [h3] at h2
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (h2.mfderiv.trans (ContinuousLinearMap.comp_id _)) ?_
  rw [HalfPlaneMoebius.det_planeMap]
  simp [p]

/-- **The first arc is the upper one.**  No oriented coordinates with the marked corners of the
diagram as first and third quadrant have the second arc as first and the first arc as second
axis. -/
theorem not_swapped {e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2))}
    (he : IsSmoothChart (𝓡 2) e) (hx : c₀ ∈ e.source) (h0 : e c₀ = 0)
    (ho : _root_.Skein.halfPlaneOrientation.PreservesAt (Manifold.Orientation.euclidean 2) e c₀)
    (hm : twoArcs.mark c₀ =
      ((fun q => 0 < e q 0 * e q 1 : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 c₀) Prop))
    (h1 : ∀ᶠ q in 𝓝 c₀, q ∈ arc 1 → e q 1 = 0) : ¬ ∀ᶠ q in 𝓝 c₀, q ∈ arc 0 → e q 0 = 0 := by
  intro h2
  refine not_exchange_axes isSmoothChart_orientedCoords he c₀_mem_source hx orientedCoords_c₀ h0
    preservesAt_orientedCoords ho (h1.mono fun q h hq => h ((mem_arc_iff q).2.2 hq))
    (h2.mono fun q h hq => h ((mem_arc_iff q).1.2 hq)) ?_
  filter_upwards [Filter.Germ.coe_eq.1 (twoArcs_mark_c₀.symm.trans hm)] with q hq h
  exact hq.mp ((mul_comm _ _).trans_gt h)

/-! ### The bands -/

/-- The point with the parameters `p` of the flat band of the half-plane about the arc of parabola
`x₀ = 1 - (x₁ - c)²`. -/
def arcPoint (c : ℝ) (p : ℝ × ℝ) : EuclideanHalfSpace 2 :=
  HalfPlaneBand.pt (Loop.loopX p) (c + (1 - 2 * p.1) * (1 + p.2 / 8))

/-- The band about the arc of parabola `x₀ = 1 - (x₁ - c)²` on the graph of the function `ζ`. -/
def arcBand (c : ℝ) (ζ : EuclideanHalfSpace 2 → ℝ) (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (arcPoint c p, ζ (arcPoint c p))

/-- The band is flat. -/
theorem isFlatBand_arcBand (c : ℝ) (ζ : EuclideanHalfSpace 2 → ℝ) :
    IsFlatBand (𝓡∂ 2) (arcBand c ζ) := by
  intro p hp
  have hY : HasFDerivAt (fun p : ℝ × ℝ => c + (1 - 2 * p.1) * (1 + p.2 / 8))
      ((-2 * (1 + p.2 / 8)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 - 2 * p.1) / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := HalfPlaneBand.hasFDerivAt_mul_fst_snd (a := fun t => 1 - 2 * t)
      (b := fun s => 1 + s / 8) (p := p) (((hasDerivAt_id p.1).const_mul 2).const_sub 1)
      (((hasDerivAt_id p.2).div_const 8).const_add 1)
    refine (h.const_add c).congr_fderiv ?_
    ext
    · simp
    · simp
      ring
  refine HalfPlaneBand.injective_mfderivWithin_pt hp (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
    (Loop.hasFDerivAt_loopX p).hasFDerivWithinAt hY.hasFDerivWithinAt
    (fun _ hq => Loop.loopX_nonneg hq) fun v h1 h2 => ?_
  obtain ⟨t, s⟩ := p
  obtain ⟨x, y⟩ := v
  have hs : -1 ≤ s := hp.2.1
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul] at h1 h2
  set u := 1 - 2 * t with hu
  have hr : (1 + s / 8) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have e1 : (1 + s / 8) ^ 2 * x = 0 := by
    linear_combination (u / 4) * h1 - ((1 - u ^ 2) * (1 + s / 8) / 2) * h2
  have e2 : (1 + s / 8) ^ 2 * y = 0 := by
    linear_combination 4 * (1 + s / 8) * h1 + 8 * u * (1 + s / 8) ^ 2 * h2
  exact Prod.ext ((mul_eq_zero.1 e1).resolve_left hr) ((mul_eq_zero.1 e2).resolve_left hr)

/-- The centre line of the band runs along the arc. -/
theorem image_arcPoint (c : ℝ) : (fun t => arcPoint c (t, 0)) '' Icc 0 1 = arc c := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    show (arcPoint c (t, 0)).1 0 = 1 - ((arcPoint c (t, 0)).1 1 - c) ^ 2
    rw [arcPoint, HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one,
      max_eq_left (Loop.loopX_nonneg (Loop.mk_zero_mem_bandRect ht)), Loop.loopX]
    ring
  · intro hx
    have hx' : x.1 0 = 1 - (x.1 1 - c) ^ 2 := hx
    have h2 : 0 ≤ x.1 0 := x.2
    have h3 : |x.1 1 - c| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      linarith
    rw [abs_le] at h3
    have ht : (1 - (x.1 1 - c)) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨_, ht, halfPlane_ext ?_ ?_⟩
    · show (arcPoint c (_, 0)).1 0 = _
      rw [arcPoint, HalfPlaneBand.pt_val_zero,
        max_eq_left (Loop.loopX_nonneg (Loop.mk_zero_mem_bandRect ht)), Loop.loopX, hx']
      ring
    · show (arcPoint c (_, 0)).1 1 = _
      rw [arcPoint, HalfPlaneBand.pt_val_one]
      ring

/-- The centre line of one band. -/
theorem exists_arcBand_eq_iff {c : ℝ} {ζ : EuclideanHalfSpace 2 → ℝ}
    {x : EuclideanHalfSpace 2 × ℝ} :
    (∃ s, 0 ≤ s ∧ s ≤ 1 ∧ arcBand c ζ (s, 0) = x) ↔ x.1 ∈ arc c ∧ x.2 = ζ x.1 := by
  rw [← image_arcPoint]
  constructor
  · rintro ⟨s, h0, h1, rfl⟩
    exact ⟨⟨s, ⟨h0, h1⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨s, h, hs⟩, h2⟩
    refine ⟨s, h.1, h.2, Prod.ext hs ?_⟩
    rw [h2, ← hs]
    rfl

/-- The centre lines of the bands about the two arcs. -/
theorem mem_relCoreSet_iff {ζ ξ : EuclideanHalfSpace 2 → ℝ} {x : EuclideanHalfSpace 2 × ℝ} :
    x ∈ relCoreSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      ![arcBand 0 ζ, arcBand 1 ξ] ↔ x.1 ∈ arc 0 ∧ x.2 = ζ x.1 ∨ x.1 ∈ arc 1 ∧ x.2 = ξ x.1 := by
  constructor
  · rintro (⟨i, -⟩ | ⟨j, h⟩)
    · exact i.elim0
    · fin_cases j
      exacts [Or.inl (exists_arcBand_eq_iff.1 h), Or.inr (exists_arcBand_eq_iff.1 h)]
  · rintro (h | h)
    exacts [Or.inr ⟨0, exists_arcBand_eq_iff.2 h⟩, Or.inr ⟨1, exists_arcBand_eq_iff.2 h⟩]

/-- The projection of the centre lines is the union of the two arcs. -/
theorem image_fst_relCoreSet (ζ ξ : EuclideanHalfSpace 2 → ℝ) :
    Prod.fst '' relCoreSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      ![arcBand 0 ζ, arcBand 1 ξ] = arc 0 ∪ arc 1 := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_relCoreSet_iff.1 hx).imp And.left And.left
  · rintro (h | h)
    exacts [⟨(q, ζ q), mem_relCoreSet_iff.2 (Or.inl ⟨h, rfl⟩), rfl⟩,
      ⟨(q, ξ q), mem_relCoreSet_iff.2 (Or.inr ⟨h, rfl⟩), rfl⟩]

variable {ζ ξ : EuclideanHalfSpace 2 → ℝ}

/-- Two points of the centre lines over one another lie over the crossing, on different bands. -/
theorem eq_of_mem_relCoreSet {x y : EuclideanHalfSpace 2 × ℝ}
    (hx : x ∈ relCoreSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      ![arcBand 0 ζ, arcBand 1 ξ])
    (hy : y ∈ relCoreSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      ![arcBand 0 ζ, arcBand 1 ξ]) (hxy : x.1 = y.1) (h : y.2 < x.2) :
    x = (c₀, ζ c₀) ∧ y = (c₀, ξ c₀) ∨ x = (c₀, ξ c₀) ∧ y = (c₀, ζ c₀) := by
  obtain ⟨q, s⟩ := x
  obtain ⟨q', s'⟩ := y
  obtain rfl : q = q' := hxy
  have hx' := mem_relCoreSet_iff.1 hx
  have hy' := mem_relCoreSet_iff.1 hy
  dsimp only at hx' hy' h
  rcases hx' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hy' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
  · exact absurd h (lt_irrefl _)
  · obtain rfl := eq_c₀_of_mem_arc h1 h2
    exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl := eq_c₀_of_mem_arc h2 h1
    exact Or.inr ⟨rfl, rfl⟩
  · exact absurd h (lt_irrefl _)

/-- Near their points over the crossing the centre lines run over one arc each. -/
theorem eventually_mem_arc (hζ : Continuous ζ) (hξ : Continuous ξ) (hne : ζ c₀ ≠ ξ c₀) :
    (∀ᶠ z in 𝓝[relCoreSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      ![arcBand 0 ζ, arcBand 1 ξ]] (c₀, ζ c₀), z.1 ∈ arc 0) ∧
    ∀ᶠ z in 𝓝[relCoreSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      ![arcBand 0 ζ, arcBand 1 ξ]] (c₀, ξ c₀), z.1 ∈ arc 1 := by
  constructor
  · have h : ∀ᶠ z : EuclideanHalfSpace 2 × ℝ in 𝓝 (c₀, ζ c₀), z.2 ≠ ξ z.1 :=
      (isOpen_ne_fun continuous_snd (hξ.comp continuous_fst)).mem_nhds hne
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with z hz h
    exact ((mem_relCoreSet_iff.1 hz).resolve_right fun h' => h h'.2).1
  · have h : ∀ᶠ z : EuclideanHalfSpace 2 × ℝ in 𝓝 (c₀, ξ c₀), z.2 ≠ ζ z.1 :=
      (isOpen_ne_fun continuous_snd (hζ.comp continuous_fst)).mem_nhds hne.symm
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with z hz h
    exact ((mem_relCoreSet_iff.1 hz).resolve_left fun h' => h h'.2).1

/-- A property of the points below the centre line of one of the bands near the crossing holds at
all points of its arc there. -/
theorem eventually_of_mem_arc {c : ℝ} {ν : EuclideanHalfSpace 2 → ℝ} (hν : Continuous ν)
    (hK : ∀ q ∈ arc c, (q, ν q) ∈ relCoreSet
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) ![arcBand 0 ζ, arcBand 1 ξ])
    {P : EuclideanHalfSpace 2 → Prop} (h : ∀ᶠ z in 𝓝[relCoreSet
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) ![arcBand 0 ζ, arcBand 1 ξ]]
        (c₀, ν c₀), P z.1) : ∀ᶠ q in 𝓝 c₀, q ∈ arc c → P q := by
  have h1 : Filter.Tendsto (fun q => (q, ν q)) (𝓝[arc c] c₀) (𝓝[relCoreSet
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) ![arcBand 0 ζ, arcBand 1 ξ]]
        (c₀, ν c₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk hν).tendsto c₀).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall hK⟩
  exact eventually_nhdsWithin_iff.1 (h1.eventually h)

end MixedLemmas.Skein.CrossedArcs
