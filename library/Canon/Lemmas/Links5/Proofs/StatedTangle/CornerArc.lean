/-
Corner arcs given by framed curves and by bands.
-/
import Canon.Lemmas.Checks.CornerArcHomotopy
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc.HalfCircle
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc.Trivial
import Canon.Lemmas.QuantumTrace.BadArc.CornerDepth
import Canon.Published5.StatedCornerArc

/-!
# Corner arcs given by framed curves and by bands

A corner arc of a marked surface is an arc around a marked point of the boundary that cannot be
pushed into the boundary. Stated tangles given by framed curves and by bands have the same corner
arcs, with all states. So they have the same bad arcs, the corner arcs with the states `-` and `+`.

## Main results

* `Links5.isStatedCornerArc_iff`: the corner arcs agree.
* `Links5.image_badArcs`: the bad arcs agree, as elements of the stated skein algebras.
-/

noncomputable section

open Set Function Filter Skein
open Canon.Skein (IsCornerChart TangleClass framedPointInSurface halfPlanePoint cornerModel)
open scoped Manifold ContDiff Topology

namespace Links5

/-- A corner arc of a chart has the class of the vertical ribbon over the standard curve. -/
theorem class_arcTangle_arch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
    {ψ : EuclideanHalfSpace 2 → F} {L : Type*}
    (h : IsTangleParam I (I.boundary F) (fun i : Fin 0 => i.elim0) fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => t)
        (1 / 4))
    {f : ℝ → ℝ} (hf : IsHeightChange f) {T : StatedTangle I (I.boundary F) L} {μ ν : L}
    (hT : T.1.1 = Prod.map ψ f '' cornerArc)
    (hT' : T.1.2 = addEnds (fun _ => ∅) (Prod.map ψ f '' cornerStart)
      (Prod.map ψ f '' cornerEnd) μ ν) :
    (Quot.mk _ (arcTangle h μ ν) : StatedTangle.Class I (I.boundary F) L) = Quot.mk _ T := by
  have e : ∀ A : Set (EuclideanHalfSpace 2 × ℝ),
      Prod.map (id : F → F) f '' (Prod.map ψ (id : ℝ → ℝ) '' A) = Prod.map ψ f '' A := fun A =>
    image_image _ _ _
  refine Quot.sound (StatedTangle.isotopicB_of_heightChange hf.1 hf.2
    (Prod.ext ?_ (funext fun l => ?_)))
  · rw [hT, arcTangle_arch_bands, e]
  · show T.1.2 l = Prod.map (id : F → F) f '' (arcTangle h μ ν).1.2 l
    rw [hT', arcTangle_arch_ends, image_addEnds, e, e]
    simp only [image_empty]

variable {S : Canon.MarkedSurface} {i j : ℤˣ}

/-- **A corner arc of the punctured surface** has the class of the rising half circle at a marked
boundary point, which is not trivial. -/
theorem exists_cornerArc_of_isCornerArc {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    (hT : T.IsCornerArc (puncturedOrientation S) i j) :
    ∃ (p : S.carrier) (φ : EuclideanHalfSpace 2 → S.carrier) (hφ : IsCornerChart S p φ),
      (∀ k, ¬(hφ.cornerArc i j).toTangle.IsTrivialArc k) ∧
        tangleClassEquiv (puncturedOrientation S) (Quot.mk _ T) =
          TangleClass.mk (hφ.cornerArc i j) := by
  obtain ⟨ψ, f, hψ, hf, hT, hT'⟩ := hT
  obtain ⟨p, φ, c, hφ, hc, hc3, hsub, ⟨a, ha, h₁⟩, b, hb, h₂⟩ :=
    exists_isCornerChart_of_isOrientedCorner hψ
  refine ⟨p, φ, hφ, fun k hk => ?_, ?_⟩
  · obtain ⟨φ', hφ', hpt, himg⟩ := exists_isCornerChart_halfCircle hφ
    refine not_isTrivialArc_of_isOrientedCorner hψ (fun s hs => ?_) hφ'
      (halfPlanePt_zero_ne_zero hc.ne')
      (halfPlanePt_zero_ne_zero (b := 2 * b) (mul_ne_zero two_ne_zero hb.1.ne')) ?_
      ((image_range_arcPath rfl rfl (hφ.image_support_cornerArc i j)).trans himg.symm)
      (isTrivialArc_range_arcPath (hφ.isCornerArc i j) hk)
    · rcases hs.lt_or_gt with h | h
      · exact mem_connectedComponentIn_ray hψ hφ isPreconnected_Iio self_notMem_Iio h
          (neg_lt_zero.2 hc) h₁
      · exact mem_connectedComponentIn_ray hψ hφ isPreconnected_Ioi self_notMem_Ioi h hc h₂
    · rw [hpt, h₂, mul_div_cancel_left₀ _ two_ne_zero]
  obtain ⟨T', hv, hx, e⟩ := CornerDepth.exists_isVerticalArc_class_eq hψ.1 hψ.2.1 hψ.2.2.1
    hψ.2.2.2.1 hc hc3 hψ.isTangleParam_arch i j
  rw [← class_arcTangle_arch hψ.isTangleParam_arch hf hT hT', e]
  refine tangleClassEquiv_eq_cornerArc hφ hv (fun q hq => ?_) ha hb h₁ h₂ zero_lt_one
  obtain ⟨x, hx0, hxc, hqx⟩ := hx q hq
  rw [hqx]
  exact hsub x hx0 hxc

/-- A corner arc of a marked surface has the class of the rising half circle of its chart. -/
theorem mk_eq_mk_cornerArc {p : S.carrier} {φ : EuclideanHalfSpace 2 → S.carrier}
    (hφ : IsCornerChart S p φ) {α : Canon.Skein.StatedTangle S.punctured}
    (h : framedPointInSurface S '' α.support =
      (fun q => ((φ (halfPlanePoint q), q 2), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))) ''
        cornerModel)
    (h' : (fun e : (S.punctured × ℝ) × ℤˣ => (((e.1.1 : S.carrier), e.1.2), e.2)) '' α.statedEnds =
      {((φ (halfPlanePoint !₂[0, -(1 / 2), 0]), 1 / 4), i),
        ((φ (halfPlanePoint !₂[0, 1 / 2, 0]), 3 / 4), j)}) :
    TangleClass.mk α = TangleClass.mk (hφ.cornerArc i j) := by
  refine Quot.sound (Canon.Skein.StatedTangle.isIsotopic_of_support_eq ?_ fun q q' e => ?_)
  · have hi : Injective (framedPointInSurface S) := fun x y e =>
      Canon.Skein.framedPoint_ext (Prod.ext (Subtype.ext (congrArg (fun v => v.1.1) e))
        (congrArg (fun v => v.1.2) e :)) (congrArg Prod.snd e :)
    exact hi.image_injective (h.trans (hφ.image_support_cornerArc i j).symm)
  · obtain ⟨_, ⟨r, rfl⟩, e'⟩ := (h'.trans (hφ.image_statedEnds_cornerArc i j).symm).superset
      (mem_image_of_mem _ ⟨q', rfl⟩)
    obtain rfl : r = q := α.endPoint_proj_inj (Eq.trans (Prod.ext (Subtype.ext
      (congrArg (fun v => v.1.1) e')) (congrArg (fun v => v.1.2) e' :)) e.symm)
    exact (congrArg Prod.snd e').symm

/-- A corner arc of a marked surface is one of the punctured surface. -/
theorem isStatedCornerArc_of_isCornerArc {p : S.carrier} {α : Canon.Skein.StatedTangle S.punctured}
    (h : Canon.Skein.IsCornerArc S p i j α) (hnt : ∀ k, ¬α.toTangle.IsTrivialArc k)
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    (hT : tangleClassEquiv (puncturedOrientation S) (Quot.mk _ T) = TangleClass.mk α) :
    Published5.IsStatedCornerArc (puncturedOrientation S) i j T := by
  obtain ⟨hl, ha⟩ := h.numLoops_eq_zero_and_numArcs_eq_one
  obtain ⟨hp, φ, hc, h0, hm, hsupp, hends⟩ := h
  have hφ : IsCornerChart S p φ := ⟨hp, hc, h0, hm⟩
  let k : Fin α.numArcs := ⟨0, by omega⟩
  obtain ⟨φ', hφ', hpt, himg⟩ := exists_isCornerChart_halfCircle hφ
  obtain ⟨χ, hχ, c₁, c₂, c₃, c₄⟩ := exists_puncturedChart hφ'
  have hrange : range (arcPath α.toTangle k) = χ '' cornerCurve := by
    refine Subtype.val_injective.image_injective
      ((image_range_arcPath hl ha hsupp).trans (himg.symm.trans ?_))
    rw [← image_comp]
    exact image_congr fun x hx => (hχ x (PuncturedBoundary.ne_zero_of_mem_cornerCurve hx)).symm
  have hO : IsOrientedCorner (puncturedOrientation S) χ :=
    Checks.isOrientedCorner_of_not_homotopic c₁ c₂ c₃ c₄ (α.isTangleBand.end_boundary k false)
      (α.isTangleBand.end_boundary k true) (arcPath α.toTangle k) hrange
      fun h => hnt k ((isTrivialArc_iff hl ha).2 h)
  refine ⟨arcTangle hO.isTangleParam_arch i j, ⟨χ, id, hO, ?_, arcTangle_arch_bands _ _ _,
    arcTangle_arch_ends _ _ _⟩, (tangleClassEquiv (puncturedOrientation S)).injective ?_⟩
  · exact ⟨contDiff_id, fun x => by simp⟩
  rw [hT, mk_eq_mk_cornerArc hφ hsupp hends]
  refine tangleClassEquiv_eq_cornerArc hφ (isVerticalArc_arcTangle_verticalBand (by norm_num)
    hO.isTangleParam_arch hO.injOn_arch i j) (fun q hq => ?_) (a := -1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) ?_ ?_ zero_lt_one
  · rw [arcTangle_arch_bands] at hq
    obtain ⟨⟨x, z⟩, ⟨hx, -⟩, rfl⟩ := hq
    obtain ⟨y, hy, e⟩ := himg.subset (mem_image_of_mem φ' hx)
    have hy' : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 / 4 := hy
    refine ⟨y, ⟨?_, fun k => ?_⟩, (hχ x (PuncturedBoundary.ne_zero_of_mem_cornerCurve hx)).trans
      e.symm⟩
    · rintro rfl
      norm_num [show (0 : EuclideanHalfSpace 2).1 = (0 : EuclideanSpace ℝ (Fin 2)) from rfl] at hy'
    · refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
      fin_cases k
      · show y.1 0 ^ 2 < 3 ^ 2
        nlinarith
      · show y.1 1 ^ 2 < 3 ^ 2
        nlinarith
  · exact (congrArg (fun x => (χ x : S.carrier)) arch_zero_eq_halfPlanePt).trans
      ((hχ _ (halfPlanePt_zero_ne_zero (by norm_num))).trans (hpt _))
  · exact (congrArg (fun x => (χ x : S.carrier)) arch_one_eq_halfPlanePt).trans
      ((hχ _ (halfPlanePt_zero_ne_zero (by norm_num))).trans (hpt _))

/-- **The corner arcs agree.**  A stated tangle given by bands is a corner arc with the states `i`
and `j` if and only if its isotopy class is that of a non-trivial corner arc given by a framed curve
with these states. -/
theorem isStatedCornerArc_iff {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} :
    Published5.IsStatedCornerArc (puncturedOrientation S) i j T ↔
      ∃ (p : S.carrier) (α : Canon.Skein.StatedTangle S.punctured),
        Canon.Skein.IsCornerArc S p i j α ∧ (∀ k, ¬α.toTangle.IsTrivialArc k) ∧
          tangleClassEquiv (puncturedOrientation S) (Quot.mk _ T) = TangleClass.mk α := by
  constructor
  · rintro ⟨T₀, h, e⟩
    obtain ⟨p, φ, hφ, hnt, hT⟩ := exists_cornerArc_of_isCornerArc h
    exact ⟨p, _, hφ.isCornerArc i j, hnt, e ▸ hT⟩
  · rintro ⟨p, α, h, hnt, hT⟩
    exact isStatedCornerArc_of_isCornerArc h hnt hT

/-- **The bad arcs agree**, as elements of the stated skein algebras. -/
theorem image_badArcs {R : Type*} [CommRing R] {r : Rˣ}
    (h : HasSameRelations (puncturedOrientation S) r) :
    statedSkeinEquiv h '' Skein.StatedSkein.badArcs (puncturedOrientation S) R r =
      {x | ∃ α, Canon.Skein.IsBadArc S α ∧
        x = Canon.Skein.StatedSkeinAlgebra.mk S.puncturedOrientation r α} := by
  ext x
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    obtain ⟨p, α, hα, hnt, e⟩ := isStatedCornerArc_iff.1 hT
    obtain ⟨T', hT'⟩ := exists_thickens α
    have he := (tangleClassEquiv (puncturedOrientation S)).injective
      (e.trans (tangleClassEquiv_mk _ hT').symm)
    have hm : StatedSkein.mk (puncturedOrientation S) R r T =
        StatedSkein.mk (puncturedOrientation S) R r T' := by
      unfold StatedSkein.mk
      rw [he]
    exact ⟨α, ⟨⟨p, hα⟩, hnt⟩, (congrArg (statedSkeinEquiv h) hm).trans (statedSkeinEquiv_mk h hT')⟩
  · rintro ⟨α, ⟨⟨p, hα⟩, hnt⟩, rfl⟩
    obtain ⟨T, hT⟩ := exists_thickens α
    exact ⟨_, ⟨T, isStatedCornerArc_iff.2 ⟨p, α, hα, hnt, tangleClassEquiv_mk _ hT⟩, rfl⟩,
      statedSkeinEquiv_mk h hT⟩

end Links5
