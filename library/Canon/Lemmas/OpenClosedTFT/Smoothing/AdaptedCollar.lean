/-
Collars of compact oriented surfaces adapted to half plane charts and circle collars.
-/
import Canon.Lemmas.OpenClosedTFT.Smoothing.CollarExtend
import Canon.Lemmas.OpenClosedTFT.Smoothing.Lift
import Canon.Lemmas.OpenClosedTFT.Boundary.Edge
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Bordism.Basic

/-!
# Adapted collars

A compact oriented surface with boundary carries finitely many orientation-preserving half plane
charts, inward coordinate first, and finitely many orientation-preserving circle collars, all
with disjoint images.  An adapted collar is a collar of the boundary over a closed oriented
one-manifold, reversing orientation, with the arcs and the circles in its base over which it
agrees with the charts near the segments `[-1, 1]` and with the circle collars near their
bottoms.  The arcs run by decreasing edge coordinate and so positively; the circles run
negatively.

## Main results

* `OpenClosedTFT.AdaptedCollar`: the structure.
* `OpenClosedTFT.nonempty_adaptedCollar`: existence.
-/

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace OpenClosedTFT

open BordismB

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι κ : Type*}

/-- A collar of the boundary adapted to half plane charts and circle collars. -/
structure AdaptedCollar (o : Manifold.Orientation (𝓡∂ 2) S) (e : ι → EuclideanHalfSpace 2 → S)
    (d : κ → EuclideanHalfSpace 1 × Circle → S) where
  /-- The one-manifold under the collar. -/
  base : ClosedOrientedManifold 1
  /-- The collar. -/
  collar : EuclideanHalfSpace 1 × base.carrier → S
  isLocalDiffeomorph_collar : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ collar
  injective_collar : Injective collar
  reverses_collar : (halfLine.prod base.orientation).Reverses o collar
  boundary_eq : (𝓡∂ 2).boundary S = collar '' {p | p.1.1 0 = 0}
  /-- The edges of the charts, run by decreasing edge coordinate. -/
  arcs : ArcFamily base ι
  isLocalDiffeomorph_arc : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (arcs.arc i)
  collar_arc : ∀ i t, collar (halfLineMk 0, arcs.arc i t) = e i (edgePoint (-t))
  eventually_collar_arc : ∀ i, ∀ y ∈ planeSegment, ∀ᶠ y' in 𝓝 y,
    collar (halfLineMk (y'.1 0), arcs.arc i (-(y'.1 1))) = e i y'
  /-- The bottoms of the circle collars. -/
  circles : κ → C(Circle, base.carrier)
  isLocalDiffeomorph_circles : ∀ k, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (circles k)
  injective_circles : ∀ k, Injective (circles k)
  reverses_circles : ∀ k, circle.orientation.Reverses base.orientation (circles k)
  eventually_collar_circles : ∀ k z, ∀ᶠ q in
    𝓝 ((halfLineMk 0, z) : EuclideanHalfSpace 1 × Circle), collar (q.1, circles k q.2) = d k q

section Boundary

/-- The boundary of a surface is a curve, with the restricted charts. -/
local instance boundaryCurve' : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
  BoundaryChart.boundaryChartedSpace 2 S

/-- The boundary of a smooth surface is a smooth curve. -/
local instance isManifold_boundaryCurve' : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) :=
  BoundaryChart.isManifold_boundary 2 S

/-- **The velocity of a collar points inwards.** -/
theorem proj_mfderiv_collar_pos {c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c)
    (h0 : ∀ b, c (halfLineMk 0, b) = b) (b : (𝓡∂ 2).boundary S) :
    0 < EuclideanSpace.proj (0 : Fin 2) (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, b)
      ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
        (0 : EuclideanSpace ℝ (Fin 1)))) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set p₀ : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S := (halfLineMk 0, b) with hp₀
  obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 2), D = mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c p₀ := ⟨_, rfl⟩
  rw [← hD]
  have hinj : Injective D := hD ▸ ((hc p₀).bijective_mfderiv hn).1
  refine lt_of_le_of_ne ?_ fun h => ?_
  · -- the first coordinate of the chart at `b` along the collar line is least at time `0`
    have h1 := ((hc p₀).mdifferentiableAt hn).hasMFDerivAt.comp_hasMFDerivWithinAt (0 : ℝ)
      ((hasMFDerivWithinAt_halfLineMk le_rfl).prodMk (hasMFDerivWithinAt_const b (Ici (0 : ℝ)) 0))
    have h2 := h1.2
    simp only [mfld_simps] at h2
    set f : ℝ → ℝ := fun s => EuclideanSpace.proj (0 : Fin 2)
      (extChartAt (𝓡∂ 2) (c p₀) (c (halfLineMk s, b))) with hf
    have h3 : HasDerivWithinAt f (EuclideanSpace.proj (0 : Fin 2)
        (D ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin 1))))) (Ici 0) 0 := by
      refine ((((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        ).hasFDerivAt.comp_hasFDerivWithinAt (0 : ℝ) h2).hasDerivWithinAt).congr_deriv ?_
      rw [hD]
      show EuclideanSpace.proj (0 : Fin 2) (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c p₀
        (((1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)),
          (0 : EuclideanSpace ℝ (Fin 1)))) = _
      rw [one_smul]
      rfl
    have hf0 : f 0 = 0 := by
      show EuclideanSpace.proj (0 : Fin 2) (extChartAt (𝓡∂ 2) (c p₀) (c p₀)) = 0
      have e1 : c p₀ = b.1 := h0 b
      rw [e1]
      exact BoundaryChartChange.extChartAt_apply_zero_of_mem_boundary (mem_chart_source _ _) b.2
    have h4 := hasDerivWithinAt_iff_tendsto_slope.1 h3
    rw [Ici_sdiff_left] at h4
    refine ge_of_tendsto h4 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, hf0, sub_zero, sub_zero]
    exact div_nonneg ((chartAt (EuclideanHalfSpace 2) (c p₀) (c (halfLineMk s, b))).2) (le_of_lt hs)
  · set v := D ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
      (0 : EuclideanSpace ℝ (Fin 1)))
    set w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (v 1) with hw
    have hv : v = BoundaryStatement.insertZero 2 w := by
      ext k
      fin_cases k
      · exact h.symm.trans (by simp [BoundaryStatement.insertZero])
      · simp [BoundaryStatement.insertZero, hw]
    have hcol : D ((0 : EuclideanSpace ℝ (Fin 1)), w) = BoundaryStatement.insertZero 2 w := by
      have e1 : c ∘ (fun b' : (𝓡∂ 2).boundary S => (halfLineMk 0, b')) = Subtype.val := funext h0
      have e2 := mfderiv_comp b ((hc p₀).mdifferentiableAt hn)
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
          MDifferentiableAt (𝓡 1) ((𝓡∂ 1).prod (𝓡 1))
            (fun b' : (𝓡∂ 2).boundary S => (halfLineMk 0, b')) b)
      rw [e1] at e2
      erw [mfderiv_prod_right] at e2
      have e3 := BoundaryChart.mfderiv_subtypeVal (n := 2) _
        (BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S) b w
      rw [hD]
      exact (DFunLike.congr_fun e2 w).symm.trans e3
    have := hinj ((hcol.trans hv.symm) :
      D ((0 : EuclideanSpace ℝ (Fin 1)), w) = D (EuclideanSpace.single 0 1, 0))
    simpa using congrArg (fun q => q.1 0) this

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A map into the base of a collar is a local diffeomorphism when, seen on the bottom of the
collar, it is smooth with injective differential. -/
theorem isLocalDiffeomorph_of_collar {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N] [Nonempty N]
    {c : EuclideanHalfSpace 1 × N → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hci : Injective c)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H' P] [IsManifold J ∞ P] [BoundarylessManifold J P]
    (hdim : Module.finrank ℝ E' = 1) {f : P → N} {g : P → S} (hg : ContMDiff J (𝓡∂ 2) ∞ g)
    (hgi : ∀ x, Injective (mfderiv J (𝓡∂ 2) g x)) (hfg : ∀ x, c (halfLineMk 0, f x) = g x) :
    IsLocalDiffeomorph J (𝓡 1) ∞ f := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hsm : ContMDiff J (𝓡 1) ∞ f := fun x => by
    have h := (isLocalDiffeomorphAt_invFun_apply hc hci (halfLineMk 0, f x)).contMDiffAt
    rw [hfg] at h
    refine (contMDiffAt_snd.comp x (h.comp x hg.contMDiffAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun x' => ?_)
    show f x' = (invFun c (g x')).2
    rw [← hfg, leftInverse_invFun hci]
  intro x
  have hpd : MDifferentiableAt J ((𝓡∂ 1).prod (𝓡 1)) (fun x' => (halfLineMk 0, f x')) x :=
    mdifferentiableAt_const.prodMk (hsm.mdifferentiableAt hn)
  have hfi : Injective (mfderiv J (𝓡 1) f x) := fun v v' hv => by
    refine hgi x ?_
    rw [show g = c ∘ fun x' => (halfLineMk 0, f x') from funext fun x' => (hfg x').symm,
      mfderiv_comp x ((hc _).mdifferentiableAt hn) hpd,
      mfderiv_prodMk mdifferentiableAt_const (hsm.mdifferentiableAt hn)]
    exact congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, f x))
      (Prod.ext (by rw [mfderiv_const]; rfl) hv)
  refine isLocalDiffeomorphAt_of_bijective_mfderiv hn BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => hsm y) ⟨hfi, ?_⟩
  let L : E' →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv J (𝓡 1) f x
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by rw [hdim, finrank_euclideanSpace_fin])).1 hfi

end Boundary

/-- The edge point of a real number. -/
theorem planePoint_ofReal (u : ℝ) : planePoint (u : ℂ) = edgePoint u := by
  refine Subtype.ext ?_
  ext k
  fin_cases k <;> simp [planePoint, edgePoint]

/-- The complex coordinate of an edge point. -/
theorem planeCoord_edgePoint (u : ℝ) : planeCoord (edgePoint u) = (u : ℂ) := by
  rw [← planePoint_ofReal, planeCoord_planePoint (by simp [upperPlane])]

variable [T2Space S] [CompactSpace S] [Finite ι] [Finite κ]

/-- **Adapted collars exist.** -/
theorem nonempty_adaptedCollar (o : Manifold.Orientation (𝓡∂ 2) S)
    {e : ι → EuclideanHalfSpace 2 → S} (he : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (e i))
    (hei : ∀ i, Injective (e i)) (heo : ∀ i, planeOrientation.Preserves o (e i))
    (hee : Pairwise (Disjoint on fun i => range (e i)))
    {d : κ → EuclideanHalfSpace 1 × Circle → S}
    (hd : ∀ k, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (d k))
    (hdi : ∀ k, Injective (d k))
    (hdo : ∀ k, (halfLine.prod circle.orientation).Preserves o (d k))
    (hdd : Pairwise (Disjoint on fun k => range (d k)))
    (hed : ∀ i k, Disjoint (range (e i)) (range (d k))) :
    Nonempty (AdaptedCollar o e d) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := BoundaryChart.isManifold_boundary 2 S
  have : CompactSpace ((𝓡∂ 2).boundary S) := compactSpace_boundary
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨c, hc, hci, h0, hce, hcd⟩ := exists_collar_extending e he hei hee d hd hdi hdd hed
  obtain ⟨oM, hoM⟩ := exists_orientation_boundary_reverses o
  have hrev : (halfLine.prod oM).Reverses o c := hoM c hc h0 (proj_mfderiv_collar_pos hc h0)
  let L : ClosedOrientedManifold 1 := ⟨(𝓡∂ 2).boundary S, oM⟩
  have hz : (halfLineMk 0 : EuclideanHalfSpace 1) = ⟨0, le_rfl⟩ := halfLine_ext (by
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    rfl)
  have hbd : (𝓡∂ 2).boundary S = c '' {p | p.1.1 0 = 0} := by
    ext x
    constructor
    · exact fun hx => ⟨(halfLineMk 0, ⟨x, hx⟩), halfLineCoord_mk_of_nonneg le_rfl, h0 _⟩
    · rintro ⟨p, hp, rfl⟩
      have hp1 : p.1 = halfLineMk 0 :=
        halfLine_ext ((show halfLineCoord p.1 = 0 from hp).trans
          (halfLineCoord_mk_of_nonneg le_rfl).symm)
      rw [show p = (halfLineMk 0, p.2) from Prod.ext hp1 rfl, h0]
      exact p.2.2
  have hmem : ∀ i u, e i (edgePoint u) ∈ (𝓡∂ 2).boundary S := fun i u => by
    rw [← mem_preimage, IsLocalDiffeomorph.preimage_boundary (by simp) (he i)]
    exact isBoundaryPoint_edgePoint u
  -- the edges
  let a : ι → ℝ → L.carrier := fun i u => (⟨e i (edgePoint u), hmem i u⟩ : (𝓡∂ 2).boundary S)
  have ha : ∀ i u, c (⟨0, le_rfl⟩, a i u) = e i (edgePoint u) := fun i u => hz ▸ h0 _
  let F : ArcFamily L ι :=
    { arc := fun i t => a i (-t)
      positive := fun i =>
        isPositiveArc_edge (N := L) hc hci hrev (he i) (hei i) (heo i) (ha i)
      disjoint := fun i j s _ t _ h => by
        by_contra hne
        exact Set.disjoint_left.1 (hee hne) (mem_range_self _)
          ⟨edgePoint (-t), (congrArg Subtype.val h).symm⟩ }
  have harc : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (F.arc i) := fun i => by
    have : Nonempty ((𝓡∂ 2).boundary S) := ⟨⟨_, hmem i 0⟩⟩
    have hedge : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => edgePoint (-t)) :=
      contMDiff_edgePoint.comp (contDiff_neg.contMDiff)
    refine isLocalDiffeomorph_of_collar hc hci (Module.finrank_self ℝ)
      ((he i).contMDiff.comp hedge) (fun t => ?_) fun t => h0 _
    rw [mfderiv_comp t ((he i _).mdifferentiableAt hn) (hedge.mdifferentiableAt hn)]
    refine ((he i _).bijective_mfderiv hn).1.comp ?_
    rw [show (fun t : ℝ => edgePoint (-t)) = edgePoint ∘ Neg.neg from rfl,
      mfderiv_comp t (contMDiff_edgePoint.mdifferentiableAt hn)
        (differentiable_neg.differentiableAt.mdifferentiableAt)]
    intro (v : ℝ) (w : ℝ) hvw
    have hm : ∀ r : ℝ, (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) edgePoint (-t) r : EuclideanSpace ℝ (Fin 2)) =
        r • EuclideanSpace.single 1 1 := fun r => by
      conv_lhs => rw [show r = r • (1 : ℝ) from (mul_one r).symm]
      exact (map_smul _ r (1 : ℝ)).trans (congrArg (r • ·) (mfderiv_edgePoint (-t)))
    have h1 : ∀ r : ℝ, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Neg.neg : ℝ → ℝ) t r : ℝ) = -r := fun r => by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (Neg.neg : ℝ → ℝ) t r = -r
      rw [show (Neg.neg : ℝ → ℝ) = fun x => -x from rfl]
      simp
    have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1)
      (((hm (-v)).symm.trans ((congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) edgePoint (-t)) (h1 v).symm).trans
        (hvw.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) edgePoint (-t)) (h1 w))))).trans (hm (-w)))
    have key : ∀ r : ℝ, (r • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))) 1 = r := by
      simp
    exact neg_injective ((key (-v)).symm.trans (h2.trans (key (-w))))
  -- the circles
  have hdmem : ∀ k z, d k (halfLineMk 0, z) ∈ (𝓡∂ 2).boundary S := fun k z => by
    rw [← mem_preimage, IsLocalDiffeomorph.preimage_boundary (by simp) (hd k),
      ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨(mem_boundary_euclideanHalfSpace_iff _).2 (halfLineCoord_mk_of_nonneg le_rfl), trivial⟩
  let q : κ → C(Circle, L.carrier) := fun k =>
    ⟨fun z => (⟨d k (halfLineMk 0, z), hdmem k z⟩ : (𝓡∂ 2).boundary S),
      ((hd k).contMDiff.continuous.comp (Continuous.prodMk_right _)).subtype_mk _⟩
  have hqd : ∀ k, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (q k) := fun k => by
    have : Nonempty ((𝓡∂ 2).boundary S) := ⟨⟨_, hdmem k 1⟩⟩
    have hb : ContMDiff (𝓡 1) ((𝓡∂ 1).prod (𝓡 1)) ∞
        (fun z : Circle => ((halfLineMk 0, z) : EuclideanHalfSpace 1 × Circle)) :=
      contMDiff_const.prodMk contMDiff_id
    refine isLocalDiffeomorph_of_collar hc hci finrank_euclideanSpace_fin
      ((hd k).contMDiff.comp hb) (fun z => ?_) fun z => h0 _
    rw [mfderiv_comp z ((hd k _).mdifferentiableAt hn) (hb.mdifferentiableAt hn)]
    refine ((hd k _).bijective_mfderiv hn).1.comp ?_
    erw [mfderiv_prod_right]
    exact fun v w hvw => congrArg Prod.snd hvw
  have hqev : ∀ k z, ∀ᶠ p in 𝓝 ((halfLineMk 0, z) : EuclideanHalfSpace 1 × Circle),
      c (p.1, q k p.2) = d k p := fun k z => by
    have hcont : Continuous fun p : EuclideanHalfSpace 1 × Circle => (p.1, q k p.2) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (hcd k (q k z) (mem_range_self _))] with p hp
    rw [hp]
    show d k (p.1, (invFun (d k) (d k (halfLineMk 0, p.2))).2) = d k p
    rw [leftInverse_invFun (hdi k)]
  refine ⟨⟨L, c, hc, hci, hrev, hbd, F, harc, fun i t => h0 _, fun i y hy => ?_, q, hqd,
    fun k z z' h => ?_, fun k z => ?_, hqev⟩⟩
  · -- near the segment the collar is the chart
    have hy0 : y.1 0 = 0 := hy.1
    have hcont : Continuous fun y' : EuclideanHalfSpace 2 =>
        ((halfLineMk (y'.1 0), a i (y'.1 1)) :
          EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S) := by
      refine (continuous_halfLineMk.comp ((PiLp.continuous_apply 2 _ 0).comp
        continuous_subtype_val)).prodMk (Continuous.subtype_mk ?_ _)
      exact (he i).contMDiff.continuous.comp (continuous_edgePoint.comp
        ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))
    have h := hce i (a i (y.1 1)) (y.1 1) hy.2 (by rw [planePoint_ofReal])
    rw [show halfLineMk 0 = halfLineMk (y.1 0) by rw [hy0]] at h
    filter_upwards [hcont.continuousAt.eventually h] with y' hy'
    show c (halfLineMk (y'.1 0), a i (- -(y'.1 1))) = e i y'
    rw [neg_neg, hy']
    congr 1
    show planePoint (planeCoord (invFun (e i) (e i (edgePoint (y'.1 1)))) +
      halfLineCoord (halfLineMk (y'.1 0)) • Complex.I) = y'
    rw [leftInverse_invFun (hei i), planeCoord_edgePoint,
      halfLineCoord_mk_of_nonneg (show 0 ≤ y'.1 0 from planeCoord_mem y')]
    refine Eq.trans (congrArg planePoint ?_) (planePoint_planeCoord y')
    exact Complex.ext (by simp [planeCoord]) (by simp [planeCoord])
  · exact congrArg Prod.snd (hdi k (congrArg Subtype.val h))
  · -- the circle runs negatively
    rcases Manifold.Orientation.preservesAt_or_neg circle.orientation oM
      ((hqd k z).bijective_mfderiv hn) with h | h
    · exfalso
      set P := halfLine.prod circle.orientation
      set m : EuclideanHalfSpace 1 × Circle → EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S :=
        Prod.map id (q k) with hm
      have hmd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) m (halfLineMk 0, z) :=
        mdifferentiableAt_id.prodMap ((hqd k z).mdifferentiableAt hn)
      have h1 : P.PreservesAt (halfLine.prod oM) m (halfLineMk 0, z) :=
        Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _) h
          mdifferentiableAt_id ((hqd k z).mdifferentiableAt hn)
      have h2 : P.PreservesAt (-o) (c ∘ m) (halfLineMk 0, z) :=
        Manifold.Orientation.PreservesAt.comp (hrev _) h1 ((hc _).mdifferentiableAt hn) hmd
      exact (hdo k (halfLineMk 0, z)).not_neg (h2.congr_of_eventuallyEq (hqev k z))
    · exact h

end OpenClosedTFT
