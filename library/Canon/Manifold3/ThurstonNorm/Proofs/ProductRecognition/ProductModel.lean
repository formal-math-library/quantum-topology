import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Manifold.FlatSide
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# The product over a boundary piece of an irreducible manifold

Let a bordered surface with non-trivial group lie in the boundary of a compact orientable
irreducible manifold, π₁-injectively, with a product side in the boundary along its own boundary.
The product of the surface with the interval sits in a collar of the boundary as the closure of a
flat side, the charts at its corners being those of the side. So it is an orientable irreducible
manifold whose boundary consists of the two ends and the product over the boundary.

## Main results

* `Canon.prod_interval_model`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval Manifold

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The parameter space of a chart of a product near its boundary. -/
private abbrev R3 := (ℝ × ℝ) × ℝ

/-- The height in the collar of a parameter of the interval. -/
private def height (t : ℝ) : Ico (0 : ℝ) 1 :=
  ⟨1 / 3 + (projIcc (-1 : ℝ) 2 (by norm_num) t : ℝ) / 6,
    by linarith [(projIcc (-1 : ℝ) 2 (by norm_num) t).2.1],
    by linarith [(projIcc (-1 : ℝ) 2 (by norm_num) t).2.2]⟩

/-- Heights in the collar are positive. -/
private theorem height_pos (t : ℝ) : 0 < (height t : ℝ) := by
  show (0 : ℝ) < 1 / 3 + _ / 6
  linarith [(projIcc (-1 : ℝ) 2 (by norm_num) t).2.1]

/-- The height depends continuously on the parameter. -/
private theorem continuous_height : Continuous height := by
  unfold height
  fun_prop

/-- The height is injective on the parameters in `[-1, 2]`. -/
private theorem height_injOn {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) (ht : t ∈ Icc (-1 : ℝ) 2)
    (h : height s = height t) : s = t := by
  have h' : (1 / 3 : ℝ) + (projIcc (-1 : ℝ) 2 (by norm_num) s : ℝ) / 6 =
      1 / 3 + (projIcc (-1 : ℝ) 2 (by norm_num) t : ℝ) / 6 := congrArg Subtype.val h
  rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at h'
  linarith

/-- The point of the closed half plane below a point of the plane. -/
private def clampHalf (v : ℝ × ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max v.1 0, v.2], by simp⟩

/-- The projection of the plane to the closed half plane is continuous. -/
private theorem continuous_clampHalf : Continuous clampHalf := by
  unfold clampHalf
  fun_prop

/-- The projection to the half plane replaces a negative first coordinate by `0`. -/
private theorem clampHalf_val (v : ℝ × ℝ) :
    (clampHalf v).val 0 = max v.1 0 ∧ (clampHalf v).val 1 = v.2 := by
  simp [clampHalf]

/-- The corner is straightened. -/
private def cornerMap : R3 ≃ₜ E3 where
  toFun v := !₂[min v.1.1 v.2, v.1.2, v.1.1 - v.2]
  invFun w := ((w 0 + max (w 2) 0, w 1), w 0 + max (-w 2) 0)
  left_inv := by
    rintro ⟨⟨a, b⟩, c⟩
    rcases le_total a c with h | h <;> simp [h]
  right_inv w := by
    ext i
    fin_cases i <;> rcases le_total (w 2) 0 with h | h <;> simp [h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The first coordinate of the straightened corner is the smaller of the two coordinates. -/
private theorem cornerMap_apply_zero (v : R3) : cornerMap v 0 = min v.1.1 v.2 := rfl

variable {W : Type} [TopologicalSpace W] {P : MarkedSurface}

/-- A point is on the boundary of a surface if a chart puts it on the edge. -/
private theorem mem_boundary_iff {e : OpenPartialHomeomorph P.carrier (EuclideanHalfSpace 2)}
    {x : P.carrier} (hx : x ∈ e.source) : x ∈ P.boundary ↔ (e x).val 0 = 0 := by
  rw [← mem_manifoldBoundary_halfSpace_iff (p := e x),
    ← OpenPartialHomeomorph.mem_manifoldBoundary_iff e hx, manifoldBoundary_eq_boundary]
  rfl

open scoped Classical in
/-- The surface and its side as one map, the side running on negative heights. -/
private def flap (i₀ : C(P.carrier, W)) (side : C(P.boundary × I, W))
    (e : OpenPartialHomeomorph P.carrier (EuclideanHalfSpace 2)) (v : ℝ × ℝ) : W :=
  if 0 ≤ v.1 then i₀ (e.symm (clampHalf v))
  else if h : e.symm (clampHalf v) ∈ P.boundary then
    side (⟨_, h⟩, projIcc 0 1 zero_le_one (-v.1))
  else i₀ (e.symm (clampHalf v))

section Flap

variable {i₀ : C(P.carrier, W)} {side : C(P.boundary × I, W)}
  {e : OpenPartialHomeomorph P.carrier (EuclideanHalfSpace 2)}

/-- A point of non-positive first coordinate projects to the boundary of the surface. -/
private theorem mem_boundary_of_nonpos {v : ℝ × ℝ} (hv : clampHalf v ∈ e.target) (h : v.1 ≤ 0) :
    e.symm (clampHalf v) ∈ P.boundary := by
  rw [mem_boundary_iff (e.map_target hv), e.right_inv hv, (clampHalf_val v).1]
  exact max_eq_right h

/-- On the half plane the flap is the surface. -/
private theorem flap_of_nonneg {v : ℝ × ℝ} (h : 0 ≤ v.1) :
    flap i₀ side e v = i₀ (e.symm (clampHalf v)) :=
  if_pos h

/-- At non-positive first coordinate the flap runs along the side. -/
private theorem flap_of_nonpos (h0 : ∀ p, side (p, 0) = i₀ p.1) {v : ℝ × ℝ}
    (hv : clampHalf v ∈ e.target) (h : v.1 ≤ 0) :
    flap i₀ side e v =
      side (⟨_, mem_boundary_of_nonpos hv h⟩, projIcc 0 1 zero_le_one (-v.1)) := by
  rcases h.eq_or_lt with h' | h'
  · rw [flap_of_nonneg h'.ge, projIcc_of_le_left _ (by linarith)]
    exact (h0 ⟨_, mem_boundary_of_nonpos hv h⟩).symm
  · rw [flap, if_neg h'.not_ge, dif_pos]

/-- The flap is continuous on the domain of the chart when the side starts on the surface. -/
private theorem continuousOn_flap (h0 : ∀ p, side (p, 0) = i₀ p.1) :
    ContinuousOn (flap i₀ side e) (clampHalf ⁻¹' e.target) := by
  have hx : ContinuousOn (fun v => e.symm (clampHalf v)) (clampHalf ⁻¹' e.target) :=
    e.continuousOn_symm.comp continuous_clampHalf.continuousOn fun v hv => hv
  set D := clampHalf ⁻¹' e.target
  have hp : ContinuousOn (flap i₀ side e) (D ∩ {v | 0 ≤ v.1}) :=
    (i₀.continuous.comp_continuousOn (hx.mono inter_subset_left)).congr fun v hv =>
      flap_of_nonneg hv.2
  have hn : ContinuousOn (flap i₀ side e) (D ∩ {v | v.1 ≤ 0}) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hq : Continuous fun v : ↥(D ∩ {v : ℝ × ℝ | v.1 ≤ 0}) =>
        (⟨e.symm (clampHalf v), mem_boundary_of_nonpos v.2.1 v.2.2⟩ : P.boundary) :=
      ((hx.mono inter_subset_left).domRestrict).subtype_mk _
    exact (side.continuous.comp (hq.prodMk (continuous_projIcc.comp
      (by fun_prop : Continuous fun v : ↥(D ∩ {v : ℝ × ℝ | v.1 ≤ 0}) => -(v : ℝ × ℝ).1)))).congr
        fun v => (flap_of_nonpos h0 v.2.1 v.2.2).symm
  intro v hv
  have hu : D = (D ∩ {v | 0 ≤ v.1}) ∪ (D ∩ {v | v.1 ≤ 0}) := by
    ext w
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => (le_total 0 w.1).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim And.left And.left⟩
  rw [hu, continuousWithinAt_union]
  constructor
  · by_cases h : 0 ≤ v.1
    · exact hp v ⟨hv, h⟩
    · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
      exact (isClosed_le continuous_const continuous_fst).closure_subset
        (closure_mono inter_subset_right hc)
  · by_cases h : v.1 ≤ 0
    · exact hn v ⟨hv, h⟩
    · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
      exact (isClosed_le continuous_fst continuous_const).closure_subset
        (closure_mono inter_subset_right hc)

/-- The flap stays in any set containing the surface and the side. -/
private theorem flap_mem {M : Set W} (h₀ : range i₀ ⊆ M) (hs : range side ⊆ M) (v : ℝ × ℝ) :
    flap i₀ side e v ∈ M := by
  unfold flap
  split_ifs
  exacts [h₀ (mem_range_self _), hs (mem_range_self _), h₀ (mem_range_self _)]

variable (hi₀ : IsEmbedding i₀) (hside : IsEmbedding side) (h0 : ∀ p, side (p, 0) = i₀ p.1)
  (hside0 : range side ∩ range i₀ ⊆ i₀ '' P.boundary)

include hside h0 hside0 in
/-- A point of the side lies on the surface only at parameter `0`. -/
private theorem side_eq_end {q : P.boundary} {s : I} {x : P.carrier}
    (h : side (q, s) = i₀ x) : s = 0 := by
  obtain ⟨y, hy, hyx⟩ := hside0 ⟨mem_range_self _, ⟨x, h.symm⟩⟩
  exact (Prod.ext_iff.1 (hside.injective (hyx.symm.trans (h0 ⟨y, hy⟩).symm :
    side (q, s) = side (⟨y, hy⟩, 0)))).2

include hi₀ hside h0 hside0 in
/-- The flap meets the surface only on the half plane, at the point of the chart. -/
private theorem flap_eq_end {v : ℝ × ℝ} (hv : clampHalf v ∈ e.target) (hv1 : -(1 : ℝ) ≤ v.1)
    {x : P.carrier} (h : flap i₀ side e v = i₀ x) : 0 ≤ v.1 ∧ e.symm (clampHalf v) = x := by
  have hpos : 0 ≤ v.1 := by
    by_contra! hn
    rw [flap_of_nonpos h0 hv hn.le] at h
    have := congrArg Subtype.val (side_eq_end hside h0 hside0 h)
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩] at this
    simp only [Icc.coe_zero] at this
    linarith
  exact ⟨hpos, hi₀.injective (by rwa [flap_of_nonneg hpos] at h)⟩

include hi₀ hside h0 hside0 in
/-- The flap is injective on the domain of the chart from first coordinate `-1` on. -/
private theorem injOn_flap :
    InjOn (flap i₀ side e) (clampHalf ⁻¹' e.target ∩ {v | -(1 : ℝ) ≤ v.1}) := by
  have key : ∀ v ∈ clampHalf ⁻¹' e.target ∩ {v | -(1 : ℝ) ≤ v.1},
      ∀ w ∈ clampHalf ⁻¹' e.target ∩ {v | -(1 : ℝ) ≤ v.1},
        flap i₀ side e v = flap i₀ side e w → 0 ≤ w.1 → v = w := fun v hv w hw h hw0 => by
    obtain ⟨hv0, he⟩ := flap_eq_end hi₀ hside h0 hside0 hv.1 hv.2
      (h.trans (flap_of_nonneg hw0))
    have hc := congrArg Subtype.val (e.symm.injOn hv.1 hw.1 he)
    refine Prod.ext ?_ ?_
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hc
      simpa [(clampHalf_val _).1, hv0, hw0] using this
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hc
      simpa [(clampHalf_val _).2] using this
  intro v hv w hw h
  rcases le_total 0 w.1 with hw0 | hw0
  · exact key v hv w hw h hw0
  rcases le_total 0 v.1 with hv0 | hv0
  · exact (key w hw v hv h.symm hv0).symm
  rw [flap_of_nonpos h0 hv.1 hv0, flap_of_nonpos h0 hw.1 hw0] at h
  obtain ⟨hp, ht⟩ := Prod.ext_iff.1 (hside.injective h)
  refine Prod.ext ?_ ?_
  · rw [projIcc_of_mem _ ⟨by linarith, by linarith [hv.2.out]⟩,
      projIcc_of_mem _ ⟨by linarith, by linarith [hw.2.out]⟩] at ht
    linarith [congrArg Subtype.val ht]
  · have hc := congrArg (fun z : EuclideanHalfSpace 2 => z.val 1)
      (e.symm.injOn hv.1 hw.1 (congrArg Subtype.val hp))
    simpa [(clampHalf_val _).2] using hc

end Flap

/-- The interior of a surface is dense in it. -/
private theorem dense_compl_boundary : Dense (P.boundary)ᶜ := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) := inferInstanceAs
    (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) P.carrier
  have h := (isTopologicalManifoldWithBoundary_of_chartedSpace
    (n := 2) (M := P.carrier)).dense_manifoldInterior
  rwa [← compl_compl (manifoldInterior 2 P.carrier),
    show (manifoldInterior 2 P.carrier)ᶜ = P.boundary from manifoldBoundary_eq_boundary] at h

/-- **The product over a boundary piece.** A surface with non-trivial group that lies
π₁-injectively in the boundary of a compact orientable irreducible manifold, with a product side
along its boundary, has as its product with the interval an orientable irreducible manifold, the
boundary of which is made of the ends and the product over the boundary of the surface. -/
theorem prod_interval_model [CompactSpace W] (hW : IsIrreducible W)
    (hWo : IsOrientableManifold 3 W) [ConnectedSpace P.carrier]
    (hP : ∀ x : P.carrier, Nontrivial (FundamentalGroup P.carrier x)) (i₀ : C(P.carrier, W))
    (side : C(P.boundary × I, W)) (hi₀ : IsEmbedding i₀) (hside : IsEmbedding side)
    (h0 : ∀ p, side (p, 0) = i₀ p.1) (hside0 : range side ∩ range i₀ ⊆ i₀ '' P.boundary)
    (hmem₀ : range i₀ ⊆ manifoldBoundary 3 W) (hmems : range side ⊆ manifoldBoundary 3 W)
    (hπ₀ : ∀ x, Injective (FundamentalGroup.map i₀ x)) :
    IsIrreducible (P.carrier × I) ∧ IsOrientableManifold 3 (P.carrier × I) ∧
      manifoldBoundary 3 (P.carrier × I) =
        {z : P.carrier × I | z.1 ∈ P.boundary ∨ z.2 = 0 ∨ z.2 = 1} := by
  classical
  have := hW.1.t2Space
  have := hW.1.secondCountable
  obtain ⟨c, hc, hc0, hcb⟩ := hW.1.exists_boundaryCollar
  -- the interior
  let X := manifoldInterior 3 W
  have hXo : IsOpenEmbedding (Subtype.val : X → W) :=
    isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have hch : ∀ x : X, ∃ d : OpenPartialHomeomorph X E3, x ∈ d.source := fun x => by
    obtain ⟨d, hd⟩ := x.2
    have : Nonempty X := ⟨x⟩
    exact ⟨(hXo.toOpenPartialHomeomorph _).trans d, by simp [hd]⟩
  choose ch hch using hch
  let _ : ChartedSpace E3 X :=
    { atlas := range ch
      chartAt := ch
      mem_chart_source := hch
      chart_mem_atlas := fun x => mem_range_self x }
  let ψ : C(P.carrier × ℝ, X) :=
    ⟨fun q => ⟨c (⟨i₀ q.1, hmem₀ (mem_range_self _)⟩, height q.2),
      not_not.1 fun h => (height_pos q.2).ne' (hcb _ h)⟩,
      (hc.continuous.comp (((i₀.continuous.comp continuous_fst).subtype_mk _).prodMk
        (continuous_height.comp continuous_snd))).subtype_mk _⟩
  let φ : C(P.carrier × I, X) :=
    ⟨fun z => ψ (z.1, z.2), by fun_prop⟩
  have hI : ∀ t : I, (t : ℝ) ∈ Icc (-1 : ℝ) 2 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hφi : Injective φ := fun z z' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (congrArg Subtype.val h))
    exact Prod.ext (hi₀.injective (congrArg Subtype.val h1))
      (Subtype.ext (height_injOn (hI _) (hI _) h2))
  let A : Set (P.carrier × I) := {z | z.1 ∈ P.boundary ∨ z.2 = 0 ∨ z.2 = 1}
  let U : Set X := φ '' Aᶜ
  -- the flat charts
  have hflat : ∀ z : P.carrier × I, ∃ d : OpenPartialHomeomorph X E3, φ z ∈ d.source ∧
      ∀ y ∈ d.source, y ∈ U ↔ 0 < d y 0 := fun z => by
    obtain ⟨p, t⟩ := z
    obtain ⟨τ, b₀, hτc, hτi, hτI, hb₀, hτb₀, hτ⟩ : ∃ (τ : ℝ → ℝ) (b₀ : ℝ),
        Continuous τ ∧ Injective τ ∧ (∀ b ∈ Ioo (-1 : ℝ) 1, τ b ∈ Icc (-1 : ℝ) 2) ∧
        b₀ ∈ Ioo (-1 : ℝ) 1 ∧ τ b₀ = t ∧
        ∀ b ∈ Ioo (-1 : ℝ) 1, τ b ∈ Ioo (0 : ℝ) 1 ↔ 0 < b := by
      by_cases ht : (t : ℝ) < 1
      · exact ⟨id, t, continuous_id, injective_id,
          fun b hb => ⟨hb.1.le, (hb.2.trans one_lt_two).le⟩,
          ⟨by linarith [t.2.1], ht⟩, rfl, fun b hb => ⟨fun h => h.1, fun h => ⟨h, hb.2⟩⟩⟩
      · refine ⟨fun b => 1 - b, 0, by fun_prop,
          fun a b h => by linarith [show 1 - a = 1 - b from h],
          fun b hb => ⟨by linarith [hb.2], by linarith [hb.1]⟩, ⟨by norm_num, one_pos⟩,
          by linarith [t.2.2, not_lt.1 ht], fun b hb => ⟨fun h => by linarith [h.2],
            fun h => ⟨by linarith [hb.2], by linarith⟩⟩⟩
    let e := chartAt (EuclideanHalfSpace 2) p
    let D : Set R3 := {v | clampHalf v.1 ∈ e.target ∧ -(1 : ℝ) < v.1.1 ∧ v.2 ∈ Ioo (-1 : ℝ) 1}
    have hD : IsOpen D :=
      (e.open_target.preimage (continuous_clampHalf.comp continuous_fst)).inter
        ((isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
          (isOpen_Ioo.preimage continuous_snd))
    let F : R3 → X := fun v =>
      ⟨c (⟨flap i₀ side e v.1, flap_mem hmem₀ hmems v.1⟩, height (τ v.2)),
        not_not.1 fun h => (height_pos (τ v.2)).ne' (hcb _ h)⟩
    have hFc : ContinuousOn F D := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hc.continuous.comp (((((continuousOn_flap h0).comp continuous_fst.continuousOn
        fun v hv => hv.1).domRestrict).subtype_mk _).prodMk
          (continuous_height.comp (hτc.comp (continuous_snd.comp continuous_subtype_val))))
          ).subtype_mk _
    have hFi : InjOn F D := fun v hv w hw h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (congrArg Subtype.val h))
      exact Prod.ext (injOn_flap hi₀ hside h0 hside0 ⟨hv.1, hv.2.1.le⟩ ⟨hw.1, hw.2.1.le⟩
        (congrArg Subtype.val h1))
        (hτi (height_injOn (hτI _ hv.2.2) (hτI _ hw.2.2) h2))
    let v₀ : R3 := (((e p).val 0, (e p).val 1), b₀)
    have hcl : clampHalf v₀.1 = e p := Subtype.ext (PiLp.ext fun i => by
      fin_cases i <;> simp [v₀, clampHalf, (e p).2])
    have hv₀ : v₀ ∈ D := ⟨by rw [hcl]; exact e.map_source (mem_chart_source _ p),
      show (-1 : ℝ) < (e p).val 0 by linarith [(e p).2], hb₀⟩
    have : Nonempty D := ⟨⟨v₀, hv₀⟩⟩
    have hg : IsOpenEmbedding fun v : D => F v :=
      .of_continuous_injective_isOpenMap (hFc.domRestrict)
        (fun v w h => Subtype.ext (hFi v.2 w.2 h)) fun O hO => by
          rw [show (fun v : D => F v) '' O = F '' (Subtype.val '' O) by rw [image_image]]
          exact isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp)
            (hD.isOpenMap_subtype_val O hO) (hFc.mono (Subtype.coe_image_subset D O))
            (hFi.mono (Subtype.coe_image_subset D O))
    refine ⟨(hg.toOpenPartialHomeomorph _).symm.trans
      ((hD.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
        cornerMap.toOpenPartialHomeomorph), ?_, fun y hy => ?_⟩
    · have : F v₀ = φ (p, t) := by
        refine Subtype.ext (congrArg c (Prod.ext (Subtype.ext ?_) (congrArg height hτb₀)))
        show flap i₀ side e v₀.1 = i₀ p
        rw [flap_of_nonneg (show (0 : ℝ) ≤ (e p).val 0 from (e p).2), hcl,
          e.left_inv (mem_chart_source _ p)]
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage]
      exact ⟨⟨⟨v₀, hv₀⟩, this⟩, by simp⟩
    · obtain ⟨v, rfl⟩ : y ∈ range fun v : D => F v := by
        simpa using hy
      have hd : ((hg.toOpenPartialHomeomorph _).symm.trans
          ((hD.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
            cornerMap.toOpenPartialHomeomorph)) (F v) = cornerMap (v : R3) := by
        show cornerMap (((hg.toOpenPartialHomeomorph _).symm (F v) : D) : R3) = _
        rw [hg.toOpenPartialHomeomorph_left_inv]
      rw [hd, cornerMap_apply_zero]
      obtain ⟨⟨⟨a, b⟩, s⟩, hvt, hva, hvs⟩ := v
      have hbd : 0 ≤ a → (e.symm (clampHalf (a, b)) ∈ P.boundary ↔ a = 0) := fun ha => by
        rw [mem_boundary_iff (e.map_target hvt), e.right_inv hvt, (clampHalf_val (a, b)).1,
          max_eq_left ha]
      constructor
      · rintro ⟨⟨x, u⟩, hz, hzy⟩
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (congrArg Subtype.val hzy))
        have hu : (u : ℝ) = τ s := height_injOn (hI u) (hτI _ hvs) h2
        obtain ⟨ha, rfl⟩ := flap_eq_end hi₀ hside h0 hside0 hvt hva.le
          (congrArg Subtype.val h1).symm
        simp only [A, mem_compl_iff, mem_ofPred_eq, not_or] at hz
        refine lt_min (lt_of_le_of_ne ha fun h => hz.1 ((hbd ha).2 h.symm))
          ((hτ s hvs).1 ⟨?_, ?_⟩)
        · exact hu ▸ lt_of_le_of_ne u.2.1 fun h => hz.2.1 (Subtype.ext h.symm)
        · exact hu ▸ lt_of_le_of_ne u.2.2 fun h => hz.2.2 (Subtype.ext h)
      · intro h
        obtain ⟨ha, hs⟩ := lt_min_iff.1 h
        have hτs := (hτ s hvs).2 hs
        refine ⟨(e.symm (clampHalf (a, b)), ⟨τ s, hτs.1.le, hτs.2.le⟩), ?_, ?_⟩
        · rintro (h | h | h)
          · exact ha.ne' ((hbd ha.le).1 h)
          · exact hτs.1.ne' (congrArg Subtype.val h)
          · exact hτs.2.ne (congrArg Subtype.val h)
        · exact Subtype.ext (congrArg c (Prod.ext (Subtype.ext
            (flap_of_nonneg ha.le).symm) rfl))
  -- the side
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun y ⟨z, hz, hzy⟩ => by
    subst hzy
    obtain ⟨d, hd, hiff⟩ := hflat z
    refine Filter.mem_of_superset ((d.isOpen_inter_preimage
      (isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ (0 : Fin 3)))).mem_nhds
        ⟨hd, (hiff _ hd).1 (mem_image_of_mem φ hz)⟩) fun w hw => (hiff w hw.1).2 hw.2
  have hdense : Dense Aᶜ := by
    have hA : Aᶜ = (P.boundary)ᶜ ×ˢ Ioo (0 : I) 1 := by
      ext z
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_or, mem_prod, mem_Ioo,
        lt_iff_le_and_ne, unitInterval.nonneg', unitInterval.le_one', true_and, ne_comm]
    rw [hA]
    exact dense_compl_boundary.prod (dense_iff_closure_eq.2 (by
      rw [closure_Ioo (zero_ne_one (α := I))]
      exact eq_univ_of_forall fun t => ⟨t.2.1, t.2.2⟩))
  have hrange : IsClosed (range φ) := (isCompact_range φ.continuous).isClosed
  have hcl : closure U = range φ :=
    (closure_minimal (image_subset_range _ _) hrange).antisymm (by
      rw [← image_univ, ← hdense.closure_eq]
      exact image_closure_subset_closure_image φ.continuous)
  have hfr : frontier U = φ '' A := by
    rw [hUo.frontier_eq, hcl, ← image_univ, ← image_sdiff hφi, Set.sdiff_compl, univ_inter]
  have hU : IsFlatSide U := ⟨hUo, fun y hy => by
    obtain ⟨z, -, rfl⟩ := hfr.subset hy
    exact hflat z⟩
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P.carrier)
  have hne : U.Nonempty := by
    have : Nonempty (P.carrier × I) := ⟨(p₀, 0)⟩
    obtain ⟨z, hz⟩ := hdense.nonempty
    exact ⟨φ z, mem_image_of_mem φ hz⟩
  have : Nonempty X := ⟨hne.some⟩
  -- the surface is in no ball
  have hball : ∀ y ∈ frontier U, ∀ f : closedBall (0 : E3) 1 → X, IsEmbedding f →
      range f ⊆ univ → ¬ connectedComponentIn (frontier U) y ⊆ range f := fun y hy f hf _ hsub => by
    obtain ⟨⟨p, t⟩, hz, rfl⟩ := hfr.subset hy
    obtain ⟨k, S, hS, hyS, hSA, hkS⟩ : ∃ (k : I) (S : Set (P.carrier × I)), IsPreconnected S ∧
        (p, t) ∈ S ∧ S ⊆ A ∧ univ ×ˢ {k} ⊆ S := by
      by_cases ht : t = 0 ∨ t = 1
      · refine ⟨t, univ ×ˢ {t}, isPreconnected_univ.prod isPreconnected_singleton, by simp,
          fun z hz => .inr ?_, Subset.rfl⟩
        rwa [show z.2 = t from hz.2]
      · have hp : p ∈ P.boundary := hz.resolve_right ht
        refine ⟨0, univ ×ˢ {0} ∪ {p} ×ˢ univ,
          (isPreconnected_univ.prod isPreconnected_singleton).union (p, 0) (by simp) (by simp)
            (isPreconnected_singleton.prod isPreconnected_univ), .inr (by simp), ?_,
          subset_union_left⟩
        rintro z (hz | hz)
        · exact .inr (.inl hz.2)
        · exact .inl ((show z.1 = p from hz.1) ▸ hp)
    have hin : ∀ x, φ (x, k) ∈ range f := fun x => hsub ((hS.image φ
      φ.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem φ hyS)
        (hfr ▸ image_mono hSA) (mem_image_of_mem φ (hkS (by simp))))
    let j : C(P.carrier, range f) := ⟨fun x => ⟨φ (x, k), hin x⟩, by fun_prop⟩
    let ι : C(range f, W) :=
      ⟨fun y => ((y : X) : W), continuous_subtype_val.comp continuous_subtype_val⟩
    have hom : i₀.Homotopic (ι.comp j) := ⟨
      { toFun := fun q => c (⟨i₀ q.2, hmem₀ (mem_range_self _)⟩,
          ⟨(q.1 : ℝ) * height (k : ℝ), mul_nonneg q.1.2.1 (height_pos _).le,
            lt_of_le_of_lt (mul_le_of_le_one_left (height_pos _).le q.1.2.2) (height (k : ℝ)).2.2⟩)
        continuous_toFun := hc.continuous.comp (((i₀.continuous.comp
          continuous_snd).subtype_mk _).prodMk (Continuous.subtype_mk (by fun_prop) _))
        map_zero_left := fun x => by
          simp only [Icc.coe_zero, zero_mul]
          exact hc0 _
        map_one_left := fun x => by
          simp only [Icc.coe_one, one_mul]
          rfl }⟩
    have hinj : Injective (FundamentalGroup.map j p) :=
      fundamentalGroup_map_injective_of_comp (g := ι)
        (fundamentalGroup_map_injective_of_homotopic hom (hπ₀ p))
    have := (convex_closedBall (0 : E3) 1).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace (range f) := hf.toHomeomorph.symm.contractibleSpace
    have : Subsingleton (FundamentalGroup P.carrier p) := hinj.subsingleton
    exact not_subsingleton (FundamentalGroup P.carrier p) ‹_›
  have hirr : IsIrreducible (closure U) :=
    hU.isIrreducible isOpen_univ
      (hW.isIrreducible_manifoldInterior.of_homeomorph (Homeomorph.Set.univ X).symm)
      (subset_univ U) hball
  have hor := hU.isOrientableManifold hne (hWo.of_isOpenEmbedding hXo)
  let Φ : P.carrier × I ≃ₜ closure U :=
    (φ.continuous.isClosedEmbedding hφi).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hcl.symm)
  refine ⟨hirr.of_homeomorph Φ.symm, hor.of_homeomorph Φ.symm, ?_⟩
  rw [← Φ.preimage_image (manifoldBoundary 3 (P.carrier × I)), image_manifoldBoundary,
    hU.manifoldBoundary_eq, hfr]
  exact preimage_image_eq A hφi

end Canon

end
