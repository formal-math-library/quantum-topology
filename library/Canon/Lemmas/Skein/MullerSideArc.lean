/-
The arcs along one side of a face with charted corners have one class.
-/
import Canon.Lemmas.QuantumTrace.ReturnArcClass
import Canon.Lemmas.Skein.CornerPairChart
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Surface.IdealRealization.FaceEmbedding
import Canon.Skein.Muller.EdgeClass

/-!
# The arcs along one side of a face

Let a map `Φ` of the plane to a surface restrict to the characteristic map of a face `f` of an
ideal triangulation on the open triangle and be a chart of the pair of corners `k`, `k + 1`
(`Skein.IsCornerPairChart`): the face is smoothly immersed up to these two corners, which may go
to one marked point.  Then all arcs pushed into `f` along the side `k` whose ends are in the same
order of heights give the same element of the skein module
(`Skein.MullerSkein.IsEdgeClass.IsSideArc.mk_eq`).

## Main definitions and statements

* `Surface.planeVertex k`: the plane coordinates of the vertex `k` of the triangle.
* `Surface.isArc_bezierArc_planeVertex`: an arc of parabola between two vertices.
* `Skein.MullerSkein.IsEdgeClass.IsSideArc.exists_lift`: the plane coordinates of an arc along a
  side form a continuous curve between the two vertices.
* `Skein.MullerSkein.IsEdgeClass.IsSideArc.mk_eq`: the theorem.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Filter

noncomputable section

namespace Surface

/-- The plane coordinates of the vertex `k` of the triangle. -/
def planeVertex (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  triangleToPlane fun i => if i = k then 1 else 0

/-- The barycentric coordinates of a vertex. -/
theorem planeToTriangle_planeVertex (k i : Fin 3) :
    planeToTriangle (planeVertex k) i = if i = k then 1 else 0 := by
  fin_cases k <;> fin_cases i <;> simp [planeVertex, planeToTriangle, triangleToPlane]

/-- A vertex is not a point of the open triangle. -/
theorem planeVertex_notMem (k : Fin 3) : planeVertex k ∉ openPlaneTriangle := by
  intro h
  have := h (k + 1)
  rw [planeToTriangle_planeVertex, if_neg (by fin_cases k <;> decide)] at this
  exact lt_irrefl _ this

/-- The arc of parabola from one vertex to the next with the barycentre as control point is an
embedded arc of the open triangle. -/
theorem isArc_bezierArc_planeVertex (k : Fin 3) :
    Skein.DiscArc.IsArc openPlaneTriangle (planeVertex k) (planeVertex (k + 1))
      (bezierArc (planeVertex k) !₂[1 / 3, 1 / 3] (planeVertex (k + 1))) := by
  have hk : k + 1 ≠ k := by fin_cases k <;> decide
  have hk' : k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by fin_cases k <;> decide
  have hM : ∀ i, planeToTriangle (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) i = 1 / 3 := by
    intro i
    fin_cases i <;> norm_num [planeToTriangle]
  have hdiff : ∀ t, planeToTriangle (bezierArc (planeVertex k) !₂[1 / 3, 1 / 3]
      (planeVertex (k + 1)) t) (k + 1) -
      planeToTriangle (bezierArc (planeVertex k) !₂[1 / 3, 1 / 3] (planeVertex (k + 1)) t) k =
        2 * t - 1 := by
    intro t
    simp only [planeToTriangle_bezierArc, planeToTriangle_planeVertex, hM, if_neg hk,
      if_neg hk.symm, ↓reduceIte]
    ring
  refine ⟨?_, fun t _ t' _ e => ?_, fun t ht h0 => ?_, fun t ht i => ?_, by simp [bezierArc],
    by simp [bezierArc]⟩
  · have : ContDiff ℝ ∞ (bezierArc (planeVertex k) !₂[1 / 3, 1 / 3] (planeVertex (k + 1))) := by
      unfold bezierArc
      fun_prop
    exact this.contDiffOn
  · have e1 := hdiff t
    rw [e, hdiff t'] at e1
    linarith
  · have i1 := inner_coordGrad_derivWithin_bezierArc (k + 1) (planeVertex k)
      !₂[1 / 3, 1 / 3] (planeVertex (k + 1)) ht
    have i2 := inner_coordGrad_derivWithin_bezierArc k (planeVertex k)
      !₂[1 / 3, 1 / 3] (planeVertex (k + 1)) ht
    rw [h0, inner_zero_right] at i1 i2
    simp only [planeToTriangle_planeVertex, hM, if_neg hk, if_neg hk.symm, ↓reduceIte] at i1 i2
    linarith
  · simp only [planeToTriangle_bezierArc, planeToTriangle_planeVertex, hM]
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : 0 < 2 * t * (1 - t) * (1 / 3) := by have := ht.1; positivity
    have h3 : 0 ≤ (1 - t) ^ 2 * (if i = k then (1 : ℝ) else 0) := by
      split_ifs <;> positivity
    have h4 : 0 ≤ t ^ 2 * (if i = k + 1 then (1 : ℝ) else 0) := by
      split_ifs <;> positivity
    linarith

end Surface

namespace Skein.MullerSkein.IsEdgeClass.IsSideArc

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {U : TopologicalSpace.Opens S}
  {T : Surface.IdealTriangulation U F E} {f : F} {k : Fin 3} {a a' : ℝ × ℝ → S × ℝ}
  {Φ : EuclideanSpace ℝ (Fin 2) → S}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The plane coordinates of an arc along a side, completed by the two vertices, form a
continuous curve, and the arc lies over its image under a map which restricts to the face on
the open triangle and is continuous at the two vertices. -/
theorem exists_lift [T2Space S] (h : IsSideArc T f k a)
    (hext : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ openPlaneTriangle),
      Φ p = T.faceMap f ⟨planeToTriangle p, planeToTriangle_mem_of_pos hp⟩)
    (h0 : ContinuousWithinAt Φ openPlaneTriangle (planeVertex k))
    (h1 : ContinuousWithinAt Φ openPlaneTriangle (planeVertex (k + 1))) :
    ∃ d : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn d (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, d t ∈ openPlaneTriangle) ∧ d 0 = planeVertex k ∧
      d 1 = planeVertex (k + 1) ∧ InjOn d (Ioo 0 1) ∧ ∀ p ∈ bandRect, (a p).1 = Φ (d p.1) := by
  obtain ⟨c, hparam, hface, hinj, hc0, hc1⟩ := h
  set d : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    if t ≤ 0 then planeVertex k else if 1 ≤ t then planeVertex (k + 1)
    else triangleToPlane (c t) with hd
  have hmid : ∀ t ∈ Ioo (0 : ℝ) 1, d t = triangleToPlane (c t) := fun t ht => by
    simp [hd, ht.1.not_ge, ht.2.not_ge]
  have hd0 : d 0 = planeVertex k := by simp [hd]
  have hd1 : d 1 = planeVertex (k + 1) := by simp [hd]
  have hK : ∀ t ∈ Ioo (0 : ℝ) 1, d t ∈ openPlaneTriangle := fun t ht i => by
    rw [hmid t ht, planeToTriangle_triangleToPlane (c t).2]
    exact (hface t ht).1 i
  have hrect : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ bandRect := fun t ht =>
    ⟨ht, by norm_num, by norm_num⟩
  have hfst : ContinuousOn (fun t : ℝ => (a (t, 0)).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn
      ((hparam.1.2.1 0).continuousOn.comp (Continuous.prodMk_left (0 : ℝ)).continuousOn
        fun t ht => hrect t ht)
  -- inside the open triangle the curve is continuous, the open face being embedded
  have hcont : ContinuousOn d (Ioo 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun t : Ioo (0 : ℝ) 1 =>
        (⟨c t, (hface t t.2).1⟩ : {x : idealTriangle // ∀ i, 0 < (x : Fin 3 → ℝ) i}) := by
      rw [(T.isEmbedding_faceMap_interior f).continuous_iff,
        Topology.IsInducing.subtypeVal.continuous_iff]
      refine (continuousOn_iff_continuous_domRestrict.1
        (hfst.mono Ioo_subset_Icc_self)).congr fun t => ?_
      exact (hface t t.2).2 0 ⟨by norm_num, by norm_num⟩
    refine ((continuous_triangleToPlane.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp h2))).congr fun t => ?_)
    exact (hmid t t.2).symm
  have hlim : ∀ (j : Fin 3) {l : Filter ℝ},
      Tendsto (fun t => (c t : Fin 3 → ℝ) j) l (𝓝 1) →
        Tendsto (fun t => triangleToPlane (c t)) l (𝓝 (planeVertex j)) := by
    intro j l hj
    refine (continuous_triangleToPlane.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    by_cases hi : i = j
    · subst hi
      simpa using hj
    · have hz : Tendsto (fun t => 1 - (c t : Fin 3 → ℝ) j) l (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hj
      rw [if_neg hi]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
        (fun t => (c t).2.1.1 i) fun t => ?_
      have hs : ∑ m, (c t : Fin 3 → ℝ) m = 1 := (c t).2.1.2
      have hnn := (c t).2.1.1
      rw [Fin.sum_univ_three] at hs
      change (c t : Fin 3 → ℝ) i ≤ 1 - (c t : Fin 3 → ℝ) j
      fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> linarith [hnn 0, hnn 1, hnn 2]
  have ht0 : Tendsto d (𝓝[>] 0) (𝓝 (planeVertex k)) := (hlim k hc0).congr'
    (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht => (hmid t ht).symm)
  have ht1 : Tendsto d (𝓝[<] 1) (𝓝 (planeVertex (k + 1))) := (hlim (k + 1) hc1).congr'
    (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => (hmid t ht).symm)
  have hdc : ContinuousOn d (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h
      refine continuousWithinAt_Icc_iff_Ici zero_lt_one |>.2 (continuousWithinAt_Ioi_iff_Ici.1 ?_)
      rw [ContinuousWithinAt, hd0]
      exact ht0
    rcases ht.2.eq_or_lt with h' | h'
    · subst h'
      refine continuousWithinAt_Icc_iff_Iic zero_lt_one |>.2 (continuousWithinAt_Iio_iff_Iic.1 ?_)
      rw [ContinuousWithinAt, hd1]
      exact ht1
    · exact (hcont.continuousAt (isOpen_Ioo.mem_nhds ⟨h, h'⟩)).continuousWithinAt
  -- the arc lies over the image of the curve
  have hΦd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, (a (t, s)).1 = Φ (d t) := by
    intro t ht s hs
    rw [(hface t ht).2 s hs, hext _ (hK t ht)]
    congr 2
    refine Subtype.ext ?_
    change (c t : Fin 3 → ℝ) = planeToTriangle (d t)
    rw [hmid t ht, planeToTriangle_triangleToPlane (c t).2]
  have hend : ∀ {t₀ : ℝ} {j : Fin 3} {l : Filter ℝ} [l.NeBot],
      ContinuousWithinAt Φ openPlaneTriangle (planeVertex j) → t₀ ∈ Icc (0 : ℝ) 1 →
      l ≤ 𝓝 t₀ → Ioo (0 : ℝ) 1 ∈ l → Tendsto d l (𝓝 (planeVertex j)) →
      (a (t₀, 0)).1 = Φ (planeVertex j) := by
    intro t₀ j l _ hj ht hle hIoo hdl
    have hA : Tendsto (fun t => (a (t, 0)).1) l (𝓝 (a (t₀, 0)).1) :=
      (hfst t₀ ht).tendsto.mono_left (le_inf hle (le_principal_iff.2
        (mem_of_superset hIoo Ioo_subset_Icc_self)))
    refine tendsto_nhds_unique (hA.congr' ?_) (hj.tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hdl, eventually_of_mem hIoo hK⟩))
    exact eventually_of_mem hIoo fun t ht' => hΦd t ht' 0 ⟨by norm_num, by norm_num⟩
  refine ⟨d, hdc, hK, hd0, hd1, fun t ht t' ht' e => hinj ht ht' (Subtype.ext ?_), ?_⟩
  · rw [← planeToTriangle_triangleToPlane (c t).2, ← planeToTriangle_triangleToPlane (c t').2,
      ← hmid t ht, ← hmid t' ht', e]
  · rintro ⟨t, s⟩ ⟨ht, hs⟩
    rcases ht.1.eq_or_lt with h | h
    · dsimp only at h ⊢
      subst h
      rw [(hparam.2.1 0 0 (by simp) s hs).2, hd0]
      exact hend h0 ⟨le_rfl, zero_le_one⟩ nhdsWithin_le_nhds (Ioo_mem_nhdsGT zero_lt_one) ht0
    rcases ht.2.eq_or_lt with h' | h'
    · dsimp only at h' ⊢
      subst h'
      rw [(hparam.2.1 0 1 (by simp) s hs).2, hd1]
      exact hend h1 ⟨zero_le_one, le_rfl⟩ nhdsWithin_le_nhds (Ioo_mem_nhdsLT zero_lt_one) ht1
    · exact hΦd t ⟨h, h'⟩ s hs

/-- **The arcs along one side of a face have one class for each order of their ends.**  Let a
map of the plane restrict to the face `f` on the open triangle and be a chart of the pair of
corners `k`, `k + 1`.  Two arcs along the side `k` of `f` whose ends are in the same order of
heights, when the images of the two corners lie in one component of the marked points, give one
element of the skein module. -/
theorem mk_eq [T2Space S] (h : IsSideArc T f k a) (h' : IsSideArc T f k a')
    (hΦ : IsCornerPairChart Φ openPlaneTriangle (planeVertex k) (planeVertex (k + 1)))
    (hext : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ openPlaneTriangle),
      Φ p = T.faceMap f ⟨planeToTriangle p, planeToTriangle_mem_of_pos hp⟩)
    (hord : connectedComponentIn ((U : Set S)ᶜ) (Φ (planeVertex k)) =
        connectedComponentIn ((U : Set S)ᶜ) (Φ (planeVertex (k + 1))) →
      0 < ((a (0, 0)).2 - (a (1, 0)).2) * ((a' (0, 0)).2 - (a' (1, 0)).2))
    (o : Manifold.Orientation (𝓡∂ 2) S) {R : Type*} [CommRing R] (q : Rˣ)
    {A A' : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)}
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hA' : A'.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a')) :
    mk o ((U : Set S)ᶜ) R q A = mk o ((U : Set S)ᶜ) R q A' := by
  have hcw : ∀ x ∈ insert (planeVertex k) (insert (planeVertex (k + 1)) openPlaneTriangle),
      ContinuousWithinAt Φ openPlaneTriangle x := fun x hx =>
    (hΦ.contMDiffOn.continuousOn x hx).mono fun y hy =>
      mem_insert_of_mem _ (mem_insert_of_mem _ hy)
  obtain ⟨d, hd, hdK, hd0, hd1, hdi, had⟩ := h.exists_lift hext (hcw _ (mem_insert _ _))
    (hcw _ (mem_insert_of_mem _ (mem_insert _ _)))
  obtain ⟨d', hd', hdK', hd0', hd1', hdi', had'⟩ := h'.exists_lift hext
    (hcw _ (mem_insert _ _)) (hcw _ (mem_insert_of_mem _ (mem_insert _ _)))
  obtain ⟨-, hp, -⟩ := h
  obtain ⟨-, hp', -⟩ := h'
  have hk : k + 1 ≠ k := by fin_cases k <;> decide
  have hnn : ∀ x ∈ openPlaneTriangle, ∀ i, planeToTriangle x i ≤ 1 := fun x hx i => by
    have hs := planeToTriangle_sum x
    have := hx 0; have := hx 1; have := hx 2
    fin_cases i <;> simp <;> linarith
  have hv := planeToTriangle_planeVertex
  have hM : ∀ i, planeToTriangle (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) i = 1 / 3 := by
    intro i
    fin_cases i <;> norm_num [planeToTriangle]
  have key := hΦ.class_eq_of_lift isOpen_openPlaneTriangle convex_openPlaneTriangle
    (isArc_bezierArc_planeVertex k) (e₀ := -coordGrad k) (e₁ := -coordGrad (k + 1))
    (fun x hx => by
      rw [inner_neg_left, inner_coordGrad, hv, if_pos rfl]
      linarith [hnn x hx k])
    (by simp [inner_coordGrad, hv, hk.symm])
    (fun x hx => by
      rw [inner_neg_left, inner_coordGrad, hv, if_pos rfl]
      linarith [hnn x hx (k + 1)])
    (by simp [inner_coordGrad, hv, hk])
    (by
      rw [inner_neg_left, inner_coordGrad_derivWithin_bezierArc _ _ _ _ ⟨le_rfl, zero_le_one⟩,
        hv, hv, hM, if_pos rfl, if_neg hk.symm]
      norm_num)
    (by
      rw [inner_neg_left, inner_coordGrad_derivWithin_bezierArc _ _ _ _ ⟨zero_le_one, le_rfl⟩,
        hv, hv, hM, if_pos rfl, if_neg hk]
      norm_num)
    hp hp' hd hd' hdK hdK' hd0 hd0' hd1 hd1' hdi hdi' had had' hord () ()
  rw [StatedTangle.ext_of_fst_eq (T' := arcTangle hp () ()) hA,
    StatedTangle.ext_of_fst_eq (T' := arcTangle hp' () ()) hA']
  exact congrArg (fun c : StatedTangle.Class (𝓡∂ 2) ((U : Set S)ᶜ) Unit =>
    (Submodule.Quotient.mk (Finsupp.single c (1 : R)) : MullerSkein o ((U : Set S)ᶜ) R q)) key

/-- **Arcs along a side exist with either order of their ends.**  When a map of the plane
restricts to the face `f` on the open triangle and is a chart of the pair of corners `k`, `k + 1`
over marked points, then for every `σ` with `2 < |σ|` some arc along the side `k` of `f` has its
ends at the heights `0` and `σ`. -/
theorem exists_heights
    (hΦ : IsCornerPairChart Φ openPlaneTriangle (planeVertex k) (planeVertex (k + 1)))
    (hext : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ openPlaneTriangle),
      Φ p = T.faceMap f ⟨planeToTriangle p, planeToTriangle_mem_of_pos hp⟩)
    (hP : Φ (planeVertex k) ∉ U) (hQ : Φ (planeVertex (k + 1)) ∉ U) {σ : ℝ} (hσ : 2 < |σ|) :
    ∃ a, IsSideArc T f k a ∧ (a (0, 0)).2 = 0 ∧ (a (1, 0)).2 = σ := by
  classical
  set γ := bezierArc (planeVertex k) !₂[1 / 3, 1 / 3] (planeVertex (k + 1)) with hγdef
  have hγ := isArc_bezierArc_planeVertex k
  have hc : (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) ∈ openPlaneTriangle := fun i => by
    fin_cases i <;> norm_num [planeToTriangle]
  set c : ℝ → idealTriangle := fun t => if h : γ t ∈ openPlaneTriangle then
    ⟨planeToTriangle (γ t), planeToTriangle_mem_of_pos h⟩
    else ⟨planeToTriangle _, planeToTriangle_mem_of_pos hc⟩ with hcdef
  have hct : ∀ t ∈ Ioo (0 : ℝ) 1, (c t : Fin 3 → ℝ) = planeToTriangle (γ t) := fun t ht => by
    have hm : γ t ∈ openPlaneTriangle := hγ.mem t ht
    rw [hcdef]
    simp only [dif_pos hm]
  have hcont : ContinuousOn γ (Icc 0 1) := hγ.contDiffOn.continuousOn
  have hlim : ∀ (i : Fin 3) {t₀ : ℝ} {l : Filter ℝ}, t₀ ∈ Icc (0 : ℝ) 1 → l ≤ 𝓝 t₀ →
      Ioo (0 : ℝ) 1 ∈ l → γ t₀ = planeVertex i → Tendsto (fun t => (c t : Fin 3 → ℝ) i) l (𝓝 1) := by
    intro i t₀ l ht hle hIoo he
    have h1 : Tendsto (fun t => planeToTriangle (γ t) i) l (𝓝 (planeToTriangle (γ t₀) i)) :=
      ((continuous_apply i).comp continuous_planeToTriangle).continuousAt.tendsto.comp
        ((hcont t₀ ht).tendsto.mono_left (le_inf hle (le_principal_iff.2
          (mem_of_superset hIoo Ioo_subset_Icc_self))))
    rw [he, planeToTriangle_planeVertex, if_pos rfl] at h1
    exact h1.congr' (eventually_of_mem hIoo fun t ht' => (congrFun (hct t ht') i).symm)
  refine ⟨planeBand Φ (fun p => γ p.1) (fun p => σ * p.1 + 1 * p.2), ⟨c,
    hΦ.isTangleParam_planeBand (hγ.isPlanarBand_vertical σ one_pos) hP hQ
      (fun _ s hs s' hs' e => ?_), fun t ht => ⟨fun i => ?_, fun s _ => ?_⟩,
    fun t ht t' ht' e => ?_, hlim k ⟨le_rfl, zero_le_one⟩ nhdsWithin_le_nhds
      (Ioo_mem_nhdsGT zero_lt_one) hγ.start, hlim (k + 1) ⟨zero_le_one, le_rfl⟩ nhdsWithin_le_nhds
      (Ioo_mem_nhdsLT zero_lt_one) hγ.finish⟩, by simp [planeBand],
    by simp [planeBand]⟩
  · have hss : |σ| ≤ 2 :=
      abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
    linarith
  · rw [hct t ht]
    exact hγ.mem t ht i
  · change Φ (γ t) = _
    rw [hext _ (hγ.mem t ht)]
    congr 2
    exact Subtype.ext (hct t ht).symm
  · refine hγ.injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') ?_
    rw [← hγdef, ← triangleToPlane_planeToTriangle (γ t), ← triangleToPlane_planeToTriangle (γ t'),
      ← hct t ht, ← hct t' ht', e]

end Skein.MullerSkein.IsEdgeClass.IsSideArc
