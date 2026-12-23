import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle

/-!
# Charts where two levels cross

At an interior point where the differentials of two functions are independent some chart has the
two functions as its second and third coordinates. So the common zeros of two functions that cross
in this way are a smooth retract of a neighbourhood, and the retraction with the two functions is a
chart round each common zero. In particular the common zeros have arcs.

## Main definitions

* `Canon.crossProj`: the projection of space onto its first axis.
* `Canon.IsCrossCoordinates`: a chart in which a retraction and two functions are the coordinates.

## Main results

* `Canon.exists_transverseChart`: the chart.
* `Canon.hasArcs_transverse_inter`: the arcs of the common zeros.
* `Canon.exists_crossRetraction`: the retraction with its charts.
* `Canon.IsCrossCoordinates.isOpen_image`: the retraction and the functions are open there.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The projection of space onto its first axis. -/
def crossProj : E3 →L[ℝ] E3 := (coordProj 1).comp (coordProj 2)

/-- The projection keeps the first coordinate and forgets the others. -/
theorem crossProj_apply (l : Fin 3) (q : E3) : crossProj q l = if l = 0 then q 0 else 0 := by
  fin_cases l <;> simp [crossProj, coordProj_apply]

/-- The fixed points of the projection are the points of the axis. -/
theorem crossProj_eq_self_iff {q : E3} : crossProj q = q ↔ q 1 = 0 ∧ q 2 = 0 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · rw [← h, crossProj_apply]; simp
  · rw [← h, crossProj_apply]; simp
  · ext l
    fin_cases l <;> simp [crossProj_apply, h.1, h.2]

/-- The chart `c` has as coordinates the position on `C`, read in the chart `e`, of the image by
`π`, and the two functions. -/
structure IsCrossCoordinates {M : Type*} [TopologicalSpace M] (C : Set M) (π : M → M)
    (a b : M → ℝ) (e c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) : Prop where
  /-- The map sends the chart to the part of the set in the other chart. -/
  mapsTo : MapsTo π c.source (e.source ∩ C)
  /-- In the other chart the set is on the axis. -/
  axis : ∀ z ∈ e.source, z ∈ C → crossProj (e z).val = (e z).val
  /-- The coordinates are the axis coordinate of the image and the functions. -/
  coord : ∀ y ∈ c.source,
    (c y).val 0 = (e (π y)).val 0 ∧ (c y).val 1 = b y ∧ (c y).val 2 = a y

namespace IsCrossCoordinates

variable {M : Type*} [TopologicalSpace M] {C : Set M} {π : M → M} {a b : M → ℝ}
  {e c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}

/-- Two points of the set in the chart with equal axis coordinate are equal. -/
theorem eq_of_coord (h : IsCrossCoordinates C π a b e c) {z w : M} (hz : z ∈ e.source ∩ C)
    (hw : w ∈ e.source ∩ C) (he : (e z).val 0 = (e w).val 0) : z = w := by
  refine e.injOn hz.1 hw.1 (Subtype.ext ?_)
  rw [← h.axis z hz.1 hz.2, ← h.axis w hw.1 hw.2]
  ext l
  simp [crossProj_apply, he]

/-- The images by the map agree exactly when the first coordinates do. -/
theorem map_eq_iff (h : IsCrossCoordinates C π a b e c) {z w : M} (hz : z ∈ c.source)
    (hw : w ∈ c.source) : π w = π z ↔ (c w).val 0 = (c z).val 0 := by
  rw [(h.coord z hz).1, (h.coord w hw).1]
  exact ⟨fun he => by rw [he], h.eq_of_coord (h.mapsTo hw) (h.mapsTo hz)⟩

/-- The map and the two functions send open sets of the chart to open sets. -/
theorem isOpen_image (h : IsCrossCoordinates C π a b e c) {A : Set M} (hA : IsOpen A)
    (hAc : A ⊆ c.source) :
    IsOpen {q : C × ℝ × ℝ | ∃ y ∈ A, π y = q.1 ∧ a y = q.2.1 ∧ b y = q.2.2} := by
  let g : C × ℝ × ℝ → E3 := fun q => crossProj (e q.1).val +
    (q.2.2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      q.2.1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hg : ∀ q, g q 0 = (e q.1).val 0 ∧ g q 1 = q.2.2 ∧ g q 2 = q.2.1 := fun q => by
    simp [g, crossProj_apply]
  let gH : C × ℝ × ℝ → EuclideanHalfSpace 3 := fun q => ⟨g q, (hg q).1.symm ▸ (e q.1).2⟩
  set B : Set (C × ℝ × ℝ) := Prod.fst ⁻¹' (Subtype.val ⁻¹' e.source)
  have hB : IsOpen B :=
    (e.open_source.preimage continuous_subtype_val).preimage continuous_fst
  have hgH : ContinuousOn gH B := by
    refine (𝓡∂ 3).isClosedEmbedding.isInducing.continuousOn_iff.2 ?_
    show ContinuousOn g B
    refine ContinuousOn.add (crossProj.continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn ?_))
      ((continuous_snd.snd.smul continuous_const).add
        (continuous_snd.fst.smul continuous_const)).continuousOn
    exact e.continuousOn.comp (continuous_subtype_val.comp continuous_fst).continuousOn
      fun q hq => hq
  refine isOpen_iff_mem_nhds.2 ?_
  rintro q ⟨y, hyA, hy1, hy2, hy3⟩
  obtain ⟨h0, h1, h2⟩ := h.coord y (hAc hyA)
  have hqB : q ∈ B := show (q.1 : M) ∈ e.source from hy1 ▸ (h.mapsTo (hAc hyA)).1
  have hgy : gH q = c y := by
    refine Subtype.ext (show g q = (c y).val from ?_)
    ext l
    fin_cases l
    · simpa [hy1, h0] using (hg q).1
    · simpa [hy3, h1] using (hg q).2.1
    · simpa [hy2, h2] using (hg q).2.2
  refine mem_of_superset ((hgH.isOpen_inter_preimage hB
    (c.isOpen_inter_preimage_symm hA)).mem_nhds ⟨hqB, ?_⟩) ?_
  · rw [mem_preimage, hgy]
    exact ⟨c.map_source (hAc hyA), by rwa [mem_preimage, c.left_inv (hAc hyA)]⟩
  rintro r ⟨hr, hrt, hrA⟩
  have hrs : c.symm (gH r) ∈ c.source := c.map_target hrt
  have hv : (c (c.symm (gH r))).val = g r := congrArg Subtype.val (c.right_inv hrt)
  obtain ⟨k0, k1, k2⟩ := h.coord _ hrs
  rw [hv, (hg r).1] at k0
  rw [hv, (hg r).2.1] at k1
  rw [hv, (hg r).2.2] at k2
  exact ⟨_, hrA, h.eq_of_coord (h.mapsTo hrs) ⟨hr, r.1.2⟩ k0.symm, k2.symm, k1.symm⟩

end IsCrossCoordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {U V : Set M} {a b : M → ℝ}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The interior of a manifold with charts over the half-space is where the first coordinate is
positive. -/
theorem mem_manifoldInterior_iff_chart_pos (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3))
    {x : M} (hx : x ∈ e.source) : x ∈ manifoldInterior 3 M ↔ 0 < (e x).val 0 := by
  have h : x ∈ manifoldBoundary 3 M ↔ (e x).val 0 = 0 := by
    rw [manifoldBoundary_eq_boundary, mem_boundary_iff_chart_zero e hx]
  rw [← not_iff_not, show ¬ x ∈ manifoldInterior 3 M ↔ x ∈ manifoldBoundary 3 M from Iff.rfl, h]
  exact ⟨fun h' => h'.not_gt, fun h' => le_antisymm (not_lt.1 h') (e x).2⟩

/-- At an interior point with independent differentials of two functions some chart has them as
its second and third coordinates. -/
theorem exists_transverseChart (hU : IsOpen U) (ha : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ a U) (hV : IsOpen V)
    (hb : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ b V) {p : M} (hpU : p ∈ U) (hpV : p ∈ V)
    (hpi : p ∈ manifoldInterior 3 M)
    (hb0 : ∃ w : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p w ≠ (0 : ℝ))
    (hind : ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p v = (0 : ℝ) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a p v ≠ (0 : ℝ)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, p ∈ e.source ∧
      e.source ⊆ U ∩ V ∩ manifoldInterior 3 M ∧
      ∀ y ∈ e.source, (e y).val 1 = b y ∧ (e y).val 2 = a y := by
  have hpb : p ∉ (𝓡∂ 3).boundary M := fun h => by
    rw [← manifoldBoundary_eq_boundary] at h
    exact h hpi
  obtain ⟨w, hw⟩ := hb0
  obtain ⟨e₀, he₀, hpe, hsub, heb⟩ := exists_levelChart hV hb hpV ⟨w, fun h => absurd h hpb, hw⟩
  set W : Set E3 :=
    (𝓡∂ 3).symm ⁻¹' (e₀.target ∩ e₀.symm ⁻¹' (U ∩ e₀.source)) ∩ {q | 0 < q 0}
  have hW : IsOpen W := ((e₀.isOpen_inter_preimage_symm (hU.inter e₀.open_source)).preimage
    (𝓡∂ 3).continuous_symm).inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
  set g : E3 → ℝ := a ∘ e₀.symm ∘ (𝓡∂ 3).symm
  have hWup : W ⊆ upperHalf := fun q hq => show (0 : ℝ) ≤ q 0 from hq.2.le
  have hg : ContDiffOn ℝ ∞ g W :=
    (ha.comp ((contMDiffOn_chart_symm_model he₀).mono fun q hq => ⟨hq.1.1, hWup hq⟩)
      fun q hq => hq.1.2.1).contDiffOn
  set q₀ := (e₀ p).val
  have hq₀ : q₀ ∈ W := by
    refine ⟨?_, (mem_manifoldInterior_iff_chart_pos e₀ hpe).1 hpi⟩
    show (𝓡∂ 3).symm q₀ ∈ e₀.target ∩ e₀.symm ⁻¹' (U ∩ e₀.source)
    rw [show (𝓡∂ 3).symm q₀ = e₀ p from (𝓡∂ 3).left_inv _]
    exact ⟨e₀.map_source hpe, by rw [mem_preimage, e₀.left_inv hpe]; exact ⟨hpU, hpe⟩⟩
  have hgd : HasFDerivAt g (fderiv ℝ g q₀) q₀ :=
    ((hg.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hq₀)).hasFDerivAt
  set L := fderiv ℝ g q₀
  -- the two differentials read in the chart
  have hval : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, E3) ∞ (fun y => (e₀ y).val) e₀.source :=
    (𝓡∂ 3).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he₀)
  set D := mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun y => (e₀ y).val) p
  have hD : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, E3) (fun y => (e₀ y).val) p D :=
    ((hval.contMDiffAt (e₀.open_source.mem_nhds hpe)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hbD : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p = (EuclideanSpace.proj (2 : Fin 3)).comp D :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasMFDerivAt.comp p hD).congr_of_eventuallyEq
      (eventuallyEq_of_mem (e₀.open_source.mem_nhds hpe) fun y hy => (heb y hy).symm)).mfderiv
  have hk : L (EuclideanSpace.single 0 1) ≠ 0 ∨ L (EuclideanSpace.single 1 1) ≠ 0 := by
    by_contra! h
    obtain ⟨v, hv, hva⟩ := hind
    have haD : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a p = L.comp D := by
      refine ((hgd.hasMFDerivAt.comp p hD).congr_of_eventuallyEq ?_).mfderiv
      filter_upwards [e₀.open_source.mem_nhds hpe] with y hy
      show a y = a (e₀.symm ((𝓡∂ 3).symm (e₀ y).val))
      rw [show (𝓡∂ 3).symm (e₀ y).val = e₀ y from (𝓡∂ 3).left_inv _, e₀.left_inv hy]
    have hL : ∀ u : E3, L u = u 2 * L (EuclideanSpace.single 2 1) := fun u => by
      have hu : u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 +
          u 2 • EuclideanSpace.single 2 (1 : ℝ) := by ext l; fin_cases l <;> simp
      conv_lhs => rw [hu]
      simp [h.1, h.2]
    rw [haD] at hva
    rw [hbD] at hv
    exact hva ((hL _).trans (mul_eq_zero_of_left hv _))
  obtain ⟨i, k, hijk, hk⟩ : ∃ i k : Fin 3, (∀ l, l = i ∨ l = 2 ∨ l = k) ∧
      L (EuclideanSpace.single k 1) ≠ 0 := by
    rcases hk with h | h
    exacts [⟨1, 0, by decide, h⟩, ⟨0, 1, by decide, h⟩]
  obtain ⟨A, hA⟩ := exists_equiv_coordinateMap i 2 k hijk L hk
  set K := 1 - q₀ i
  set W' := W ∩ {q : E3 | 0 < q i + K}
  have hW' : IsOpen W' :=
    hW.inter (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).add continuous_const))
  have hq₀' : q₀ ∈ W' := ⟨hq₀, by simp [K]⟩
  let F : E3 → E3 := fun q => !₂[q i + K, q 2, g q]
  have hF : ContDiffOn ℝ ∞ F (W' ∩ upperHalf) := contDiffOn_euclidean.2 fun l => by
    fin_cases l
    · simpa [F] using ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.add contDiffOn_const)
    · simpa [F] using (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
    · simpa [F] using hg.mono fun q hq => hq.1.1
  have hFd : HasFDerivWithinAt F (coordinateMap i 2 L) (W' ∩ upperHalf) q₀ :=
    (hasFDerivWithinAt_euclidean (𝕜 := ℝ)).2 fun l => by
      fin_cases l
      · have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivWithinAt
          (s := W' ∩ upperHalf) (x := q₀)).add_const K
        refine (this.congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;>
          simp [F, coordinateMap]
      · have := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivWithinAt
          (s := W' ∩ upperHalf) (x := q₀)
        refine (this.congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;>
          simp [F, coordinateMap]
      · refine (hgd.hasFDerivWithinAt.congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;> simp [F, coordinateMap]
  obtain ⟨e', hpe', hem, he'⟩ := exists_openPartialHomeomorph_halfSpace hW' hF
    (p := e₀ p) hq₀' A (hA ▸ hFd) fun q hq =>
      ⟨by simpa [F] using hq.1.2.le, by simpa [F] using iff_of_false hq.1.2.ne' hq.1.1.2.ne'⟩
  refine ⟨e₀.trans e', trans_mem_maximalAtlas he₀ hem, ⟨hpe, hpe'⟩, fun y hy => ?_,
    fun y hy => ?_⟩
  · have h := (he' (e₀ y) hy.2).1
    have h2 := h.1.1.2
    rw [mem_preimage, show (𝓡∂ 3).symm (e₀ y).val = e₀ y from (𝓡∂ 3).left_inv _,
      e₀.left_inv hy.1] at h2
    exact ⟨⟨h2.1, hsub hy.1⟩, (mem_manifoldInterior_iff_chart_pos e₀ hy.1).2 h.1.2⟩
  · rw [show (e₀.trans e') y = e' (e₀ y) from rfl, (he' (e₀ y) hy.2).2]
    refine ⟨by simpa [F] using heb y hy.1, ?_⟩
    show g (e₀ y).val = a y
    show a (e₀.symm ((𝓡∂ 3).symm (e₀ y).val)) = a y
    rw [show (𝓡∂ 3).symm (e₀ y).val = e₀ y from (𝓡∂ 3).left_inv _, e₀.left_inv hy.1]

/-- The common interior zeros of two functions that cross there have arcs. -/
theorem hasArcs_transverse_inter (hU : IsOpen U) (ha : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ a U)
    (hV : IsOpen V) (hb : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ b V)
    (hb0 : ∀ p ∈ {z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M,
      ∃ w : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p w ≠ (0 : ℝ))
    (hind : ∀ p ∈ {z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M,
      ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p v = (0 : ℝ) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a p v ≠ (0 : ℝ)) :
    HasArcs ↥({z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M) := by
  rintro ⟨p, hp⟩
  obtain ⟨e, -, hpe, hsub, he⟩ :=
    exists_transverseChart hU ha hV hb hp.1.1.1 hp.1.2.1 hp.2 (hb0 p hp) (hind p hp)
  set C : Set M := {z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M
  let ax : ℝ → E3 := fun t => t • EuclideanSpace.single 0 (1 : ℝ)
  have haxc : Continuous ax := by fun_prop
  have hax : ∀ y ∈ e.source, y ∈ C → ax ((e y).val 0) = (e y).val := fun y hy hC => by
    ext l
    fin_cases l <;> simp [ax, (he y hy).1, (he y hy).2, hC.1.1.2, hC.1.2.2]
  let J : Set ℝ := {t | 0 < t} ∩ (fun t => (𝓡∂ 3).symm (ax t)) ⁻¹' e.target
  have hJ : J ∈ 𝓝 ((e p).val 0) := by
    refine (isOpen_Ioi.inter (e.open_target.preimage
      ((𝓡∂ 3).continuous_symm.comp haxc))).mem_nhds
      ⟨(mem_manifoldInterior_iff_chart_pos e hpe).1 hp.2, ?_⟩
    show (𝓡∂ 3).symm (ax ((e p).val 0)) ∈ e.target
    rw [hax p hpe hp, show (𝓡∂ 3).symm (e p).val = e p from (𝓡∂ 3).left_inv _]
    exact e.map_source hpe
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.1 hJ
  let φ := OpenPartialHomeomorph.univBall ((e p).val 0) ε
  have hφs : ∀ s, s ∈ φ.source := fun s => by simp [φ]
  have hφJ : ∀ s, φ s ∈ J := fun s => hεJ (by
    simpa [φ, OpenPartialHomeomorph.univBall_target _ hε] using φ.map_source (hφs s))
  let pt : ℝ → M := fun s => e.symm ((𝓡∂ 3).symm (ax (φ s)))
  have hpts : ∀ s, pt s ∈ e.source ∧ (e (pt s)).val = ax (φ s) := fun s => by
    refine ⟨e.map_target (hφJ s).2, ?_⟩
    show (e (e.symm _)).val = _
    rw [e.right_inv (hφJ s).2]
    refine (𝓡∂ 3).right_inv ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa [ax] using (hφJ s).1.le
  have hptC : ∀ s, pt s ∈ C := fun s => by
    obtain ⟨hs, hv⟩ := hpts s
    refine ⟨⟨⟨(hsub hs).1.1, ?_⟩, (hsub hs).1.2, ?_⟩, (hsub hs).2⟩
    · rw [← (he _ hs).2, hv]; simp [ax]
    · rw [← (he _ hs).1, hv]; simp [ax]
  have hco : ∀ s, (e (pt s)).val 0 = φ s := fun s => by rw [(hpts s).2]; simp [ax]
  refine ⟨fun s => ⟨pt s, hptC s⟩, .of_continuous_injective_isOpenMap ?_ (fun s t h => ?_)
    fun A hA => ?_, 0, Subtype.ext ?_⟩
  · exact (e.symm.continuousOn.comp_continuous ((𝓡∂ 3).continuous_symm.comp (haxc.comp
      (φ.continuousOn.comp_continuous continuous_id hφs))) fun s => (hφJ s).2).subtype_mk _
  · refine φ.injOn (hφs s) (hφs t) ?_
    rw [← hco, ← hco, show pt s = pt t from congrArg Subtype.val h]
  · rw [show (fun s => (⟨pt s, hptC s⟩ : C)) '' A = Subtype.val ⁻¹'
      (e.source ∩ (fun y => (e y).val 0) ⁻¹' (φ '' A)) from ?_]
    · exact ((((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).comp_continuousOn
        e.continuousOn).isOpen_inter_preimage e.open_source
          (φ.isOpen_image_of_subset_source hA fun s _ => hφs s)).preimage continuous_subtype_val
    ext ⟨y, hyC⟩
    refine ⟨fun ⟨s, hs, h⟩ => ?_, fun ⟨hy, s, hs, h⟩ => ⟨s, hs, Subtype.ext ?_⟩⟩
    · obtain rfl : pt s = y := congrArg Subtype.val h
      exact ⟨(hpts s).1, s, hs, (hco s).symm⟩
    · refine e.injOn (hpts s).1 hy (Subtype.ext ?_)
      rw [(hpts s).2, ← hax y hy hyC, h]
  · refine e.injOn (hpts 0).1 hpe (Subtype.ext ?_)
    rw [(hpts 0).2, ← hax p hpe hp, show φ 0 = (e p).val 0 from
      OpenPartialHomeomorph.univBall_apply_zero _ _]

/-- The common interior zeros of two functions that cross there are a retract of a neighbourhood,
and the retraction with the two functions is a chart round each of them. -/
theorem exists_crossRetraction [T2Space M] [SigmaCompactSpace M] (hU : IsOpen U)
    (ha : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ a U) (hV : IsOpen V)
    (hb : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ b V)
    (hC : IsCompact ({z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M))
    (hb0 : ∀ p ∈ {z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M,
      ∃ w : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p w ≠ (0 : ℝ))
    (hind : ∀ p ∈ {z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M,
      ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p v = (0 : ℝ) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a p v ≠ (0 : ℝ)) :
    ∃ (π : M → M) (N : Set M),
      IsRetractionOn ({z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M)
        (fun _ _ => True) π N ∧
      ∀ p ∈ {z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M,
        ∃ e c : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
          c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M ∧ p ∈ c.source ∧
          c.source ⊆ N ∩ (U ∩ V ∩ manifoldInterior 3 M) ∧
          IsCrossCoordinates ({z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M)
            π a b e c := by
  set C := {z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M
  choose e he hpe hesub heq using fun p : C =>
    exists_transverseChart hU ha hV hb p.2.1.1.1 p.2.1.2.1 p.2.2 (hb0 p p.2) (hind p p.2)
  have heC : ∀ (p : C), ∀ z ∈ (e p).source, z ∈ C ↔ crossProj (e p z).val = (e p z).val :=
    fun p z hz => by
      rw [crossProj_eq_self_iff, (heq p z hz).1, (heq p z hz).2]
      exact ⟨fun h => ⟨h.1.2.2, h.1.1.2⟩, fun h => ⟨⟨⟨(hesub p hz).1.1, h.2⟩,
        (hesub p hz).1.2, h.1⟩, (hesub p hz).2⟩⟩
  have hPP : ∀ q, crossProj (crossProj q) = crossProj q := fun q =>
    crossProj_eq_self_iff.2 ⟨by simp [crossProj_apply], by simp [crossProj_apply]⟩
  have hPH : ∀ q ∈ upperHalf, crossProj q ∈ upperHalf := fun q hq =>
    show (0 : ℝ) ≤ crossProj q 0 by rw [crossProj_apply, if_pos rfl]; exact hq
  obtain ⟨π, N, hπ, hCN⟩ := exists_smooth_retraction_near (T := C) (R := fun _ _ => True) hC
    subset_rfl fun x hx => ⟨⟨e ⟨x, hx⟩, crossProj, he _, hPP, hPH, heC _, fun z _ =>
      ⟨univ, convex_univ, mem_univ _, fun w _ => iff_of_true trivial (mem_univ _)⟩⟩, hpe _⟩
  refine ⟨π, N, hπ, fun p hp => ?_⟩
  set d := e ⟨p, hp⟩
  set τ : M → E3 := fun y =>
    b y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      a y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let L : E3 →L[ℝ] E3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single 1 1) +
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 2 1)
  have hτ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, E3) ∞ τ (U ∩ V ∩ manifoldInterior 3 M) :=
    ((hb.mono fun y hy => hy.1.2).smul contMDiffOn_const).add
      ((ha.mono fun y hy => hy.1.1).smul contMDiffOn_const)
  have hL0 : ∀ v, L v 0 = 0 := fun v => by simp [L]
  obtain ⟨c, hc, hpc, hcsub, hπc, hcval⟩ := hπ.exists_chart_complement (he _) crossProj hPP hPH
    (heC _) ((hU.inter hV).inter isOpen_manifoldInterior) hτ (hpe ⟨p, hp⟩) hp (hCN hp)
    ⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2⟩ (L := L)
    (by
      refine L.hasFDerivWithinAt.congr (fun q hq => ?_) ?_
      · show τ (d.symm ((𝓡∂ 3).symm q)) = L q
        have hv := chart_symm_model_symm (e := d) hq.2 hq.1.1
        have := heq ⟨p, hp⟩ _ (d.map_target hq.1.1)
        rw [hv] at this
        simp [τ, L, this.1, this.2]
      · show τ (d.symm ((𝓡∂ 3).symm (d p).val)) = L (d p).val
        rw [show (𝓡∂ 3).symm (d p).val = d p from (𝓡∂ 3).left_inv _, d.left_inv (hpe _)]
        simp [τ, L, (heq ⟨p, hp⟩ p (hpe _)).1, (heq ⟨p, hp⟩ p (hpe _)).2, d])
    (fun a' v h => by
      ext l
      have := congrArg (fun q : E3 => q l) h
      fin_cases l
      · simpa using hL0 v
      · simpa [crossProj_apply] using this
      · simpa [crossProj_apply] using this)
    (fun v h => crossProj_eq_self_iff.2
      ⟨by simpa [L] using congrArg (fun q : E3 => q 1) h,
        by simpa [L] using congrArg (fun q : E3 => q 2) h⟩)
    fun y hy hry => by
      have h1 := (mem_manifoldInterior_iff_chart_pos d hry).1 (hπ.mem y hy.2).2
      have h2 := (mem_manifoldInterior_iff_chart_pos d hy.1.1).1 hy.1.2.2
      have h3 : (crossProj (d (π y)).val + τ y) 0 = (d (π y)).val 0 := by simp [τ, crossProj_apply]
      rw [h3]
      exact ⟨h1.le, iff_of_false h1.ne' h2.ne'⟩
  refine ⟨d, c, hc, hpc, fun y hy => ⟨(hcsub hy).2, (hcsub hy).1.2⟩,
    fun y hy => ⟨hπc hy, hπ.mem y (hcsub hy).2⟩, fun z hz h => (heC _ z hz).1 h, fun y hy => ?_⟩
  rw [hcval y hy]
  simp [τ, crossProj_apply, d]

end Canon
