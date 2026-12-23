/-
On a nice surface every family of bad curves has one whose outer side reaches an edge.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Sides
import Mathlib.Topology.Connected.Clopen

/-!
# The regions of `R₊` and `R₋` outside a family of curves

For a family of curves in the interior of `R₊` or of `R₋`, some side of one of them is joined to
an edge outside the family.  If the surface is nice, this can be the side `-σ`: for one curve this
is boundary-coherence, and two curves with parallel coorientations bound an annulus, whose interior
is a whole region, so their sides `-σ` are never in one region.

## Main results

* `Sutured.GoodSurface.not_joinedIn_sides`: the like sides of two parallel curves lie in different
  regions.
* `Sutured.GoodSurface.hasReachingCurves_of_isNice`: nice surfaces have reaching curves.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology

noncomputable section

namespace Sutured.GoodSurface

attribute [local instance] boundaryCharts curveCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The point `q` is joined to an edge of the annuli inside the part of sign `σ`, outside `X`. -/
def ReachesEdge (γ : SuturedManifold o) (σ : ℤˣ) (X : Set M) (q : M) : Prop :=
  ∃ e ∈ signedPart γ σ ∩ γ.annuli, JoinedIn (signedPart γ σ \ X) q e

theorem ReachesEdge.of_joinedIn {σ : ℤˣ} {X : Set M} {q q' : M}
    (h' : ReachesEdge γ σ X q') (h : JoinedIn (signedPart γ σ \ X) q q') :
    ReachesEdge γ σ X q :=
  let ⟨e, he, hj⟩ := h'
  ⟨e, he, h.trans hj⟩

theorem signedPart_subset_surfaceR (σ : ℤˣ) : signedPart γ σ ⊆ γ.surfaceR := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [SuturedManifold.surfaceR]

theorem mem_connectedComponentIn_surfaceR {σ : ℤˣ} {a b : M}
    (h : JoinedIn (signedPart γ σ) a b) : b ∈ connectedComponentIn γ.surfaceR a := by
  refine (isPreconnected_range h.somePath.continuous).subset_connectedComponentIn
    ⟨0, h.somePath.source⟩ ?_ ⟨1, h.somePath.target⟩
  rintro _ ⟨r, rfl⟩
  exact signedPart_subset_surfaceR σ (h.somePath_mem r)

/-- A component of `R(γ)` that meets a part lies in it. -/
theorem connectedComponentIn_surfaceR_subset {σ : ℤˣ} {a : M} (ha : a ∈ signedPart γ σ) :
    connectedComponentIn γ.surfaceR a ⊆ signedPart γ σ := by
  have ha' : a ∈ γ.surfaceR := signedPart_subset_surfaceR σ ha
  have h := isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    γ.isClosed_rPlus γ.isClosed_rMinus (connectedComponentIn_subset γ.surfaceR a)
    (by rw [γ.disjoint_rPlus_rMinus.inter_eq, inter_empty])
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp only [signedPart_one, signedPart_neg_one] at *
  · exact h.resolve_right fun h =>
      disjoint_left.1 γ.disjoint_rPlus_rMinus ha (h (mem_connectedComponentIn ha'))
  · exact h.resolve_left fun h =>
      disjoint_left.1 γ.disjoint_rPlus_rMinus (h (mem_connectedComponentIn ha')) ha

/-- Whether a point reaches an edge outside a closed set is locally constant. -/
theorem eventually_reachesEdge_iff {σ : ℤˣ} {X : Set M} (hX : IsClosed X) {q : M}
    (hq : q ∈ signedPart γ σ \ X) :
    ∀ᶠ q' in 𝓝[signedPart γ σ \ X] q, ReachesEdge γ σ X q ↔ ReachesEdge γ σ X q' := by
  have hqb := signedPart_subset_boundary σ hq.1
  rw [eventually_nhdsWithin_iff]
  by_cases hA : q ∈ γ.annuli
  · obtain ⟨i, z, hiz⟩ := eq_edge_of_mem hq.1 hA
    subst hiz
    obtain ⟨W, hW, L, hL, hWL⟩ := mem_nhds_prod_iff.1
      ((hX.isOpen_compl.preimage (γ.collar i).contMDiff.continuous).mem_nhds hq.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hL
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1
      ((γ.isLocalDiffeomorph_collarToBoundary i).isOpenMap _
        (isOpen_interior.prod (Metric.isOpen_ball (x := ((σ : ℤ) : ℝ)) (ε := δ)) :
          IsOpen (interior W ×ˢ Metric.ball ((σ : ℤ) : ℝ) δ)))
    have hzU : γ.collarToBoundary i (z, ((σ : ℤ) : ℝ)) ∈ Subtype.val ⁻¹' U := by
      rw [hUeq]
      exact mem_image_of_mem _ ⟨mem_interior_iff_mem_nhds.2 hW, Metric.mem_ball_self hδ⟩
    filter_upwards [hU.mem_nhds hzU] with q' hq'U hq'
    refine iff_of_true ⟨_, ⟨hq.1, hA⟩, JoinedIn.refl hq⟩ ?_
    have hmem : (⟨q', signedPart_subset_boundary σ hq'.1⟩ : (𝓡∂ 3).boundary M) ∈
        Subtype.val ⁻¹' U := hq'U
    rw [hUeq] at hmem
    obtain ⟨⟨w, r⟩, ⟨hw, hr⟩, he⟩ := hmem
    have he' : γ.collar i (w, r) = q' := congrArg Subtype.val he
    set J := Metric.ball ((σ : ℤ) : ℝ) δ ∩ (LinearMap.mulLeft ℝ ((σ : ℤ) : ℝ)) ⁻¹' Ici 1
    have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have hJ : IsPathConnected J := ((convex_ball _ _).inter
      ((convex_Ici 1).linear_preimage _)).isPathConnected
        ⟨_, Metric.mem_ball_self hδ, hσ.ge⟩
    refine ⟨γ.collar i (w, ((σ : ℤ) : ℝ)), ⟨(collar_mem_signedPart_iff σ i _).2 hσ.ge,
      mem_iUnion.2 ⟨i, mem_image_of_mem _ (show ((σ : ℤ) : ℝ) ∈ Icc (-1 : ℝ) 1 by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp)⟩⟩, ?_⟩
    rw [← he'] at hq' ⊢
    refine ((hJ.joinedIn r ⟨hr, (collar_mem_signedPart_iff σ i _).1 hq'.1⟩ _
      ⟨Metric.mem_ball_self hδ, hσ.ge⟩).map (f := fun r => γ.collar i (w, r))
      ((γ.collar i).contMDiff.continuous.comp (continuous_const.prodMk continuous_id))).mono ?_
    rintro _ ⟨u, ⟨hu, hu1⟩, rfl⟩
    exact ⟨(collar_mem_signedPart_iff σ i _).2 hu1, hWL ⟨interior_subset hw, hball hu⟩⟩
  · have := locallyPathConnectedSpace_boundary_manifold (M := M)
    have hq0 : (⟨q, hqb⟩ : (𝓡∂ 3).boundary M) ∈ Subtype.val ⁻¹' (openPart γ σ \ X) :=
      ⟨⟨hq.1, hA⟩, hq.2⟩
    obtain ⟨U, hU, hUeq⟩ :=
      isOpen_induced_iff.1 ((isOpen_preimage_openPart_diff (σ := σ) (γ := γ) hX).pathComponentIn
        ⟨q, hqb⟩)
    have hzU : (⟨q, hqb⟩ : (𝓡∂ 3).boundary M) ∈ Subtype.val ⁻¹' U := by
      rw [hUeq]
      exact mem_pathComponentIn_self hq0
    filter_upwards [hU.mem_nhds hzU] with q' hq'U hq'
    have hmem : (⟨q', signedPart_subset_boundary σ hq'.1⟩ : (𝓡∂ 3).boundary M) ∈
        Subtype.val ⁻¹' U := hq'U
    rw [hUeq] at hmem
    have hj : JoinedIn (signedPart γ σ \ X) q q' := by
      refine (JoinedIn.map hmem continuous_subtype_val).mono ?_
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hu.1.1, hu.2⟩
    exact ⟨fun h => h.of_joinedIn hj.symm, fun h => h.of_joinedIn hj⟩

/-- A connected set in a part outside `X` with an edge point reaches the edges everywhere. -/
theorem reachesEdge_of_isPreconnected {σ : ℤˣ} {X K : Set M} (hX : IsClosed X)
    (hK : IsPreconnected K) (hsub : K ⊆ signedPart γ σ \ X) {a : M} (ha : a ∈ K)
    (haA : a ∈ γ.annuli) {q : M} (hq : q ∈ K) : ReachesEdge γ σ X q := by
  refine (hK.induction₂' (fun u v => ReachesEdge γ σ X u ↔ ReachesEdge γ σ X v) (fun u hu => ?_)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) ha hq).1 ⟨a, ⟨(hsub ha).1, haA⟩, JoinedIn.refl (hsub ha)⟩
  exact (eventually_reachesEdge_iff hX (hsub hu)).filter_mono (nhdsWithin_mono _ hsub) |>.mono
    fun v hv => ⟨hv, hv.symm⟩

variable (S : DecomposingSurface γ)

theorem mem_connectedComponent_of_curve_eq {x y : (𝓡∂ 2).boundary S.Surface}
    (h : curve S y = curve S x) : y ∈ connectedComponent x :=
  (isEmbedding_curvePoint S).injective.mem_set_image.1 (h ▸ mem_curve_self S y :)

/-- The segment of the fibre from a curve point to a side point stays in the part. -/
theorem joinedIn_curvePoint_sidePoint {σ : ℤˣ} (ε : ℤˣ) {x : (𝓡∂ 2).boundary S.Surface}
    (hx : curvePoint S x ∈ openPart γ σ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    JoinedIn (signedPart γ σ) (curvePoint S x) (sidePoint S ε x t) := by
  have h := joinedIn_of_continuousOn (c := sidePoint S ε x) (G := signedPart γ σ) ht.1.le
    (S.isDecomposingTube.1.continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).continuousOn
    fun r hr => (tube_mem_openPart S hx (by
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        constructor <;> simp <;> linarith [hr.1, hr.2, ht.2])).1
  simpa [sidePoint, curvePoint] using h

/-- The component of the trace in a component of `R(γ)` at a curve point is the curve. -/
theorem connectedComponentIn_trace {σ : ℤˣ} {x : (𝓡∂ 2).boundary S.Surface}
    (hx : curve S x ⊆ openPart γ σ) {v : M}
    (hv : curvePoint S x ∈ connectedComponentIn γ.surfaceR v) :
    connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) (curvePoint S x) =
      curve S x := by
  have hsub : curve S x ⊆ S.carrier ∩ connectedComponentIn γ.surfaceR v := by
    rw [connectedComponentIn_eq hv]
    exact subset_inter (fun q hq => (curve_subset S x hq).1)
      ((isPreconnected_curve S x).subset_connectedComponentIn (mem_curve_self S x)
        fun q hq => signedPart_subset_surfaceR σ (hx hq).1)
  refine (subset_curve S isPreconnected_connectedComponentIn (fun q hq => ?_)
    (mem_connectedComponentIn (hsub (mem_curve_self S x)))).antisymm
    ((isPreconnected_curve S x).subset_connectedComponentIn (mem_curve_self S x) hsub)
  obtain ⟨hc, hV⟩ := connectedComponentIn_subset _ _ hq
  refine ⟨hc, ?_⟩
  rw [γ.boundary_eq]
  exact Or.inl (Or.inl (connectedComponentIn_subset γ.surfaceR v hV))

theorem sUnion_subset_carrier {F : Set (Set M)} (hF : ∀ C ∈ F, ∃ x, curve S x = C) :
    ⋃₀ F ⊆ S.carrier := by
  refine sUnion_subset fun C hC q hq => ?_
  obtain ⟨x, rfl⟩ := hF C hC
  exact (curve_subset S x hq).1

theorem openPart_diff_carrier_subset {σ : ℤˣ} {X : Set M} (hX : X ⊆ S.carrier) :
    openPart γ σ \ S.carrier ⊆ signedPart γ σ \ X :=
  sdiff_subset_sdiff (openPart_subset σ) hX

/-- Some side of a curve of a family in a part reaches an edge outside the family. -/
theorem exists_side_reachesEdge (hγ : γ.IsBalanced) {σ : ℤˣ} {F : Set (Set M)}
    (hF : ∀ C ∈ F, ∃ x, curve S x = C ∧ curve S x ⊆ openPart γ σ) (hne : F.Nonempty) :
    ∃ (x : (𝓡∂ 2).boundary S.Surface) (ε : ℤˣ) (t : ℝ), curve S x ∈ F ∧ t ∈ Ioc (0 : ℝ) 1 ∧
      ReachesEdge γ σ (⋃₀ F) (sidePoint S ε x t) := by
  obtain ⟨C, hC⟩ := hne
  obtain ⟨x, rfl, hx⟩ := hF C hC
  obtain ⟨e, he, hj⟩ := exists_joinedIn_edge hγ (hx (mem_curve_self S x))
  have heF : e ∉ ⋃₀ F := by
    rintro ⟨D, hD, heD⟩
    obtain ⟨y, rfl, hy⟩ := hF D hD
    exact (hy heD).2 he.2
  obtain ⟨y, ε, t, hy, ht, hjy⟩ := exists_side_of_path S (signedPart_subset_boundary σ)
    (fun D hD => ⟨(hF D hD).choose, (hF D hD).choose_spec.1⟩)
    ((finite_curves S).subset fun D hD => ⟨(hF D hD).choose, (hF D hD).choose_spec.1⟩)
    hj.symm heF ⟨_, hC, mem_curve_self S x⟩
  exact ⟨y, ε, t, hy, ht, e, he, hjy.symm⟩

/-- For one boundary-coherent curve the outer side reaches an edge. -/
theorem reachesEdge_of_isNice (hS : S.IsNice) {σ : ℤˣ} {x : (𝓡∂ 2).boundary S.Surface}
    (hx : curve S x ⊆ openPart γ σ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (h : ReachesEdge γ σ (curve S x) (sidePoint S σ x t)) :
    ReachesEdge γ σ (curve S x) (sidePoint S (-σ) x 1) := by
  have hq0 := hx (mem_curve_self S x)
  have hv : curvePoint S x ∈ γ.surfaceR := signedPart_subset_surfaceR σ hq0.1
  set V := connectedComponentIn γ.surfaceR (curvePoint S x) with hVdef
  have hVσ : V ⊆ signedPart γ σ := connectedComponentIn_surfaceR_subset hq0.1
  have hcarrier : curve S x ⊆ S.carrier := fun q hq => (curve_subset S x hq).1
  have hside : ∀ (ε : ℤˣ) {r : ℝ}, r ∈ Ioc (0 : ℝ) 1 → sidePoint S ε x r ∈ V \ curve S x :=
    fun ε r hr => ⟨mem_connectedComponentIn_surfaceR (joinedIn_curvePoint_sidePoint S ε hq0 hr),
      fun hq => (sidePoint_mem S hx mem_connectedComponent hr).2 (hcarrier hq)⟩
  have hp := hside (-σ) (right_mem_Ioc.2 zero_lt_one)
  set U := connectedComponentIn (V \ curve S x) (sidePoint S (-σ) x 1)
  by_cases hU : Disjoint U γ.annuli
  swap
  · obtain ⟨a, ha, haA⟩ := not_disjoint_iff.1 hU
    exact reachesEdge_of_isPreconnected (isCompact_curve S x).isClosed
      isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_left hVσ)) ha haA
      (mem_connectedComponentIn hp)
  exfalso
  obtain ⟨e, he, hj⟩ := h
  have heV : e ∈ V := mem_connectedComponentIn_surfaceR
    ((joinedIn_curvePoint_sidePoint S σ hq0 ht).trans (hj.mono sdiff_subset))
  have hy : curvePoint S x ∈ S.carrier ∩ V :=
    ⟨(curve_subset S x (mem_curve_self S x)).1, mem_connectedComponentIn hv⟩
  have hcomp := connectedComponentIn_trace S hx (v := curvePoint S x) hy.2
  have hcoh := (hS.2 _ hv _ hy (hcomp.symm ▸ nonempty_homeomorph_curve S x)).1
  rw [hcomp] at hcoh
  have hpoints := hcoh ⟨e, heV, he.2⟩ _ hp hU
  have hsign : (open Classical in if sidePoint S (-σ) x 1 ∈ γ.rPlus then (1 : ℤˣ) else -1) = σ := by
    have := hVσ hp.1
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact if_pos (by simpa using this)
    · exact if_neg fun h => disjoint_left.1 γ.disjoint_rPlus_rMinus h (by simpa using this)
  rw [hsign] at hpoints
  obtain ⟨δ, hδ, hin⟩ := hpoints x.1 (mem_curve_self S x)
  have hr : min (δ / 2) 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩
  have hsU : sidePoint S σ x (min (δ / 2) 1) ∈ U :=
    hin _ ⟨hr.1, (min_le_left _ _).trans_lt (by linarith)⟩
  have hj' : JoinedIn (signedPart γ σ \ curve S x) (sidePoint S σ x (min (δ / 2) 1)) e :=
    ((joinedIn_side S σ hx mem_connectedComponent mem_connectedComponent hr ht).mono
      (openPart_diff_carrier_subset S hcarrier)).trans hj
  refine disjoint_left.1 hU ?_ he.2
  rw [show U = _ from connectedComponentIn_eq hsU]
  refine (isPreconnected_range hj'.somePath.continuous).subset_connectedComponentIn
    ⟨0, hj'.somePath.source⟩ ?_ ⟨1, hj'.somePath.target⟩
  rintro _ ⟨r, rfl⟩
  refine ⟨?_, (hj'.somePath_mem r).2⟩
  rw [hVdef, connectedComponentIn_eq (hside σ hr).1]
  exact (isPreconnected_range hj'.somePath.continuous).subset_connectedComponentIn
    ⟨0, hj'.somePath.source⟩ (range_subset_iff.2 fun u =>
      signedPart_subset_surfaceR σ (hj'.somePath_mem u).1) ⟨r, rfl⟩

omit [CompactSpace M] [T2Space M] in
/-- The open annulus between the ends of an embedded annulus is open in the boundary. -/
theorem exists_isOpen_inter_boundary (e : C(Circle × unitInterval, M)) (he : IsEmbedding e)
    (hb : range e ⊆ (𝓡∂ 3).boundary M) :
    ∃ U : Set M, IsOpen U ∧ U ∩ (𝓡∂ 3).boundary M =
      e '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  let g : Circle × ↥(Ioo (0 : ℝ) 1) → (𝓡∂ 3).boundary M := fun p =>
    ⟨e (p.1, ⟨p.2.1, Ioo_subset_Icc_self p.2.2⟩), hb (mem_range_self _)⟩
  have hg : Continuous g := (e.continuous.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _
  have hinj : Injective g := fun p q h => by
    have := he.injective (congrArg Subtype.val h)
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    exact Prod.ext this.1 (Subtype.ext this.2)
  have hopen : IsOpenMap g := Brouwer.isOpenMap_of_continuous_of_injective
    (E := EuclideanSpace ℝ (Fin 1) × ℝ) (F := EuclideanSpace ℝ (Fin 2)) (by simp) continuous_id
    injective_id
    (fun p =>
      have : Nonempty ↥(Ioo (0 : ℝ) 1) := ⟨p.2⟩
      ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _),
        mem_chart_source _ _, by simp⟩)
    (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ _⟩) hg hinj
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hopen.isOpen_range
  refine ⟨U, hU, ?_⟩
  ext q
  constructor
  · rintro ⟨hqU, hqb⟩
    have : (⟨q, hqb⟩ : (𝓡∂ 3).boundary M) ∈ range g := hUeq ▸ hqU
    obtain ⟨⟨z, r⟩, hzr⟩ := this
    exact ⟨(z, ⟨r.1, Ioo_subset_Icc_self r.2⟩), r.2, congrArg Subtype.val hzr⟩
  · rintro ⟨⟨z, r⟩, hr, rfl⟩
    have : g (z, ⟨r, hr⟩) ∈ Subtype.val ⁻¹' U := by rw [hUeq]; exact mem_range_self _
    exact ⟨this, hb (mem_range_self _)⟩

/-- A curve that is an end of an embedded annulus does not have both sides in the annulus. -/
theorem false_of_sides_subset_range (e : C(Circle × unitInterval, M)) (he : IsEmbedding e)
    (hb : range e ⊆ (𝓡∂ 3).boundary M) {k : unitInterval} (hk : k = 0 ∨ k = 1)
    {x : (𝓡∂ 2).boundary S.Surface} (hC : e '' {p | p.2 = k} = curve S x)
    (hsides : ∀ s ∈ Icc (-1 : ℝ) 1, S.tube (x.1, s) ∈ range e) : False := by
  obtain ⟨⟨z, k'⟩, (rfl : k' = k), hz⟩ := hC.symm ▸ mem_curve_self S x
  have hev := (e.continuous.tendsto (z, k')).eventually (hz.symm ▸ eventually_exists_tube S x
    ((isOpen_connectedComponent_boundary S x).mem_nhds mem_connectedComponent) one_pos)
  obtain ⟨W₀, hW₀, L₀, hL₀, hWL⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hL₀
  have : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  set W := connectedComponentIn (interior W₀) z
  have hzi : z ∈ interior W₀ := mem_interior_iff_mem_nhds.2 hW₀
  have hWn : W ∈ 𝓝 z := isOpen_interior.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzi)
  set B : Set (Circle × unitInterval) := W ×ˢ {r | r ∈ Metric.ball k' δ ∧ r ≠ k'}
  have hBc : IsPreconnected B := by
    refine isPreconnected_connectedComponentIn.prod
      (IsInducing.subtypeVal.isPreconnected_image.1 ?_)
    rcases hk with rfl | rfl
    · convert ((convex_ball (0 : ℝ) δ).inter (convex_Ioc 0 1)).isPreconnected using 1
      ext r
      constructor
      · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩
        exact ⟨hu, lt_of_le_of_ne u.2.1 fun h => hu0 (Subtype.ext h.symm), u.2.2⟩
      · rintro ⟨hr, hr0, hr1⟩
        exact ⟨⟨r, hr0.le, hr1⟩, ⟨hr, fun h => hr0.ne' (congrArg Subtype.val h)⟩, rfl⟩
    · convert ((convex_ball (1 : ℝ) δ).inter (convex_Ico 0 1)).isPreconnected using 1
      ext r
      constructor
      · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩
        exact ⟨hu, u.2.1, lt_of_le_of_ne u.2.2 fun h => hu0 (Subtype.ext h)⟩
      · rintro ⟨hr, hr0, hr1⟩
        exact ⟨⟨r, hr0, hr1.le⟩, ⟨hr, fun h => hr1.ne (congrArg Subtype.val h)⟩, rfl⟩
  have hsub : ∀ p ∈ B, e p ∈ S.tube '' {q | 0 < q.2} ∪ S.tube '' {q | q.2 < 0} := by
    rintro ⟨w, r⟩ ⟨hw, hr, hrk⟩
    obtain ⟨y, hy, s, -, hys⟩ := hWL
      ⟨interior_subset (connectedComponentIn_subset _ _ hw), hball hr⟩ (hb (mem_range_self _))
    have hs : s ≠ 0 := by
      rintro rfl
      have : e (w, r) ∈ e '' {p | p.2 = k'} := hC.symm ▸ hys ▸ mem_image_of_mem (curvePoint S) hy
      exact hrk ((he.injective.mem_set_image).1 this)
    rcases lt_or_gt_of_ne hs with h | h
    · exact Or.inr ⟨(y.1, s), h, hys⟩
    · exact Or.inl ⟨(y.1, s), h, hys⟩
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → S.tube (x.1, s) ∈ e '' B := by
    have hmap : e '' (W ×ˢ Metric.ball k' δ) ∈ 𝓝[range e] curvePoint S x := by
      rw [← hz, ← he.isInducing.map_nhds_eq]
      exact image_mem_map (prod_mem_nhds hWn (Metric.ball_mem_nhds _ hδ))
    have hI : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Icc (-1 : ℝ) 1 := Icc_mem_nhds (by norm_num) one_pos
    have ht : Tendsto (fun s => S.tube (x.1, s)) (𝓝 0) (𝓝[range e] curvePoint S x) :=
      tendsto_nhdsWithin_iff.2
        ⟨(S.isDecomposingTube.1.continuous.comp (continuous_const.prodMk continuous_id)).tendsto 0,
          hI.mono hsides⟩
    filter_upwards [ht hmap] with s hs hs0
    obtain ⟨⟨w, r⟩, ⟨hw, hr⟩, hwr⟩ := hs
    refine ⟨(w, r), ⟨hw, hr, fun h => tube_notMem_carrier S x.1 hs0 ?_⟩, hwr⟩
    have hmem : S.tube (x.1, s) ∈ curve S x := hC ▸ ⟨(w, r), h, hwr⟩
    exact (curve_subset S x hmem).1
  obtain ⟨s, hs, hs0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨s', hs', hs'0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
  obtain ⟨q, -, ⟨a, ha, hqa⟩, b, hbn, hqb⟩ :=
    hBc.image e e.continuous.continuousOn (S.tube '' {q | 0 < q.2}) (S.tube '' {q | q.2 < 0})
      (S.isDecomposingTube.2.1.isOpenMap _ (isOpen_lt continuous_const continuous_snd))
      (S.isDecomposingTube.2.1.isOpenMap _ (isOpen_lt continuous_snd continuous_const))
      (image_subset_iff.2 hsub)
      ⟨_, hs (ne_of_gt hs0), (x.1, s), hs0, rfl⟩ ⟨_, hs' (ne_of_lt hs'0), (x.1, s'), hs'0, rfl⟩
  obtain rfl := S.isDecomposingTube.2.1.injective (hqa.trans hqb.symm)
  exact lt_asymm (a := (0 : ℝ)) ha hbn

/-- If the curves `a` and `b` bound an annulus into which the side `-σ` of `a` and the side `σ` of
`b` point, then their sides `-σ` lie in different regions. -/
theorem false_of_pointsInto {σ : ℤˣ} {a b : (𝓡∂ 2).boundary S.Surface}
    (ha : curve S a ⊆ openPart γ σ) (hb : curve S b ⊆ openPart γ σ)
    (e : C(Circle × unitInterval, M)) (he : IsEmbedding e)
    (heb : range e ⊆ (𝓡∂ 3).boundary M) {k : unitInterval} (hk : k = 0 ∨ k = 1)
    (hkb : e '' {p | p.2 = k} = curve S b)
    (hends : e '' {p | p.2 = 0} ∪ e '' {p | p.2 = 1} = curve S a ∪ curve S b)
    (hin : PointsInto S.tube (curve S a) (range e) (-σ))
    (hout : PointsInto S.tube (curve S b) (range e) σ) {t t' : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (ht' : t' ∈ Ioc (0 : ℝ) 1)
    (hj : JoinedIn (signedPart γ σ \ (curve S a ∪ curve S b)) (sidePoint S (-σ) a t)
      (sidePoint S (-σ) b t')) : False := by
  obtain ⟨U, hU, hUeq⟩ := exists_isOpen_inter_boundary e he heb
  have hcar : curve S a ∪ curve S b ⊆ S.carrier :=
    union_subset (fun q hq => (curve_subset S a hq).1) fun q hq => (curve_subset S b hq).1
  have hA : ∀ q ∈ range e, q ∉ curve S a ∪ curve S b → q ∈ U := by
    rintro _ ⟨⟨z, r⟩, rfl⟩ hq
    rw [← hends] at hq
    have : e (z, r) ∈ e '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} := by
      refine ⟨_, ⟨lt_of_le_of_ne r.2.1 fun h => hq (Or.inl ⟨_, Subtype.ext h.symm, rfl⟩),
        lt_of_le_of_ne r.2.2 fun h => hq (Or.inr ⟨_, Subtype.ext h, rfl⟩)⟩, rfl⟩
    exact (hUeq.symm ▸ this : e (z, r) ∈ U ∩ (𝓡∂ 3).boundary M).1
  -- connected sets off the two curves are inside or outside
  have hstay : ∀ {p q : M}, JoinedIn (signedPart γ σ \ (curve S a ∪ curve S b)) p q →
      p ∈ range e → q ∈ range e := by
    intro p q h hp
    by_contra hq
    have hclosed : IsClosed (range e) := (isCompact_range e.continuous).isClosed
    obtain ⟨v, hvK, hvU, hvV⟩ := isPreconnected_range h.somePath.continuous U (range e)ᶜ hU
      hclosed.isOpen_compl
      (fun v ⟨r, hr⟩ => by
        by_cases hv : v ∈ range e
        · exact Or.inl (hA v hv (hr ▸ (h.somePath_mem r).2))
        · exact Or.inr hv)
      ⟨p, ⟨0, h.somePath.source⟩, hA p hp h.source_mem.2⟩ ⟨q, ⟨1, h.somePath.target⟩, hq⟩
    obtain ⟨r, rfl⟩ := hvK
    exact hvV (image_subset_range _ _
      (hUeq ▸ ⟨hvU, signedPart_subset_boundary σ (h.somePath_mem r).1⟩ :
        _ ∈ e '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}))
  have hall : ∀ (ε : ℤˣ) {c : (𝓡∂ 2).boundary S.Surface}, curve S c ⊆ openPart γ σ →
      PointsInto S.tube (curve S c) (range e) ε → ∀ r ∈ Ioc (0 : ℝ) 1,
      sidePoint S ε c r ∈ range e := by
    intro ε c hc hP r hr
    obtain ⟨δ, hδ, hδin⟩ := hP c.1 (mem_curve_self S c)
    have hs : min (δ / 2) 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩
    exact hstay ((joinedIn_side S ε hc mem_connectedComponent mem_connectedComponent hs hr).mono
      (openPart_diff_carrier_subset S hcar))
      (hδin _ ⟨hs.1, (min_le_left _ _).trans_lt (by linarith)⟩)
  have hneg : ∀ r ∈ Ioc (0 : ℝ) 1, sidePoint S (-σ) b r ∈ range e := fun r hr =>
    hstay ((joinedIn_side S (-σ) hb mem_connectedComponent mem_connectedComponent ht' hr).mono
      (openPart_diff_carrier_subset S hcar)) (hstay hj (hall _ ha hin t ht))
  have hpos := hall σ hb hout
  refine false_of_sides_subset_range S e he heb hk hkb fun s hs => ?_
  rcases lt_trichotomy (((σ : ℤ) : ℝ) * s) 0 with h | h | h
  · have := hneg (-(((σ : ℤ) : ℝ) * s)) ⟨by linarith, by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp <;> linarith [hs.1, hs.2]⟩
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [sidePoint] using this
  · obtain rfl : s = 0 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using h
    exact image_subset_range e _ (hkb.symm ▸ mem_curve_self S b)
  · have := hpos (((σ : ℤ) : ℝ) * s) ⟨h, by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp <;> linarith [hs.1, hs.2]⟩
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [sidePoint] using this

/-- The like sides of two parallel curves lie in different regions. -/
theorem not_joinedIn_sides (hS : S.IsNice) {σ : ℤˣ} {a b : (𝓡∂ 2).boundary S.Surface}
    (ha : curve S a ⊆ openPart γ σ) (hb : curve S b ⊆ openPart γ σ)
    (hne : curve S a ≠ curve S b) {t t' : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1) :
    ¬ JoinedIn (signedPart γ σ \ (curve S a ∪ curve S b)) (sidePoint S (-σ) a t)
      (sidePoint S (-σ) b t') := by
  intro hj
  have hqa := ha (mem_curve_self S a)
  have hva : curvePoint S a ∈ γ.surfaceR := signedPart_subset_surfaceR σ hqa.1
  have hbV : curvePoint S b ∈ connectedComponentIn γ.surfaceR (curvePoint S a) :=
    mem_connectedComponentIn_surfaceR (((joinedIn_curvePoint_sidePoint S (-σ) hqa ht).trans
      (hj.mono sdiff_subset)).trans
        (joinedIn_curvePoint_sidePoint S (-σ) (hb (mem_curve_self S b)) ht').symm)
  have hca := connectedComponentIn_trace S ha (mem_connectedComponentIn hva)
  have hcb := connectedComponentIn_trace S hb hbV
  have hpar := (hS.2 _ hva _
    ⟨(curve_subset S a (mem_curve_self S a)).1, mem_connectedComponentIn hva⟩
    (hca.symm ▸ nonempty_homeomorph_curve S a)).2 _
    ⟨(curve_subset S b (mem_curve_self S b)).1, hbV⟩
    (hcb.symm ▸ nonempty_homeomorph_curve S b) (by rwa [hca, hcb])
  rw [hca, hcb] at hpar
  obtain ⟨e, he, heV, h0, h1, hpar⟩ := hpar
  have heb : range e ⊆ (𝓡∂ 3).boundary M := fun q hq => signedPart_subset_boundary σ
    (connectedComponentIn_surfaceR_subset hqa.1 (heV hq))
  obtain ⟨δ, hda, hdb⟩ : ∃ δ : ℤˣ, PointsInto S.tube (curve S a) (range e) δ ∧
      PointsInto S.tube (curve S b) (range e) (-δ) := by
    rcases hpar with ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [⟨1, h, h'⟩, ⟨-1, h, by simpa using h'⟩]
  obtain rfl | rfl : δ = -σ ∨ δ = σ := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      simp
  · exact false_of_pointsInto S ha hb e he heb (Or.inr rfl) h1 (by rw [h0, h1]) hda
      (by simpa using hdb) ht ht' hj
  · exact false_of_pointsInto S hb ha e he heb (Or.inl rfl) h0
      (by rw [h0, h1, union_comm]) hdb hda ht' ht (union_comm (curve S a) _ ▸ hj.symm)

/-- In every family of curves in a part of a nice surface some outer side reaches an edge. -/
theorem exists_outer_side_reachesEdge (hγ : γ.IsBalanced) (hS : S.IsNice) {σ : ℤˣ}
    {F : Set (Set M)} (hF : ∀ C ∈ F, ∃ x, curve S x = C ∧ curve S x ⊆ openPart γ σ)
    (hne : F.Nonempty) :
    ∃ (x : (𝓡∂ 2).boundary S.Surface) (t : ℝ), curve S x ∈ F ∧ t ∈ Ioc (0 : ℝ) 1 ∧
      ReachesEdge γ σ (⋃₀ F) (sidePoint S (-σ) x t) := by
  induction hn : F.ncard using Nat.strong_induction_on generalizing F with
  | _ n ih => ?_
  subst hn
  have hfin : F.Finite := (finite_curves S).subset fun D hD =>
    ⟨(hF D hD).choose, (hF D hD).choose_spec.1⟩
  have units : ∀ ε : ℤˣ, ε = -σ ∨ ε = σ := fun ε => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp
  obtain ⟨x, ε, t, hxF, ht, hE⟩ := exists_side_reachesEdge S hγ hF hne
  rcases units ε with rfl | hε
  · exact ⟨x, t, hxF, ht, hE⟩
  rw [hε] at hE
  obtain ⟨x₀, hx₀, hxs⟩ := hF _ hxF
  rw [hx₀] at hxs
  set F' := F \ {curve S x} with hF'def
  rcases F'.eq_empty_or_nonempty with hemp | hne'
  · have hFs : ⋃₀ F = curve S x := by
      rw [show F = {curve S x} from (sdiff_eq_empty.1 hemp).antisymm (singleton_subset_iff.2 hxF),
        sUnion_singleton]
    exact ⟨x, 1, hxF, right_mem_Ioc.2 zero_lt_one,
      hFs ▸ reachesEdge_of_isNice S hS hxs ht (hFs ▸ hE)⟩
  obtain ⟨y, u, hyF, hu, f, hf, hj⟩ := ih F'.ncard
    (ncard_lt_ncard (sdiff_singleton_ssubset.2 hxF) hfin) (fun C hC => hF C hC.1) hne' rfl
  obtain ⟨y₀, hy₀, hys⟩ := hF _ hyF.1
  rw [hy₀] at hys
  have hXeq : ∀ {q}, q ∉ ⋃₀ F' → q ∉ curve S x → q ∉ ⋃₀ F := by
    rintro q hq hqx ⟨D, hD, hqD⟩
    by_cases hDx : D = curve S x
    · exact hqx (hDx ▸ hqD)
    · exact hq ⟨D, ⟨hD, hDx⟩, hqD⟩
  by_cases hmiss : ∀ r, hj.somePath r ∉ curve S x
  · exact ⟨y, u, hyF.1, hu, f, hf, hj.somePath, fun r =>
      ⟨(hj.somePath_mem r).1, hXeq (hj.somePath_mem r).2 (hmiss r)⟩⟩
  push Not at hmiss
  obtain ⟨r, hr⟩ := hmiss
  have hjr : JoinedIn (signedPart γ σ \ ⋃₀ F') (sidePoint S (-σ) y u) (hj.somePath r) := by
    have := joinedIn_of_continuousOn (G := signedPart γ σ \ ⋃₀ F') r.2.1
      hj.somePath.continuous_extend.continuousOn fun v hv => by
        rw [hj.somePath.extend_apply ⟨hv.1, hv.2.trans r.2.2⟩]
        exact hj.somePath_mem _
    simpa using this
  have hyC : sidePoint S (-σ) y u ∉ ⋃₀ {curve S x} := fun h =>
    (sidePoint_mem S hys mem_connectedComponent hu).2
      ((curve_subset S x (sUnion_singleton _ ▸ h)).1)
  obtain ⟨x₁, ε₁, t₁, hx₁, ht₁, hj₁⟩ := exists_side_of_path S
    (sdiff_subset.trans (signedPart_subset_boundary σ)) (F := {curve S x})
    (fun C hC => ⟨x, hC.symm⟩) (finite_singleton _) hjr hyC ⟨_, rfl, hr⟩
  have hx₁mem := mem_connectedComponent_of_curve_eq S hx₁
  rcases units ε₁ with rfl | hε₁
  · refine absurd (hj₁.mono ?_) (not_joinedIn_sides S hS hys (hx₁ ▸ hxs) ?_ hu ht₁)
    · rintro q ⟨⟨hq, hqF'⟩, hqx⟩
      refine ⟨hq, ?_⟩
      rintro (h | h)
      · exact hqF' ⟨_, hyF, h⟩
      · exact hqx ⟨_, rfl, hx₁ ▸ h⟩
    · exact fun h => hyF.2 (h.trans hx₁)
  · rw [hε₁] at hj₁
    have h₂ : JoinedIn (signedPart γ σ \ ⋃₀ F) (sidePoint S (-σ) y u) (sidePoint S σ x₁ t₁) :=
      hj₁.mono fun q hq => ⟨hq.1.1, hXeq hq.1.2 fun h => hq.2 ⟨_, rfl, h⟩⟩
    refine ⟨y, u, hyF.1, hu, hE.of_joinedIn ?_⟩
    refine h₂.trans
      ((joinedIn_side S σ hxs hx₁mem mem_connectedComponent ht₁ ht).mono
        (openPart_diff_carrier_subset S (sUnion_subset_carrier S fun D hD => ?_)))
    exact ⟨(hF D hD).choose, (hF D hD).choose_spec.1⟩

/-- **Reaching curves:** a nice surface in a balanced sutured manifold has reaching curves. -/
theorem hasReachingCurves_of_isNice (hγ : γ.IsBalanced) (hS : S.IsNice) :
    HasReachingCurves S := by
  intro σ F hF hne
  have hF' : ∀ C ∈ F, ∃ x, curve S x = C ∧ curve S x ⊆ openPart γ σ := fun C hC => by
    obtain ⟨⟨x, rfl, -⟩, hsub⟩ := hF hC
    exact ⟨x, rfl, hsub⟩
  obtain ⟨x, u, hxF, hu, e, he, hj⟩ := exists_outer_side_reachesEdge S hγ hS hF' hne
  obtain ⟨x₀, hx₀, hxs⟩ := hF' _ hxF
  rw [hx₀] at hxs
  refine ⟨_, hxF, x, mem_curve_self S x, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  refine ⟨e, he, JoinedIn.trans ?_ hj⟩
  have hjs := (joinedIn_side S (-σ) hxs mem_connectedComponent mem_connectedComponent
    (Ioo_subset_Ioc_self ht) hu).mono (openPart_diff_carrier_subset S
      (sUnion_subset_carrier S fun D hD => ⟨(hF' D hD).choose, (hF' D hD).choose_spec.1⟩))
  simpa [sidePoint] using hjs

end Sutured.GoodSurface
