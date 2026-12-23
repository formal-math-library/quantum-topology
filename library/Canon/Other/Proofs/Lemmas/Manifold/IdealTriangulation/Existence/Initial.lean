import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Cells
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# An ideal triangulation with more marked points

The boundary and the rims of a cover by discs in general position, cut at their common points and
at two further points of each rim, form a graph with disc cells, so every marked surface has an
ideal triangulation after more points are marked, with distinct ends of each edge.

## Main definitions

* `Canon.MarkedSurface.DiscCover.vertexSet`: the vertices of that graph.

## Main results

* `Canon.MarkedSurface.exists_idealTriangulation_superset`
-/

noncomputable section

open Set Metric Filter Function Complex
open scoped Manifold ContDiff Topology Real

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A point is in the closure of a half of a ball around it. -/
lemma mem_closure_half_ball {L : ℂ →L[ℝ] ℝ} {v z : ℂ} {δ : ℝ} (hL : 0 < L v) (hδ : 0 < δ) :
    z ∈ closure (ball z δ ∩ {w | L z < L w}) := by
  have hv : v ≠ 0 := fun h => by simp [h] at hL
  rw [Metric.mem_closure_iff]
  intro ε hε
  set τ := min ε δ / 2 / ‖v‖
  have hτ : 0 < τ := div_pos (half_pos (lt_min hε hδ)) (norm_pos_iff.2 hv)
  have hd : dist z (z + τ • v) = min ε δ / 2 := by
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos hτ,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
  refine ⟨z + τ • v, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_comm, hd]
    linarith [min_le_right ε δ]
  · show L z < L (z + τ • v)
    rw [map_add, map_smul, smul_eq_mul]
    linarith [mul_pos hτ hL]
  · rw [hd]
    linarith [min_le_left ε δ]

namespace DiscCover

variable (C : S.DiscCover)

/-- The common points of two rims, the points of the rims on the boundary, the marked points of
the graph and two more points of each rim. -/
def vertexSet : Set S.carrier :=
  (⋃ i, ⋃ j ∈ ({i}ᶜ : Set (Fin C.num)), (C.disc i).rim (C.r i) ∩ (C.disc j).rim (C.r j)) ∪
    (⋃ i, (C.disc i).rim (C.r i) ∩ S.boundary) ∪ ((S.marked : Set S.carrier) ∩ C.graph) ∪
    ⋃ i, (fun t : ℝ => (C.disc i).arc (C.r i) t) '' {0, π}

variable {C}

lemma finite_vertexSet : C.vertexSet.Finite := by
  refine (((finite_iUnion fun i => (toFinite _).biUnion fun j hj =>
    C.finite_rim_inter (Ne.symm hj)).union (finite_iUnion fun i => ?_)).union
      (S.marked.finite_toSet.inter_of_left _)).union (finite_iUnion fun i => (toFinite _).image _)
  refine (((toFinite ({0, (C.disc i).angleBound} : Set ℝ))).image
    ((C.disc i).arc (C.r i))).subset ?_
  rintro x ⟨hx, hxb⟩
  rw [← (C.disc i).image_arc (C.pos i)] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
  · exact mem_image_of_mem _ (.inl rfl)
  · exact mem_image_of_mem _ (.inr rfl)
  · exact absurd hxb (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((C.disc i).arc_mem_interior ⟨C.pos i, (C.lt_radius i).le⟩ h))

lemma mem_vertexSet_of_rims {i j : Fin C.num} (h : j ≠ i) {x : S.carrier}
    (hi : x ∈ (C.disc i).rim (C.r i)) (hj : x ∈ (C.disc j).rim (C.r j)) : x ∈ C.vertexSet :=
  .inl (.inl (.inl (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨j, h, hi, hj⟩⟩)))

lemma mem_vertexSet_of_boundary {i : Fin C.num} {x : S.carrier}
    (hi : x ∈ (C.disc i).rim (C.r i)) (hx : x ∈ S.boundary) : x ∈ C.vertexSet :=
  .inl (.inl (.inr (mem_iUnion.2 ⟨i, hi, hx⟩)))

lemma vertexSet_subset_graph : C.vertexSet ⊆ C.graph := by
  rintro x (((h | h) | h) | h)
  · obtain ⟨i, h⟩ := mem_iUnion.1 h
    obtain ⟨j, -, h, -⟩ := mem_iUnion₂.1 h
    exact C.rim_subset_graph i h
  · obtain ⟨i, h, -⟩ := mem_iUnion.1 h
    exact C.rim_subset_graph i h
  · exact h.2
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
    refine C.rim_subset_graph i ?_
    rcases (C.disc i).cases with ⟨-, hp⟩ | ⟨-, hp⟩
    · exact mem_image_of_mem _ ((C.disc i).circle_mem_of_interior hp (C.pos i).le t)
    · refine (C.disc i).arc_mem_rim (C.pos i).le ?_
      rw [(C.disc i).angleBound_of_boundary hp]
      rcases ht with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]

variable (C) in
/-- An open edge of the graph with its two sides. -/
structure IsEdge (e : ℝ → S.carrier) : Prop where
  continuousOn : ContinuousOn e (Icc 0 1)
  injOn : InjOn e (Icc 0 1)
  zero_mem : e 0 ∈ C.vertexSet
  one_mem : e 1 ∈ C.vertexSet
  mapsTo : MapsTo e (Ioo 0 1) (C.graph \ C.vertexSet)
  contMDiffOn : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ e (Ioo 0 1)
  immersion : ∀ t ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡∂ 2) e t (1 : ℝ) ≠ 0
  interior_or_boundary : MapsTo e (Ioo 0 1) S.interior ∨ MapsTo e (Ioo 0 1) S.boundary
  sides : ∀ x ∈ e '' Ioo 0 1, ∃ N P Q : Set S.carrier, IsOpen N ∧ x ∈ N ∧
    N ∩ C.graph ⊆ e '' Ioo 0 1 ∧ IsPreconnected P ∧ IsPreconnected Q ∧ N \ C.graph = P ∪ Q ∧
    x ∈ closure P ∧ x ∈ closure Q ∧ (x ∈ S.boundary → P = Q)

lemma IsEdge.subset_of_inter {e e' : ℝ → S.carrier} (h : C.IsEdge e) (h' : C.IsEdge e')
    (hne : (e '' Ioo 0 1 ∩ e' '' Ioo 0 1).Nonempty) : e' '' Ioo 0 1 ⊆ e '' Ioo 0 1 := by
  choose N P Q hN hxN hNg hrest using h.sides
  set O := ⋃ x, ⋃ hx : x ∈ e '' Ioo 0 1, N x hx
  have hO : O ∩ C.graph ⊆ e '' Ioo 0 1 := fun y ⟨hy, hyg⟩ => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    exact hNg x hx ⟨hy, hyg⟩
  intro y hy
  by_contra hn
  have hg : ∀ z ∈ e' '' Ioo 0 1, z ∈ C.graph \ C.vertexSet := by
    rintro _ ⟨t, ht, rfl⟩
    exact h'.mapsTo ht
  have hcl : ∀ z ∈ e' '' Ioo 0 1, z ∈ closure (e '' Ioo 0 1) →
      z ∈ e '' Ioo 0 1 := fun z hz hzc => by
    obtain ⟨t, ht, rfl⟩ := closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn h.continuousOn).isClosed hzc
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    exacts [absurd h.zero_mem (hg _ hz).2, absurd h.one_mem (hg _ hz).2, mem_image_of_mem e ht']
  obtain ⟨x, hxe, hxe'⟩ := hne
  obtain ⟨w, hw, hwO, hwc⟩ := (isPreconnected_Ioo.image e'
      (h'.continuousOn.mono Ioo_subset_Icc_self)) O (closure (e '' Ioo 0 1))ᶜ
    (isOpen_iUnion fun x => isOpen_iUnion fun hx => hN x hx) isClosed_closure.isOpen_compl
    (fun z hz => by
      by_cases hze : z ∈ e '' Ioo 0 1
      · exact .inl (mem_iUnion₂.2 ⟨z, hze, hxN z hze⟩)
      · exact .inr fun hzc => hze (hcl z hz hzc))
    ⟨x, hxe', mem_iUnion₂.2 ⟨x, hxe, hxN x hxe⟩⟩ ⟨y, hy, fun hyc => hn (hcl y hy hyc)⟩
  exact hwc (subset_closure (hO ⟨hwO, (hg w hw).1⟩))

/-- The part of a smooth coordinate curve between two consecutive vertices is an edge, given its
sides. -/
lemma isEdge_gap (i : Fin C.num) {w : ℝ → ℂ} {u v : ℝ} (huv : u < v) (hw : ContDiff ℝ ∞ w)
    (hw' : ∀ t, deriv w t ≠ 0)
    (hm : MapsTo w (Icc u v) ((C.disc i).model ∩ closedBall 0 (C.r i)))
    (hinj : InjOn w (Icc u v)) (hu : (C.disc i).map (w u) ∈ C.vertexSet)
    (hv : (C.disc i).map (w v) ∈ C.vertexSet)
    (hgap : MapsTo ((C.disc i).map ∘ w) (Ioo u v) (C.graph \ C.vertexSet))
    (hib : MapsTo ((C.disc i).map ∘ w) (Ioo u v) S.interior ∨
      MapsTo ((C.disc i).map ∘ w) (Ioo u v) S.boundary)
    (hsides : ∀ t ∈ Ioo u v, ∃ N P Q : Set S.carrier, IsOpen N ∧ (C.disc i).map (w t) ∈ N ∧
      N ∩ C.graph ⊆ ((C.disc i).map ∘ w) '' Ioo u v ∧ IsPreconnected P ∧ IsPreconnected Q ∧
      N \ C.graph = P ∪ Q ∧ (C.disc i).map (w t) ∈ closure P ∧ (C.disc i).map (w t) ∈ closure Q ∧
      ((C.disc i).map (w t) ∈ S.boundary → P = Q)) :
    C.IsEdge fun s => (C.disc i).map (w (u + s * (v - u))) := by
  set D := C.disc i
  set g : ℝ → ℝ := fun s => u + s * (v - u)
  have hgI : MapsTo g (Icc 0 1) (Icc u v) := fun s hs =>
    ⟨by simp only [g]; nlinarith [hs.1], by simp only [g]; nlinarith [hs.2]⟩
  have hgo : MapsTo g (Ioo 0 1) (Ioo u v) := fun s hs =>
    ⟨by simp only [g]; nlinarith [hs.1], by simp only [g]; nlinarith [hs.2]⟩
  have him : g '' Ioo 0 1 = Ioo u v := by
    refine Subset.antisymm (mapsTo_iff_image_subset.1 hgo) fun t ht =>
      ⟨(t - u) / (v - u), ⟨div_pos (by linarith [ht.1]) (by linarith), ?_⟩, ?_⟩
    · rw [div_lt_one (by linarith)]; linarith [ht.2]
    · simp only [g]
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 huv.ne'), add_sub_cancel]
  have hwg : ContDiff ℝ ∞ (w ∘ g) :=
    hw.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hmK : MapsTo (w ∘ g) (Icc 0 1) (D.model ∩ closedBall 0 D.radius) := fun s hs =>
    MarkedPointDisc.closedBall_subset (C.lt_radius i).le (hm (hgI hs))
  have hsmooth : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (D.map ∘ (w ∘ g)) (Ioo 0 1) :=
    D.contMDiffOn_map.comp hwg.contMDiff.contMDiffOn (hmK.mono_left Ioo_subset_Icc_self)
  refine ⟨D.continuousOn_map.comp hwg.continuous.continuousOn hmK,
    D.leftInvOn.injOn.comp (hinj.comp ?_ hgI) hmK, by simpa using hu, by simpa using hv,
    hgap.comp hgo, hsmooth, fun s hs h0 => ?_,
    hib.imp (fun h => h.comp hgo) fun h => h.comp hgo, ?_⟩
  · intro a _ b _ h
    exact mul_right_cancel₀ (sub_ne_zero.2 huv.ne') (add_left_cancel h)
  · have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have hd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (D.map ∘ (w ∘ g)) s :=
      ((hsmooth s hs).contMDiffAt hnhds).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) D.coord ((D.map ∘ (w ∘ g)) s) :=
      D.mdifferentiableAt _ (hmK (Ioo_subset_Icc_self hs))
    have heq : D.coord ∘ (D.map ∘ (w ∘ g)) =ᶠ[𝓝 s] w ∘ g := by
      filter_upwards [hnhds] with a ha
      exact D.leftInvOn (hmK (Ioo_subset_Icc_self ha))
    have h1 := mfderiv_comp s hc hd
    rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at h1
    have h2 : deriv (w ∘ g) s = 0 := by
      rw [← fderiv_apply_one_eq_deriv]
      exact (DFunLike.congr_fun h1 (1 : ℝ)).trans (by
        show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) D.coord _ (mfderiv 𝓘(ℝ) (𝓡∂ 2) (D.map ∘ (w ∘ g)) s (1 : ℝ)) = 0
        exact (congrArg _ h0).trans (map_zero _))
    have hg' : HasDerivAt g (v - u) s := by
      simpa [g] using (((hasDerivAt_id s).mul_const (v - u)).const_add u)
    rw [((hw.differentiable (by simp) (g s)).hasDerivAt.scomp s hg').deriv] at h2
    exact hw' _ ((smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 huv.ne'))
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨N, P, Q, h1, h2, h3, h4⟩ := hsides (g s) (hgo hs)
    refine ⟨N, P, Q, h1, h2, h3.trans ?_, h4⟩
    rw [← him, image_image]
    exact subset_rfl

/-- The sides of a rim at a point which is not a vertex. -/
lemma exists_sides_rim (i : Fin C.num) {u v θ : ℝ} (hθ : θ ∈ Ioo u v)
    (hm : ∀ t ∈ Icc u v,
      ((C.r i : ℂ) * exp (t * I)) ∈ (C.disc i).model ∩ sphere 0 (C.r i))
    (hx : (C.disc i).arc (C.r i) θ ∉ C.vertexSet) :
    ∃ N P Q : Set S.carrier, IsOpen N ∧ (C.disc i).arc (C.r i) θ ∈ N ∧
      N ∩ C.graph ⊆ (C.disc i).arc (C.r i) '' Ioo u v ∧ IsPreconnected P ∧ IsPreconnected Q ∧
      N \ C.graph = P ∪ Q ∧ (C.disc i).arc (C.r i) θ ∈ closure P ∧
      (C.disc i).arc (C.r i) θ ∈ closure Q ∧
      ((C.disc i).arc (C.r i) θ ∈ S.boundary → P = Q) := by
  classical
  set D := C.disc i
  set r := C.r i
  have hr := C.mem_Ioo i
  have hxr : D.arc r θ ∈ D.rim r := mem_image_of_mem _ (hm θ (Ioo_subset_Icc_self hθ))
  have hxb : D.arc r θ ∉ S.boundary := fun h => hx (mem_vertexSet_of_boundary hxr h)
  set K := S.boundary ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin C.num)), (C.disc j).rim (C.r j)
  have hK : IsClosed K := ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).union
    (Finite.isClosed_biUnion (toFinite _) fun j _ =>
      ((C.disc j).isCompact_rim (C.lt_radius j).le).isClosed)
  have hxK : D.arc r θ ∉ K := by
    rintro (h | h)
    · exact hxb h
    · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
      exact hx (mem_vertexSet_of_rims hj hxr h)
  set z₀ : ℂ := ⟨Real.log r, θ⟩
  have hz₀ : exp z₀ = (r : ℂ) * exp (θ * I) := by
    rw [← re_add_im z₀, exp_add, ← ofReal_exp, show Real.exp z₀.re = r from Real.exp_log hr.1]
  have hnorm : ∀ z : ℂ, ‖exp z‖ < r ↔ z.re < Real.log r := fun z => by
    rw [norm_exp, Real.lt_log_iff_exp_lt hr.1]
  have hnorm' : ∀ z : ℂ, ‖exp z‖ = r ↔ z.re = Real.log r := fun z => by
    rw [norm_exp]
    exact ⟨fun h => by rw [← h, Real.log_exp], fun h => by rw [h, Real.exp_log hr.1]⟩
  set M := D.innerModel D.radius
  have hMK : M ⊆ D.model ∩ closedBall 0 D.radius := D.innerModel_subset _
  have hz₀M : exp z₀ ∈ M := by
    rw [hz₀, D.mem_innerModel D.radius_pos, MarkedPointDisc.norm_circle hr.1.le]
    refine ⟨hr.2, ?_⟩
    rcases D.cases with ⟨-, hp⟩ | ⟨hmod, hp⟩
    · exact .inl hp
    · have h0 := (hm θ (Ioo_subset_Icc_self hθ)).1
      rw [hmod] at h0
      refine .inr (lt_of_le_of_ne h0 fun e => hxb (D.map_boundary hp _ ?_ e.symm))
      exact MarkedPointDisc.sphere_subset hr.2.le (hm θ (Ioo_subset_Icc_self hθ))
  set W := exp ⁻¹' M ∩ (fun z => D.map (exp z)) ⁻¹' Kᶜ
  have hW : IsOpen W := (D.continuousOn_map.comp continuous_exp.continuousOn fun z hz =>
    hMK hz).isOpen_inter_preimage (isOpen_interior.preimage continuous_exp) hK.isOpen_compl
  have hz₀W : z₀ ∈ W := ⟨hz₀M, show D.map (exp z₀) ∈ Kᶜ by rw [hz₀]; exact hxK⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW z₀ hz₀W
  set δ := min ε (min (θ - u) (v - θ))
  have hδ : 0 < δ := lt_min hε (lt_min (by linarith [hθ.1]) (by linarith [hθ.2]))
  set B := ball z₀ δ
  have hBW : B ⊆ W := (ball_subset_ball (min_le_left _ _)).trans hεW
  have hBim : ∀ z ∈ B, z.im ∈ Ioo u v := fun z hz => by
    have h1 := (abs_im_le_norm (z - z₀)).trans_lt (mem_ball_iff_norm.1 hz)
    simp only [sub_im, z₀, abs_lt] at h1
    constructor <;> linarith [min_le_right ε (min (θ - u) (v - θ)),
      min_le_left (θ - u) (v - θ), min_le_right (θ - u) (v - θ)]
  set φ : ℂ → S.carrier := fun z => D.map (exp z)
  have hφc : ContinuousOn φ B :=
    D.continuousOn_map.comp continuous_exp.continuousOn fun z hz => hMK (hBW hz).1
  have hφg : ∀ z ∈ B, φ z ∈ C.graph ↔ z.re = Real.log r := fun z hz => by
    constructor
    · rintro (h | h)
      · exact absurd (Or.inl h) (hBW hz).2
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        rcases eq_or_ne j i with rfl | hne
        · obtain ⟨w, hw, e⟩ := hj
          rw [D.leftInvOn.injOn (MarkedPointDisc.sphere_subset hr.2.le hw) (hMK (hBW hz).1) e] at hw
          exact (hnorm' z).1 (mem_sphere_zero_iff_norm.1 hw.2)
        · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)) (hBW hz).2
    · exact fun h => C.rim_subset_graph i
        ⟨exp z, ⟨(hMK (hBW hz).1).1, mem_sphere_zero_iff_norm.2 ((hnorm' z).2 h)⟩, rfl⟩
  have hopen : IsOpen (φ '' B) := by
    have h := D.isOpen_image_inter (isOpenMap_exp _ (isOpen_ball : IsOpen B))
    rw [inter_eq_right.2 fun w hw => ?_] at h
    · rwa [image_image] at h
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨(hMK (hBW hz).1).1,
      mem_ball_zero_iff.2 ((D.mem_innerModel D.radius_pos).1 (hBW hz).1).1⟩
  have hmem : ∀ T : Set ℂ, z₀ ∈ closure (B ∩ T) → φ z₀ ∈ closure (φ '' (B ∩ T)) := fun T hT =>
    ((hφc z₀ (mem_ball_self hδ)).mono inter_subset_left).mem_closure_image hT
  have hlog : z₀.re = Real.log r := rfl
  have hP : IsPreconnected (φ '' (B ∩ {z | z.re < Real.log r})) :=
    ((convex_ball z₀ δ).inter (convex_halfSpace_lt reCLM.toLinearMap.isLinear _)
      ).isPreconnected.image _ (hφc.mono inter_subset_left)
  have hQ : IsPreconnected (φ '' (B ∩ {z | Real.log r < z.re})) :=
    ((convex_ball z₀ δ).inter (convex_halfSpace_gt reCLM.toLinearMap.isLinear _)
      ).isPreconnected.image _ (hφc.mono inter_subset_left)
  have hφ₀ : φ z₀ = D.arc r θ := congrArg D.map hz₀
  refine ⟨φ '' B, _, _, hopen, hφ₀ ▸ mem_image_of_mem φ (mem_ball_self hδ), ?_, hP, hQ, ?_,
    hφ₀ ▸ hmem _ ?_, hφ₀ ▸ hmem _ ?_, fun h => absurd h hxb⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hg⟩
    refine ⟨z.im, hBim z hz, congrArg D.map ?_⟩
    rw [show (r : ℂ) = exp z.re by rw [(hφg z hz).1 hg, ← ofReal_exp, Real.exp_log (C.pos i)],
      ← exp_add, re_add_im]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hg⟩
      exact (lt_or_gt_of_ne fun e => hg ((hφg z hz).2 e)).imp
        (fun h => mem_image_of_mem φ ⟨hz, h⟩) fun h => mem_image_of_mem φ ⟨hz, h⟩
    · rintro _ (⟨z, ⟨hz, h⟩, rfl⟩ | ⟨z, ⟨hz, h⟩, rfl⟩)
      exacts [⟨mem_image_of_mem φ hz, fun hg => (h : z.re < _).ne ((hφg z hz).1 hg)⟩,
        ⟨mem_image_of_mem φ hz, fun hg => (h : _ < z.re).ne' ((hφg z hz).1 hg)⟩]
  · have := mem_closure_half_ball (L := -reCLM) (v := -1) (z := z₀) (by simp) hδ
    simpa [hlog] using this
  · have := mem_closure_half_ball (L := reCLM) (v := 1) (z := z₀) (by simp) hδ
    simpa [hlog] using this

/-- The one side of the boundary at a point of a diameter which is not a vertex. -/
lemma exists_sides_boundary (i : Fin C.num) (hp : C.center i ∈ S.boundary) {u v t : ℝ}
    (huv : Icc u v ⊆ Icc (-C.r i) (C.r i)) (ht : t ∈ Ioo u v)
    (hx : (C.disc i).map t ∉ C.vertexSet) :
    ∃ N P Q : Set S.carrier, IsOpen N ∧ (C.disc i).map t ∈ N ∧
      N ∩ C.graph ⊆ ((C.disc i).map ∘ fun s : ℝ => (s : ℂ)) '' Ioo u v ∧ IsPreconnected P ∧
      IsPreconnected Q ∧ N \ C.graph = P ∪ Q ∧ (C.disc i).map t ∈ closure P ∧
      (C.disc i).map t ∈ closure Q ∧ ((C.disc i).map t ∈ S.boundary → P = Q) := by
  set D := C.disc i
  set r := C.r i
  have hr := C.mem_Ioo i
  have hmod := D.model_eq_of_mem_boundary hp
  have htr : |t| < D.radius := by
    have h1 := huv (left_mem_Icc.2 (ht.1.trans ht.2).le)
    have h2 := huv (right_mem_Icc.2 (ht.1.trans ht.2).le)
    exact abs_lt.2 ⟨by linarith [hr.2, h1.1, ht.1], by linarith [hr.2, h2.2, ht.2]⟩
  have htm : (t : ℂ) ∈ D.model ∩ closedBall 0 D.radius :=
    ⟨by simp [hmod], mem_closedBall_zero_iff.2 (by simpa using htr.le)⟩
  have hxb : D.map t ∈ S.boundary := D.map_boundary hp _ htm (by simp)
  set K := ⋃ j, (C.disc j).rim (C.r j)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j =>
    ((C.disc j).isCompact_rim (C.lt_radius j).le).isClosed
  have hxK : D.map t ∉ K := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hx (mem_vertexSet_of_boundary hj hxb)
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhdsWithin_iff.1
    ((D.continuousOn_map _ htm).preimage_mem_nhdsWithin (hK.isOpen_compl.mem_nhds hxK))
  set δ := min ε (min (D.radius - |t|) (min (t - u) (v - t)))
  have hδ : 0 < δ :=
    lt_min hε (lt_min (by linarith) (lt_min (by linarith [ht.1]) (by linarith [ht.2])))
  have hδ1 : δ ≤ D.radius - |t| := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ t - u := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ ≤ v - t := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set B := ball (t : ℂ) δ
  have hBR : B ⊆ ball 0 D.radius := fun z hz => by
    have := norm_le_norm_add_norm_sub' z (t : ℂ)
    rw [mem_ball_iff_norm] at hz
    simp only [norm_real, Real.norm_eq_abs] at this
    exact mem_ball_zero_iff.2 (by linarith)
  have hmK : ∀ z ∈ D.model ∩ B, z ∈ D.model ∩ closedBall 0 D.radius := fun z hz =>
    ⟨hz.1, ball_subset_closedBall (hBR hz.2)⟩
  have hnK : ∀ z ∈ D.model ∩ B, D.map z ∉ K := fun z hz =>
    hεK ⟨ball_subset_ball (min_le_left _ _) hz.2, hmK z hz⟩
  have hφg : ∀ z ∈ D.model ∩ B, D.map z ∈ C.graph ↔ z.im = 0 := fun z hz => by
    constructor
    · rintro (h | h)
      · by_contra hne
        have h0 := hz.1
        rw [hmod] at h0
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (D.map_interior z (hmK z hz) (.inr (lt_of_le_of_ne h0 (Ne.symm hne)))) h
      · exact absurd h (hnK z hz)
    · exact fun h => .inl (D.map_boundary hp z (hmK z hz) h)
  have hopen : IsOpen (D.map '' (D.model ∩ B)) := by
    have h := D.isOpen_image_inter (isOpen_ball : IsOpen B)
    rwa [inter_assoc, inter_eq_right.2 hBR] at h
  have hup : B ∩ {z | 0 < z.im} ⊆ D.model ∩ B := fun z hz => by
    refine ⟨?_, hz.1⟩
    rw [hmod]
    exact le_of_lt (show 0 < z.im from hz.2)
  have hP : IsPreconnected (D.map '' (B ∩ {z | 0 < z.im})) :=
    ((convex_ball _ δ).inter (convex_halfSpace_gt imCLM.toLinearMap.isLinear _)
      ).isPreconnected.image _ (D.continuousOn_map.mono fun z hz => hmK z (hup hz))
  have hcl : D.map t ∈ closure (D.map '' (B ∩ {z | 0 < z.im})) := by
    refine ((D.continuousOn_map _ htm).mono fun z hz => hmK z (hup hz)).mem_closure_image ?_
    have := mem_closure_half_ball (L := imCLM) (v := I) (z := (t : ℂ)) (by simp) hδ
    simpa using this
  refine ⟨D.map '' (D.model ∩ B), _, _, hopen,
    mem_image_of_mem _ ⟨htm.1, mem_ball_self hδ⟩, ?_, hP, hP, ?_, hcl, hcl, fun _ => rfl⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hg⟩
    have him := (hφg z hz).1 hg
    have h1 := (abs_re_le_norm (z - t)).trans_lt (mem_ball_iff_norm.1 hz.2)
    simp only [sub_re, ofReal_re, abs_lt] at h1
    exact ⟨z.re, ⟨by linarith, by linarith⟩, congrArg D.map (Complex.ext (by simp) (by simp [him]))⟩
  · rw [union_self]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hg⟩
      have h0 := hz.1
      rw [hmod] at h0
      exact mem_image_of_mem _ ⟨hz.2, lt_of_le_of_ne h0 fun e => hg ((hφg z hz).2 e.symm)⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨mem_image_of_mem _ (hup hz), fun hg => (hz.2 : 0 < z.im).ne' ((hφg z (hup hz)).1 hg)⟩

/-- The gaps between the vertices of a coordinate curve are edges covering its other points. -/
lemma exists_edges (i : Fin C.num) {w : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hw : ContDiff ℝ ∞ w)
    (hw' : ∀ t, deriv w t ≠ 0)
    (hm : MapsTo w (Icc a b) ((C.disc i).model ∩ closedBall 0 (C.r i)))
    (hinj : InjOn w (Icc a b))
    (hgraph : MapsTo ((C.disc i).map ∘ w) (Icc a b) C.graph)
    (ha : (C.disc i).map (w a) ∈ C.vertexSet) (hb : (C.disc i).map (w b) ∈ C.vertexSet)
    (hib : MapsTo ((C.disc i).map ∘ w) (Ioo a b) S.interior ∨
      MapsTo ((C.disc i).map ∘ w) (Ioo a b) S.boundary)
    (hsides : ∀ u v t : ℝ, Icc u v ⊆ Icc a b → t ∈ Ioo u v →
      (C.disc i).map (w t) ∉ C.vertexSet →
      ∃ N P Q : Set S.carrier, IsOpen N ∧ (C.disc i).map (w t) ∈ N ∧
        N ∩ C.graph ⊆ ((C.disc i).map ∘ w) '' Ioo u v ∧ IsPreconnected P ∧ IsPreconnected Q ∧
        N \ C.graph = P ∪ Q ∧ (C.disc i).map (w t) ∈ closure P ∧
        (C.disc i).map (w t) ∈ closure Q ∧ ((C.disc i).map (w t) ∈ S.boundary → P = Q)) :
    ∃ F : Set (ℝ → S.carrier), F.Finite ∧ (∀ e ∈ F, C.IsEdge e) ∧
      ((C.disc i).map ∘ w) '' Icc a b ⊆ C.vertexSet ∪ ⋃ e ∈ F, e '' Ioo 0 1 := by
  set c := (C.disc i).map ∘ w
  have hci : InjOn c (Icc a b) := (C.disc i).leftInvOn.injOn.comp hinj fun t ht =>
    MarkedPointDisc.closedBall_subset (C.lt_radius i).le (hm ht)
  set Z := Icc a b ∩ c ⁻¹' C.vertexSet
  have hZ : Z.Finite := Finite.of_finite_image
    (finite_vertexSet.subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.2)) (hci.mono inter_subset_left)
  refine ⟨(fun J : ℝ × ℝ => fun s => (C.disc i).map (w (J.1 + s * (J.2 - J.1)))) ''
      {J | J.1 ∈ Z ∧ J.2 ∈ Z ∧ J.1 < J.2 ∧ Disjoint (Ioo J.1 J.2) Z},
    ((hZ.prod hZ).subset fun J hJ => ⟨hJ.1, hJ.2.1⟩).image _, ?_, ?_⟩
  · rintro _ ⟨⟨u, v⟩, ⟨hu, hv, huv, hgap⟩, rfl⟩
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1.1 hv.1.2
    have hsub' : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hu.1.1 hv.1.2
    have hnv : ∀ t ∈ Ioo u v, c t ∉ C.vertexSet := fun t ht h =>
      hgap.notMem_of_mem_left ht ⟨hsub (Ioo_subset_Icc_self ht), h⟩
    exact isEdge_gap i huv hw hw' (hm.mono_left hsub) (hinj.mono hsub) hu.2 hv.2
      (fun t ht => ⟨hgraph (hsub (Ioo_subset_Icc_self ht)), hnv t ht⟩)
      (hib.imp (fun h => h.mono_left hsub') fun h => h.mono_left hsub')
      fun t ht => hsides u v t hsub ht (hnv t ht)
  · rintro _ ⟨t, ht, rfl⟩
    by_cases htV : c t ∈ C.vertexSet
    · exact .inl htV
    obtain ⟨u, ⟨huZ, hut⟩, humax⟩ := exists_max_image {z ∈ Z | z < t} id
      (hZ.subset (sep_subset _ _))
      ⟨a, ⟨left_mem_Icc.2 hab, ha⟩, ht.1.lt_of_ne fun e => htV (e ▸ ha)⟩
    obtain ⟨v, ⟨hvZ, hvt⟩, hvmin⟩ := exists_min_image {z ∈ Z | t < z} id
      (hZ.subset (sep_subset _ _))
      ⟨b, ⟨right_mem_Icc.2 hab, hb⟩, ht.2.lt_of_ne fun e => htV (e.symm ▸ hb)⟩
    have hgap : Disjoint (Ioo u v) Z := disjoint_left.2 fun z hz hzZ => by
      rcases lt_trichotomy z t with h | rfl | h
      · exact (humax z ⟨hzZ, h⟩).not_gt hz.1
      · exact htV hzZ.2
      · exact (hvmin z ⟨hzZ, h⟩).not_gt hz.2
    refine .inr (mem_iUnion₂.2 ⟨_, mem_image_of_mem _
      (show (u, v) ∈ _ from ⟨huZ, hvZ, hut.trans hvt, hgap⟩), (t - u) / (v - u), ⟨?_, ?_⟩, ?_⟩)
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
    · show c (u + (t - u) / (v - u) * (v - u)) = c t
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 (hut.trans hvt).ne'), add_sub_cancel]

lemma deriv_circle_ne_zero {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    deriv (fun t : ℝ => (r : ℂ) * exp (t * I)) t ≠ 0 := by
  have h : HasDerivAt (fun t : ℝ => (r : ℂ) * exp (t * I)) ((r : ℂ) * (exp (t * I) * I)) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp.const_mul (r : ℂ)
  rw [h.deriv]
  simp [hr, exp_ne_zero]

/-- Finitely many edges cover the graph outside the vertices. -/
lemma exists_edge_family (C : S.DiscCover) :
    ∃ F : Set (ℝ → S.carrier), F.Finite ∧ (∀ e ∈ F, C.IsEdge e) ∧
      C.graph ⊆ C.vertexSet ∪ ⋃ e ∈ F, e '' Ioo 0 1 := by
  classical
  have hπ := Real.pi_pos
  have hsplit : ∀ i t, (t = 0 ∨ t = π) → (C.disc i).arc (C.r i) t ∈ C.vertexSet := fun i t ht =>
    .inr (mem_iUnion.2 ⟨i, mem_image_of_mem (fun t : ℝ => (C.disc i).arc (C.r i) t)
      (ht : t ∈ ({0, π} : Set ℝ))⟩)
  have hinjc : ∀ (i : Fin C.num) (a : ℝ),
      InjOn (fun t : ℝ => (C.r i : ℂ) * exp (t * I)) (Icc a (a + π)) := fun i a t ht u hu e =>
    eq_of_exp_mul_I (mul_left_cancel₀ (ofReal_ne_zero.2 (C.pos i).ne') e)
      (abs_lt.2 ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩)
  have harc : ∀ (i : Fin C.num) (a : ℝ), (a = 0 ∨ a = π ∧ C.center i ∈ S.interior) →
      ∃ F : Set (ℝ → S.carrier), F.Finite ∧ (∀ e ∈ F, C.IsEdge e) ∧
        (C.disc i).arc (C.r i) '' Icc a (a + π) ⊆ C.vertexSet ∪ ⋃ e ∈ F, e '' Ioo 0 1 := by
    intro i a ha
    set D := C.disc i
    have hr : C.r i ∈ Ioc 0 D.radius := ⟨C.pos i, (C.lt_radius i).le⟩
    have hmem : ∀ t ∈ Icc a (a + π),
        (C.r i : ℂ) * exp (t * I) ∈ D.model ∩ sphere 0 (C.r i) := fun t ht => by
      rcases D.cases with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact D.circle_mem_of_interior hp (C.pos i).le t
      · rcases ha with rfl | ⟨-, hi⟩
        · exact D.circle_mem (C.pos i).le (by rwa [D.angleBound_of_boundary hp, ← zero_add π])
        · exact absurd hp (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi)
    refine exists_edges i (by linarith) (MarkedPointDisc.contDiff_circle (C.r i))
      (deriv_circle_ne_zero (C.pos i).ne')
      (fun t ht => ⟨(hmem t ht).1, sphere_subset_closedBall (hmem t ht).2⟩) (hinjc i a)
      (fun t ht => C.rim_subset_graph i (mem_image_of_mem _ (hmem t ht))) ?_ ?_ (.inl ?_)
      fun u v t hsub ht hx => exists_sides_rim i ht (fun s hs => hmem s (hsub hs)) hx
    · exact hsplit i a (ha.imp_right And.left)
    · rcases ha with rfl | ⟨rfl, -⟩
      · simpa [MarkedPointDisc.arc] using hsplit i π (.inr rfl)
      · show D.arc (C.r i) (π + π) ∈ _
        rw [← two_mul, ← zero_add (2 * π), D.periodic_arc (C.r i) 0]
        exact hsplit i 0 (.inl rfl)
    · intro t ht
      rcases ha with rfl | ⟨-, hi⟩
      · refine D.arc_mem_interior hr ⟨ht.1, ?_⟩
        rcases D.cases with ⟨-, hp⟩ | ⟨-, hp⟩
        · rw [D.angleBound_of_interior hp]; linarith [ht.2]
        · rw [D.angleBound_of_boundary hp]; linarith [ht.2]
      · exact D.map_interior _ (MarkedPointDisc.sphere_subset hr.2
          (D.circle_mem_of_interior hi hr.1.le t)) (.inl hi)
  have hdiam : ∀ i, C.center i ∈ S.boundary →
      ∃ F : Set (ℝ → S.carrier), F.Finite ∧ (∀ e ∈ F, C.IsEdge e) ∧
        ((C.disc i).map ∘ fun t : ℝ => (t : ℂ)) '' Icc (-C.r i) (C.r i) ⊆
          C.vertexSet ∪ ⋃ e ∈ F, e '' Ioo 0 1 := by
    intro i hp
    set D := C.disc i
    have hmod := D.model_eq_of_mem_boundary hp
    have hm : ∀ t ∈ Icc (-C.r i) (C.r i), (t : ℂ) ∈ D.model ∩ closedBall 0 (C.r i) := fun t ht =>
      ⟨hmod.superset (ofReal_im t).ge, mem_closedBall_zero_iff.2 (by simpa [abs_le] using ht)⟩
    have hbd : ∀ t ∈ Icc (-C.r i) (C.r i), D.map (t : ℂ) ∈ S.boundary := fun t ht =>
      D.map_boundary hp _ (MarkedPointDisc.closedBall_subset (C.lt_radius i).le (hm t ht))
        (ofReal_im t)
    have hends : ∀ t : ℝ, |t| = C.r i → D.map (t : ℂ) ∈ C.vertexSet := fun t ht => by
      refine mem_vertexSet_of_boundary ⟨t, ⟨hmod.superset (ofReal_im t).ge, ?_⟩, rfl⟩
        (hbd t (abs_le.1 ht.le))
      exact mem_sphere_zero_iff_norm.2 (by rw [norm_real, Real.norm_eq_abs, ht])
    refine exists_edges i (by linarith [C.pos i]) Complex.ofRealCLM.contDiff ?_ hm
      ofReal_injective.injOn (fun t ht => .inl (hbd t ht))
      (hends _ (by rw [abs_neg, abs_of_pos (C.pos i)])) (hends _ (abs_of_pos (C.pos i)))
      (.inr fun t ht => hbd t (Ioo_subset_Icc_self ht))
      fun u v t hsub ht hx => exists_sides_boundary i hp hsub ht hx
    intro t
    rw [show deriv (fun t : ℝ => (t : ℂ)) t = 1 from Complex.ofRealCLM.hasDerivAt.deriv]
    exact one_ne_zero
  have hall : ∀ i, ∃ F : Set (ℝ → S.carrier), F.Finite ∧ (∀ e ∈ F, C.IsEdge e) ∧
      (C.disc i).rim (C.r i) ∪ (C.disc i).openDisc (C.r i) ∩ S.boundary ⊆
        C.vertexSet ∪ ⋃ e ∈ F, e '' Ioo 0 1 := by
    intro i
    set D := C.disc i
    obtain ⟨F₀, h₀f, h₀e, h₀⟩ := harc i 0 (.inl rfl)
    rcases D.cases with ⟨-, hp⟩ | ⟨hmod, hp⟩
    · obtain ⟨F₁, h₁f, h₁e, h₁⟩ := harc i π (.inr ⟨rfl, hp⟩)
      refine ⟨F₀ ∪ F₁, h₀f.union h₁f, fun e he => he.elim (h₀e e) (h₁e e), ?_⟩
      rw [biUnion_union]
      rintro x (hx | ⟨⟨w, hw, rfl⟩, hxb⟩)
      · rw [← D.image_arc (C.pos i), D.angleBound_of_interior hp] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        rcases le_total t π with h | h
        · exact (h₀ (mem_image_of_mem _ ⟨ht.1, by linarith⟩)).imp_right Or.inl
        · exact (h₁ (mem_image_of_mem _ ⟨h, by linarith [ht.2]⟩)).imp_right Or.inr
      · exact absurd hxb (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (D.map_interior w (MarkedPointDisc.ball_subset (C.lt_radius i).le hw) (.inl hp)))
    · obtain ⟨F₁, h₁f, h₁e, h₁⟩ := hdiam i hp
      refine ⟨F₀ ∪ F₁, h₀f.union h₁f, fun e he => he.elim (h₀e e) (h₁e e), ?_⟩
      rw [biUnion_union]
      rintro x (hx | ⟨⟨w, hw, rfl⟩, hxb⟩)
      · rw [← D.image_arc (C.pos i), D.angleBound_of_boundary hp] at hx
        rw [zero_add] at h₀
        exact (h₀ hx).imp_right Or.inl
      · have h0 := hw.1
        rw [hmod] at h0
        have him : w.im = 0 := by
          by_contra hne
          exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (D.map_interior w (MarkedPointDisc.ball_subset (C.lt_radius i).le hw)
              (.inr (lt_of_le_of_ne h0 (Ne.symm hne)))) hxb
        have hre : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [him])
        have hlt := (abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw.2)
        exact (h₁ ⟨w.re, abs_le.1 hlt.le, congrArg D.map hre⟩).imp_right Or.inr
  choose F hFf hFe hF using hall
  refine ⟨⋃ i, F i, finite_iUnion hFf, fun e he => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 he
    exact hFe i e hi
  · have hmono : ∀ i, C.vertexSet ∪ ⋃ e ∈ F i, e '' Ioo 0 1 ⊆
        C.vertexSet ∪ ⋃ e ∈ ⋃ i, F i, e '' Ioo 0 1 := fun i =>
      union_subset_union_right _ (biUnion_subset_biUnion_left (subset_iUnion F i))
    rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := C.cover x
      exact hmono i (hF i (.inr ⟨hi, hx⟩))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hmono i (hF i (.inl hi))

/-- The cell graph of a cover by discs. -/
lemma exists_cellGraph (C : S.DiscCover) : Nonempty S.CellGraph := by
  classical
  obtain ⟨F, hFf, hFe, hF⟩ := C.exists_edge_family
  obtain ⟨n, img, himg, hrange⟩ :=
    (hFf.image fun e : ℝ → S.carrier => e '' Ioo (0 : ℝ) 1).fin_param
  have hrep : ∀ k, ∃ e ∈ F, e '' Ioo 0 1 = img k := fun k => hrange.subset (mem_range_self k)
  choose edge hmemF hedge using hrep
  have hE : ∀ k, C.IsEdge (edge k) := fun k => hFe _ (hmemF k)
  exact ⟨{
    graph := C.graph
    vertices := finite_vertexSet.toFinset
    numEdges := n
    edge := edge
    vertices_subset := by simpa using C.vertexSet_subset_graph
    marked_mem := fun p hp hg => finite_vertexSet.mem_toFinset.2 (.inl (.inr ⟨hp, hg⟩))
    continuousOn := fun k => (hE k).continuousOn
    injOn := fun k => (hE k).injOn
    zero_mem := fun k => finite_vertexSet.mem_toFinset.2 (hE k).zero_mem
    one_mem := fun k => finite_vertexSet.mem_toFinset.2 (hE k).one_mem
    mapsTo := fun k => by simpa using (hE k).mapsTo
    contMDiffOn := fun k => (hE k).contMDiffOn
    immersion := fun k => (hE k).immersion
    interior_or_boundary := fun k => (hE k).interior_or_boundary
    disjoint := fun k l hkl => by
      show Disjoint (edge k '' Ioo 0 1) (edge l '' Ioo 0 1)
      rw [Set.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      intro hne
      refine hkl (himg ?_)
      rw [← hedge, ← hedge]
      exact Subset.antisymm ((hE l).subset_of_inter (hE k) (by rwa [inter_comm]))
        ((hE k).subset_of_inter (hE l) hne)
    cover := fun x hx => by
      rw [Finite.coe_toFinset]
      refine (hF hx).imp_right fun h => ?_
      obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 h
      obtain ⟨k, hk⟩ := hrange.superset (mem_image_of_mem _ he)
      exact mem_iUnion.2 ⟨k, by rwa [hedge, hk]⟩
    sides := fun k => (hE k).sides
    exists_cell := fun x hx => C.exists_cell hx
    finite_cells := C.finite_cells
    marked_cell := C.marked_cell }⟩

end DiscCover

/-- Every marked surface has an ideal triangulation after finitely many more points are marked,
with the two ends of each edge distinct. -/
theorem exists_idealTriangulation_superset (S : MarkedSurface) :
    ∃ (V : Finset S.carrier) (T : IdealTriangulation (S.withMarked V)),
      S.marked ⊆ V ∧ ∀ i, T.edge i 0 ≠ T.edge i 1 :=
  let ⟨C⟩ := nonempty_discCover S
  let ⟨A⟩ := C.exists_cellGraph
  A.exists_idealTriangulation

end Canon.MarkedSurface
