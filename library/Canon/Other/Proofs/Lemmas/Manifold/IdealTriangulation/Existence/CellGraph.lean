import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Fan
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Marking
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.TopFaces

/-!
# An ideal triangulation from a graph with disc cells

A finite graph of smooth arcs in a marked surface whose complement consists of finitely many open
discs with closure a closed disc gives an ideal triangulation of the surface with more marked
points: the vertices of the graph and one centre in each disc, which is fanned from its centre.

## Main definitions

* `Canon.MarkedSurface.IsCell Γ U`: `U` is a disc cell of the complement of `Γ`.
* `Canon.MarkedSurface.CellGraph`: a graph of smooth arcs with disc cells.

## Main results

* `Canon.MarkedSurface.CellGraph.exists_idealTriangulation`
-/

noncomputable section

open Set Metric Filter Function Complex
open scoped Manifold ContDiff Topology Real

namespace Canon.MarkedSurface

variable (S : MarkedSurface)

/-- An open set off `Γ` that is the inside of an embedded closed disc with rim in `Γ`. -/
def IsCell (Γ U : Set S.carrier) : Prop :=
  IsOpen U ∧ U ⊆ S.interior \ Γ ∧ ∃ G : ℂ → S.carrier, ContinuousOn G (closedBall 0 1) ∧
    InjOn G (closedBall 0 1) ∧ G '' ball 0 1 = U ∧ G '' sphere 0 1 ⊆ Γ

/-- A finite graph of smooth arcs with distinct ends in a surface, whose complement is a finite
union of disc cells, none with two marked points. -/
structure CellGraph where
  /-- The points of the graph. -/
  graph : Set S.carrier
  /-- The vertices. -/
  vertices : Finset S.carrier
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The edges. -/
  edge : Fin numEdges → ℝ → S.carrier
  vertices_subset : (vertices : Set S.carrier) ⊆ graph
  marked_mem : ∀ p ∈ S.marked, p ∈ graph → p ∈ vertices
  continuousOn : ∀ i, ContinuousOn (edge i) (Icc 0 1)
  injOn : ∀ i, InjOn (edge i) (Icc 0 1)
  zero_mem : ∀ i, edge i 0 ∈ vertices
  one_mem : ∀ i, edge i 1 ∈ vertices
  mapsTo : ∀ i, MapsTo (edge i) (Ioo 0 1) (graph \ vertices)
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (edge i) (Ioo 0 1)
  immersion : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡∂ 2) (edge i) t (1 : ℝ) ≠ 0
  interior_or_boundary : ∀ i,
    MapsTo (edge i) (Ioo 0 1) S.interior ∨ MapsTo (edge i) (Ioo 0 1) S.boundary
  disjoint : Pairwise fun i j => Disjoint (edge i '' Ioo 0 1) (edge j '' Ioo 0 1)
  cover : graph ⊆ vertices ∪ ⋃ i, edge i '' Ioo 0 1
  sides : ∀ i, ∀ x ∈ edge i '' Ioo 0 1, ∃ N P Q : Set S.carrier, IsOpen N ∧ x ∈ N ∧
    N ∩ graph ⊆ edge i '' Ioo 0 1 ∧ IsPreconnected P ∧ IsPreconnected Q ∧ N \ graph = P ∪ Q ∧
    x ∈ closure P ∧ x ∈ closure Q ∧ (x ∈ S.boundary → P = Q)
  exists_cell : ∀ x ∉ graph, ∃ U, S.IsCell graph U ∧ x ∈ U
  finite_cells : {U | S.IsCell graph U}.Finite
  marked_cell : ∀ U, S.IsCell graph U → ((S.marked : Set S.carrier) ∩ U).Subsingleton

variable {S} {Γ U U' : Set S.carrier}

lemma IsCell.isPreconnected (h : S.IsCell Γ U) : IsPreconnected U := by
  obtain ⟨-, -, G, hG, -, rfl, -⟩ := h
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ (hG.mono ball_subset_closedBall)

/-- The closure of a cell adds only points of the graph. -/
lemma IsCell.closure_subset (h : S.IsCell Γ U) : closure U ⊆ U ∪ Γ := by
  obtain ⟨-, -, G, hG, -, rfl, hS⟩ := h
  refine (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image_of_continuousOn hG).isClosed).trans ?_
  rw [← ball_union_sphere, image_union]
  exact union_subset_union subset_rfl hS

/-- A connected set off the graph that meets a cell lies in it. -/
lemma IsCell.subset_of_inter (h : S.IsCell Γ U) {P : Set S.carrier} (hP : IsPreconnected P)
    (hPΓ : Disjoint P Γ) (hne : (P ∩ U).Nonempty) : P ⊆ U := by
  refine hP.subset_left_of_subset_union h.1 isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) hne
  by_contra hn
  simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
  exact (h.closure_subset hn.2).elim hn.1 fun hΓ => hPΓ.notMem_of_mem_left hx hΓ

lemma IsCell.eq_of_inter (h : S.IsCell Γ U) (h' : S.IsCell Γ U') (hne : (U ∩ U').Nonempty) :
    U = U' :=
  (h'.subset_of_inter h.isPreconnected (disjoint_left.2 fun _ hx => (h.2.1 hx).2) hne).antisymm
    (h.subset_of_inter h'.isPreconnected (disjoint_left.2 fun _ hx => (h'.2.1 hx).2)
      (by rwa [inter_comm]))

/-- A point of the rim of an embedded disc has no neighbourhood covered by the closed disc, unless
it is on the boundary. -/
lemma not_mem_nhds_of_mem_rim {G : ℂ → S.carrier} (hG : ContinuousOn G (closedBall 0 1))
    (hi : InjOn G (closedBall 0 1)) {x : S.carrier} (hx : x ∈ S.interior)
    (hxs : x ∈ G '' sphere 0 1) : G '' closedBall 0 1 ∉ 𝓝 x := by
  intro hn
  obtain ⟨Φ, hΦ⟩ := exists_planeDiffeomorph (M := S.carrier) hx
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.1 (inter_mem hn (Φ.open_source.mem_nhds hΦ))
  set W := Φ '' O
  have hW : IsOpen W := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO
    fun y hy => (hOsub hy).2
  set f : ℂ → ℂ := fun w => invFunOn G (closedBall 0 1) (Φ.symm w)
  have hback : ∀ y ∈ O, f (Φ y) = invFunOn G (closedBall 0 1) y := fun y hy =>
    congrArg (invFunOn G (closedBall 0 1)) (Φ.left_inv (hOsub hy).2)
  have hWt : W ⊆ Φ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact Φ.map_source (hOsub hy).2
  have hmaps : MapsTo Φ.symm W (G '' closedBall 0 1) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [show Φ.symm (Φ y) = y from Φ.left_inv (hOsub hy).2]
    exact (hOsub hy).1
  have hfc : ContinuousOn f W :=
    (continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hG hi).comp
      (Φ.symm.contMDiffOn.continuousOn.mono hWt) hmaps
  have hfi : InjOn f W := by
    intro a ha b hb hab
    exact Φ.symm.toPartialEquiv.injOn (hWt ha) (hWt hb)
      (((invFunOn_eq (hmaps ha)).symm.trans (congrArg G hab)).trans (invFunOn_eq (hmaps hb)))
  have hsub : f '' W ⊆ ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    refine interior_maximal ?_ (isOpen_image_of_continuousOn_injOn hW hfc hfi)
    rintro _ ⟨w, hw, rfl⟩
    exact invFunOn_mem (hmaps hw)
  obtain ⟨ζ, hζ, rfl⟩ := hxs
  have h1 := hsub (mem_image_of_mem f (mem_image_of_mem Φ hxO))
  rw [hback _ hxO, hi.leftInvOn_invFunOn (sphere_subset_closedBall hζ), mem_ball_zero_iff] at h1
  exact h1.ne (mem_sphere_zero_iff_norm.1 hζ)

/-- A periodic set of angles, finite and with at least two points in a period, in increasing
order round the circle. -/
lemma exists_cyclic_angles {A : Set ℝ} (hA : Function.Periodic (· ∈ A) (2 * π))
    (hfin : (A ∩ Ico 0 (2 * π)).Finite) (h2 : 2 ≤ (A ∩ Ico 0 (2 * π)).ncard) :
    ∃ (n : ℕ) (θ : Fin (n + 1) → ℝ), 2 ≤ n ∧ StrictMono θ ∧ θ (Fin.last n) = θ 0 + 2 * π ∧
      (∀ k, θ k ∈ A) ∧ ∀ t ∈ Ico (θ 0) (θ 0 + 2 * π), t ∈ A → ∃ k : Fin n, θ k.castSucc = t := by
  classical
  rw [ncard_eq_toFinset_card _ hfin] at h2
  set P := hfin.toFinset
  have hP : ∀ t, t ∈ P ↔ t ∈ A ∧ t ∈ Ico 0 (2 * π) := fun t => hfin.mem_toFinset
  obtain ⟨n, hn⟩ : ∃ n, P.card = n + 1 := ⟨P.card - 1, by omega⟩
  set e := P.orderEmbOfFin hn
  have he : ∀ k, e k ∈ A ∧ e k ∈ Ico 0 (2 * π) := fun k =>
    (hP _).1 (P.orderEmbOfFin_mem hn k)
  set θ : Fin (n + 1 + 1) → ℝ := Fin.snoc e (e 0 + 2 * π)
  have hc : ∀ k, θ k.castSucc = e k := fun k => by simp [θ]
  have h0 : θ 0 = e 0 := by rw [← Fin.castSucc_zero, hc]
  have hl : θ (Fin.last (n + 1)) = e 0 + 2 * π := by simp [θ]
  refine ⟨n + 1, θ, by omega, ?_, by rw [hl, h0], ?_, fun t ht htA => ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun k => ?_
    rw [hc]
    rcases Fin.eq_castSucc_or_eq_last k.succ with ⟨j, hj⟩ | hj
    · rw [hj, hc]
      exact e.strictMono (Fin.castSucc_lt_castSucc_iff.1 (hj ▸ k.castSucc_lt_succ))
    · rw [hj, hl]
      linarith [(he k).2.2, (he 0).2.1]
  · refine Fin.lastCases ?_ fun k => (hc k).symm ▸ (he k).1
    rw [hl]
    exact (iff_of_eq (hA (e 0))).2 (he 0).1
  · rw [h0] at ht
    have hlt : t < 2 * π := by
      by_contra! hge
      have hm : t - 2 * π ∈ P := (hP _).2 ⟨by
        have := hA (t - 2 * π)
        rw [sub_add_cancel] at this
        exact (iff_of_eq this).1 htA, by linarith, by linarith [ht.2, (he 0).2.2]⟩
      obtain ⟨j, hj⟩ := (P.range_orderEmbOfFin hn).superset (Finset.mem_coe.2 hm)
      linarith [e.monotone (Fin.zero_le j), hj, ht.2]
    obtain ⟨k, hk⟩ := (P.range_orderEmbOfFin hn).superset
      (Finset.mem_coe.2 ((hP t).2 ⟨htA, (he 0).2.1.trans ht.1, hlt⟩))
    exact ⟨k, (hc k).trans hk⟩

/-- A point of a period lies at or between consecutive angles. -/
lemma exists_interval {n : ℕ} {θ : Fin (n + 1) → ℝ} {t : ℝ}
    (ht : t ∈ Ico (θ 0) (θ (Fin.last n))) :
    ∃ k : Fin n, θ k.castSucc = t ∨ t ∈ Ioo (θ k.castSucc) (θ k.succ) := by
  classical
  induction n with
  | zero => exact absurd ht.2 (not_lt.2 ht.1)
  | succ n ih =>
    rcases lt_or_ge t (θ (Fin.last n).castSucc) with h | h
    · obtain ⟨k, hk⟩ := ih (θ := θ ∘ Fin.castSucc)
        ⟨by simpa using ht.1, by simpa using h⟩
      exact ⟨k.castSucc, by simpa [← Fin.castSucc_succ] using hk⟩
    · refine ⟨Fin.last n, ?_⟩
      rcases h.eq_or_lt with e | h'
      · exact .inl e
      · exact .inr ⟨h', by simpa using ht.2⟩

lemma periodic_exp_mul_I : Function.Periodic (fun t : ℝ => exp (t * I)) (2 * π) := fun t => by
  simp only
  push_cast
  rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]

/-- No continuous periodic function takes every value only once in a period. -/
lemma not_injOn_periodic {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2 * π))
    (c : ℝ) : ¬ InjOn f (Ico c (c + 2 * π)) := by
  intro hi
  have hπ := Real.pi_pos
  obtain ⟨a, ha⟩ : ∃ a, f c < a ∧ a < f (c + π) ∨ f (c + π) < a ∧ a < f c := by
    rcases lt_trichotomy (f c) (f (c + π)) with h | h | h
    · obtain ⟨a, ha⟩ := exists_between h; exact ⟨a, .inl ha⟩
    · exact absurd (hi ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ h) (by linarith)
    · obtain ⟨a, ha⟩ := exists_between h; exact ⟨a, .inr ha⟩
  have h2 : f (c + 2 * π) = f c := hp c
  obtain ⟨u, hu, hua⟩ : ∃ u ∈ Ioo c (c + π), f u = a := by
    rcases ha with ha | ha
    · exact intermediate_value_Ioo (by linarith) hf.continuousOn ha
    · exact intermediate_value_Ioo' (by linarith) hf.continuousOn ha
  obtain ⟨v, hv, hva⟩ : ∃ v ∈ Ioo (c + π) (c + 2 * π), f v = a := by
    rcases ha with ha | ha
    · exact intermediate_value_Ioo' (by linarith) hf.continuousOn (h2.symm ▸ ha)
    · exact intermediate_value_Ioo (by linarith) hf.continuousOn (h2.symm ▸ ha)
  have := hi ⟨hu.1.le, by linarith [hu.2]⟩ ⟨by linarith [hv.1], hv.2⟩ (hua.trans hva.symm)
  linarith [hu.2, hv.1]

namespace CellGraph

variable (A : S.CellGraph)

/-- A connected part of the graph without vertices lies on one edge. -/
lemma exists_subset_edge {P : Set S.carrier} (hP : IsPreconnected P) (hne : P.Nonempty)
    (hsub : P ⊆ A.graph \ A.vertices) : ∃ i, P ⊆ A.edge i '' Ioo 0 1 := by
  choose N P' Q' hN hxN hNΓ h using A.sides
  set O := fun i => ⋃ (x : S.carrier) (hx : x ∈ A.edge i '' Ioo 0 1), N i x hx
  have hO : ∀ i, O i ∩ A.graph ⊆ A.edge i '' Ioo 0 1 := fun i y ⟨hy, hyΓ⟩ => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    exact hNΓ i x hx ⟨hy, hyΓ⟩
  have hEO : ∀ i, A.edge i '' Ioo 0 1 ⊆ O i := fun i x hx =>
    mem_iUnion₂.2 ⟨x, hx, hxN i x hx⟩
  have hOo : ∀ i, IsOpen (O i) := fun i => isOpen_iUnion fun x => isOpen_iUnion fun hx => hN i x hx
  have hmem : ∀ x ∈ P, ∃ i, x ∈ A.edge i '' Ioo 0 1 := fun x hx =>
    mem_iUnion.1 ((A.cover (hsub hx).1).resolve_left (hsub hx).2)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := hmem x hx
  refine ⟨i, fun y hy => hO i ⟨?_, (hsub hy).1⟩⟩
  by_contra hn
  obtain ⟨j, hj⟩ := hmem y hy
  have hji : j ≠ i := fun e => hn (hEO i (e ▸ hj))
  obtain ⟨w, hwP, hwi, hwo⟩ := hP (O i) (⋃ j ∈ ({i}ᶜ : Set (Fin A.numEdges)), O j) (hOo i)
    (isOpen_biUnion fun j _ => hOo j) (fun w hw => by
      obtain ⟨j, hj⟩ := hmem w hw
      by_cases e : j = i
      · exact .inl (hEO i (e ▸ hj))
      · exact .inr (mem_iUnion₂.2 ⟨j, e, hEO j hj⟩))
    ⟨x, hx, hEO i hi⟩ ⟨y, hy, mem_iUnion₂.2 ⟨j, hji, hEO j hj⟩⟩
  obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 hwo
  exact (A.disjoint (Ne.symm hk)).notMem_of_mem_left (hO i ⟨hwi, (hsub hwP).1⟩)
    (hO k ⟨hwk, (hsub hwP).1⟩)

/-- The closed image of a circle with no vertex strictly inside a period does not fit on an
edge. -/
lemma exists_vertices_on_rim {G : ℂ → S.carrier} (hG : ContinuousOn G (closedBall 0 1))
    (hi : InjOn G (closedBall 0 1)) (hrim : G '' sphere 0 1 ⊆ A.graph) (c : ℝ) :
    ∃ t ∈ Ioo c (c + 2 * π), G (exp (t * I)) ∈ A.vertices := by
  set γ : ℝ → S.carrier := fun t => G (exp (t * I))
  have hmem : ∀ t : ℝ, exp ((t : ℂ) * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  have hγc : Continuous γ := hG.comp_continuous (by fun_prop) hmem
  have hγp : Function.Periodic γ (2 * π) := periodic_exp_mul_I.comp G
  by_contra! hn
  have hπ := Real.pi_pos
  obtain ⟨i, hP⟩ := A.exists_subset_edge (P := γ '' Ioo c (c + 2 * π))
    (isPreconnected_Ioo.image _ hγc.continuousOn) ((nonempty_Ioo.2 (by linarith)).image _)
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hrim (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 (norm_exp_ofReal_mul_I t))),
        hn t ht⟩)
  have hcl : IsClosed (A.edge i '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (A.continuousOn i)).isClosed
  have hIco : ∀ t ∈ Icc c (c + 2 * π), γ t ∈ A.edge i '' Icc 0 1 := fun t ht => by
    rw [← closure_Ioo (by linarith : c ≠ c + 2 * π)] at ht
    exact closure_minimal (hP.trans (image_mono Ioo_subset_Icc_self)) hcl
      (hγc.continuousWithinAt.mem_closure_image ht)
  have hall : ∀ t, γ t ∈ A.edge i '' Icc 0 1 := fun t => by
    obtain ⟨t', ht', e⟩ := hγp.exists_mem_Ico Real.two_pi_pos t c
    exact e ▸ hIco t' (Ico_subset_Icc_self ht')
  refine not_injOn_periodic (f := fun t => invFunOn (A.edge i) (Icc 0 1) (γ t))
    ((continuousOn_invFunOn isCompact_Icc (A.continuousOn i) (A.injOn i)).comp_continuous hγc hall)
    (fun t => congrArg (invFunOn (A.edge i) (Icc 0 1)) (hγp t)) c fun a ha b hb hab => ?_
  refine eq_of_exp_mul_I (hi (hmem a) (hmem b) ?_)
    (abs_lt.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  exact ((invFunOn_eq (hall a)).symm.trans (congrArg (A.edge i) hab)).trans (invFunOn_eq (hall b))

/-- The data of a fan in a cell: a smooth parametrisation, a centre, and the angles of the
vertices on the rim. -/
lemma exists_fan {U : Set S.carrier} (hU : S.IsCell A.graph U) :
    ∃ (G : ℂ → S.carrier) (z : ℂ) (n : ℕ) (θ : Fin (n + 1) → ℝ),
      ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧ G '' ball 0 1 = U ∧
      G '' sphere 0 1 ⊆ A.graph ∧
      (∀ w ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ G w) ∧
      ‖z‖ < 1 ∧ (∀ p ∈ S.marked, p ∈ U → G z = p) ∧
      2 ≤ n ∧ StrictMono θ ∧ θ (Fin.last n) = θ 0 + 2 * π ∧
      (∀ k, G (exp (θ k * I)) ∈ A.vertices) ∧
      ∀ t ∈ Ico (θ 0) (θ 0 + 2 * π), G (exp (t * I)) ∈ A.vertices →
        ∃ k : Fin n, θ k.castSucc = t := by
  classical
  obtain ⟨hUo, hUsub, G₀, hG₀, hG₀i, rfl, hrim⟩ := hU
  obtain ⟨G, hGc, hGS, hGb, hGim, hGd⟩ := exists_smooth_disc (M := S.carrier) hG₀
    (hG₀i.mono ball_subset_closedBall) fun w hw => (hUsub (mem_image_of_mem _ hw)).1
  have hSim : G '' sphere 0 1 ⊆ A.graph := by rwa [hGS.image_eq]
  have hGi : InjOn G (closedBall 0 1) := by
    rw [← ball_union_sphere, injOn_union (disjoint_left.2 fun w h1 h2 => by simp_all)]
    refine ⟨hGb, ((hG₀i.mono sphere_subset_closedBall).congr hGS.symm), fun a ha b hb hab => ?_⟩
    exact (hUsub (hGim ▸ mem_image_of_mem G ha)).2 (hab ▸ hSim (mem_image_of_mem G hb))
  obtain ⟨z, hz, hzm⟩ : ∃ z : ℂ, ‖z‖ < 1 ∧ ∀ p ∈ S.marked, p ∈ G₀ '' ball 0 1 → G z = p := by
    by_cases h : ∃ p ∈ S.marked, p ∈ G₀ '' ball 0 1
    · obtain ⟨p, hp, hpU⟩ := h
      obtain ⟨z, hz, rfl⟩ := hGim.superset hpU
      exact ⟨z, mem_ball_zero_iff.1 hz, fun q hq hqU =>
        A.marked_cell _ ⟨hUo, hUsub, G₀, hG₀, hG₀i, rfl, hrim⟩ ⟨hp, hpU⟩ ⟨hq, hqU⟩⟩
    · push Not at h
      exact ⟨0, by simp, fun p hp hpU => absurd hpU (h p hp)⟩
  set γ : ℝ → S.carrier := fun t => G (exp (t * I))
  set T := {t | γ t ∈ A.vertices}
  have hper : Function.Periodic (· ∈ T) (2 * π) := fun t =>
    congrArg (fun y => y ∈ A.vertices) ((periodic_exp_mul_I.comp G) t)
  have hinj : InjOn γ (Ico 0 (2 * π)) := fun a ha b hb hab =>
    eq_of_exp_mul_I (hGi (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I a).le)
      (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I b).le) hab)
      (abs_lt.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  have hfin : (T ∩ Ico 0 (2 * π)).Finite :=
    Finite.of_finite_image (A.vertices.finite_toSet.subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.1))
      (hinj.mono inter_subset_right)
  have h2 : 2 ≤ (T ∩ Ico 0 (2 * π)).ncard := by
    have hπ := Real.two_pi_pos
    obtain ⟨t, -, ht⟩ := A.exists_vertices_on_rim hGc hGi hSim 0
    obtain ⟨t₁, ht₁, e₁⟩ := periodic_exp_mul_I.exists_mem_Ico₀ hπ t
    obtain ⟨s, hs, hsT⟩ := A.exists_vertices_on_rim hGc hGi hSim t₁
    obtain ⟨s₁, hs₁, es⟩ := periodic_exp_mul_I.exists_mem_Ico₀ hπ s
    have ht₁T : t₁ ∈ T := show G (exp (t₁ * I)) ∈ A.vertices from e₁ ▸ ht
    have hsT₁ : s₁ ∈ T := show G (exp (s₁ * I)) ∈ A.vertices from es ▸ hsT
    refine (one_lt_ncard hfin).2 ⟨t₁, ⟨ht₁T, ht₁⟩, s₁, ⟨hsT₁, hs₁⟩, fun e => ?_⟩
    subst e
    exact hs.1.ne' (eq_of_exp_mul_I es (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  obtain ⟨n, θ, hn, hmono, hlast, hθA, hθall⟩ := exists_cyclic_angles hper hfin h2
  exact ⟨G, z, n, θ, hGc, hGi, hGim, hSim, hGd, hz, hzm, hn, hmono, hlast, hθA, hθall⟩

/-- Consecutive angles bound an interval carried by the rim onto one edge. -/
lemma exists_edge_bijOn {G : ℂ → S.carrier} (hG : ContinuousOn G (closedBall 0 1))
    (hi : InjOn G (closedBall 0 1)) (hrim : G '' sphere 0 1 ⊆ A.graph) {a b : ℝ} (hab : a < b)
    (hb : b < a + 2 * π) (ha' : G (exp (a * I)) ∈ A.vertices) (hb' : G (exp (b * I)) ∈ A.vertices)
    (hmid : ∀ t ∈ Ioo a b, G (exp (t * I)) ∉ A.vertices) :
    ∃ i, BijOn (fun t : ℝ => G (exp (t * I))) (Ioo a b) (A.edge i '' Ioo 0 1) := by
  set γ : ℝ → S.carrier := fun t => G (exp (t * I))
  have hmem : ∀ t : ℝ, exp ((t : ℂ) * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  have hγc : Continuous γ := hG.comp_continuous (by fun_prop) hmem
  obtain ⟨i, hP⟩ := A.exists_subset_edge (P := γ '' Ioo a b)
    (isPreconnected_Ioo.image _ hγc.continuousOn) ((nonempty_Ioo.2 hab).image _) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hrim (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 (norm_exp_ofReal_mul_I t))),
        hmid t ht⟩)
  have hI : ∀ t ∈ Icc a b, γ t ∈ A.edge i '' Icc 0 1 := fun t ht => by
    rw [← closure_Ioo hab.ne] at ht
    exact closure_minimal (hP.trans (image_mono Ioo_subset_Icc_self))
      (isCompact_Icc.image_of_continuousOn (A.continuousOn i)).isClosed
      (hγc.continuousWithinAt.mem_closure_image ht)
  set f : ℝ → ℝ := fun t => invFunOn (A.edge i) (Icc 0 1) (γ t)
  have hfc : ContinuousOn f (Icc a b) :=
    (continuousOn_invFunOn isCompact_Icc (A.continuousOn i) (A.injOn i)).comp hγc.continuousOn hI
  have hf : ∀ t ∈ Icc a b, f t ∈ Icc (0 : ℝ) 1 ∧ A.edge i (f t) = γ t := fun t ht =>
    ⟨invFunOn_mem (hI t ht), invFunOn_eq (hI t ht)⟩
  have hend : ∀ t ∈ Icc a b, γ t ∈ A.vertices → f t = 0 ∨ f t = 1 := fun t ht hv => by
    obtain ⟨hm, he⟩ := hf t ht
    by_contra! hn
    exact (A.mapsTo i ⟨lt_of_le_of_ne hm.1 (Ne.symm hn.1), lt_of_le_of_ne hm.2 hn.2⟩).2 (he ▸ hv)
  have hinj : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, γ u = γ v → u = v := fun u hu v hv h =>
    eq_of_exp_mul_I (hi (hmem u) (hmem v) h)
      (abs_lt.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩)
  have hne : f a ≠ f b := fun e => hab.ne (hinj a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le)
    (((hf a (left_mem_Icc.2 hab.le)).2.symm.trans (congrArg (A.edge i) e)).trans
      (hf b (right_mem_Icc.2 hab.le)).2))
  refine ⟨i, fun t ht => hP (mem_image_of_mem γ ht), fun u hu v hv h =>
    hinj u (Ioo_subset_Icc_self hu) v (Ioo_subset_Icc_self hv) h, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨t, ht, rfl⟩ : s ∈ f '' Ioo a b := by
    rcases hend a (left_mem_Icc.2 hab.le) ha' with e | e <;>
      rcases hend b (right_mem_Icc.2 hab.le) hb' with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · exact intermediate_value_Ioo hab.le hfc (by rwa [e, e'])
    · exact intermediate_value_Ioo' hab.le hfc (by rwa [e, e'])
    · exact absurd (e.trans e'.symm) hne
  exact ⟨t, ht, (hf t (Ioo_subset_Icc_self ht)).2.symm⟩

/-- The cells beside a point of an edge are the cells of its sides. -/
lemma exists_beside (i : Fin A.numEdges) {x : S.carrier} (hx : x ∈ A.edge i '' Ioo 0 1) :
    ∃ U U', S.IsCell A.graph U ∧ S.IsCell A.graph U' ∧ x ∈ closure U ∧ x ∈ closure U' ∧
      (∀ W, S.IsCell A.graph W → x ∈ closure W → W = U ∨ W = U') ∧
      (x ∈ S.boundary → U = U') ∧ (x ∈ S.interior → U ≠ U') := by
  obtain ⟨N, P, Q, hN, hxN, hNΓ, hP, hQ, hNPQ, hxP, hxQ, hbd⟩ := A.sides i x hx
  have hcell : ∀ R : Set S.carrier, IsPreconnected R → R ⊆ N \ A.graph → x ∈ closure R →
      ∃ U, S.IsCell A.graph U ∧ R ⊆ U := fun R hR hRN hxR => by
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨x, hxR⟩
    obtain ⟨U, hU, hyU⟩ := A.exists_cell y (hRN hy).2
    exact ⟨U, hU, hU.subset_of_inter hR (disjoint_left.2 fun _ h => (hRN h).2) ⟨y, hy, hyU⟩⟩
  obtain ⟨U, hU, hPU⟩ := hcell P hP (hNPQ ▸ subset_union_left) hxP
  obtain ⟨U', hU', hQU⟩ := hcell Q hQ (hNPQ ▸ subset_union_right) hxQ
  refine ⟨U, U', hU, hU', closure_mono hPU hxP, closure_mono hQU hxQ, fun W hW hxW => ?_,
    fun hb => ?_, fun hint e => ?_⟩
  · obtain ⟨y, hyN, hyW⟩ := mem_closure_iff.1 hxW N hN hxN
    have hy : y ∈ P ∪ Q := hNPQ ▸ (⟨hyN, (hW.2.1 hyW).2⟩ : y ∈ N \ A.graph)
    exact hy.imp (fun h => hW.eq_of_inter hU ⟨y, hyW, hPU h⟩)
      fun h => hW.eq_of_inter hU' ⟨y, hyW, hQU h⟩
  · obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨x, hxP⟩
    exact hU.eq_of_inter hU' ⟨y, hPU hy, hQU (hbd hb ▸ hy)⟩
  · subst e
    have hsub : N \ A.graph ⊆ U := hNPQ ▸ union_subset hPU hQU
    have hNU : N ⊆ closure U := fun y hy => by
      by_cases hyΓ : y ∈ A.graph
      · obtain ⟨N', P', Q', hN', hyN', -, -, -, hN'PQ, hyP', -, -⟩ := A.sides i y (hNΓ ⟨hy, hyΓ⟩)
        refine closure_mono ?_ (hN.inter_closure ⟨hy, hyP'⟩)
        exact fun w ⟨hwN, hwP⟩ => hsub ⟨hwN, (hN'PQ.symm ▸ .inl hwP : w ∈ N' \ A.graph).2⟩
      · exact subset_closure (hsub ⟨hy, hyΓ⟩)
    obtain ⟨-, hUsub, G, hG, hGi, hGb, hGs⟩ := hU
    have hcl : closure U ⊆ G '' closedBall 0 1 := by
      rw [← hGb]
      exact closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn hG).isClosed
    obtain ⟨t, ht, rfl⟩ := hx
    refine not_mem_nhds_of_mem_rim hG hGi hint ?_
      (mem_of_superset (hN.mem_nhds hxN) (hNU.trans hcl))
    obtain ⟨w, hw, hwx⟩ := hcl (closure_mono hPU hxP)
    refine ⟨w, mem_sphere_zero_iff_norm.2
      ((mem_closedBall_zero_iff.1 hw).eq_of_not_lt fun h => ?_), hwx⟩
    exact (hUsub (hGb ▸ ⟨w, mem_ball_zero_iff.2 h, hwx⟩)).2 (A.mapsTo i ht).1

include A in
/-- **A cell graph gives an ideal triangulation** of the surface with more marked points, with
distinct ends at every edge. -/
theorem exists_idealTriangulation :
    ∃ (V : Finset S.carrier) (T : IdealTriangulation (S.withMarked V)),
      S.marked ⊆ V ∧ ∀ i, T.edge i 0 ≠ T.edge i 1 := by
  classical
  let ι := {U : Set S.carrier // S.IsCell A.graph U}
  have : Finite ι := A.finite_cells.to_subtype
  have : Fintype ι := Fintype.ofFinite ι
  choose G z n θ hGc hGi hGim hrim hGd hz hzm hn hmono hlast hθv hθall using
    fun U : ι => A.exists_fan U.2
  set c : ι → S.carrier := fun U => G U (z U)
  have hUsub : ∀ U : ι, U.1 ⊆ S.interior \ A.graph := fun U => U.2.2.1
  have hball : ∀ U {w : ℂ}, ‖w‖ < 1 → G U w ∈ U.1 := fun U w hw =>
    (hGim U).subset (mem_image_of_mem _ (mem_ball_zero_iff.2 hw))
  have hsame : ∀ {U U' : ι} {y : S.carrier}, y ∈ U.1 → y ∈ U'.1 → U = U' := fun {U U' y} h h' =>
    Subtype.ext (U.2.eq_of_inter U'.2 ⟨y, h, h'⟩)
  set V : Finset S.carrier := A.vertices ∪ Finset.univ.image c
  have hVΓ : ∀ {y}, y ∈ V → y ∈ A.graph → y ∈ A.vertices := fun {y} hy hyΓ => by
    refine (Finset.mem_union.1 hy).resolve_right fun h => ?_
    obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 h
    exact (hUsub U (hball U (hz U))).2 hyΓ
  have hnot : ∀ U {w : ℂ}, ‖w‖ < 1 → w ≠ z U → G U w ∉ V := fun U w hw hwz hV => by
    rcases Finset.mem_union.1 hV with h | h
    · exact (hUsub U (hball U hw)).2 (A.vertices_subset h)
    · obtain ⟨U', -, e⟩ := Finset.mem_image.1 h
      have hcU : c U' ∈ U.1 := e.symm ▸ hball U hw
      obtain rfl : U' = U := hsame (hball U' (hz U')) hcU
      exact hwz (hGi _ (mem_closedBall_zero_iff.2 hw.le) (mem_closedBall_zero_iff.2 (hz _).le)
        e.symm)
  have hray_mem : ∀ U (φ : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, discRay (z U) φ s ∈ closedBall (0 : ℂ) 1 :=
    fun U φ s hs => by
      rcases hs.2.eq_or_lt with rfl | h
      · simp [norm_exp_ofReal_mul_I]
      · exact mem_closedBall_zero_iff.2 (norm_discRay_lt (hz U) ⟨hs.1, h⟩).le
  have hray_ne : ∀ U (φ s : ℝ), 0 < s → discRay (z U) φ s ≠ z U := fun U φ s hs e => by
    have := discRay_sub (z U) φ s
    rw [e, sub_self, eq_comm, mul_eq_zero] at this
    rcases this with h | h
    · exact hs.ne' (by exact_mod_cast h)
    · exact (hz U).ne (by rw [← sub_eq_zero.1 h, norm_exp_ofReal_mul_I])
  -- the angles
  have hspan : ∀ U k, θ U k ∈ Icc (θ U 0) (θ U 0 + 2 * π) := fun U k =>
    ⟨(hmono U).monotone (Fin.zero_le k), (hlast U).symm ▸ (hmono U).monotone (Fin.le_last k)⟩
  have hlt : ∀ U (k : Fin (n U)), θ U k.castSucc < θ U k.succ := fun U k =>
    hmono U k.castSucc_lt_succ
  have hgap : ∀ U (k : Fin (n U)), θ U k.succ < θ U k.castSucc + 2 * π := fun U k => by
    by_contra! h
    have h1 : θ U k.succ = θ U (Fin.last (n U)) :=
      le_antisymm ((hmono U).monotone (Fin.le_last _))
        (by linarith [hlast U, (hspan U k.castSucc).1])
    have h2 : θ U k.castSucc = θ U 0 := by linarith [(hspan U k.castSucc).1, hlast U]
    have e1 := congrArg Fin.val ((hmono U).injective h1)
    have e2 := congrArg Fin.val ((hmono U).injective h2)
    simp at e1 e2
    have := hn U
    omega
  have hmid : ∀ U (k : Fin (n U)), ∀ t ∈ Ioo (θ U k.castSucc) (θ U k.succ),
      G U (exp (t * I)) ∉ A.vertices := fun U k t ht hv => by
    obtain ⟨j, rfl⟩ := hθall U t
      ⟨(hspan U k.castSucc).1.trans ht.1.le, ht.2.trans_le (hspan U k.succ).2⟩ hv
    have h1 := (hmono U).lt_iff_lt.1 ht.1
    have h2 := (hmono U).lt_iff_lt.1 ht.2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  have huniq : ∀ U (k j : Fin (n U)) (t : ℝ), t ∈ Ioo (θ U k.castSucc) (θ U k.succ) →
      t ∈ Ioo (θ U j.castSucc) (θ U j.succ) → k = j := fun U k j t hk hj => by
    have h1 := (hmono U).lt_iff_lt.1 (hk.1.trans hj.2)
    have h2 := (hmono U).lt_iff_lt.1 (hj.1.trans hk.2)
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
    exact Fin.ext (by omega)
  have hangle : ∀ U (k j : Fin (n U)),
      exp (θ U k.castSucc * I) = exp (θ U j.castSucc * I) → k = j := fun U k j e => by
    have h : ∀ k : Fin (n U), θ U k.castSucc < θ U 0 + 2 * π := fun k =>
      hlast U ▸ hmono U k.castSucc_lt_last
    exact Fin.castSucc_injective _ ((hmono U).injective (eq_of_exp_mul_I e (abs_lt.2
      ⟨by linarith [(hspan U k.castSucc).1, h j], by linarith [(hspan U j.castSucc).1, h k]⟩)))
  -- the edge after the last of a cell is the first
  set nxt : ∀ U, Fin (n U) → Fin (n U) := fun U k =>
    ⟨(k + 1) % n U, Nat.mod_lt _ (by linarith [hn U])⟩
  have hnxt : ∀ U k, exp ((θ U (Fin.succ k) : ℝ) * I) = exp ((θ U (nxt U k).castSucc : ℝ) * I) :=
    fun U k => by
      rcases Nat.lt_or_ge (k + 1 : ℕ) (n U) with h | h
      · rw [show (nxt U k).castSucc = k.succ from Fin.ext (by simp [nxt, Nat.mod_eq_of_lt h])]
      · have hk : (k + 1 : ℕ) = n U := le_antisymm k.2 h
        rw [show k.succ = Fin.last (n U) from Fin.ext (by simp [hk]),
          show (nxt U k).castSucc = 0 from Fin.ext (by simp [nxt, hk]), hlast]
        exact periodic_exp_mul_I (θ U 0)
  have hnxt_ne : ∀ U k, nxt U k ≠ k := fun U k e => by
    have := congrArg Fin.val e
    simp only [nxt] at this
    rcases Nat.lt_or_ge (k + 1 : ℕ) (n U) with h | h
    · rw [Nat.mod_eq_of_lt h] at this; omega
    · rw [show (k + 1 : ℕ) = n U from le_antisymm k.2 h, Nat.mod_self] at this
      linarith [hn U, le_antisymm k.2 h]
  have hnxt_surj : ∀ U, Surjective (nxt U) := fun U => by
    refine Finite.injective_iff_surjective.1 fun k j e => ?_
    have := congrArg Fin.val e
    simp only [nxt] at this
    rcases Nat.lt_or_ge (k + 1 : ℕ) (n U) with h | h <;>
      rcases Nat.lt_or_ge (j + 1 : ℕ) (n U) with h' | h'
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at this; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h, le_antisymm j.2 h', Nat.mod_self] at this; omega
    · rw [le_antisymm k.2 h, Nat.mod_eq_of_lt h', Nat.mod_self] at this; omega
    · exact Fin.ext (by have := le_antisymm k.2 h; have := le_antisymm j.2 h'; omega)
  choose E hE using fun q : Σ U, Fin (n U) => A.exists_edge_bijOn (hGc q.1) (hGi q.1) (hrim q.1)
    (hlt q.1 q.2) (hgap q.1 q.2) (hθv q.1 _) (hθv q.1 _) (hmid q.1 q.2)
  -- the edges
  let old : Fin A.numEdges → IdealArc (S.withMarked V) := fun i =>
    { toFun := A.edge i
      continuousOn := A.continuousOn i
      zero_mem := Finset.mem_union_left _ (A.zero_mem i)
      one_mem := Finset.mem_union_left _ (A.one_mem i)
      injOn := (A.injOn i).mono Ioo_subset_Icc_self
      notMem_marked := fun t ht h => (A.mapsTo i ht).2 (hVΓ h (A.mapsTo i ht).1)
      contMDiffOn := A.contMDiffOn i
      immersion := A.immersion i
      interior_or_boundary := A.interior_or_boundary i }
  have hrad : ∀ U φ, ∀ t ∈ Ioo (0 : ℝ) 1, ‖discRay (z U) φ t‖ < 1 := fun U φ t ht =>
    norm_discRay_lt (hz U) ⟨ht.1.le, ht.2⟩
  have hdray : ∀ U φ, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (discRay (z U) φ) := fun U φ => by
    refine ContDiff.contMDiff ?_
    unfold discRay
    exact ((ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).mul contDiff_const).add
      (ofRealCLM.contDiff.mul contDiff_const)
  let new : (Σ U, Fin (n U)) → IdealArc (S.withMarked V) := fun q =>
    { toFun := fun t => G q.1 (discRay (z q.1) (θ q.1 q.2.castSucc) t)
      continuousOn := (hGc q.1).comp (hdray _ _).continuous.continuousOn
        fun t ht => hray_mem _ _ t ht
      zero_mem := by
        simp only [discRay_zero]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem c (Finset.mem_univ q.1))
      one_mem := by
        simp only [discRay_one]
        exact Finset.mem_union_left _ (hθv _ _)
      injOn := (hGi q.1).comp ((injOn_discRay (hz q.1) _).mono Ioo_subset_Icc_self)
        fun t ht => hray_mem _ _ t (Ioo_subset_Icc_self ht)
      notMem_marked := fun t ht => hnot _ (hrad _ _ t ht) (hray_ne _ _ _ ht.1)
      contMDiffOn := fun t ht =>
        ((hGd q.1 _ (mem_ball_zero_iff.2 (hrad _ _ t ht))).contMDiffAt.comp t
          (hdray _ _ t)).contMDiffWithinAt
      immersion := fun t ht h => by
        set φ := θ q.1 q.2.castSucc
        have hd : HasDerivAt (discRay (z q.1) φ) (exp (φ * I) - z q.1) t := by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := ofRealCLM.hasDerivAt
          refine (((h1.const_sub (1 : ℂ)).mul_const (z q.1)).add
            (h1.mul_const (exp (φ * I)))).congr_deriv (by ring) |>.congr_of_eventuallyEq ?_
          filter_upwards with s
          simp [discRay]
        have hloc := hGd q.1 _ (mem_ball_zero_iff.2 (hrad q.1 φ t ht))
        have hcomp := (hloc.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
          (hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt)
        change mfderiv 𝓘(ℝ) (𝓡∂ 2) (G q.1 ∘ discRay (z q.1) φ) t 1 = 0 at h
        rw [hcomp.mfderiv] at h
        have h' : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (G q.1) (discRay (z q.1) φ t)
            ((1 : ℝ) • (exp (φ * I) - z q.1)) = 0 := h
        rw [one_smul] at h'
        have h0 := (hloc.mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1 h'
        exact (hz q.1).ne (by rw [← sub_eq_zero.1 h0, norm_exp_ofReal_mul_I])
      interior_or_boundary :=
        .inl fun t ht => (hUsub q.1 (hball _ (hrad _ _ t ht))).1 }
  let edge : Fin A.numEdges ⊕ (Σ U, Fin (n U)) → IdealArc (S.withMarked V) := Sum.elim old new
  let side : (Σ U, Fin (n U)) → Fin 3 → Fin A.numEdges ⊕ (Σ U, Fin (n U)) := fun q =>
    ![.inr q, .inl (E q), .inr ⟨q.1, nxt q.1 q.2⟩]
  let face : (Σ U, Fin (n U)) → EuclideanPlane → S.carrier := fun q =>
    G q.1 ∘ fanMap (z q.1) (θ q.1 q.2.castSucc) (θ q.1 q.2.succ)
  have hsec : ∀ q : Σ U, Fin (n U), ∀ y ∈ face q '' stdTriangleInterior,
      ∃ φ ∈ Ioo (θ q.1 q.2.castSucc) (θ q.1 q.2.succ), ∃ s ∈ Ioo (0 : ℝ) 1,
        G q.1 (discRay (z q.1) φ s) = y := fun q y hy => by
    rw [show face q = G q.1 ∘ _ from rfl, image_comp, image_fanMap_interior (hlt _ _)] at hy
    obtain ⟨_, ⟨⟨φ, s⟩, ⟨hφ, hs⟩, rfl⟩, rfl⟩ := hy
    exact ⟨φ, hφ, s, hs, rfl⟩
  have hrayeq : ∀ U {φ φ' s s' : ℝ}, s ∈ Ioo (0 : ℝ) 1 → s' ∈ Ioo (0 : ℝ) 1 →
      G U (discRay (z U) φ s) = G U (discRay (z U) φ' s') → exp (φ * I) = exp (φ' * I) :=
    fun U φ φ' s s' hs hs' h => (discRay_inj (hz U) hs.1 hs'.1
      (hGi U (hray_mem U φ s (Ioo_subset_Icc_self hs))
        (hray_mem U φ' s' (Ioo_subset_Icc_self hs')) h)).2
  have hface_U : ∀ q, ∀ y ∈ face q '' stdTriangleInterior, y ∈ (q.1 : Set S.carrier) :=
    fun q y hy => by
      obtain ⟨φ, -, s, hs, rfl⟩ := hsec q y hy
      exact hball _ (hrad _ φ s hs)
  have hnew_U : ∀ q, ∀ y ∈ (new q).inner, y ∈ (q.1 : Set S.carrier) := by
    rintro q _ ⟨t, ht, rfl⟩
    exact hball _ (hrad _ _ t ht)
  have hold_Γ : ∀ i, ∀ y ∈ (old i).inner, y ∈ A.graph := by
    rintro i _ ⟨t, ht, rfl⟩
    exact (A.mapsTo i ht).1
  have hfan_maps : ∀ q : Σ U, Fin (n U), MapsTo
      (fanMap (z q.1) (θ q.1 q.2.castSucc) (θ q.1 q.2.succ)) stdTriangle (closedBall 0 1) :=
    fun q p hp => hray_mem _ _ _ ⟨add_nonneg hp.1 hp.2.1, hp.2.2⟩
  -- counting
  have hcount : ∀ i, ∀ d : ℕ,
      (∀ x ∈ A.edge i '' Ioo 0 1, {U : ι | x ∈ G U '' sphere 0 1}.ncard = d) →
      {p : (Σ U, Fin (n U)) × Fin 3 | side p.1 p.2 = .inl i}.ncard = d := fun i d hd => by
    have hm : A.edge i (1 / 2) ∈ A.edge i '' Ioo 0 1 := mem_image_of_mem _
      ⟨by norm_num, by norm_num⟩
    set x := A.edge i (1 / 2)
    rw [← hd x hm]
    have hk : ∀ {p : (Σ U, Fin (n U)) × Fin 3}, side p.1 p.2 = .inl i → p.2 = 1 ∧ E p.1 = i := by
      rintro ⟨q, k⟩ h
      fin_cases k <;> simp [side] at h ⊢
      exact h
    have hx : ∀ q, E q = i → ∃ t ∈ Ioo (θ q.1 q.2.castSucc) (θ q.1 q.2.succ),
        G q.1 (exp (t * I)) = x := fun q hq => (hE q).surjOn (hq.symm ▸ hm)
    refine ncard_congr (fun p _ => p.1.1) (fun p hp => ?_) (fun p p' hp hp' e => ?_)
      fun U hU => ?_
    · obtain ⟨t, -, ht⟩ := hx p.1 (hk hp).2
      exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_exp_ofReal_mul_I t), ht⟩
    · obtain ⟨⟨U, k⟩, a⟩ := p
      obtain ⟨⟨U', j⟩, a'⟩ := p'
      obtain rfl : U = U' := e
      obtain ⟨rfl : a = 1, h⟩ := hk hp
      obtain ⟨rfl : a' = 1, h'⟩ := hk hp'
      obtain ⟨t, ht, htx⟩ := hx ⟨U, k⟩ h
      obtain ⟨t', ht', htx'⟩ := hx ⟨U, j⟩ h'
      have e : t = t' := eq_of_exp_mul_I (hGi U
        (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le)
        (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t').le) (htx.trans htx'.symm))
        (abs_lt.2 ⟨by linarith [ht.1, ht'.2, (hspan U k.castSucc).1, (hspan U j.succ).2],
          by linarith [ht.2, ht'.1, (hspan U k.succ).2, (hspan U j.castSucc).1]⟩)
      rw [huniq U k j t ht (e ▸ ht')]
    · obtain ⟨w, hw, hwx⟩ := hU
      obtain ⟨t₀, rfl⟩ := (norm_eq_one_iff w).1 (mem_sphere_zero_iff_norm.1 hw)
      obtain ⟨t, ht, e⟩ := periodic_exp_mul_I.exists_mem_Ico Real.two_pi_pos t₀ (θ U 0)
      have hxv : x ∉ A.vertices := (A.mapsTo i ⟨by norm_num, by norm_num⟩).2
      have htx : G U (exp (t * I)) = x := by
        rw [show exp ((t : ℂ) * I) = exp ((t₀ : ℂ) * I) from e.symm]
        exact hwx
      obtain ⟨k, rfl | hk'⟩ := exists_interval (θ := θ U) (t := t) (by rwa [hlast U])
      · exact absurd (htx ▸ hθv U k.castSucc) hxv
      · have hEi : E ⟨U, k⟩ = i := by
          by_contra hne
          exact (A.disjoint hne).notMem_of_mem_left ((hE ⟨U, k⟩).mapsTo hk') (htx.symm ▸ hm)
        exact ⟨(⟨U, k⟩, 1), by simp [side, hEi], rfl⟩
  have hbeside : ∀ i, ∀ x ∈ A.edge i '' Ioo 0 1, ∃ U U' : ι,
      {W : ι | x ∈ G W '' sphere 0 1} = {U, U'} ∧
        (x ∈ S.boundary → U = U') ∧ (x ∈ S.interior → U ≠ U') := fun i x hx => by
    obtain ⟨U, U', hU, hU', hxU, hxU', hall, hb, hi⟩ := A.exists_beside i hx
    have hxΓ : x ∈ A.graph := by
      obtain ⟨t, ht, rfl⟩ := hx
      exact (A.mapsTo i ht).1
    have hrim' : ∀ W : ι, x ∈ closure W.1 → x ∈ G W '' sphere 0 1 := fun W hW => by
      obtain ⟨w, hw, rfl⟩ := closure_minimal ((hGim W).ge.trans (image_mono ball_subset_closedBall))
        ((isCompact_closedBall _ _).image_of_continuousOn (hGc W)).isClosed hW
      exact ⟨w, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hw).eq_of_not_lt fun h =>
        (hUsub W (hball W h)).2 hxΓ), rfl⟩
    refine ⟨⟨U, hU⟩, ⟨U', hU'⟩, ext fun W => ⟨fun hW => ?_, ?_⟩, fun h => Subtype.ext (hb h),
      fun h e => hi h (congrArg Subtype.val e)⟩
    · obtain ⟨w, hw, rfl⟩ := hW
      have : G W w ∈ closure W.1 := by
        rw [← hGim W]
        exact ((hGc W).mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure
          (mem_image_of_mem _ (by rw [closure_ball (0 : ℂ) one_ne_zero];
                                  exact sphere_subset_closedBall hw))
      exact (hall W.1 W.2 this).imp (fun h => Subtype.ext h) fun h => Subtype.ext h
    · rintro (rfl | rfl)
      exacts [hrim' ⟨U, hU⟩ hxU, hrim' ⟨U', hU'⟩ hxU']
  have hc1 : ∀ e, (edge e).IsBoundary →
      {p : (Σ U, Fin (n U)) × Fin 3 | side p.1 p.2 = e}.ncard = 1 := by
    rintro (i | q) hb
    · refine hcount i 1 fun x hx => ?_
      obtain ⟨U, U', h, hb', -⟩ := hbeside i x hx
      rw [h, hb' (hb hx), pair_eq_singleton, ncard_singleton]
    · exact absurd ⟨fun y hy => (hUsub _ (hnew_U q y hy)).1, hb⟩
        (new q).not_isInterior_and_isBoundary
  have hc2 : ∀ e, (edge e).IsInterior →
      {p : (Σ U, Fin (n U)) × Fin 3 | side p.1 p.2 = e}.ncard = 2 := by
    rintro (i | ⟨U, k⟩) hi
    · refine hcount i 2 fun x hx => ?_
      obtain ⟨U, U', h, -, hi'⟩ := hbeside i x hx
      rw [h, ncard_pair (hi' (hi hx))]
    · obtain ⟨j, rfl⟩ := hnxt_surj U k
      refine ncard_eq_two.2 ⟨(⟨U, nxt U j⟩, 0), (⟨U, j⟩, 2), by simp,
        ext fun p => ⟨fun h => ?_, ?_⟩⟩
      · obtain ⟨⟨W, l⟩, a⟩ := p
        fin_cases a <;> simp [side] at h ⊢
        · obtain ⟨rfl, h⟩ := h
          simpa using h
        · obtain ⟨rfl, h⟩ := h
          simpa using Finite.injective_iff_surjective.2 (hnxt_surj W) (by simpa using h)
      · rintro (rfl | rfl) <;> simp [side]
  -- the triangulation
  let eE := Fintype.equivFin (Fin A.numEdges ⊕ Σ U, Fin (n U))
  let eF := Fintype.equivFin (Σ U, Fin (n U))
  have htr : ∀ e', {p : Fin (Fintype.card (Σ U, Fin (n U))) × Fin 3 |
      eE (side (eF.symm p.1) p.2) = e'}.ncard = {p : (Σ U, Fin (n U)) × Fin 3 |
        side p.1 p.2 = eE.symm e'}.ncard := fun e' =>
    ncard_congr (fun p _ => (eF.symm p.1, p.2)) (fun p hp => eE.eq_symm_apply.2 hp)
      (fun p p' _ _ h => Prod.ext (eF.symm.injective (congrArg Prod.fst h))
        (congrArg (fun q : (Σ U, Fin (n U)) × Fin 3 => q.2) h))
      fun p hp => ⟨(eF p.1, p.2), by simpa [← eE.eq_symm_apply] using hp, by simp⟩
  obtain ⟨T, hm, hT⟩ := exists_idealTriangulation_of_topFaces (S := S.withMarked V)
    (fun e => edge (eE.symm e)) (fun f k => eE (side (eF.symm f) k)) (fun f => face (eF.symm f))
    (fun f => (hGc _).comp (continuousOn_fanMap _ _ _) (hfan_maps _))
    (fun f => by
      refine (hGi _).comp (injOn_fanMap (hz _) (hlt _ _) (hgap _ _).le) ?_
      exact fun p hp => hfan_maps _ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩)
    (fun f p hp => by
      obtain ⟨φ, -, s, hs, e⟩ := hsec _ _ (mem_image_of_mem (face (eF.symm f)) hp)
      exact ⟨(hUsub _ (hface_U _ _ (mem_image_of_mem _ hp))).1,
        e ▸ hnot _ (hrad _ φ s hs) (hray_ne _ φ s hs.1)⟩)
    (fun f k => by
      rw [eE.symm_apply_apply]
      obtain ⟨U, j⟩ := eF.symm f
      have hrays : ∀ φ, InjOn (G U) (discRay (z U) φ '' Ioo 0 1) := fun φ =>
        (hGi U).mono (mapsTo_iff_image_subset.1 fun t ht => hray_mem U φ t (Ioo_subset_Icc_self ht))
      fin_cases k
      all_goals simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
      · refine BijOn.comp ?_ (bijOn_fanMap_radii (hz U)).1
        rw [show (edge (side ⟨U, j⟩ 0)).inner = (fun t => G U (discRay (z U) (θ U j.castSucc) t)) ''
          Ioo 0 1 from rfl, ← image_image (G U)]
        exact (hrays _).bijOn_image
      · refine BijOn.comp ?_ (bijOn_fanMap_arc (hlt U j) (hgap U j).le)
        have h := (hE ⟨U, j⟩).image_eq
        rw [show (edge (side ⟨U, j⟩ 1)).inner = A.edge (E ⟨U, j⟩) '' Ioo 0 1 from rfl, ← h,
          ← image_image (G U)]
        refine ((hGi U).mono (image_subset_iff.2 fun t _ => ?_)).bijOn_image
        simp [norm_exp_ofReal_mul_I]
      · refine BijOn.comp ?_ (bijOn_fanMap_radii (hz U)).2
        have : discRay (z U) (θ U j.succ) = discRay (z U) (θ U (nxt U j).castSucc) :=
          funext fun s => by simp [discRay, hnxt U j]
        rw [show (edge (side ⟨U, j⟩ 2)).inner =
          (fun t => G U (discRay (z U) (θ U (nxt U j).castSucc) t)) '' Ioo 0 1 from rfl,
          ← image_image (G U), this]
        exact (hrays _).bijOn_image)
    (fun e e' h => by
      have h' : eE.symm e ≠ eE.symm e' := eE.symm.injective.ne h
      show Disjoint (edge (eE.symm e)).inner (edge (eE.symm e')).inner
      revert h'
      generalize eE.symm e = a
      generalize eE.symm e' = b
      intro h'
      refine disjoint_left.2 fun y hy hy' => ?_
      rcases a with i | q <;> rcases b with i' | q'
      · exact (A.disjoint fun e => h' (congrArg Sum.inl e)).notMem_of_mem_left hy hy'
      · exact (hUsub _ (hnew_U q' y hy')).2 (hold_Γ i y hy)
      · exact (hUsub _ (hnew_U q y hy)).2 (hold_Γ i' y hy')
      · obtain ⟨U, k⟩ := q
        obtain ⟨U', k'⟩ := q'
        obtain rfl := hsame (hnew_U _ y hy) (hnew_U _ y hy')
        obtain ⟨t, ht, rfl⟩ := hy
        obtain ⟨t', ht', e'⟩ := hy'
        exact h' (by rw [hangle U k k' (hrayeq U ht ht' e'.symm)]))
    (fun f g h => disjoint_left.2 fun y hy hy' => by
      have h' : eF.symm f ≠ eF.symm g := eF.symm.injective.ne h
      revert h' hy hy'
      generalize eF.symm f = q
      generalize eF.symm g = q'
      intro hy hy' h'
      obtain ⟨U, k⟩ := q
      obtain ⟨U', k'⟩ := q'
      obtain rfl := hsame (hface_U _ y hy) (hface_U _ y hy')
      obtain ⟨φ, hφ, s, hs, rfl⟩ := hsec _ y hy
      obtain ⟨φ', hφ', s', hs', e⟩ := hsec _ _ hy'
      have := eq_of_exp_mul_I (hrayeq U hs hs' e.symm) (abs_lt.2
        ⟨by linarith [hφ.1, hφ'.2, (hspan U k.castSucc).1, (hspan U k'.succ).2],
          by linarith [hφ.2, hφ'.1, (hspan U k.succ).2, (hspan U k'.castSucc).1]⟩)
      exact h' (by rw [huniq U k k' φ hφ (this ▸ hφ')]))
    (fun e f => disjoint_left.2 fun y hy hy' => by
      revert hy hy'
      generalize eE.symm e = a
      generalize eF.symm f = q'
      intro hy hy'
      rcases a with i | q
      · exact (hUsub _ (hface_U _ y hy')).2 (hold_Γ i y hy)
      · obtain ⟨U, k⟩ := q
        obtain ⟨U', k'⟩ := q'
        obtain rfl := hsame (hnew_U _ y hy) (hface_U _ y hy')
        obtain ⟨φ, hφ, s, hs, e'⟩ := hsec _ y hy'
        obtain ⟨t, ht, rfl⟩ := hy
        have h0 := hrayeq U hs ht e'
        have hkk := eq_of_exp_mul_I h0 (abs_lt.2
          ⟨by linarith [hφ.1, (hspan U k'.castSucc).1, (hspan U k.castSucc).2],
            by linarith [hφ.2, (hspan U k'.succ).2, (hspan U k.castSucc).1]⟩)
        exact hmid U k' φ hφ (hkk ▸ hθv U k.castSucc))
    (fun y => by
      by_cases hyΓ : y ∈ A.graph
      · rcases A.cover hyΓ with h | h
        · exact .inl (Finset.mem_union_left _ h)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact .inr (.inl ⟨eE (.inl i), by simpa [edge, old, IdealArc.inner] using hi⟩)
      · obtain ⟨U, hU, hyU⟩ := A.exists_cell y hyΓ
        obtain ⟨w, hw, rfl⟩ := (hGim ⟨U, hU⟩).superset hyU
        set W : ι := ⟨U, hU⟩
        by_cases hwz : w = z W
        · exact .inl (Finset.mem_union_right _ (Finset.mem_image.2 ⟨W, Finset.mem_univ _, by
            rw [hwz]⟩))
        obtain ⟨φ, hφ, s, hs, rfl⟩ :=
          exists_discRay_eq (mem_ball_zero_iff.1 hw) hwz (θ W 0)
        obtain ⟨k, rfl | hk⟩ := exists_interval (θ := θ W) (t := φ) (by rwa [hlast W])
        · exact .inr (.inl ⟨eE (.inr ⟨W, k⟩), by
            rw [eE.symm_apply_apply]; exact ⟨s, hs, rfl⟩⟩)
        · refine .inr (.inr ⟨eF ⟨W, k⟩, ?_⟩)
          rw [eF.symm_apply_apply, show face ⟨W, k⟩ = G W ∘ _ from rfl, image_comp,
            image_fanMap_interior (hlt _ _)]
          exact ⟨_, ⟨(φ, s), ⟨hk, hs⟩, rfl⟩, rfl⟩)
    (fun e h => (htr e).trans (hc1 _ h)) (fun e h => (htr e).trans (hc2 _ h))
  refine ⟨V, T, fun p hp => ?_, fun i => ?_⟩
  · by_cases hpΓ : p ∈ A.graph
    · exact Finset.mem_union_left _ (A.marked_mem p hp hpΓ)
    · obtain ⟨U, hU, hpU⟩ := A.exists_cell p hpΓ
      exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨⟨U, hU⟩, Finset.mem_univ _, hzm ⟨U, hU⟩ p hp hpU⟩)
  · rw [hT i]
    rcases eE.symm (Fin.cast hm i) with j | ⟨U, k⟩
    · exact fun e => zero_ne_one (A.injOn j (by simp) (by simp) e)
    · show G U (discRay _ _ 0) ≠ G U (discRay _ _ 1)
      rw [discRay_zero, discRay_one]
      exact fun e => (hUsub U (hball U (hz U))).2
        (e ▸ A.vertices_subset (hθv U k.castSucc))

end CellGraph

end Canon.MarkedSurface

end
