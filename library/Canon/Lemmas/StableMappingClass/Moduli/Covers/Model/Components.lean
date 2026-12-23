/-
The components of the model curve and cuts along stable graphs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GraphCut.Gluing

/-!
# Cuts of the model curve

A locally constant function on the model curve is one on `C` which does not tell apart the two
branches of a smoothed node, and the two have on corresponding fibres the same Euler sum.  So a
cut of `C` along a stable graph at nodes which are kept is one of the model curve and conversely.

## Main results

* `CoverDiscs.exists_descent`, `CoverDiscs.exists_ascent`: the correspondence.
* `CoverDiscs.fibreEuler_curve`: the Euler sums agree.
* `CoverDiscs.exists_graphCut_curve`: cuts at kept nodes go from `C` to the model curve.
* `CoverDiscs.exists_graphCut_of_curve`: cuts go from the model curve to `C`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

open scoped Classical in
/-- Componentwise sums of weights at indexed points give those of the fibres. -/
theorem fibreEuler_eq_sum_weight (C : StableNodalCurve g n) {ι : Type} [TopologicalSpace ι]
    [DiscreteTopology ι] {V : C.carrier → ι} (hV : Continuous V) {S : Type*} [Fintype S]
    (pt : S → C.carrier) (c : S → ℤ)
    (h : ∀ x, 2 * (Surface.genus (connectedComponent x) : ℤ) - 2 +
      ((range C.mark ∪ C.branchSet) ∩ connectedComponent x).ncard =
      ∑ i with ConnectedComponents.mk (pt i) = ConnectedComponents.mk x, c i) (v : ι) :
    fibreEuler C V v = ∑ i with V (pt i) = v, c i := by
  have := finite_connectedComponents_carrier C
  have := Fintype.ofFinite (ConnectedComponents C.carrier)
  rw [fibreEuler_eq_sum C hV v (fun K => ∑ i with ConnectedComponents.mk (pt i) = K, c i) h,
    finsum_mem_eq_toFinset_sum]
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := fun i => ConnectedComponents.mk (pt i))
    (t := (ConnectedComponents.mk '' (V ⁻¹' {v})).toFinset) (fun i hi => ?_) c)
  · refine Finset.sum_congr rfl fun K hK => Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hi => ⟨?_, hi⟩, fun hi => hi.2⟩
    obtain ⟨x, hx, rfl⟩ := mem_toFinset.1 hK
    exact (isPreconnected_connectedComponent.constant hV.continuousOn
      (ConnectedComponents.coe_eq_coe'.1 hi) mem_connectedComponent).trans hx
  · exact mem_toFinset.2 ⟨pt i, (Finset.mem_filter.1 hi).2, rfl⟩

namespace CoverDiscs

variable {C : StableNodalCurve g n} (F : CoverDiscs C) (w : Param F.crit C.nodes n)
  (hw : ‖w‖ < 1 / 8) {β : Type} [TopologicalSpace β] [DiscreteTopology β]

/-- A locally constant function is constant on a closed disc. -/
theorem apply_symm_eq_center {ψ : C.carrier → β} (hψ : Continuous ψ)
    (s : Cut F.crit C.nodes ⊕ Fin n) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ψ ((F.coord s).symm z) = ψ (F.center s) :=
  ((convex_closedBall (0 : ℂ) 2).isPreconnected.image _
    ((F.coord s).continuousOn_symm.mono (F.closedBall_subset s))).constant hψ.continuousOn
    ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩ ⟨0, mem_closedBall_self (by norm_num), rfl⟩

/-- A function agreeing with one of `C` on the core agrees with it at the marks. -/
theorem apply_markPoint {ψ : C.carrier → β} (hψ : Continuous ψ) {φ : F.Carrier w hw → β}
    (hφ : ∀ x : F.core, φ (F.ofCore w hw x) = ψ x) (i : Fin n) :
    φ (F.markPoint w hw i) = ψ (C.mark i) := by
  rw [markPoint, hφ, F.apply_symm_eq_center hψ _ ((Param.norm_mark_lt hw i).le.trans (by norm_num)),
    ← F.coord_mark i]
  rfl

/-- **Descent**: a locally constant function on `C` with one value at the two branches of each
smoothed node gives one on the model. -/
theorem exists_descent {ψ : C.carrier → β} (hψ : Continuous ψ)
    (hsm : ∀ k, (w.2.1 k).2 ≠ 0 →
      ψ (F.center (.inl (.inr (k, false)))) = ψ (F.center (.inl (.inr (k, true))))) :
    ∃ φ : F.Carrier w hw → β, Continuous φ ∧ (∀ x : F.core, φ (F.ofCore w hw x) = ψ x) ∧
      ∀ s, φ (F.specialPoint w hw s) = ψ (F.center (.inl s)) := by
  classical
  have hsrc : ∀ s, ψ (F.center (.inl (pieceSource w s))) = ψ (F.center (.inl s)) := by
    rintro (j | ⟨k, b⟩)
    · rfl
    · by_cases ht : (w.2.1 k).2 = 0
      · simp [pieceSource, ht]
      · cases b
        · simp [pieceSource]
        · simpa [pieceSource, ht] using hsm k ht
  let pc : F.pieces w → β := fun y => ψ (F.center (.inl (mem_iUnion.1 y.2).choose))
  have hpc : ∀ (y : F.pieces w) p, (y : ℂ) - F.shift p ∈ pieceDom w p →
      pc y = ψ (F.center (.inl p)) := fun y p hp => by
    simp only [pc, piece_unique hw (mem_iUnion.1 y.2).choose_spec hp]
  let φ : F.Carrier w hw → β := fun z => Sum.elim (fun x => ψ x.1) (fun y => pc y.1) z.val
  have hcore : ∀ x : F.core, φ (F.ofCore w hw x) = ψ x := fun x => rfl
  have hpiece : ∀ y : F.pieces w, φ (F.ofPiece w hw y) = pc y := fun y => by
    by_cases hy : y ∈ (F.model w hw).V
    · obtain ⟨p, hp⟩ := id hy
      rw [ofPiece, (F.model w hw).inr_of_mem hy]
      change ψ (F.gluingInv w hw y) = _
      obtain ⟨z, hz, he⟩ := F.gluingInv_mem_collar w hw hp
      rw [← he, F.apply_symm_eq_center hψ _ (mem_ball_zero_iff.1 hz.1).le, hpc y p hp.1, ← hsrc,
        (to_fromPiece hw hp.1.1 hp.2).1]
    · rw [ofPiece, (F.model w hw).inr_of_notMem hy]
      rfl
  refine ⟨φ, continuous_coinduced_dom.2 ?_, hcore, fun s => ?_⟩
  · have he : φ ∘ (F.model w hw).proj = Sum.elim (fun x : F.core => ψ x) pc := by
      funext z
      rcases z with x | y
      exacts [rfl, hpiece y]
    rw [he]
    refine Continuous.sumElim (hψ.comp continuous_subtype_val)
      (IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_))
    obtain ⟨p, hp⟩ := mem_iUnion.1 y.2
    filter_upwards [((isOpen_pieceDom w p).preimage
      (by fun_prop : Continuous fun u : F.pieces w => (u : ℂ) - F.shift p)).mem_nhds hp] with u hu
    rw [hpc u p hu, hpc y p hp]
  · rw [specialPoint, hpiece, hpc _ (pieceSource w s) (by
      simp only [specialPiece, add_sub_cancel_left]
      exact (specialValue_mem hw s).1), hsrc]

/-- **Ascent**: a locally constant function on the model gives one on `C`. -/
theorem exists_ascent {φ : F.Carrier w hw → β} (hφ : Continuous φ) :
    ∃ ψ : C.carrier → β, Continuous ψ ∧ (∀ x : F.core, φ (F.ofCore w hw x) = ψ x) ∧
      ∀ s, φ (F.specialPoint w hw s) = ψ (F.center (.inl s)) := by
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have : DiscreteTopology (ConnectedComponents C.carrier) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  obtain ⟨Φ, -, hΦ, hΦs⟩ := F.exists_componentMap w hw
  have := F.riemannSurface_carrier w hw
  have : LocallyConnectedSpace (F.Carrier w hw) :=
    ChartedSpace.locallyConnectedSpace ℂ (F.Carrier w hw)
  refine ⟨fun x => hφ.connectedComponentsLift (Φ (ConnectedComponents.mk x)),
    (continuous_of_discreteTopology (f := fun K => hφ.connectedComponentsLift (Φ K))).comp
      ConnectedComponents.continuous_coe, fun x => ?_, fun s => ?_⟩
  · simp only [← hΦ, Continuous.connectedComponentsLift_apply_coe]
  · simp only [← hΦs, Continuous.connectedComponentsLift_apply_coe]

/-- Corresponding functions have the same Euler sums on the fibres. -/
theorem fibreEuler_curve (hN : ∃ f P r, F.Normalises f P r) {ψ : C.carrier → β}
    (hψ : Continuous ψ) {φ : F.Carrier w hw → β} (hφ : Continuous φ)
    (hcore : ∀ x : F.core, φ (F.ofCore w hw x) = ψ x)
    (hspec : ∀ s, φ (F.specialPoint w hw s) = ψ (F.center (.inl s))) (v : β) :
    fibreEuler (F.curve w hN hw) φ v = fibreEuler C ψ v := by
  classical
  obtain ⟨f, P, r, hF⟩ := id hN
  rw [fibreEuler_eq_sum_weight C hψ
      (Sum.elim (fun p : P => p.1) (Sum.elim (fun s => F.center (.inl s)) C.mark))
      (F.weight P) fun x => ?_,
    fibreEuler_eq_sum_weight (F.curve w hN hw) hφ
      (Sum.elim (fun p : P => F.ofCore w hw ⟨p.1, hF.mem_core p.2⟩)
        (Sum.elim (F.specialPoint w hw) (F.markPoint w hw)))
      (F.weight P) fun x => ?_]
  · refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    rcases i with p | s | i <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact Iff.of_eq (congrArg (· = v) (hcore _))
    · exact Iff.of_eq (congrArg (· = v) (hspec s))
    · exact Iff.of_eq (congrArg (· = v) (F.apply_markPoint w hw hψ hcore i))
  · rw [← range_branch_eq, ncard_special_inter (F.curve w hN hw).injective_mark
      (F.curve w hN hw).injective_branch (F.curve w hN hw).mark_ne_branch]
    refine Eq.trans ?_ (hF.total_model_eq hw x)
    rw [Nat.cast_add, ← add_assoc]
    refine congr (congrArg HAdd.hAdd (congrArg _ (congrArg Nat.cast (Nat.card_congr
      (Equiv.subtypeEquivRight fun i => ?_))))) (congrArg Nat.cast (Nat.card_congr
      (Equiv.subtypeEquivRight fun q => ?_)))
    exacts [ConnectedComponents.coe_eq_coe'.symm, ConnectedComponents.coe_eq_coe'.symm]
  · rw [← range_branch_eq, ncard_special_inter C.injective_mark C.injective_branch C.mark_ne_branch]
    refine Eq.trans ?_ (hF.total_eq x)
    simp only [ConnectedComponents.coe_eq_coe', Nat.cast_add, add_assoc]

/-- The centres of the two discs at a node are its branches. -/
theorem center_branch (k : Fin C.nodes) :
    F.center (.inl (.inr (k, false))) = (C.node k).1 ∧
      F.center (.inl (.inr (k, true))) = (C.node k).2 :=
  ⟨F.coord_branch k false, F.coord_branch k true⟩

/-- The pairs of the model are those of the kept nodes. -/
theorem mem_nodePairs_curve (hN : ∃ f P r, F.Normalises f P r)
    {z : Sym2 (F.curve w hN hw).carrier} :
    z ∈ (F.curve w hN hw).nodePairs ↔ ∃ k, (w.2.1 k).2 = 0 ∧
      z = s(F.specialPoint w hw (.inr (k, false)), F.specialPoint w hw (.inr (k, true))) := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨(F.keptEquiv w l).1, (F.keptEquiv w l).2, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨l, hl⟩ := (F.keptEquiv w).surjective ⟨k, hk⟩
    refine ⟨l, ?_⟩
    change s((F.node w hw l).1, (F.node w hw l).2) = _
    simp only [node, hl]

/-- A node of `C` in a given set of pairs, read on the discs. -/
theorem sym2_center (k : Fin C.nodes) :
    s(F.center (.inl (.inr (k, false))), F.center (.inl (.inr (k, true)))) =
      s((C.node k).1, (C.node k).2) := by
  rw [(F.center_branch k).1, (F.center_branch k).2]

/-- Two discs are those of a node in the model exactly when they are in `C`. -/
theorem pair_eq_iff (a b : Cut F.crit C.nodes) (k : Fin C.nodes) :
    s(F.center (.inl a), F.center (.inl b)) = s((C.node k).1, (C.node k).2) ↔
      s(F.specialPoint w hw a, F.specialPoint w hw b) =
        s(F.specialPoint w hw (.inr (k, false)), F.specialPoint w hw (.inr (k, true))) := by
  rw [← F.sym2_center k]
  simp only [Sym2.eq_iff, (F.specialPoint_injective w hw).eq_iff, F.center_injective.eq_iff,
    Sum.inl.injEq]

/-- A locally constant function has one value at the two points of a smoothed node. -/
theorem apply_neck_eq {G : F.Carrier w hw → β} (hG : Continuous G) {k : Fin C.nodes}
    (ht : (w.2.1 k).2 ≠ 0) :
    G (F.specialPoint w hw (.inr (k, false))) = G (F.specialPoint w hw (.inr (k, true))) := by
  have hy : ∀ b, (F.specialPiece w hw (.inr (k, b)) : ℂ) -
      F.shift (pieceSource w (.inr (k, false))) ∈ pieceDom w (pieceSource w (.inr (k, false))) := by
    intro b
    have hs : pieceSource w (.inr (k, b)) =
        pieceSource w (.inr (k, false) : Cut F.crit C.nodes) := by simp [pieceSource, ht]
    simp only [specialPiece, hs, add_sub_cancel_left]
    exact hs ▸ (specialValue_mem hw (F := F) (.inr (k, b))).1
  rw [specialPoint, specialPoint, F.apply_ofPiece_eq w hw hG _ _ (hy false),
    F.apply_ofPiece_eq w hw hG _ _ (hy true)]

variable {Γ : StableGraph g n}

/-- **Cuts at kept nodes go from `C` to the model curve**, and a vertex without inner nodes keeps
none. -/
theorem exists_graphCut_curve (hN : ∃ f P r, F.Normalises f P r) (d : GraphCut Γ C)
    (hkept : ∀ k, s((C.node k).1, (C.node k).2) ∈ cutPairs d.point → (w.2.1 k).2 = 0) :
    ∃ d' : GraphCut Γ (F.curve w hN hw), ∀ v, d.inner v = ∅ → d'.inner v = ∅ := by
  classical
  have hnotin : ∀ k, (w.2.1 k).2 ≠ 0 → s((C.node k).1, (C.node k).2) ∈
      C.nodePairs \ cutPairs d.point := fun k hk => ⟨mem_range_self k, fun h => hk (hkept k h)⟩
  obtain ⟨φ, hφ, hcore, hspec⟩ := F.exists_descent w hw d.continuous_vertex fun k hk =>
    d.vertex_eq _ (hnotin k hk) _ (by rw [← F.sym2_center k]; exact Sym2.mem_mk_left _ _) _
      (by rw [← F.sym2_center k]; exact Sym2.mem_mk_right _ _)
  -- the points
  have hend : ∀ (e : Fin Γ.numEdges) (b : Bool),
      ∃ s, F.center (.inl s) = d.point (Sum.inr (e, b)) := by
    intro e b
    obtain ⟨z, hz, hzm⟩ := exists_mem_cutPairs d.point e b
    obtain ⟨k, rfl⟩ := d.cut_subset hz
    rcases Sym2.mem_iff.1 hzm with h | h
    exacts [⟨.inr (k, false), (F.center_branch k).1.trans h.symm⟩,
      ⟨.inr (k, true), (F.center_branch k).2.trans h.symm⟩]
  choose cs hcs using hend
  let p : Γ.Slot → (F.curve w hN hw).carrier :=
    Sum.elim (F.markPoint w hw) fun q => F.specialPoint w hw (cs q.1 q.2)
  have hp : Injective p := (markPoint_injective hw).sumElim
    (fun a b h => by
      have h' := congrArg (fun s => F.center (.inl s)) (F.specialPoint_injective w hw h)
      simp only [hcs] at h'
      exact Sum.inr_injective (d.injective_point h'))
    fun i q h => F.specialPoint_ne_ofCore w hw _ _ h
  -- the pairs
  have hpair : ∀ k e, s(d.point (Sum.inr (e, false)), d.point (Sum.inr (e, true))) =
      s((C.node k).1, (C.node k).2) ↔
      s(p (Sum.inr (e, false)), p (Sum.inr (e, true))) =
        s(F.specialPoint w hw (.inr (k, false)), F.specialPoint w hw (.inr (k, true))) := by
    intro k e
    rw [← hcs, ← hcs]
    exact F.pair_eq_iff w hw _ _ k
  have hsub : cutPairs p ⊆ (F.curve w hN hw).nodePairs := by
    rintro _ ⟨e, rfl⟩
    obtain ⟨k, hk⟩ := d.cut_subset (mem_range_self e)
    exact (F.mem_nodePairs_curve w hw hN).2
      ⟨k, hkept k (by rw [show s((C.node k).1, (C.node k).2) = _ from hk]; exact mem_range_self e),
        (hpair k e).1 hk.symm⟩
  have hout : ∀ z ∈ (F.curve w hN hw).nodePairs \ cutPairs p, ∃ k, (w.2.1 k).2 = 0 ∧
      z = s(F.specialPoint w hw (.inr (k, false)), F.specialPoint w hw (.inr (k, true))) ∧
      s((C.node k).1, (C.node k).2) ∈ C.nodePairs \ cutPairs d.point := by
    rintro z ⟨hz, hzc⟩
    obtain ⟨k, hk, rfl⟩ := (F.mem_nodePairs_curve w hw hN).1 hz
    exact ⟨k, hk, rfl, mem_range_self k, fun ⟨e, he⟩ => hzc ⟨e, (hpair k e).1 he⟩⟩
  refine ⟨{ vertex := φ, continuous_vertex := hφ, point := p, injective_point := hp
            point_leg := fun j => rfl
            vertex_point := ?_
            cut_subset := hsub
            vertex_eq := fun z hz x hx y hy => ?_
            connected := fun G hG hGP x y hxy => ?_
            fibreEuler_eq := fun v => by
              rw [F.fibreEuler_curve w hw hN d.continuous_vertex hφ hcore hspec,
                d.fibreEuler_eq] }, fun v hv => ?_⟩
  · rintro (j | ⟨e, b⟩)
    · exact (F.apply_markPoint w hw d.continuous_vertex hcore j).trans
        ((congrArg d.vertex (d.point_leg j).symm).trans (d.vertex_point _))
    · exact (hspec _).trans ((congrArg d.vertex (hcs e b)).trans (d.vertex_point _))
  · obtain ⟨k, -, rfl, hk⟩ := hout z hz
    have h := d.vertex_eq _ hk (C.node k).1 (Sym2.mem_mk_left _ _) (C.node k).2
      (Sym2.mem_mk_right _ _)
    rw [← (F.center_branch k).1, ← (F.center_branch k).2] at h
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl <;>
      simp [hspec, h]
  · obtain ⟨H, hH, hHcore, hHspec⟩ := F.exists_ascent w hw hG
    have hnode : ∀ z ∈ C.nodePairs \ cutPairs d.point, ∀ a ∈ z, ∀ b ∈ z, H a = H b := by
      rintro _ ⟨⟨k, rfl⟩, hkc⟩ a ha b hb
      have h : H (C.node k).1 = H (C.node k).2 := by
        rw [← (F.center_branch k).1, ← (F.center_branch k).2, ← hHspec, ← hHspec]
        by_cases ht : (w.2.1 k).2 = 0
        · refine hGP _ ⟨(F.mem_nodePairs_curve w hw hN).2 ⟨k, ht, rfl⟩, fun ⟨e, he⟩ => hkc ?_⟩ _
            (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _)
          exact ⟨e, (hpair k e).2 he⟩
        · exact F.apply_neck_eq w hw hG ht
      rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl
      exacts [rfl, h, h.symm, rfl]
    have hrep : ∀ z, ∃ a : F.core, φ z = d.vertex a ∧ G z = H a := fun z => by
      have := F.riemannSurface_carrier w hw
      obtain ⟨a | u, rfl⟩ := (F.model w hw).surjective_proj z
      · exact ⟨a, hcore a, hHcore a⟩
      · obtain ⟨q, hq⟩ := mem_iUnion.1 u.2
        have hq' := F.pieceSource_self w ⟨_, hq⟩
        exact ⟨F.collarPoint q,
          (F.apply_ofPiece_eq w hw hφ u q (by rwa [hq'])).trans (hcore _),
          (F.apply_ofPiece_eq w hw hG u q (by rwa [hq'])).trans (hHcore _)⟩
    obtain ⟨a, ha, ha'⟩ := hrep x
    obtain ⟨b, hb, hb'⟩ := hrep y
    rw [ha', hb']
    exact d.connected H hH hnode a b (ha.symm.trans (hxy.trans hb))
  · refine eq_empty_of_forall_notMem fun z ⟨hz, hzv⟩ => ?_
    obtain ⟨k, -, rfl, hk⟩ := hout z hz
    refine hv.le (show s((C.node k).1, (C.node k).2) ∈ d.inner v from ⟨hk, fun c hc => ?_⟩)
    have := hzv _ (Sym2.mem_mk_left _ _)
    have h' := hzv _ (Sym2.mem_mk_right _ _)
    simp only [hspec, (F.center_branch k).1, (F.center_branch k).2] at this h'
    rcases Sym2.mem_iff.1 hc with rfl | rfl
    exacts [this, h']

/-- **Cuts go from the model curve to `C`**: the smoothed nodes are inner, each at the vertex of
its branches, and the vertices of the marks stay. -/
theorem exists_graphCut_of_curve (hN : ∃ f P r, F.Normalises f P r)
    (d' : GraphCut Γ (F.curve w hN hw)) :
    ∃ d : GraphCut Γ C, ∀ k, (w.2.1 k).2 ≠ 0 →
      s((C.node k).1, (C.node k).2) ∈ d.inner (d.vertex (C.node k).1) := by
  classical
  obtain ⟨ψ, hψ, hcore, hspec⟩ := F.exists_ascent w hw (φ := d'.vertex) d'.continuous_vertex
  have hend : ∀ (e : Fin Γ.numEdges) (b : Bool),
      ∃ s, F.specialPoint w hw s = d'.point (Sum.inr (e, b)) := by
    intro e b
    obtain ⟨z, hz, hzm⟩ := exists_mem_cutPairs d'.point e b
    obtain ⟨k, -, rfl⟩ := (F.mem_nodePairs_curve w hw hN).1 (d'.cut_subset hz)
    rcases Sym2.mem_iff.1 hzm with h | h <;> exact ⟨_, h.symm⟩
  choose cs hcs using hend
  let p : Γ.Slot → C.carrier := Sum.elim C.mark fun q => F.center (.inl (cs q.1 q.2))
  have hkey : ∀ (k : Fin C.nodes) (e : Fin Γ.numEdges),
      s(d'.point (Sum.inr (e, false)), d'.point (Sum.inr (e, true))) =
        s(F.specialPoint w hw (.inr (k, false)), F.specialPoint w hw (.inr (k, true))) ↔
      s(p (Sum.inr (e, false)), p (Sum.inr (e, true))) = s((C.node k).1, (C.node k).2) := by
    intro k e
    rw [← hcs, ← hcs]
    exact (F.pair_eq_iff w hw _ _ k).symm
  have hcutk : ∀ e, ∃ k, (w.2.1 k).2 = 0 ∧
      s(p (Sum.inr (e, false)), p (Sum.inr (e, true))) = s((C.node k).1, (C.node k).2) :=
    fun e => by
      obtain ⟨k, hk, he⟩ := (F.mem_nodePairs_curve w hw hN).1 (d'.cut_subset (mem_range_self e))
      exact ⟨k, hk, (hkey k e).1 he⟩
  have hsub : cutPairs p ⊆ C.nodePairs := range_subset_iff.2 fun e =>
    let ⟨k, _, hk⟩ := hcutk e
    ⟨k, hk.symm⟩
  have hkn : ∀ k, (w.2.1 k).2 ≠ 0 → s((C.node k).1, (C.node k).2) ∉ cutPairs p :=
    fun k hk ⟨e, he⟩ => by
      obtain ⟨k', hk', he'⟩ := hcutk e
      exact hk (nodePair_injective C (he'.symm.trans he) ▸ hk')
  have hψk : ∀ k, s((C.node k).1, (C.node k).2) ∉ cutPairs p →
      ψ (C.node k).1 = ψ (C.node k).2 := by
    intro k hk
    rw [← (F.center_branch k).1, ← (F.center_branch k).2, ← hspec, ← hspec]
    by_cases ht : (w.2.1 k).2 = 0
    · exact d'.vertex_eq _ ⟨(F.mem_nodePairs_curve w hw hN).2 ⟨k, ht, rfl⟩, fun ⟨e, he⟩ =>
        hk ⟨e, (hkey k e).1 he⟩⟩ _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _)
    · exact F.apply_neck_eq w hw d'.continuous_vertex ht
  have hveq : ∀ z ∈ C.nodePairs \ cutPairs p, ∀ x ∈ z, ∀ y ∈ z, ψ x = ψ y := by
    rintro _ ⟨⟨k, rfl⟩, hkc⟩ x hx y hy
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
    exacts [rfl, hψk k hkc, (hψk k hkc).symm, rfl]
  refine ⟨{ vertex := ψ, continuous_vertex := hψ, point := p
            injective_point := C.injective_mark.sumElim (fun a b h => by
              have h' := congrArg (F.specialPoint w hw)
                (Sum.inl_injective (F.center_injective h))
              rw [hcs, hcs] at h'
              exact Sum.inr_injective (d'.injective_point h'))
              fun i q h => Sum.inr_ne_inl (F.center_injective ((F.coord_mark i).trans h))
            point_leg := fun _ => rfl
            vertex_point := ?_
            cut_subset := hsub
            vertex_eq := hveq
            connected := fun H hH hHP x y hxy => ?_
            fibreEuler_eq := fun v => by
              rw [← F.fibreEuler_curve w hw hN hψ d'.continuous_vertex hcore hspec,
                d'.fibreEuler_eq] },
          fun k hk => ⟨⟨mem_range_self k, hkn k hk⟩, fun c hc => ?_⟩⟩
  · rintro (j | ⟨e, b⟩)
    · exact (F.apply_markPoint w hw hψ hcore j).symm.trans
        ((congrArg d'.vertex (d'.point_leg j).symm).trans (d'.vertex_point _))
    · exact (hspec _).symm.trans ((congrArg d'.vertex (hcs e b)).trans (d'.vertex_point _))
  · have hH' : ∀ k, (w.2.1 k).2 ≠ 0 →
        H (F.center (.inl (.inr (k, false)))) = H (F.center (.inl (.inr (k, true)))) :=
      fun k hk => by
      rw [(F.center_branch k).1, (F.center_branch k).2]
      exact hHP _ ⟨mem_range_self k, hkn k hk⟩ _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _)
    obtain ⟨G, hG, hGcore, hGspec⟩ := F.exists_descent w hw hH hH'
    have hrep : ∀ a, ∃ u, ψ a = d'.vertex u ∧ H a = G u := fun a => by
      obtain ⟨u, hu⟩ := (F.isConnected_component_inter_core a).nonempty
      exact ⟨F.ofCore w hw u,
        (isPreconnected_connectedComponent.constant hψ.continuousOn mem_connectedComponent hu).trans
          (hcore u).symm,
        (isPreconnected_connectedComponent.constant hH.continuousOn mem_connectedComponent hu).trans
          (hGcore u).symm⟩
    obtain ⟨a, ha, ha'⟩ := hrep x
    obtain ⟨b, hb, hb'⟩ := hrep y
    rw [ha', hb']
    refine d'.connected G hG (fun z hz c hc c' hc' => ?_) a b (ha.symm.trans (hxy.trans hb))
    obtain ⟨k, hk, rfl⟩ := (F.mem_nodePairs_curve w hw hN).1 hz.1
    have hkc : s((C.node k).1, (C.node k).2) ∉ cutPairs p := fun ⟨e, he⟩ =>
      hz.2 ⟨e, (hkey k e).2 he⟩
    have h := hHP _ ⟨mem_range_self k, hkc⟩ _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _)
    rw [← (F.center_branch k).1, ← (F.center_branch k).2, ← hGspec, ← hGspec] at h
    rcases Sym2.mem_iff.1 hc with rfl | rfl <;> rcases Sym2.mem_iff.1 hc' with rfl | rfl
    exacts [rfl, h, h.symm, rfl]
  · rcases Sym2.mem_iff.1 hc with rfl | rfl
    exacts [rfl, (hψk k (hkn k hk)).symm]

end CoverDiscs

end StableMappingClass.Moduli
