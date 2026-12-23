/-
A map of a graph which is onto the fundamental group is onto the cycles.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Surface.FatGraph.ChainCount
import Canon.Lemmas.Surface.FatGraph.SpaceMap
import Canon.Lemmas.Surface.FatGraph.UnmarkedRepresents
import Canon.Lemmas.Surface.FatGraph.WalkClass

/-!
# Maps onto the cycles

The flow of an edge path does not change with backtracks, and in a connected graph the flows of
the closed edge paths at one dart span the cycles.  So a map of the graph which is a homotopy
equivalence of spaces, such as one homotopic to a homeomorphism of the thickening, carries the
cycles onto the cycles.

* `Surface.FatGraph.IsConnected.cycles_le_span`: closed edge paths span the cycles.
* `Surface.FatGraph.WalkMap.exists_chainMap_eq`: the map of chains is onto the cycles.
* `Surface.FatGraph.FatMap.exists_chainMap_eq`: so is that of a representative on a graph without
  marked vertices.
-/

noncomputable section

open Classical Finset Module FundamentalGroup

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- Backtracks do not change the flow. -/
theorem flow_eq_of_pathEquiv {l m : List G.Dart} (h : G.PathEquiv l m) : flow l = flow m := by
  induction h with
  | rel a b hab =>
    cases hab with
    | intro l l' a =>
      rw [flow_append, flow_cons, flow_cons (G.τ a), flow_append]
      have h : flow [G.τ a] = -flow [a] := by simp [flow_singleton, G.τ_τ]
      rw [h]
      abel
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Closed edge paths span the cycles.** -/
theorem IsConnected.cycles_le_span (hG : G.IsConnected) (u : G.Dart) :
    G.cycles ≤ Submodule.span ℚ {x | ∃ l, G.IsWalk u l u ∧ flow l = x} := by
  intro f hf
  choose P hP using fun v : G.Vertex => hG.2 u v.out
  have hout : ∀ d, G.SameVertex (G.tail d).out d := fun d =>
    tail_eq_iff.1 (Quotient.out_eq (G.tail d))
  have hzero : ∑ d, f d • flow (P (G.tail d)) = 0 := by
    rw [← Finset.sum_fiberwise univ G.tail]
    refine sum_eq_zero fun v _ => ?_
    rw [sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2], ← Finset.sum_smul]
    have hv : -∑ d with G.tail d = v, f d = 0 := congrFun (LinearMap.mem_ker.1 hf.2) v
    rw [neg_eq_zero.1 hv, zero_smul]
  have hzero' : ∑ d, f d • flow (P (G.tail (G.τ d))) = 0 := by
    rw [← (Function.Involutive.bijective G.τ_τ).sum_comp fun d => f d • flow (P (G.tail (G.τ d)))]
    simp only [G.τ_τ, show ∀ d, f (G.τ d) = -f d from hf.1, neg_smul, sum_neg_distrib, hzero,
      neg_zero]
  have hsum : f = ∑ d, ((1 / 2 : ℚ) * f d) •
      flow (P (G.tail d) ++ [d] ++ G.revWalk (P (G.tail (G.τ d)))) := by
    simp only [flow_append, flow_revWalk, smul_add, smul_neg, sum_add_distrib, sum_neg_distrib,
      mul_smul, ← smul_sum, hzero, hzero', smul_zero, neg_zero, zero_add, add_zero]
    conv_lhs => rw [eq_sum_flow hf.1]
    simp only [mul_smul, ← smul_sum]
  rw [hsum]
  exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, (((hP _).congr_end (hout d)).append (isWalk_singleton d)).append
      ((hP _).congr_end (hout (G.τ d))).revWalk, rfl⟩)

/-- The flow of a closed edge path is a cycle. -/
theorem flow_mem_cycles {u : G.Dart} {l : List G.Dart} (h : G.IsWalk u l u) :
    flow l ∈ G.cycles :=
  ⟨flow_mem_chains l, LinearMap.mem_ker.2 (by rw [boundary_flow h, sub_self])⟩

namespace WalkMap

/-- A map of graphs whose map of spaces is onto the fundamental group is onto the cycles. -/
theorem exists_chainMap_eq_of_surjective (hG : G.IsConnected) {g : WalkMap G G}
    {F : C(G.Space, G.Space)} (hF : g.IsSpaceMap F) (u : G.Dart)
    (hsurj : Function.Surjective (map F (Space.mk u 0))) {f : G.Dart → ℚ} (hf : f ∈ G.cycles) :
    ∃ f' ∈ G.cycles, g.chainMap f' = f := by
  suffices h : G.cycles ≤ G.cycles.map g.chainMap from Submodule.mem_map.1 (h hf)
  refine (hG.cycles_le_span u).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨q, hq⟩ := hG.2 (g.base u) u
  obtain ⟨a, ha⟩ := ((fundamentalGroupMulEquivOfPath
    (hq.toPath.cast (hF.map_vertex u) rfl)).surjective.comp hsurj) hm.toClass
  obtain ⟨l, hl, rfl⟩ := exists_toClass_eq a
  simp only [Function.comp_apply, hl.transport_map_toClass hF hq] at ha
  refine ⟨flow l, flow_mem_cycles hl, ?_⟩
  rw [g.chainMap_flow, ← flow_eq_of_pathEquiv (IsWalk.pathEquiv_of_toClass_eq _ hm ha)]
  simp only [flow_append, flow_revWalk]
  abel

/-- **A representative is onto the cycles**: its map of spaces is homotopic, in the surface of
the thickened graph, to a homeomorphism. -/
theorem exists_chainMap_eq (hG : G.IsConnected) {g : WalkMap G G} {F : C(G.Space, G.Space)}
    (hF : g.IsSpaceMap F) {S : Type} [TopologicalSpace S] (θ : G.Thickening ≃ₜ S) (φ : S ≃ₜ S)
    (hH : (((θ : C(_, _)).comp G.toThickening).comp F).Homotopic
      (((φ : C(S, S)).comp (θ : C(_, _))).comp G.toThickening)) {f : G.Dart → ℚ}
    (hf : f ∈ G.cycles) : ∃ f' ∈ G.cycles, g.chainMap f' = f := by
  obtain ⟨u⟩ := hG.1
  obtain ⟨r, hr, hr'⟩ := G.exists_retraction
  let e : ContinuousMap.HomotopyEquiv G.Space G.Thickening :=
    { toFun := G.toThickening
      invFun := r
      left_inv := by rw [hr]
      right_inv := hr' }
  let w := e.trans ((θ.trans (φ.trans θ.symm)).toHomotopyEquiv.trans e.symm)
  have hw : F.Homotopic w.toFun := by
    have h := ((ContinuousMap.Homotopic.refl r).comp
      ((ContinuousMap.Homotopic.refl (θ.symm : C(S, G.Thickening))).comp hH))
    have h1 : r.comp ((θ.symm : C(S, G.Thickening)).comp
        (((θ : C(_, _)).comp G.toThickening).comp F)) = F :=
      ContinuousMap.ext fun z => by
        show r (θ.symm (θ (G.toThickening (F z)))) = F z
        rw [θ.symm_apply_apply]
        exact congrFun (congrArg DFunLike.coe hr) (F z)
    rw [h1] at h
    exact h
  let v : ContinuousMap.HomotopyEquiv G.Space G.Space :=
    { toFun := F
      invFun := w.invFun
      left_inv := ((ContinuousMap.Homotopic.refl _).comp hw).trans w.left_inv
      right_inv := (hw.comp (ContinuousMap.Homotopic.refl _)).trans w.right_inv }
  exact exists_chainMap_eq_of_surjective hG hF u
    (FundamentalGroup.mulEquivOfHomotopyEquiv v (Space.mk u 0)).surjective hf

end WalkMap

/-- Without marked vertices the blow-up has as many vertices. -/
theorem card_vertex_blowUp (hG : G.marked = ∅) :
    Nat.card G.blowUp.Vertex = Nat.card G.Vertex := by
  have hpow : ∀ (n : ℕ) d,
      blowUpEquiv hG ((G.σ ^ n) d) = (G.blowUp.σ ^ n) (blowUpEquiv hG d) := fun n d => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        blowUpEquiv_σ, ih]
  refine (Nat.card_congr (Quotient.congr (blowUpEquiv hG) fun a b =>
      ⟨fun h => ?_, fun h => ?_⟩)).symm
  · obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    exact ⟨n, by rw [zpow_natCast, ← hpow, hn]⟩
  · obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    rw [← hpow] at hn
    exact ⟨n, by rw [zpow_natCast]; exact (blowUpEquiv hG).injective hn⟩

/-- **A representative on a graph without marked vertices is onto the cycles.** -/
theorem FatMap.exists_chainMap_eq (hG : G.IsConnected) (hm : G.marked = ∅) (g : FatMap G G)
    {gb : WalkMap G.blowUp G.blowUp} {F : C(G.blowUp.Space, G.blowUp.Space)}
    (hw : gb.word = g.blowUpWord) (hF : gb.IsSpaceMap F) {S : Type} [TopologicalSpace S]
    (θ : G.blowUp.Thickening ≃ₜ S) (φ : S ≃ₜ S)
    (hH : (((θ : C(_, _)).comp G.blowUp.toThickening).comp F).Homotopic
      (((φ : C(S, S)).comp (θ : C(_, _))).comp G.blowUp.toThickening)) {f : G.Dart → ℚ}
    (hf : f ∈ G.cycles) : ∃ f' ∈ G.cycles, g.chainMap f' = f := by
  let r := relabelSpace (blowUpEquiv hm) (blowUpEquiv_σ hm) (blowUpEquiv_τ hm)
  let T := relabelThickening (blowUpEquiv hm) (blowUpEquiv_σ hm) (blowUpEquiv_τ hm)
  let F' : C(G.Space, G.Space) :=
    (r.symm : C(G.blowUp.Space, G.Space)).comp (F.comp (r : C(G.Space, G.blowUp.Space)))
  have hT : ∀ x, T (G.toThickening x) = G.blowUp.toThickening (r x) :=
    relabelThickening_toThickening _ _ _
  have hF' : g.IsSpaceMap F' := fun d t => by
    refine r.symm_apply_eq.2 ?_
    change F (r (Space.mk d t)) = r (G.pathPoint (g.base d) (g.word d)
        ((g.word d).length * (t : ℝ)))
    rw [relabelSpace_mk]
    refine (hF (Sum.inl d) t).trans ?_
    change G.blowUp.pathPoint (gb.base (Sum.inl d)) (gb.word (Sum.inl d))
      ((gb.word (Sum.inl d)).length * (t : ℝ)) = _
    rw [relabelSpace_pathPoint _ _ _ (g.base d) (v := gb.base (Sum.inl d)) (g.word_ne_nil d),
      show gb.word (Sum.inl d) = (g.word d).map (blowUpEquiv hm) from
        (congrFun hw _).trans (g.blowUpWord_inl hm d), List.length_map]
  refine WalkMap.exists_chainMap_eq hG hF' (T.trans θ) φ ?_ hf
  have h := hH.comp (ContinuousMap.Homotopic.refl (r : C(G.Space, G.blowUp.Space)))
  convert h using 1
  · exact ContinuousMap.ext fun x => by
      show θ (T (G.toThickening (r.symm (F (r x))))) = θ (G.blowUp.toThickening (F (r x)))
      rw [hT, r.apply_symm_apply]
  · exact ContinuousMap.ext fun x => by
      show φ (θ (T (G.toThickening x))) = φ (θ (G.blowUp.toThickening (r x)))
      rw [hT]

end FatGraph

end Surface

end
