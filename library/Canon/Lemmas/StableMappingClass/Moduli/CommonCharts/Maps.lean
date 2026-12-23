/-
Maps between curves given by common coordinates.
-/
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Embedding
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.System

/-!
# Maps given by common coordinates

Maps between surfaces that preserve a common coordinate up to small translations tend to the
inclusion.  Common node coordinates give common coordinates on the two branches of the node.

## Main results

* `StableMappingClass.Moduli.IsCommonChart.tendsToInclusion`
* `StableMappingClass.Moduli.IsCommonNode.isCommonChart`
* `StableMappingClass.Moduli.eventually_notMem_of_isCompact`: points whose coordinates stay in a
  compact set stay near the points with these coordinates.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {l : Filter α} {E : Type*}
  [TopologicalSpace E] {i : X → E} {j : ∀ a, Y a → E} {O : Set E} {u : E → ℂ}
  {z : OpenPartialHomeomorph X ℂ} {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ}

/-- **Maps given by a common coordinate**, up to translations that tend to zero, tend to the
inclusion. -/
theorem IsCommonChart.tendsToInclusion (hc : IsCommonChart l i j O u z φ) {c : α → ℂ}
    (hc0 : Tendsto c l (𝓝 0)) {h : ∀ a, X → Y a} {x : X} (hx : x ∈ z.source)
    (hh : ∀ᶠ p in l ×ˢ 𝓝 x, h p.1 p.2 = (φ p.1).symm (z p.2 + c p.1)) :
    TendsToInclusion l i j h x := by
  have hT : Tendsto (fun p : α × ℂ => p.2 + c p.1) (l ×ˢ 𝓝 (z x)) (𝓝 (z x)) := by
    simpa using (tendsto_snd (f := l) (g := 𝓝 (z x))).add (hc0.comp tendsto_fst)
  have hT1 : Tendsto (fun p : α × ℂ => (p.1, p.2 + c p.1)) (l ×ˢ 𝓝 (z x)) (l ×ˢ 𝓝 (z x)) :=
    tendsto_fst.prodMk hT
  have hz : Tendsto (fun p : α × X => (p.1, z p.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (z x)) :=
    tendsto_fst.prodMk ((z.continuousAt hx).tendsto.comp tendsto_snd)
  have hz' : Tendsto (fun p : α × ℂ => (p.1, z.symm p.2)) (l ×ˢ 𝓝 (z x)) (l ×ˢ 𝓝 x) := by
    have h1 := (z.continuousAt_symm (z.map_source hx)).tendsto
    rw [z.left_inv hx] at h1
    exact tendsto_fst.prodMk (h1.comp tendsto_snd)
  refine ⟨fun N hN => mem_map.2 ?_, O, u, z, φ, hc, hx,
    TendsToId.congr (T := fun a w => w + c a) ⟨?_, hT, ?_⟩ ?_⟩
  · filter_upwards [hh, hz.eventually (hT1.eventually (hc.tendsto_symm x hx N hN))] with p hp hN
    rw [mem_preimage, hp]
    exact hN.2
  · exact .of_forall fun p => contDiffAt_id.add contDiffAt_const
  · simp only [fderiv_add_const, fderiv_fun_id]
    exact tendsto_const_nhds
  · filter_upwards [hz'.eventually hh, hT1.eventually (hc.tendsto_symm x hx univ univ_mem),
      tendsto_snd.eventually (z.open_target.eventually_mem (z.map_source hx))] with p hp h1 h2
    rw [hp, z.right_inv h2, (φ p.1).right_inv h1.1]

omit [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] in
/-- Points whose coordinates stay in a compact set stay near the points with these coordinates. -/
theorem eventually_notMem_of_isCompact [T2Space E] {V : Type*} [TopologicalSpace V] {F : E → V}
    {K : Set V} (hK : IsCompact K) {e₀ : E}
    (h : ∀ v ∈ K, (∀ᶠ p in l ×ˢ 𝓝 v, ∀ y, j p.1 y ∈ O → F (j p.1 y) ≠ p.2) ∨
      ∃ e ≠ e₀, ∀ N ∈ 𝓝 e, ∀ᶠ p in l ×ˢ 𝓝 v, ∀ y, j p.1 y ∈ O → F (j p.1 y) = p.2 → j p.1 y ∈ N) :
    ∀ᶠ p in l ×ˢ 𝓝 e₀, ∀ y, j p.1 y = p.2 → p.2 ∈ O → F p.2 ∉ K := by
  have key : ∀ v ∈ K, ∀ᶠ q in (l ×ˢ 𝓝 e₀) ×ˢ 𝓝 v, ∀ y, j q.1.1 y = q.1.2 → q.1.2 ∈ O →
      F q.1.2 ≠ q.2 := fun v hv => by
    have h1 : Tendsto (fun q : (α × E) × V => (q.1.1, q.2)) ((l ×ˢ 𝓝 e₀) ×ˢ 𝓝 v) (l ×ˢ 𝓝 v) :=
      (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
    rcases h v hv with h | ⟨e, he, h⟩
    · filter_upwards [h1.eventually h] with q hq y hy hO
      exact hy ▸ hq y (hy ▸ hO)
    · obtain ⟨N, M, hN, hM, heN, heM, hd⟩ := t2_separation he
      filter_upwards [h1.eventually (h N (hN.mem_nhds heN)),
        (tendsto_snd.comp tendsto_fst).eventually (hM.mem_nhds heM)] with q hq hqM y hy hO hF
      exact disjoint_left.1 hd (hq y (hy ▸ hO) (hy ▸ hF)) (hy ▸ hqM)
  filter_upwards [eventually_prod_principal_iff.1 (prod_mono le_rfl principal_le_nhdsSet
    (hK.mem_prod_nhdsSet_of_forall key))] with p hp y hy hO hF
  exact hp _ hF y hy hO rfl

/-- The part of a chart with coordinates in the punctured unit disc. -/
def punctured (e : OpenPartialHomeomorph X ℂ) : OpenPartialHomeomorph X ℂ :=
  e.restr (e.source ∩ e ⁻¹' (ball 0 1 \ {0}))

omit [ChartedSpace ℂ X] in
/-- The points with coordinates in the punctured disc are an open set. -/
theorem isOpen_inter_preimage_punctured (e : OpenPartialHomeomorph X ℂ) :
    IsOpen (e.source ∩ e ⁻¹' (ball 0 1 \ {0})) :=
  e.isOpen_inter_preimage (isOpen_ball.sdiff isClosed_singleton)

omit [ChartedSpace ℂ X] in
/-- The points of the punctured chart. -/
theorem mem_source_punctured {e : OpenPartialHomeomorph X ℂ} {x : X} :
    x ∈ (punctured e).source ↔ x ∈ e.source ∧ e x ∈ ball (0 : ℂ) 1 \ {0} := by
  rw [punctured, e.restr_source' _ (isOpen_inter_preimage_punctured e), ← inter_assoc, inter_self]
  rfl

omit [ChartedSpace ℂ X] in
/-- The coordinates in the punctured chart. -/
theorem mem_target_punctured {e : OpenPartialHomeomorph X ℂ} {w : ℂ} (hw : w ∈ e.target)
    (hw' : w ∈ ball (0 : ℂ) 1 \ {0}) : w ∈ (punctured e).target := by
  have h := (punctured e).map_source (mem_source_punctured.2 ⟨e.map_target hw, by
    rwa [e.right_inv hw]⟩)
  rwa [show (punctured e) (e.symm w) = w from e.right_inv hw] at h

section Nodes

variable {g n : ℕ} {C : StableNodalCurve g n} {D : α → StableNodalCurve g n} {i : C.carrier → E}
  {j : ∀ a, (D a).carrier → E} {u : Bool → E → ℂ} {t : α → ℂ}

/-- **Common node coordinates are common coordinates** on the punctured branches. -/
theorem IsCommonNode.isCommonChart (H : IsCommonNode l i j O u t)
    {ψ₀ : Bool → OpenPartialHomeomorph C.carrier ℂ} (hψ₀ : IsBranchChart i O u 0 ψ₀)
    {ψ : ∀ a, Bool → OpenPartialHomeomorph (D a).carrier ℂ}
    (hψ : ∀ᶠ a in l, IsBranchChart (j a) O u (t a) (ψ a)) (β : Bool) :
    IsCommonChart l i j (O ∩ u β ⁻¹' (ball 0 1 \ {0})) (u β) (punctured (ψ₀ β))
      fun a => punctured (ψ a β) where
  isOpen := (H.continuousOn β).isOpen_inter_preimage H.isNodeCoordinate.isOpen
    (isOpen_ball.sdiff isClosed_singleton)
  continuousOn := (H.continuousOn β).mono inter_subset_left
  mem_atlas := restr_mem_maximalAtlas _ (hψ₀.mem_atlas β) (isOpen_inter_preimage_punctured _)
  mem_of_mem x hx := by
    obtain ⟨h1, h2⟩ := mem_source_punctured.1 hx
    obtain ⟨h3, h4⟩ := hψ₀.apply_eq β x h1
    exact ⟨h3, by rwa [mem_preimage, ← h4]⟩
  apply_eq x hx := (hψ₀.apply_eq β x (mem_source_punctured.1 hx).1).2
  eventually_chart := by
    filter_upwards [hψ] with a ha
    refine ⟨restr_mem_maximalAtlas _ (ha.mem_atlas β) (isOpen_inter_preimage_punctured _), ?_,
      fun y hy => (ha.apply_eq β y (mem_source_punctured.1 hy).1).2⟩
    ext y
    rw [mem_source_punctured]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := ha.apply_eq β y h1
      exact ⟨h3, by rwa [mem_preimage, ← h4]⟩
    · rintro ⟨h1, h2⟩
      have h3 := ha.mem_source β y h1 h2.2
      exact ⟨h3, (ha.apply_eq β y h3).2 ▸ h2⟩
  tendsto_symm x hx N hN := by
    obtain ⟨h1, h2⟩ := mem_source_punctured.1 hx
    obtain ⟨hxO, hxu⟩ := hψ₀.apply_eq β x h1
    change ∀ᶠ p in l ×ˢ 𝓝 (ψ₀ β x), _
    set w₀ := ψ₀ β x
    have hw0 : w₀ ≠ 0 := h2.2
    -- the node coordinates of the points
    have hV : Tendsto (fun p : α × ℂ => (p.1, fun β' => if β' = β then p.2 else t p.1 / p.2))
        (l ×ˢ 𝓝 w₀) (l ×ˢ 𝓝 fun β' => u β' (i x)) := by
      refine tendsto_fst.prodMk (tendsto_pi_nhds.2 fun β' => ?_)
      by_cases hβ : β' = β
      · simp only [hβ, if_true, ← hxu]
        exact tendsto_snd
      · obtain rfl : β' = !β := Bool.eq_not_iff.2 hβ
        have h3 := H.isNodeCoordinate.mul_not_eq β hxO
        rw [← hxu] at h3
        rw [(mul_eq_zero.1 h3).resolve_left hw0]
        have h4 := (H.tendsto_zero.comp (tendsto_fst (g := 𝓝 w₀))).div tendsto_snd hw0
        rw [zero_div] at h4
        simp only [hβ, if_false]
        exact h4
    have ht : ∀ᶠ p in l ×ˢ 𝓝 w₀, ‖t p.1‖ < ‖p.2‖ :=
      (H.tendsto_zero.norm.comp tendsto_fst).eventually_lt tendsto_snd.norm (by simpa using hw0)
    filter_upwards [hV.eventually (H.eventually_mem x hxO N hN), ht, tendsto_fst.eventually hψ,
      tendsto_fst.eventually H.eventually_isNodeCoordinate, tendsto_snd.eventually
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds h2)] with p hp hpt hψp hpn hpw
    have hw : p.2 ∈ (ψ p.1 β).target :=
      hψp.mem_target β p.2 hpt.le (mem_ball_zero_iff.1 hpw.1).le
    refine ⟨mem_target_punctured hw hpw, ?_⟩
    change j p.1 ((ψ p.1 β).symm p.2) ∈ N
    obtain ⟨h3, h4⟩ := hψp.apply_eq β _ ((ψ p.1 β).map_target hw)
    rw [(ψ p.1 β).right_inv hw] at h4
    refine hp _ h3 fun β' => ?_
    by_cases hβ : β' = β
    · simpa only [hβ, if_true] using h4.symm
    · obtain rfl : β' = !β := Bool.eq_not_iff.2 hβ
      have h5 := hpn.mul_not_eq β h3
      rw [← h4] at h5
      rw [if_neg hβ, ← h5, mul_div_cancel_left₀ _ (show p.2 ≠ 0 from hpw.2)]

end Nodes

end StableMappingClass.Moduli
