/-
Lifts of homotopies to maps that are coverings away from a set that stays fixed.
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of homotopies away from branch points

A closed map with finite fibres may be a covering only away from some points, as the map that glues
the boundary of a surface to a graph is away from the vertices.  Homotopies that fix these points
and stay away from them elsewhere lift.

## Main results

* `exists_continuous_lift_of_fixed`: such homotopies lift.
-/

open Set Filter Topology
open scoped unitInterval

variable {E A : Type*} [TopologicalSpace E] [TopologicalSpace A] [T2Space E] {π : E → A}

/-- **Homotopies lift to maps that are coverings off a closed set** if they fix the points of this
set and stay away from it elsewhere. -/
theorem exists_continuous_lift_of_fixed (hπ : Continuous π) (hcl : IsClosedMap π)
    (hfin : ∀ a, (π ⁻¹' {a}).Finite) {A₀ : Set A} (hA₀ : IsClosed A₀)
    (hcov : IsCoveringMap (A₀ᶜ.restrictPreimage π)) {H : I × E → A} (hH : Continuous H)
    (h0 : ∀ e, H (0, e) = π e) (hfix : ∀ t e, π e ∈ A₀ → H (t, e) = π e)
    (haway : ∀ t e, π e ∉ A₀ → H (t, e) ∉ A₀) :
    ∃ F : I × E → E, Continuous F ∧ (∀ q, π (F q) = H q) ∧ (∀ e, F (0, e) = e) ∧
      ∀ t e, π e ∈ A₀ → F (t, e) = e := by
  classical
  let H₁ : C(I × (π ⁻¹' A₀ᶜ), ↥A₀ᶜ) := ⟨fun q => ⟨H (q.1, q.2), haway q.1 q.2 q.2.2⟩, by fun_prop⟩
  have hH₁ (e : π ⁻¹' A₀ᶜ) : H₁ (0, e) = A₀ᶜ.restrictPreimage π (ContinuousMap.id _ e) :=
    Subtype.ext (h0 e)
  let F₁ := hcov.liftHomotopy H₁ (ContinuousMap.id _) hH₁
  let F (q : I × E) : E := if h : π q.2 ∈ A₀ then q.2 else F₁ (q.1, ⟨q.2, h⟩)
  have hF₁ (t e) (h : π e ∉ A₀) : F (t, e) = F₁ (t, ⟨e, h⟩) := dif_neg h
  have hF₀ (t e) (h : π e ∈ A₀) : F (t, e) = e := dif_pos h
  have hπF (q) : π (F q) = H q := by
    obtain ⟨t, e⟩ := q
    by_cases h : π e ∈ A₀
    · rw [hF₀ t e h, hfix t e h]
    · rw [hF₁ t e h]
      exact congrArg Subtype.val (congrFun (hcov.liftHomotopy_lifts H₁ _ hH₁) (t, ⟨e, h⟩))
  have hF0 (e) : F (0, e) = e := by
    by_cases h : π e ∈ A₀
    · exact hF₀ 0 e h
    · rw [hF₁ 0 e h]
      exact congrArg Subtype.val (hcov.liftHomotopy_zero H₁ _ hH₁ ⟨e, h⟩)
  have hpath (e) : Continuous fun t => F (t, e) := by
    by_cases h : π e ∈ A₀
    · simp only [hF₀ _ e h]
      exact continuous_const
    · simp only [hF₁ _ e h]
      fun_prop
  refine ⟨F, continuous_iff_continuousAt.2 ?_, hπF, hF0, hF₀⟩
  rintro ⟨t₀, e₀⟩
  by_cases h : π e₀ ∈ A₀
  · -- the lifted paths stay near the branch point
    rw [ContinuousAt, hF₀ t₀ e₀ h]
    intro N hN
    obtain ⟨U, hU, hd⟩ := (hfin (π e₀)).t2_separation
    set V := ⋃ p ∈ π ⁻¹' {π e₀} \ {e₀}, U p
    have hO : IsOpen (U e₀ ∩ interior N) := (hU e₀).2.inter isOpen_interior
    have heO : e₀ ∈ U e₀ ∩ interior N := ⟨(hU e₀).1, mem_interior_iff_mem_nhds.2 hN⟩
    have hV : IsOpen V := isOpen_biUnion fun p _ => (hU p).2
    have hOV : Disjoint (U e₀ ∩ interior N) V := disjoint_iUnion₂_right.2 fun p hp =>
      (hd rfl hp.1 fun e => hp.2 e.symm).mono_left inter_subset_left
    have hW : ∀ᶠ a in 𝓝 (π e₀), ∀ e ∈ π ⁻¹' {a}, e ∈ U e₀ ∩ interior N ∪ V :=
      hcl.eventually_nhds_fiber _ fun e he => (hO.union hV).mem_nhds <| by
        by_cases h' : e = e₀
        · exact Or.inl (h' ▸ heO)
        · exact Or.inr (mem_biUnion (show e ∈ π ⁻¹' {π e₀} \ {e₀} from ⟨he, h'⟩) (hU e).1)
    have ht : ∀ᶠ e in 𝓝 e₀, ∀ t ∈ (univ : Set I), ∀ e' ∈ π ⁻¹' {H (t, e)},
        e' ∈ U e₀ ∩ interior N ∪ V := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : Tendsto (fun q : E × I => H (q.2, q.1)) (𝓝 (e₀, t)) (𝓝 (π e₀)) :=
        hfix t e₀ h ▸ (hH.comp continuous_swap).continuousAt
      exact hc.eventually hW
    have hev : ∀ᶠ e in 𝓝 e₀, ∀ t, F (t, e) ∈ N := by
      filter_upwards [ht, hO.mem_nhds heO] with e he heO t
      refine interior_subset ((isPreconnected_range (hpath e)).subset_left_of_subset_union hO hV hOV
        (range_subset_iff.2 fun t => he t trivial _ (hπF (t, e))) ⟨e, ⟨0, hF0 e⟩, heO⟩
        (mem_range_self t)).2
    exact ((continuous_snd.continuousAt (x := (t₀, e₀))).eventually hev).mono fun q hq => hq q.1
  · have hemb : IsOpenEmbedding (Prod.map id (↑) : I × (π ⁻¹' A₀ᶜ) → I × E) :=
      IsOpenEmbedding.id.prodMap (hA₀.isOpen_compl.preimage hπ).isOpenEmbedding_subtypeVal
    refine (hemb.continuousAt_iff (x := (t₀, ⟨e₀, h⟩))).1 (Continuous.continuousAt ?_)
    refine (continuous_subtype_val.comp F₁.continuous).congr fun q => (hF₁ q.1 q.2 q.2.2).symm
