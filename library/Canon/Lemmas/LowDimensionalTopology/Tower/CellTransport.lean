/-
Transports along paths in a finite union of convex cells.
-/
import Canon.Lemmas.Covering.TransportPotential
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.Contractible

/-!
# Loops in a union of convex cells

Each convex cell has a base point and a weight in a group.  If at every common point the weighted
transports from the two base points differ by an element of a subgroup, then so does the weighted
transport of every loop in the union: near a point the union is star-shaped about it.

## Main results

* `PathTransport.exists_loopHom`: the homomorphism of the loops at a point.
* `PathTransport.toFun_eq_of_starConvex`: paths in a star-shaped part depend on their ends alone.
* `PathTransport.mem_of_cells`: the transports of loops in the union.

This file contains auxiliary lemmas only.
-/

open Set unitInterval

noncomputable section

namespace PathTransport

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {X : Set E} {G : Type*} [Group G]
  (T : PathTransport X G)

omit [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- The transports of the loops at a point of a space over `X`, conjugated, form a homomorphism. -/
theorem exists_loopHom {S : Type*} [TopologicalSpace S] (ι : C(S, X)) (s : S) (c : G) :
    ∃ φ : FundamentalGroup S s →* G, ∀ γ : Path s s,
      φ (Path.Homotopic.Quotient.mk γ) = c * (T.toFun (γ.map ι.continuous))⁻¹ * c⁻¹ := by
  refine ⟨MonoidHom.mk' (fun q => Quotient.liftOn q
    (fun γ => c * (T.toFun (γ.map ι.continuous))⁻¹ * c⁻¹) fun a b hab => ?_) ?_, fun γ => rfl⟩
  · simp only [T.map_homotopic (hab.map ι)]
  · rintro ⟨a⟩ ⟨b⟩
    show c * (T.toFun ((b.trans a).map ι.continuous))⁻¹ * c⁻¹ = _
    rw [Path.map_trans, T.map_trans, _root_.mul_inv_rev]
    group

/-- The transport of a path in a star-shaped part depends on its ends alone. -/
theorem toFun_eq_of_starConvex {S : Set X} {w : X} (hw : w ∈ S)
    (hS : StarConvex ℝ (w : E) (Subtype.val '' S)) {a b : X} (γ δ : Path a b) (hγ : ∀ t, γ t ∈ S)
    (hδ : ∀ t, δ t ∈ S) : T.toFun γ = T.toFun δ := by
  have : ContractibleSpace (Subtype.val '' S) := hS.contractibleSpace ⟨_, mem_image_of_mem _ hw⟩
  have : ContractibleSpace S :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage S).contractibleSpace
  obtain ⟨u, hu⟩ := T.exists_isPotentialOn S
  rw [hu γ hγ, hu δ hδ]

/-- Two points of a convex part are joined in it. -/
theorem exists_path_mem {C : Set E} (hC : Convex ℝ C) (hCX : C ⊆ X) {a b : X}
    (ha : (a : E) ∈ C) (hb : (b : E) ∈ C) : ∃ γ : Path a b, ∀ t, (γ t : E) ∈ C := by
  have h : ∀ t : I, (1 - (t : ℝ)) • (a : E) + (t : ℝ) • (b : E) ∈ C := fun t =>
    hC ha hb (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  exact ⟨{
    toFun := fun t => ⟨_, hCX (h t)⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (by simp)
    target' := Subtype.ext (by simp) }, h⟩

/-- **The transports of loops in a union of convex cells.** -/
theorem mem_of_cells {ι : Type*} [Finite ι] {C : ι → Set E} (hconv : ∀ i, Convex ℝ (C i))
    (hcl : ∀ i, IsClosed (C i)) (hCX : ∀ i, C i ⊆ X) {H : Subgroup G} {b : ι → X}
    (hb : ∀ i, (b i : E) ∈ C i) (g : ι → G)
    (hmeet : ∀ i j (z : X) (α : Path (b i) z) (β : Path (b j) z), (∀ t, (α t : E) ∈ C i) →
      (∀ t, (β t : E) ∈ C j) → g i * T.toFun α * (g j * T.toFun β)⁻¹ ∈ H)
    (i₀ : ι) (γ : Path (b i₀) (b i₀)) (hγ : ∀ t, (γ t : E) ∈ ⋃ i, C i) :
    g i₀ * T.toFun γ * (g i₀)⁻¹ ∈ H := by
  -- what the cells off a point leave
  let U : E → Set E := fun w => {u | ∀ i, w ∉ C i → u ∉ C i}
  have hU : ∀ w, IsOpen (U w) := fun w => by
    have e : U w = ⋂ i : {i // w ∉ C i}, (C i)ᶜ := by
      ext u
      simp [U]
    exact e ▸ isOpen_iInter_of_finite fun i => (hcl i.1).isOpen_compl
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun s : I => (fun r : I => (γ r : E)) ⁻¹' U (γ s))
    (fun s => (hU _).preimage (by fun_prop))
    fun s _ => mem_iUnion.2 ⟨s, fun i hi => hi⟩
  suffices key : ∀ n i (α : Path (b i) (γ (t n))), (∀ s, (α s : E) ∈ C i) →
      g i₀ * T.toFun (γ.subpath 0 (t n)) * (g i * T.toFun α)⁻¹ ∈ H by
    have h1 : γ (t n) = b i₀ := by rw [hn n le_rfl, γ.target]
    have := key n i₀ ((Path.refl (b i₀)).cast rfl h1) fun s => by simpa using hb i₀
    rw [T.toFun_congr (γ.subpath 0 (t n)) γ fun s => by simp [Path.subpath, hn n le_rfl],
      T.map_cast, T.map_refl, mul_one] at this
    exact this
  intro n
  induction n with
  | zero =>
    intro i α hα
    have h0 : γ (t 0) = b i₀ := by rw [ht0, γ.source]
    rw [T.toFun_congr (γ.subpath 0 (t 0)) (Path.refl (b i₀)) fun s => by simp [Path.subpath, ht0],
      T.map_refl]
    have h := hmeet i₀ i (γ (t 0)) ((Path.refl (b i₀)).cast rfl h0) α
      (fun s => by simpa using hb i₀) hα
    rwa [T.map_cast, T.map_refl] at h
  | succ n ih =>
    intro j α' hα'
    obtain ⟨s₀, hs₀⟩ := hsub n
    set w := γ s₀
    -- near the piece all cells contain the point
    have hcell : ∀ s ∈ Icc (t n) (t (n + 1)), ∃ i, (γ s : E) ∈ C i ∧ (w : E) ∈ C i := fun s hs => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hγ s)
      exact ⟨i, hi, by_contra fun h => hs₀ hs i h hi⟩
    obtain ⟨i, hin, hiw⟩ := hcell _ (left_mem_Icc.2 (htm n.le_succ))
    obtain ⟨l, hln, hlw⟩ := hcell _ (right_mem_Icc.2 (htm n.le_succ))
    obtain ⟨α, hα⟩ := exists_path_mem (hconv i) (hCX i) (hb i) hin
    obtain ⟨si, hsi⟩ := exists_path_mem (hconv i) (hCX i) hin hiw
    obtain ⟨β, hβ⟩ := exists_path_mem (hconv l) (hCX l) (hb l) hlw
    obtain ⟨sl, hsl⟩ := exists_path_mem (hconv l) (hCX l) hlw hln
    set S : Set X := {u | segment ℝ (w : E) u ⊆ ⋃ i, C i}
    have hS : ∀ k, (w : E) ∈ C k → ∀ u : X, (u : E) ∈ C k → u ∈ S := fun k hk u hu =>
      ((hconv k).segment_subset hk hu).trans (subset_iUnion C k)
    have hδ : T.toFun (γ.subpath (t n) (t (n + 1))) = T.toFun (si.trans sl) := by
      refine T.toFun_eq_of_starConvex (S := S) (w := w) (hS i hiw w hiw) ?_ _ _ (fun r => ?_)
        fun r => ?_
      · refine starConvex_iff_segment_subset.2 fun u hu p hp => ?_
        obtain ⟨u, hu, rfl⟩ := hu
        exact ⟨⟨p, iUnion_subset hCX (hu hp)⟩, ((convex_segment (w : E) (u : E)).segment_subset
          (left_mem_segment ℝ _ _) hp).trans hu, rfl⟩
      · obtain ⟨s, hs, he⟩ := (Path.range_subpath_of_le γ _ _ (htm n.le_succ)).subset
          (mem_range_self r)
        obtain ⟨k, hks, hkw⟩ := hcell s hs
        exact he ▸ hS k hkw _ hks
      · rw [Path.trans_apply]
        split_ifs
        exacts [hS i hiw _ (hsi _), hS l hlw _ (hsl _)]
    have h₁ := ih i α hα
    have h₂ := hmeet i l w (α.trans si) β (fun r => by
      rw [Path.trans_apply]; split_ifs <;> [exact hα _; exact hsi _]) hβ
    have h₃ := hmeet l j _ (β.trans sl) α' (fun r => by
      rw [Path.trans_apply]; split_ifs <;> [exact hβ _; exact hsl _]) hα'
    have h := H.mul_mem (H.mul_mem h₁ h₂) h₃
    rw [← T.map_homotopic ⟨Path.Homotopy.subpathTransSubpath γ 0 (t n) (t (n + 1))⟩, T.map_trans,
      hδ]
    simp only [T.map_trans] at h ⊢
    convert h using 1
    group

end PathTransport
