/-
The straight map to the truncated model.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carrier
import Canon.Lemmas.LowDimensionalTopology.Tower.CuspRescale
import Canon.Lemmas.LowDimensionalTopology.Tower.Frustum
import Canon.Lemmas.LowDimensionalTopology.Tower.StarChart
import Canon.Lemmas.LowDimensionalTopology.Tower.StraightHomotopy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The straight map to the truncated model

The straight map of a coned complex to the complex of orbits is followed by the clamp to the
truncated model.  The vectors of time one of the cone are convex, hence simply connected, so the
clamp of the developed map lifts through the covering of the truncated model to a map of them into
the truncated region; this lift fixes the region and moves with the group, so it takes the lifts on
the simplices to lifts of the clamped map.  Near a cusp of the complex the lift stays at the
weight one half of the bare label of that cusp.

## Main results

* `LowDimensionalTopology.Tower.exists_reindex`, `LowDimensionalTopology.Tower.exists_clamp_fintype`: numbered
  coordinates and the clamp on any finite set of vertices.
* `LowDimensionalTopology.Tower.IsDeveloped.exists_regionLift`: the equivariant lift.
* `LowDimensionalTopology.Tower.IsDeveloped.exists_clampLift`: the clamp lifted to the slice.
* `LowDimensionalTopology.Tower.IsDeveloped.exists_truncatedCarrier`: the straight map and its lifts.
-/

open Set Filter Pointwise Diagram AbstractSimplicialComplex
open scoped Classical Topology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A complex on any finite set of vertices and its truncations in numbered coordinates. -/
theorem exists_reindex {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι) (A : Finset ι) :
    ∃ (K' : AbstractSimplicialComplex (Fin (Fintype.card ι)))
      (L : (ι → ℝ) ≃L[ℝ] (Fin (Fintype.card ι) → ℝ)),
      (∀ s, s ∈ K'.faces ↔ s.map (Fintype.equivFin ι).symm.toEmbedding ∈ K.faces) ∧
      (∀ x a, L x (Fintype.equivFin ι a) = x a) ∧
      ∀ d x, L x ∈ truncation K' (A.map (Fintype.equivFin ι).toEmbedding) d ↔
        x ∈ K.stdRealization ∩ {x | ∀ a ∈ A, x a ≤ d} := by
  set e := Fintype.equivFin ι
  let K' : AbstractSimplicialComplex (Fin (Fintype.card ι)) :=
    { faces := {s | s.map e.symm.toEmbedding ∈ K.faces}
      isRelLowerSet_faces := fun s hs => ⟨by simpa using (K.isRelLowerSet_faces hs).1,
        fun t hts ht => (K.isRelLowerSet_faces hs).2 (Finset.map_subset_map.2 hts)
          (by simpa using ht)⟩
      singleton_mem := fun v => by simpa using K.singleton_mem (e.symm v) }
  let L : (ι → ℝ) ≃L[ℝ] (Fin (Fintype.card ι) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toContinuousLinearEquiv
  have hL : ∀ (x : ι → ℝ) i, L x i = x (e.symm i) := fun x i => rfl
  have hreal : ∀ x, L x ∈ K'.stdRealization ↔ x ∈ K.stdRealization := fun x => by
    rw [mem_stdRealization_iff]
    simp only [AbstractSimplicialComplex.stdRealization, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨F, hF, hnn, hsum, hz⟩
      refine ⟨_, hF, ⟨fun a => ?_, ?_⟩, fun a ha => ?_⟩
      · simpa [hL] using hnn (e a)
      · rw [← hsum, ← e.symm.sum_comp]
        rfl
      · have := hz (e a) fun hm => ha (by
          rw [Finset.mem_map_equiv, Equiv.symm_symm]; exact hm)
        simpa [hL] using this
    · rintro ⟨F, hF, ⟨hnn, hsum⟩, hz⟩
      refine ⟨F.map e.toEmbedding, ?_, fun i => hnn _, ?_, fun i hi => hz _ fun hm => hi ?_⟩
      · show (F.map e.toEmbedding).map e.symm.toEmbedding ∈ K.faces
        rwa [Finset.map_map, show e.toEmbedding.trans e.symm.toEmbedding =
          Function.Embedding.refl ι by ext; simp, Finset.map_refl]
      · rw [← hsum, ← e.symm.sum_comp]
        rfl
      · exact Finset.mem_map_equiv.2 hm
  refine ⟨K', L, fun s => Iff.rfl, fun x a => by rw [hL, e.symm_apply_apply], fun d x =>
    and_congr (hreal x) ⟨fun h a ha => ?_, fun h i hi => h _ (Finset.mem_map_equiv.1 hi)⟩⟩
  simpa [hL] using h (e a) (Finset.mem_map_of_mem _ ha)

/-- A complex with one marked vertex in a face keeps this in numbered coordinates. -/
theorem card_inter_le_one_of_reindex {ι : Type*} [Fintype ι] {K : AbstractSimplicialComplex ι}
    {A : Finset ι} (hA : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v ∈ A → w ∈ A → v = w)
    {K' : AbstractSimplicialComplex (Fin (Fintype.card ι))}
    (hK' : ∀ s, s ∈ K'.faces ↔ s.map (Fintype.equivFin ι).symm.toEmbedding ∈ K.faces) :
    ∀ s ∈ K'.faces, (s ∩ A.map (Fintype.equivFin ι).toEmbedding).card ≤ 1 := fun s hs =>
  Finset.card_le_one.2 fun _ hi _ hj => (Fintype.equivFin ι).symm.injective <| hA _ ((hK' s).1 hs) _
    (Finset.mem_map_of_mem _ (Finset.mem_inter.1 hi).1) _
    (Finset.mem_map_of_mem _ (Finset.mem_inter.1 hj).1)
    (Finset.mem_map_equiv.1 (Finset.mem_inter.1 hi).2)
    (Finset.mem_map_equiv.1 (Finset.mem_inter.1 hj).2)

/-- The clamp on any finite set of vertices. -/
theorem exists_clamp_fintype {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι)
    (A : Finset ι) (hA : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v ∈ A → w ∈ A → v = w) {b c : ℝ}
    (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1) :
    ∃ R : (ι → ℝ) → ι → ℝ,
      ContinuousOn R (K.stdRealization ∩ {x | ∀ a ∈ A, x a ≤ c}) ∧
      MapsTo R (K.stdRealization ∩ {x | ∀ a ∈ A, x a ≤ c})
        (K.stdRealization ∩ {x | ∀ a ∈ A, x a ≤ b}) ∧
      EqOn R id (K.stdRealization ∩ {x | ∀ a ∈ A, x a ≤ b}) ∧
      (∀ x ∈ K.stdRealization ∩ {x | ∀ a ∈ A, x a ≤ c}, ∀ a ∈ A, b ≤ x a → R x a = b) ∧
      HasPiecesOn (100 * (Fintype.card ι + 1) ^ 4) R
        (K.stdRealization ∩ {x | ∀ a ∈ A, x a ≤ c}) := by
  obtain ⟨K', L, hK', hL, hmem⟩ := exists_reindex K A
  have hA' := card_inter_le_one_of_reindex hA hK'
  set e := Fintype.equivFin ι
  set A' := A.map e.toEmbedding
  have hLs : ∀ (y : Fin (Fintype.card ι) → ℝ) a, L.symm y a = y (e a) := fun y a => by
    rw [← hL (L.symm y) a, L.apply_symm_apply]
  obtain ⟨R, hR, hRm, hRe, hRb, -, -, hRp⟩ := exists_clamp K' A' hA' hb hbc hc
  refine ⟨fun x => L.symm (R (L x)), ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx a ha hba => ?_, ?_⟩
  · exact L.symm.continuous.comp_continuousOn
      (hR.comp L.continuous.continuousOn fun x hx => (hmem c x).2 hx)
  · rw [← hmem, L.apply_symm_apply]
    exact hRm ((hmem c x).2 hx)
  · show L.symm (R (L x)) = x
    rw [hRe ((hmem b x).2 hx)]
    exact L.symm_apply_apply x
  · show L.symm (R (L x)) a = b
    rw [hLs]
    exact hRb _ ((hmem c x).2 hx) _ (Finset.mem_map_of_mem _ ha)
      ((hL x a).symm ▸ hba : b ≤ L x (e a))
  · have h1 := (hasPiecesOn_affine L.symm.toLinearEquiv.toLinearMap.toAffineMap univ).comp
      (hRp.comp (hasPiecesOn_affine L.toLinearEquiv.toLinearMap.toAffineMap
        (K.stdRealization ∩ {x | ∀ a ∈ A, x a ≤ c})) fun x hx => (hmem c x).2 hx) (mapsTo_univ _ _)
    simp only [one_mul, mul_one] at h1
    exact h1

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V}
  {q : Set G → V}

namespace IsDeveloped

variable (h : IsDeveloped ρ B τ future C q)
include h

/-- A point has a coordinate at one cusp vertex at most. -/
theorem eq_of_developedPoint_cusp [Fintype (ChainOrbit (labels B '' C))] {x : V} (hx : x ∈ C)
    {v w : ChainOrbit (labels B '' C)} (hv : IsCuspVertex v) (hw : IsCuspVertex w)
    (hv0 : developedPoint B τ C q x v ≠ 0) (hw0 : developedPoint B τ C q x w ≠ 0) : v = w := by
  obtain ⟨s, hs, hsx⟩ := mem_iUnion₂.1 (h.markWeight_spec hx).1.modelPoint_mem
  exact h.family.eq_of_isCuspVertex hs (by_contra fun hn => hv0 (hsx.2 v hn))
    (by_contra fun hn => hw0 (hsx.2 w hn)) hv hw

/-- A cusp coordinate that is not zero is the weight of every bare cusp label that weighs. -/
theorem developedPoint_eq_starWeight [Fintype (ChainOrbit (labels B '' C))] {x : V} {A : Set G}
    (hx : x ∈ C) (hAi : A.Infinite) (hb : 0 < starWeight B τ C q A x)
    {v : ChainOrbit (labels B '' C)} (hv : IsCuspVertex v)
    (hv0 : developedPoint B τ C q x v ≠ 0) :
    developedPoint B τ C q x v = starWeight B τ C q A x := by
  obtain ⟨w, hw, hwb⟩ := h.developedPoint_singleton hAi hx hb
  rwa [h.eq_of_developedPoint_cusp hx hv hw hv0 (hwb ▸ hb.ne')]

/-- A point of the cone is off the cusp vertices. -/
theorem developedPoint_lt_one {x : V} (hx : x ∈ C) (hxf : x ∈ future)
    {v : ChainOrbit (labels B '' C)} (hv : IsCuspVertex v) : developedPoint B τ C q x v < 1 := by
  by_contra hge
  rw [not_lt] at hge
  obtain ⟨A, -, hAi, he⟩ :=
    h.exists_starWeight_of_developedPoint hx hv (zero_lt_one.trans_le hge).ne'
  rw [he, starWeight_eq] at hge
  rcases le_max_iff.1 hge with h0 | h1
  · exact absurd h0 (not_le.2 one_pos)
  · linarith [h.weight_lt_one hx hxf hAi, outerBound_nonneg
      (S := (markWeight B τ C q x).support) (w := markWeight B τ C q x) (c := {A})]

/-- **Equivariant lifts.**  An invariant map of the vectors of time one of the cone into the
truncated model that is the developed map on the region lifts to an equivariant map of them into
the region that fixes it. -/
theorem exists_regionLift (hC : C.Nonempty) [Fintype (ChainOrbit (labels B '' C))]
    (R : C(coneSlice τ future, truncatedModel (labels B '' C)))
    (hRact : ∀ g x, R (h.labelSpace.sliceAct g x) = R x)
    (hRid : ∀ x : coneSlice τ future, x.1 ∈ truncatedRegion B τ C q →
      (R x).1 = developedPoint B τ C q x.1) :
    ∃ Ξ : C(coneSlice τ future, coneSlice τ future),
      (∀ x, (Ξ x).1 ∈ truncatedRegion B τ C q ∧ developedPoint B τ C q (Ξ x).1 = (R x).1) ∧
      (∀ x : coneSlice τ future, x.1 ∈ truncatedRegion B τ C q → Ξ x = x) ∧
      ∀ g x, Ξ (h.labelSpace.sliceAct g x) = h.labelSpace.sliceAct g (Ξ x) := by
  have hconv : Convex ℝ (coneSlice τ future) := by
    intro u hu v hv a b ha hb hab
    exact ⟨h.convex_future hu.1 hv.1 ha hb hab, by simp [hu.2, hv.2, hab]⟩
  obtain ⟨x₀, hx₀⟩ : (coneSlice τ future).Nonempty := by
    obtain ⟨x, hx⟩ := hC
    obtain ⟨y, hy⟩ := (closure_nonempty_iff.1 ⟨x, h.subset_closure hx⟩)
    have hy0 : y ≠ 0 := fun h0 =>
      h.labelSpace.zero_notMem (by rw [h.time_eq x hx]; exact one_ne_zero) (h0 ▸ hy)
    have hpos := h.labelSpace.time_pos y (_root_.subset_closure hy) hy0
    exact ⟨(τ y)⁻¹ • y, h.labelSpace.smul_mem y hy _ (inv_pos.2 hpos), by simp [hpos.ne']⟩
  have := hconv.locallyPathConnectedSpace
  have := hconv.contractibleSpace ⟨x₀, hx₀⟩
  have hsub : ∀ x ∈ truncatedRegion B τ C q, x ∈ coneSlice τ future := fun x hx =>
    ⟨h.mem_future_of_mem_truncatedRegion hx, h.time_eq x hx.1⟩
  have hS : ∀ x : coneSlice τ future, x.1 ∈ {y ∈ C | y ∈ future} := fun x =>
    ⟨h.mem_of_future _ x.2.1 x.2.2, x.2.1⟩
  -- the region is connected, being a retract
  have himage : truncateRetraction B τ C q '' coneSlice τ future = truncatedRegion B τ C q :=
    Subset.antisymm (image_subset_iff.2 fun x hx =>
      h.truncateRetraction_mem (hS ⟨x, hx⟩).1 hx.1)
      fun x hx => ⟨x, hsub x hx, h.truncateRetraction_of_mem hx⟩
  have : PreconnectedSpace (truncatedRegion B τ C q) :=
    isPreconnected_iff_preconnectedSpace.1 (himage ▸ hconv.isPreconnected.image _
      (h.continuousOn_truncateRetraction.mono fun x hx => hS ⟨x, hx⟩))
  set o : truncatedRegion B τ C q :=
    ⟨_, h.truncateRetraction_mem (hS ⟨x₀, hx₀⟩).1 hx₀.1⟩
  set cov := h.isCoveringMap_developedPoint
  let incl : C(truncatedRegion B τ C q, coneSlice τ future) :=
    ⟨fun x => ⟨x.1, hsub _ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨Φ, ⟨hΦo, hΦp⟩, -⟩ := cov.existsUnique_continuousMap_lifts R (incl o) o
    (Subtype.ext (hRid (incl o) o.2).symm)
  have hp : ∀ x, developedPoint B τ C q (Φ x).1 = (R x).1 := fun x =>
    congrArg Subtype.val (congrFun hΦp x)
  have hid : ∀ x, Φ (incl x) = x := congrFun <|
    cov.eq_of_comp_eq (Φ.continuous.comp incl.continuous) continuous_id
      (funext fun x => Subtype.ext ((hp (incl x)).trans (hRid (incl x) x.2))) o hΦo
  refine ⟨incl.comp Φ, fun x => ⟨(Φ x).2, hp x⟩,
    fun x hx => Subtype.ext (congrArg (fun p => p.1) (hid ⟨x.1, hx⟩) :), fun g x => ?_⟩
  have hact : Continuous (h.labelSpace.sliceAct (τ := τ) g) := by
    refine Continuous.subtype_mk (((τ.continuous.comp ((ρ g).continuous.comp
      continuous_subtype_val)).inv₀ fun y h0 => ?_).smul
        ((ρ g).continuous.comp continuous_subtype_val)) _
    have := h.time_eq _ (h.act_mem g y.1 (hS y).1)
    simp only [Function.comp_apply] at h0
    simp [h0] at this
  have heq := cov.eq_of_comp_eq (g₁ := fun y => Φ (h.labelSpace.sliceAct g y))
    (g₂ := fun y => ⟨_, h.act_mem_truncatedRegion g (Φ y).2⟩) (Φ.continuous.comp hact)
    ((h.continuous_act g).comp Φ.continuous)
    (funext fun y => Subtype.ext <| by
      show developedPoint B τ C q (Φ _).1 = developedPoint B τ C q (actOnSlice ρ τ g (Φ y).1)
      rw [hp, hRact, h.developedPoint_act (Φ y).2.1, hp]) (incl o) (by
      rw [show Φ (incl o) = o from hΦo]
      exact hid ⟨_, h.act_mem_truncatedRegion g o.2⟩)
  exact Subtype.ext (congrArg (fun p => p.1) (congrFun heq x) :)

/-- Near a cusp vertex of a face the bare label of the cusp has more than half the weight. -/
theorem exists_cusp_level {n : ℕ} {s A : Finset (Fin n)} {z : Fin n → V} (hC : C.Nonempty)
    (hA : (s ∩ A).card ≤ 1)
    (hfut : ∀ i ∈ s, i ∉ A → z i ∈ future)
    (hcusp : ∀ i ∈ s, i ∈ A → 0 < τ (z i) ∧ (τ (z i))⁻¹ • z i ∈ C ∧ z i ∉ future)
    {F : Finset G}
    (hF : ∀ x ∈ closedFace s, (∀ a ∈ A, x a ≠ 1) → labels B (∑ i, x i • z i) ⊆ F)
    {φ : (Fin n → ℝ) → ChainOrbit (labels B '' C) → ℝ} {ψ : (Fin n → ℝ) → V}
    (hψc : ContinuousOn ψ (closedFace s))
    (hψ : ∀ x ∈ closedFace s, ψ x ∈ C ∧ φ x = developedPoint B τ C q (ψ x) ∧
      labels B (ψ x) = labels B (straightAt τ z x) ∧ ((∀ a ∈ A, x a ≠ 1) → ψ x ∈ future) ∧
      (∀ a ∈ A, x a = 1 → ∃ v, IsCuspVertex v ∧ φ x v = 1))
    {a : Fin n} (has : a ∈ s) (ha : a ∈ A) :
    labels B (z a) ∈ labels B '' C ∧ (labels B (z a)).Infinite ∧
      ∃ c < 1, ∀ x ∈ closedFace s, c ≤ x a → x a ≠ 1 →
        1 / 2 < starWeight B τ C q (labels B (z a)) (ψ x) := by
  set e : Fin n → ℝ := Pi.single a 1
  have he : e ∈ closedFace s := single_mem_closedFace has
  have hea : e a = 1 := Pi.single_eq_same a 1
  obtain ⟨hpos, -, -, hinf⟩ := h.straight_spec hC hA hfut hcusp he
  have hsum : ∑ i, e i • z i = z a := by
    rw [Finset.sum_eq_single a (fun i _ hia => by simp [e, hia]) (by simp), hea, one_smul]
  have hlab : labels B (ψ e) = labels B (z a) := by
    rw [(hψ e he).2.2.1, straightAt, labels_smul (inv_pos.2 hpos), hsum]
  have hAi : (labels B (z a)).Infinite := hsum ▸ hinf ⟨a, ha, hea⟩
  refine ⟨hlab ▸ mem_image_of_mem _ (hψ e he).1, hAi, ?_⟩
  have hone : starWeight B τ C q (labels B (z a)) (ψ e) = 1 := by
    obtain ⟨hmem, hφe, -, -, hv⟩ := hψ e he
    obtain ⟨v, hv, hv1⟩ := hv a ha hea
    rw [hφe] at hv1
    obtain ⟨A', -, -, he'⟩ := h.exists_starWeight_of_developedPoint hmem hv (by rw [hv1]; simp)
    have hA' := mem_support_of_starWeight_pos (A := A') (x := ψ e)
      (B := B) (τ := τ) (C := C) (q := q) (by rw [← he', hv1]; exact one_pos)
    rw [h.support_eq_of_notMem_future hmem fun hf =>
      hAi (hlab ▸ (h.labelSpace.finite_labels hf).1), Finset.mem_singleton, hlab] at hA'
    rw [← hA', ← he', hv1]
  let bad : Set (Fin n → ℝ) := ⋃ g ∈ F, {x ∈ closedFace s | g ∈ labels B (ψ x) ∧
    starWeight B τ C q (labels B (z a)) (ψ x) ≤ 1 / 2}
  have hcompact : IsCompact bad := by
    refine F.isCompact_biUnion fun g _ => ?_
    have hX : IsClosed (closedFace s ∩ ψ ⁻¹' {y ∈ C | g ∈ labels B y}) :=
      hψc.preimage_isClosed_of_isClosed (isClosed_closedFace s) (h.isCompact_cell g).isClosed
    have hw : ContinuousOn (fun x => starWeight B τ C q (labels B (z a)) (ψ x))
        (closedFace s ∩ ψ ⁻¹' {y ∈ C | g ∈ labels B y}) :=
      (h.continuousOn_starWeight_cell g).comp (hψc.mono inter_subset_left) fun x hx => hx.2
    refine (isCompact_closedFace s).of_isClosed_subset ?_ fun x hx => hx.1
    convert hw.preimage_isClosed_of_isClosed hX (isClosed_Iic (a := (1 / 2 : ℝ))) using 1
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, (hψ x hx.1).1, hx.2.1⟩, hx.2.2⟩,
      fun hx => ⟨hx.1.1, hx.1.2.2, hx.2⟩⟩
  have hlt : ∀ x ∈ bad, x a < 1 := by
    intro x hx
    simp only [bad, mem_iUnion] at hx
    obtain ⟨g, -, hxs, -, hle⟩ := hx
    refine lt_of_le_of_ne (hxs.1.2 ▸ Finset.single_le_sum (fun i _ => hxs.1.1 i)
      (Finset.mem_univ a)) fun hxa => ?_
    have hxe : x = e := funext fun i => by
      by_cases hi : i = a
      · rw [hi, hxa, hea]
      · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, a})
          fun j _ _ => hxs.1.1 j
        rw [Finset.sum_pair hi, hxs.1.2, hxa] at this
        simp [e, hi]
        linarith [hxs.1.1 i]
    rw [hxe, hone] at hle
    norm_num at hle
  obtain ⟨c, hc1, hc⟩ : ∃ c < 1, ∀ x ∈ bad, x a < c := by
    rcases bad.eq_empty_or_nonempty with hb | hb
    · exact ⟨0, one_pos, fun x hx => by simp [hb] at hx⟩
    obtain ⟨m, hm, hmax⟩ := hcompact.exists_isMaxOn hb (continuous_apply a).continuousOn
    exact ⟨(1 + m a) / 2, by linarith [hlt m hm],
      fun x hx => (hmax hx).trans_lt (by linarith [hlt m hm])⟩
  refine ⟨c, hc1, fun x hx hcx hx1 => ?_⟩
  by_contra hle
  have hoff : ∀ a' ∈ A, x a' ≠ 1 := fun a' ha' he' => by
    have has' : a' ∈ s := mem_of_mem_closedFace_of_ne_zero hx (by rw [he']; exact one_ne_zero)
    exact hx1 (Finset.card_le_one.1 hA a (Finset.mem_inter.2 ⟨has, ha⟩) a'
      (Finset.mem_inter.2 ⟨has', ha'⟩) ▸ he')
  obtain ⟨-, -, hxl, hxf, -⟩ := hψ x hx
  obtain ⟨g, hg⟩ := (h.labelSpace.finite_labels (hxf hoff)).2
  have hgF : g ∈ F := hF x hx hoff (by
    rw [← labels_smul (inv_pos.2 (h.straight_spec hC hA hfut hcusp hx).1)]
    rw [hxl] at hg
    exact hg)
  exact absurd (hc x (mem_biUnion hgF ⟨hx, hg, not_lt.1 hle⟩)) (not_lt.2 hcx)

/-- **The clamp lifted to the slice.**  For a level `c` below one the clamp of the truncation at
`c` to the truncated model lifts to an equivariant map of the slice into the truncated region, and
a point with weight between one half and `c` at a bare cusp label goes to weight one half there. -/
theorem exists_clampLift (hC : C.Nonempty) [Fintype (ChainOrbit (labels B '' C))] {c : ℝ}
    (hc₀ : 1 / 2 ≤ c) (hc₁ : c < 1) :
    ∃ (R : (ChainOrbit (labels B '' C) → ℝ) → ChainOrbit (labels B '' C) → ℝ)
      (Ξ : C(coneSlice τ future, coneSlice τ future)),
      ContinuousOn R ((chainComplex (labels B '' C)).stdRealization ∩
        {y | ∀ v, IsCuspVertex v → y v ≤ c}) ∧
      MapsTo R ((chainComplex (labels B '' C)).stdRealization ∩
        {y | ∀ v, IsCuspVertex v → y v ≤ c}) (truncatedModel (labels B '' C)) ∧
      HasPiecesOn (100 * (Fintype.card (ChainOrbit (labels B '' C)) + 1) ^ 4) R
        ((chainComplex (labels B '' C)).stdRealization ∩ {y | ∀ v, IsCuspVertex v → y v ≤ c}) ∧
      (∀ g x, Ξ (h.labelSpace.sliceAct g x) = h.labelSpace.sliceAct g (Ξ x)) ∧
      ∀ y : coneSlice τ future,
        (Ξ y).1 ∈ truncatedRegion B τ C q ∧
        ((∀ v, IsCuspVertex v → developedPoint B τ C q y.1 v ≤ c) →
          developedPoint B τ C q (Ξ y).1 = R (developedPoint B τ C q y.1)) ∧
        ∀ A ∈ labels B '' C, A.Infinite → 1 / 2 ≤ starWeight B τ C q A y.1 →
          starWeight B τ C q A y.1 ≤ c → starWeight B τ C q A (Ξ y).1 = 1 / 2 := by
  set Kc := chainComplex (labels B '' C)
  set Ac : Finset (ChainOrbit (labels B '' C)) := Finset.univ.filter IsCuspVertex
  have hAc : ∀ {v}, v ∈ Ac ↔ IsCuspVertex v := by simp [Ac]
  have hKc : ∀ s ∈ Kc.faces, ∀ v ∈ s, ∀ w ∈ s, v ∈ Ac → w ∈ Ac → v = w :=
    fun s hs v hv w hw hv' hw' => h.family.eq_of_isCuspVertex hs hv hw (hAc.1 hv') (hAc.1 hw')
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc₀
  have hset : ∀ d : ℝ, {y : ChainOrbit (labels B '' C) → ℝ | ∀ v, IsCuspVertex v → y v ≤ d} =
      {y | ∀ v ∈ Ac, y v ≤ d} := fun d => by simp [Ac]
  rw [hset c]
  have hmodel : truncatedModel (labels B '' C) =
      Kc.stdRealization ∩ {y | ∀ v ∈ Ac, y v ≤ 1 / 2} := congrArg (Kc.stdRealization ∩ ·) (hset _)
  obtain ⟨R, hRc, hRm, hRid, hRb, hRp⟩ :=
    exists_clamp_fintype Kc Ac hKc (b := 1 / 2) (by norm_num) hc₀ hc₁
  obtain ⟨r, hr, -⟩ := exists_retraction (K := Kc) (A := Ac)
    (b := c) ⟨lt_of_lt_of_le (by norm_num) hc₀, hc₁⟩
  have hS : ∀ y : coneSlice τ future, y.1 ∈ {x ∈ C | x ∈ future} := fun y =>
    ⟨h.mem_of_future _ y.2.1 y.2.2, y.2.1⟩
  have hreal : ∀ y : coneSlice τ future, developedPoint B τ C q y.1 ∈ Kc.stdRealization :=
    fun y => (h.markWeight_spec (hS y).1).1.modelPoint_mem
  have hdev : ∀ y : coneSlice τ future, developedPoint B τ C q y.1 ∈ offCusps Kc Ac := fun y => by
    refine ⟨hreal y, ?_⟩
    show cuspWeight Ac _ < 1
    by_cases hex : ∃ v ∈ Ac, 0 < developedPoint B τ C q y.1 v
    · obtain ⟨v, hv, hpos⟩ := hex
      rw [cuspWeight_eq hKc (hreal y) hv hpos]
      exact h.developedPoint_lt_one (hS y).1 y.2.1 (hAc.1 hv)
    · push Not at hex
      exact (Finset.sum_nonpos hex).trans_lt one_pos
  have hrmem : ∀ y, (r y).1 ∈ Kc.stdRealization ∩ {y | ∀ a ∈ Ac, y a ≤ c} := fun y =>
    ⟨(r y).2.1, (cuspWeight_le_iff hKc hc0 (r y).2.1).1 (r y).2.2⟩
  let Rm : C(coneSlice τ future, truncatedModel (labels B '' C)) :=
    ⟨fun y => ⟨R (r ⟨_, hdev y⟩).1, hmodel.symm.subset (hRm (hrmem _))⟩,
      (hRc.comp_continuous (continuous_subtype_val.comp (r.continuous.comp
        ((h.continuousOn_developedPoint.comp_continuous continuous_subtype_val hS).subtype_mk _)))
        fun y => hrmem _).subtype_mk _⟩
  -- below the level the retraction does nothing
  have hRm' : ∀ y : coneSlice τ future, (∀ v ∈ Ac, developedPoint B τ C q y.1 v ≤ c) →
      (Rm y).1 = R (developedPoint B τ C q y.1) := fun y hy =>
    congrArg R (hr ⟨_, hdev y⟩ ⟨hreal y, (cuspWeight_le_iff hKc hc0 (hreal y)).2 hy⟩)
  obtain ⟨Ξ, hΞ, hΞid, hΞg⟩ := h.exists_regionLift hC Rm (fun g y => Subtype.ext <| by
    show R (r ⟨_, _⟩).1 = R (r ⟨_, _⟩).1
    congr 3
    exact Subtype.ext (h.developedPoint_act (hS y).1 g)) fun y hy => by
      have hy' := hmodel.subset (h.mapsTo_developedPoint hy)
      rw [hRm' y fun a ha => (hy'.2 a ha).trans hc₀]
      exact hRid hy'
  refine ⟨R, Ξ, hRc, fun x hx => hmodel.symm.subset (hRm hx), hRp, hΞg, fun y => ⟨(hΞ y).1,
    fun hy => (hΞ y).2.trans (hRm' y fun v hv => hy v (hAc.1 hv)), fun A hA hAi hlo hhi => ?_⟩⟩
  -- along the flow from the level one half the lift keeps the weight one half
  obtain ⟨hyC, hyf⟩ := hS y
  set b := starWeight B τ C q A y.1 with hb
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hlo
  have hmemγ : ∀ β : Icc (1 / 2 : ℝ) b, β.1 ∈ Ioo (0 : ℝ) 1 := fun β =>
    ⟨lt_of_lt_of_le (by norm_num) β.2.1, (β.2.2.trans hhi).trans_lt hc₁⟩
  have hγ : ∀ β : Icc (1 / 2 : ℝ) b, flowPoint B τ C q A β y.1 ∈ coneSlice τ future ∧
      starWeight B τ C q A (flowPoint B τ C q A β y.1) = β := fun β => by
    obtain ⟨h1, h2, h3⟩ := h.flowPoint_spec hAi hyC hyf hbpos (hmemγ β)
    exact ⟨⟨h2, h.time_eq _ h1⟩, h3⟩
  let γ : C(Icc (1 / 2 : ℝ) b, coneSlice τ future) :=
    ⟨fun β => ⟨_, (hγ β).1⟩, ((h.continuousOn_flowPoint hAi).comp_continuous
      (continuous_const.prodMk continuous_subtype_val)
      fun β => ⟨⟨⟨hyC, hyf⟩, hbpos⟩, hmemγ β⟩).subtype_mk _⟩
  set f : Icc (1 / 2 : ℝ) b → ℝ := fun β => starWeight B τ C q A (Ξ (γ β)).1 with hf
  have hfc : Continuous f := h.continuousOn_starWeight.comp_continuous
    (continuous_subtype_val.comp (Ξ.continuous.comp γ.continuous)) fun β => hS _
  have hpos : ∀ β, 0 < starWeight B τ C q A (γ β).1 := fun β =>
    lt_of_lt_of_eq (hmemγ β).1 (hγ β).2.symm
  have hfval : ∀ β, 0 < f β → f β = 1 / 2 := fun β hfpos => by
    obtain ⟨v, hv, hvb⟩ := h.developedPoint_singleton hAi (hS (γ β)).1 (hpos β)
    have hvβ : developedPoint B τ C q (γ β).1 v = β := hvb.trans (hγ β).2
    have hle : ∀ a ∈ Ac, developedPoint B τ C q (γ β).1 a ≤ c := by
      refine (cuspWeight_le_iff hKc hc0 (hreal _)).1 ?_
      rw [cuspWeight_eq hKc (hreal _) (hAc.2 hv) (lt_of_lt_of_eq (hmemγ β).1 hvβ.symm), hvβ]
      exact β.2.2.trans hhi
    have hR2 : developedPoint B τ C q (Ξ (γ β)).1 v = 1 / 2 := by
      rw [(hΞ (γ β)).2, hRm' _ hle]
      exact hRb _ ⟨hreal _, hle⟩ v (hAc.2 hv) (hvβ.symm ▸ β.2.1)
    exact (h.developedPoint_eq_starWeight (hS (Ξ (γ β))).1 hAi hfpos hv
      (by rw [hR2]; norm_num)).symm.trans hR2
  have hstart : f ⟨1 / 2, le_rfl, hlo⟩ = 1 / 2 := by
    set β : Icc (1 / 2 : ℝ) b := ⟨1 / 2, le_rfl, hlo⟩
    have hmem : (γ β).1 ∈ truncatedRegion B τ C q := by
      refine (h.mem_truncatedRegion_iff (hS (γ β)).1).2 fun A' hA' hAi' => ?_
      by_contra hlt
      have heq := h.eq_of_starWeight_pos (hS (γ β)).1 hA hAi hAi' (hpos β)
        ((by norm_num : (0 : ℝ) < 1 / 2).trans (not_le.1 hlt))
      exact hlt (heq ▸ (hγ β).2.le)
    show starWeight B τ C q A (Ξ (γ β)).1 = 1 / 2
    rw [hΞid _ hmem]
    exact (hγ β).2
  have hend : γ ⟨b, hlo, le_rfl⟩ = y := Subtype.ext (h.flowPoint_starWeight hyC hbpos)
  have hrange : range f ⊆ {0, 1 / 2} := by
    rintro _ ⟨β, rfl⟩
    rcases (starWeight_nonneg (B := B) (τ := τ) (C := C) (q := q) A (Ξ (γ β)).1).eq_or_lt
      with h0 | h0
    · exact .inl h0.symm
    · exact .inr (hfval β h0)
  have : PreconnectedSpace (Icc (1 / 2 : ℝ) b) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  rcases hrange ⟨⟨b, hlo, le_rfl⟩, rfl⟩ with h0 | h0
  · exfalso
    obtain ⟨β, hβ⟩ := (isPreconnected_range hfc).Icc_subset
      ⟨_, h0⟩ ⟨_, hstart⟩ (show (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by norm_num)
    rcases hrange ⟨β, rfl⟩ with h1 | h1
    · rw [hβ] at h1; norm_num at h1
    · rw [hβ, mem_singleton_iff] at h1; norm_num at h1
  · rw [mem_singleton_iff, hf] at h0
    simpa [hend] using h0

/-- **The straight map to the truncated model**: the clamped carrier, with lifts on the faces that
move with the group and put the levels at the cusps at the weight one half. -/
theorem exists_truncatedCarrier (hC : C.Nonempty) [Fintype (ChainOrbit (labels B '' C))] {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n))
    (z : Finset (Fin n) → Fin n → V)
    (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1)
    (hglue : ∀ s ∈ K.faces, ∀ u ⊆ s, u.Nonempty → ∃ g, ∀ i ∈ u, z s i = ρ g (z u i))
    (hfut : ∀ s ∈ K.faces, ∀ i ∈ s, i ∉ A → z s i ∈ future)
    (hcusp : ∀ s ∈ K.faces, ∀ i ∈ s, i ∈ A →
      0 < τ (z s i) ∧ (τ (z s i))⁻¹ • z s i ∈ C ∧ z s i ∉ future)
    {N : ℕ} (F : Finset (Fin n) → Finset G) (hN : ∀ s ∈ K.faces, (F s).card ≤ N)
    (hF : ∀ s ∈ K.faces, ∀ x ∈ closedFace s,
      (∀ a ∈ A, x a ≠ 1) → labels B (∑ i, x i • z s i) ⊆ F s) :
    ∃ (c : ℝ) (Φ : (Fin n → ℝ) → ChainOrbit (labels B '' C) → ℝ)
      (ψ : Finset (Fin n) → (Fin n → ℝ) → V),
      c ∈ Ioo (0 : ℝ) 1 ∧ ContinuousOn Φ (truncation K A c) ∧
      MapsTo Φ (truncation K A c) (truncatedModel (labels B '' C)) ∧
      HasPiecesOn (iteratedExp 10 (n + N + Fintype.card (ChainOrbit (labels B '' C)) + 8)) Φ
        (truncation K A c) ∧
      (∀ s ∈ K.faces, ContinuousOn (ψ s) (closedFace s ∩ truncation K A c) ∧
        ∀ x ∈ closedFace s ∩ truncation K A c,
          ψ s x ∈ truncatedRegion B τ C q ∧ developedPoint B τ C q (ψ s x) = Φ x ∧
          ∀ a ∈ A, x a = c → starWeight B τ C q (labels B (z s a)) (ψ s x) = 1 / 2) ∧
      ∀ s ∈ K.faces, ∀ u ⊆ s, u.Nonempty → ∀ g, (∀ i ∈ u, z s i = ρ g (z u i)) →
        ∀ x ∈ closedFace u ∩ truncation K A c, ψ s x = actOnSlice ρ τ g (ψ u x) := by
  obtain ⟨φ, ψ, hφc, hφm, hφp, hψ, hψg⟩ :=
    h.exists_straightCarrier hC K A z hA hglue hfut hcusp F hN hF
  have hlev : ∀ (s : Finset (Fin n)) (a : Fin n), ∃ c < (1 : ℝ), s ∈ K.faces → a ∈ s → a ∈ A →
      labels B (z s a) ∈ labels B '' C ∧ (labels B (z s a)).Infinite ∧
      ∀ x ∈ closedFace s, c ≤ x a → x a ≠ 1 →
        1 / 2 < starWeight B τ C q (labels B (z s a)) (ψ s x) := fun s a => by
    by_cases hs : s ∈ K.faces ∧ a ∈ s ∧ a ∈ A
    · obtain ⟨hL, hi, c, hc, hcx⟩ := h.exists_cusp_level hC (hA s hs.1) (hfut s hs.1)
        (hcusp s hs.1) (hF s hs.1) (hψ s hs.1).1 (hψ s hs.1).2 hs.2.1 hs.2.2
      exact ⟨c, hc, fun _ _ _ => ⟨hL, hi, hcx⟩⟩
    · exact ⟨0, one_pos, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hs⟩
  choose cs hcs1 hcs using hlev
  set T : Finset ℝ :=
    insert (1 / 2) (Finset.univ.image fun p : Finset (Fin n) × Fin n => cs p.1 p.2)
  set c := T.max' (Finset.insert_nonempty _ _)
  have hc : c ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (Finset.le_max' _ _ (Finset.mem_insert_self _ _)), (Finset.max'_lt_iff _ _).2 fun d hd => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · norm_num
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hd
      exact hcs1 _ _
  have hcle : ∀ s a, cs s a ≤ c := fun s a => Finset.le_max' T _
    (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(s, a), Finset.mem_univ _, rfl⟩))
  -- on the truncation the carrier is in the cone
  have hslice : ∀ {s}, s ∈ K.faces → ∀ x ∈ closedFace s ∩ truncation K A c,
      ψ s x ∈ coneSlice τ future ∧ φ x = developedPoint B τ C q (ψ s x) := fun hs x hx =>
    ⟨⟨((hψ _ hs).2 x hx.1).2.2.2.1 fun a ha => ((hx.2.2 a ha).trans_lt hc.2).ne,
      h.time_eq _ ((hψ _ hs).2 x hx.1).1⟩, ((hψ _ hs).2 x hx.1).2.1⟩
  -- a level below one that holds the image
  have hK : IsCompact (truncation K A c) := K.isCompact_realization.inter_right <| by
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply a) continuous_const
  obtain ⟨c', hc'1, hc'2, hc'3⟩ : ∃ c', 1 / 2 ≤ c' ∧ c' < 1 ∧
      ∀ x ∈ truncation K A c, ∀ v, IsCuspVertex v → φ x v ≤ c' := by
    rcases (truncation K A c).eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 2, le_rfl, by norm_num, fun x hx => by simp [he] at hx⟩
    choose xv hxv hmax using fun v => hK.exists_isMaxOn hne (f := fun x => φ x v)
      ((continuous_apply v).comp_continuousOn (hφc.mono inter_subset_left))
    set T' : Finset ℝ := insert (1 / 2)
      ((Finset.univ.filter IsCuspVertex).image fun v => φ (xv v) v)
    refine ⟨T'.max' (Finset.insert_nonempty _ _), Finset.le_max' _ _ (Finset.mem_insert_self _ _),
      (Finset.max'_lt_iff _ _).2 fun d hd => ?_, fun x hx v hv => (hmax v hx).trans
        (Finset.le_max' T' _ (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩)))⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · norm_num
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hxv v).1
    obtain ⟨hsl, he⟩ := hslice hs _ ⟨hxs, hxv v⟩
    rw [he]
    exact h.developedPoint_lt_one ((hψ s hs).2 _ hxs).1 hsl.1 (Finset.mem_filter.1 hv).2
  obtain ⟨R, Ξ, hRc, hRm, hRp, hΞg, hΞ⟩ := h.exists_clampLift hC hc'1 hc'2
  have hφR : MapsTo φ (truncation K A c) ((chainComplex (labels B '' C)).stdRealization ∩
      {y | ∀ v, IsCuspVertex v → y v ≤ c'}) := fun x hx => ⟨hφm hx.1, hc'3 x hx⟩
  let Ψ : Finset (Fin n) → (Fin n → ℝ) → V := fun s x =>
    if hx : ψ s x ∈ coneSlice τ future then (Ξ ⟨_, hx⟩).1 else ψ s x
  have hΨ : ∀ {s}, (hs : s ∈ K.faces) → ∀ x, (hx : x ∈ closedFace s ∩ truncation K A c) →
      Ψ s x = (Ξ ⟨_, (hslice hs x hx).1⟩).1 := fun hs x hx => dif_pos _
  refine ⟨c, R ∘ φ, Ψ, hc, hRc.comp (hφc.mono inter_subset_left) hφR, hRm.comp hφR, ?_,
    fun s hs => ⟨?_, fun x hx => ?_⟩, fun s hs u hus hne g hg x hx => ?_⟩
  · refine ((hRp.comp (hφp.mono_set inter_subset_left) hφR).mono ?_)
    set m := Fintype.card (ChainOrbit (labels B '' C))
    set y := n + N + m + 8
    refine iteratedExp_mul_le (k := 8) (by omega) (le_trans ?_ (iteratedExp_le_iteratedExp
      (show 3 ≤ 8 by norm_num) le_rfl)) le_rfl
    calc 100 * (m + 1) ^ 4 ≤ 2 ^ 7 * (2 ^ y) ^ 4 := Nat.mul_le_mul (by norm_num)
          (Nat.pow_le_pow_left ((by omega : m + 1 ≤ y).trans Nat.lt_two_pow_self.le) 4)
      _ = 2 ^ (7 + y * 4) := by rw [← pow_mul, ← pow_add]
      _ ≤ iteratedExp 3 y := by
          rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]
          refine Nat.pow_le_pow_right two_pos ?_
          have h1 := (Nat.lt_two_pow_self : y < 2 ^ y)
          have h2 : 2 ^ (y + 4) ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right two_pos (by
            have : 2 ^ y = 2 ^ (y - 3) * 8 := by
              conv_lhs => rw [show y = y - 3 + 3 by omega, pow_add]
              norm_num
            have := (Nat.lt_two_pow_self : y - 3 < 2 ^ (y - 3))
            omega)
          rw [pow_add] at h2
          omega
  · exact (continuousOn_iff_continuous_domRestrict.2 <| (continuous_subtype_val.comp
      (Ξ.continuous.comp (((hψ s hs).1.mono inter_subset_left).domRestrict.subtype_mk
        fun x => (hslice hs x.1 x.2).1))).congr fun x => (hΨ hs x.1 x.2).symm)
  · obtain ⟨hmem, hdev, hweight⟩ := hΞ ⟨_, (hslice hs x hx).1⟩
    obtain ⟨hsl, hφx⟩ := hslice hs x hx
    rw [hΨ hs x hx]
    refine ⟨hmem, (hdev fun v hv => hφx ▸ hc'3 x hx.2 v hv).trans (congrArg R hφx.symm),
      fun a ha hxa => ?_⟩
    have has : a ∈ s := mem_of_mem_closedFace_of_ne_zero hx.1 (hxa.trans_ne hc.1.ne')
    obtain ⟨hL, hi, hlev⟩ := hcs s a hs has ha
    have hy := hlev x hx.1 (hxa ▸ hcle s a) (hxa.trans_ne hc.2.ne)
    refine hweight _ hL hi hy.le ?_
    obtain ⟨v, hv, hvb⟩ := h.developedPoint_singleton hi ((hψ s hs).2 x hx.1).1
      (lt_trans (by norm_num) hy)
    exact (hvb.symm.trans (congrFun hφx v).symm).trans_le (hc'3 x hx.2 v hv)
  · obtain ⟨hxu, hxt⟩ := hx
    have hu := (K.isRelLowerSet_faces hs).2 hus hne
    rw [hΨ hs x ⟨closedFace_mono hus hxu, hxt⟩, hΨ hu x ⟨hxu, hxt⟩,
      show (⟨_, (hslice hs x ⟨closedFace_mono hus hxu, hxt⟩).1⟩ : coneSlice τ future) =
        h.labelSpace.sliceAct g ⟨_, (hslice hu x ⟨hxu, hxt⟩).1⟩ from
        Subtype.ext (hψg s hs u hus hne g hg x hxu), hΞg]
    rfl

end IsDeveloped

end LowDimensionalTopology.Tower
