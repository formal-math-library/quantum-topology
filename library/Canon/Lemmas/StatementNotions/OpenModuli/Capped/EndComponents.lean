/-
Surfaces with ends whose components are simply connected.
-/
import Canon.Lemmas.Manifold.GlueOpenPartition
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.PartEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Polar
import Canon.Lemmas.StatementNotions.OpenModuli.MarkedEnds

/-!
# Surfaces whose components are simply connected

The ends of an open and closed part of a surface are ends of the part. So surfaces whose components
are simply connected are classified by the order of the ends along the boundary and the number of
components without ends.

## Main results

* `StatementNotions.OpenModuli.IsEnds.exists_succ`: the end that follows an end along the boundary.
* `StatementNotions.OpenModuli.IsEnds.exists_diffeomorph_of_components`: the classification.
-/

open Set Filter Function Topology TopologicalSpace Manifold OpenClosedTFT
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- A half-annulus is connected. -/
theorem isPreconnected_norm_mem (R : ℝ) :
    IsPreconnected {z : EuclideanHalfSpace 2 | 1 < ‖z.1‖ ∧ ‖z.1‖ < R} := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h : IsPreconnected (Icc (0 : ℝ) 1 ×ˢ Ioo 1 R) := isPreconnected_Icc.prod isPreconnected_Ioo
  convert h.image HalfPlanePolar.point HalfPlanePolar.contDiff_point.continuous.continuousOn using 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨HalfPlanePolar.polar_fst_mem z.2, hz⟩, HalfPlanePolar.point_polar _⟩
  · rintro ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩
    have h0 : 0 < r := one_pos.trans hr.1
    have h1 : ‖HalfPlanePolar.point (s, r)‖ = r :=
      congrArg Prod.snd (HalfPlanePolar.polar_point hs h0)
    refine ⟨⟨HalfPlanePolar.point (s, r), ?_⟩, ?_, rfl⟩
    · exact mul_nonneg h0.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hs.1) (mul_le_of_le_one_right Real.pi_pos.le hs.2))
    · show 1 < ‖HalfPlanePolar.point (s, r)‖ ∧ ‖HalfPlanePolar.point (s, r)‖ < R
      rwa [h1]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The parts of the boundary of an open and closed part. -/
theorem mem_connectedComponentIn_boundary_iff {V : Opens S} (hV : IsClosed (V : Set S)) {x y : V}
    (hx : x.1 ∈ (𝓡∂ 2).boundary S) : y ∈ connectedComponentIn ((𝓡∂ 2).boundary V) x ↔
      y.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x.1 := by
  have hb : (𝓡∂ 2).boundary V = Subtype.val ⁻¹' (𝓡∂ 2).boundary S :=
    ModelWithCorners.boundary_open
  constructor
  · intro h
    refine (isPreconnected_connectedComponentIn.image Subtype.val
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn (hb ▸ hx))) ?_ (mem_image_of_mem _ h)
    rintro _ ⟨z, hz, rfl⟩
    exact hb.le (connectedComponentIn_subset _ _ hz)
  · intro h
    have h1 : connectedComponentIn ((𝓡∂ 2).boundary S) x.1 ⊆ V :=
      isPreconnected_connectedComponentIn.subset_isClopen ⟨hV, V.isOpen⟩
        ⟨x.1, mem_connectedComponentIn hx, x.2⟩
    refine IsPreconnected.subset_connectedComponentIn
      (s := Subtype.val ⁻¹' connectedComponentIn ((𝓡∂ 2).boundary S) x.1)
      (IsInducing.subtypeVal.isPreconnected_image.1 ?_) (mem_connectedComponentIn hx) ?_ h
    · rw [image_preimage_eq_inter_range, Subtype.range_coe]
      exact (inter_eq_left.2 h1).symm ▸ isPreconnected_connectedComponentIn
    · exact fun z hz => hb.ge (connectedComponentIn_subset ((𝓡∂ 2).boundary S) x.1 hz)

/-- The boundary of a simply connected compact surface is connected. -/
theorem mem_connectedComponentIn_boundary [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    [hS : SimplyConnectedSpace S] [hS' : CompactSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    {x y : S} (hx : x ∈ (𝓡∂ 2).boundary S) (hy : y ∈ (𝓡∂ 2).boundary S) :
    y ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x := by
  have := finite_connectedComponents_boundary (S := S)
  have := Finite.card_le_one_iff_subsingleton.1
    (card_boundary_of_simplyConnectedSpace o ⟨_, hx⟩).1.le
  exact (mem_connectedComponentIn_iff (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)).2 (Subsingleton.elim _ _)

namespace IsEnds

variable [IsManifold (𝓡∂ 2) ∞ S] {ι : Type} {R c : ℝ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {e : ι → EuclideanHalfSpace 2 → S}

/-- An end lies on one side of an open and closed part. -/
theorem mem_of_mem (h : IsEnds R o e) {V : Set S} (hV : IsClopen V) (i : ι)
    {z w : EuclideanHalfSpace 2} (hz : 1 < ‖z.1‖) (hz' : ‖z.1‖ < R) (hw : 1 < ‖w.1‖)
    (hw' : ‖w.1‖ < R) (hV' : e i z ∈ V) : e i w ∈ V :=
  ((isPreconnected_norm_mem R).image (e i) fun y hy => (h.isLocalDiffeomorphAt i y hy.1
    hy.2).contMDiffAt.continuousAt.continuousWithinAt).subset_isClopen hV
      ⟨_, ⟨z, ⟨hz, hz'⟩, rfl⟩, hV'⟩ ⟨w, ⟨hw, hw'⟩, rfl⟩

/-- The ends that lie in an open and closed part are its ends. -/
theorem exists_restrict (h : IsEnds R o e) {V : Opens S} (hV : IsClosed (V : Set S)) {P : ι → Prop}
    {w : EuclideanHalfSpace 2} (hw : 1 < ‖w.1‖) (hw' : ‖w.1‖ < R) (hP : ∀ i, P i ↔ e i w ∈ V) :
    ∃ f : {i // P i} → EuclideanHalfSpace 2 → V, IsEnds R (o.restrictOpens V) f ∧
      ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < R → (f i z : S) = e i z := by
  classical
  have hm : ∀ i : {i // P i}, ∀ z, 1 < ‖z.1‖ → ‖z.1‖ < R → e i z ∈ V := fun i z hz hz' =>
    h.mem_of_mem ⟨hV, V.isOpen⟩ i hw hw' hz hz' ((hP i).1 i.2)
  let f : {i // P i} → EuclideanHalfSpace 2 → V := fun i z =>
    if hz : e i z ∈ V then ⟨e i z, hz⟩ else ⟨e i w, (hP i).1 i.2⟩
  have hf : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < R → (f i z : S) = e i z := fun i z hz hz' => by
    simp only [f, dif_pos (hm i z hz hz')]
  refine ⟨f, h.restrict (hw.trans hw') hV Subtype.val_injective hf fun i hi z hz hz' hi' => hi
    ⟨⟨i, (hP i).2 (h.mem_of_mem ⟨hV, V.isOpen⟩ i hz hz' hw hw' hi')⟩, rfl⟩, hf⟩

variable [T2Space S] [Finite ι]

/-- The end that follows an end along the boundary. -/
theorem exists_succ (h : IsEnds R o e) (hc : 1 < c) (hR : c < R) : ∃ τ : Equiv.Perm ι,
    (∀ i k, τ i = k ↔ e k (edgePoint c) ∈
      connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c)))) ∧
    (SimplyConnectedSpace S → ∀ i k, τ.SameCycle i k) := by
  obtain ⟨M, j, hj, hji, -, hr, hje⟩ := h.exists_cappedSurface hc hR
  have h1 : ‖(edgePoint c).1‖ = c := by rw [norm_edgePoint, abs_of_pos (one_pos.trans hc)]
  have h2 : ‖(edgePoint (-c)).1‖ = c := by
    rw [norm_edgePoint, abs_neg, abs_of_pos (one_pos.trans hc)]
  refine ⟨M.arcs.succ, fun i k => M.succ_eq_iff hj hji hr hc.le (hje i _ (hc.trans_eq h2.symm)
    h2.le) (hje k _ (hc.trans_eq h1.symm) h1.le), fun hS i k => ?_⟩
  have : SimplyConnectedSpace M.carrier := CappedSurface.simplyConnectedSpace hj hji hr
  have h3 := M.card_sameCycle_add_card_window
  rw [(card_boundary_of_simplyConnectedSpace M.orientation
    ⟨_, (M.edge_mem_free (i := i) (u := 1) (by simp)).1⟩).1] at h3
  have := Finite.card_le_one_iff_subsingleton.1 (Nat.le.intro h3)
  exact Quotient.exact (s := Equiv.Perm.SameCycle.setoid _) (Subsingleton.elim ⟦i⟧ ⟦k⟧)

/-- The ends of a simply connected component follow each other. -/
theorem sameCycle_of_mem (h : IsEnds R o e) (hc : 1 < c) (hR : c < R) {τ : Equiv.Perm ι}
    (hτ : ∀ i k, τ i = k ↔ e k (edgePoint c) ∈
      connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c)))) {i k : ι}
    (hS : SimplyConnectedSpace (connectedComponent (e i (edgePoint c))))
    (hk : e k (edgePoint c) ∈ connectedComponent (e i (edgePoint c))) : τ.SameCycle i k := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let V : Opens S := ⟨connectedComponent (e i (edgePoint c)), isOpen_connectedComponent⟩
  have h1 : ‖(edgePoint c).1‖ = c := by rw [norm_edgePoint, abs_of_pos (one_pos.trans hc)]
  obtain ⟨f, hf, hfe⟩ := h.exists_restrict (V := V) isClosed_connectedComponent
    (hc.trans_eq h1.symm) (h1.trans_lt hR) fun _ => Iff.rfl
  obtain ⟨τ', hτ', hV⟩ := hf.exists_succ hc hR
  have h2 : ‖(edgePoint (-c)).1‖ = c := by
    rw [norm_edgePoint, abs_neg, abs_of_pos (one_pos.trans hc)]
  have h3 : ∀ j, (τ' j).1 = τ j.1 := fun j => by
    have h4 := (hτ' j _).1 rfl
    have h5 := hfe j (edgePoint (-c)) (hc.trans_eq h2.symm) (h2.trans_lt hR)
    rw [mem_connectedComponentIn_boundary_iff isClosed_connectedComponent (h5 ▸
      h.edge_mem_boundary _ (by rwa [← norm_edgePoint, h2]) (by rwa [← norm_edgePoint, h2])), h5,
      hfe _ _ (hc.trans_eq h1.symm) (h1.trans_lt hR)] at h4
    exact ((hτ _ _).2 h4).symm
  obtain ⟨n, hn⟩ := (hV hS ⟨i, mem_connectedComponent⟩ ⟨k, hk⟩).exists_nat_pow_eq
  have h4 : ∀ (n : ℕ) j, ((τ' ^ n) j).1 = (τ ^ n) j.1 := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun j => by rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, h3, ih]; rfl
  exact ⟨n, by rw [zpow_natCast, ← h4 n ⟨i, mem_connectedComponent⟩, hn]⟩

/-- The ends in a component are those of a cycle. -/
theorem mem_connectedComponent_iff (h : IsEnds R o e) (hc : 1 < c) (hR : c < R)
    {τ : Equiv.Perm ι} (hτ : ∀ i k, τ i = k ↔ e k (edgePoint c) ∈
      connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c))))
    (hS : ∀ x : S, SimplyConnectedSpace (connectedComponent x)) {i k : ι} :
    e k (edgePoint c) ∈ connectedComponent (e i (edgePoint c)) ↔ τ.SameCycle i k := by
  refine ⟨h.sameCycle_of_mem hc hR hτ (hS _), fun hik => ?_⟩
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have h1 : ‖(edgePoint c).1‖ = c := by rw [norm_edgePoint, abs_of_pos (one_pos.trans hc)]
  have h2 : ‖(edgePoint (-c)).1‖ = c := by
    rw [norm_edgePoint, abs_neg, abs_of_pos (one_pos.trans hc)]
  have h3 : ∀ j, connectedComponent (e (τ j) (edgePoint c)) =
      connectedComponent (e j (edgePoint c)) := fun j => by
    have h4 := (hτ j _).1 rfl
    rw [← connectedComponent_eq (isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h4⟩)) h4)]
    exact (connectedComponent_eq (h.mem_of_mem isClopen_connectedComponent j (hc.trans_eq h1.symm)
      (h1.trans_lt hR) (hc.trans_eq h2.symm) (h2.trans_lt hR) mem_connectedComponent)).symm
  obtain ⟨n, rfl⟩ := hik.exists_nat_pow_eq
  have h4 : ∀ n : ℕ, connectedComponent (e ((τ ^ n) i) (edgePoint c)) =
      connectedComponent (e i (edgePoint c)) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h3, ih]
  exact h4 n ▸ mem_connectedComponent

/-- A point of a component with ends lies in the component of exactly one cycle of ends. -/
theorem existsUnique_mem_connectedComponent (h : IsEnds R o e) (hc : 1 < c) (hR : c < R)
    {τ : Equiv.Perm ι} (hτ : ∀ i k, τ i = k ↔ e k (edgePoint c) ∈
      connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c))))
    (hS : ∀ x : S, SimplyConnectedSpace (connectedComponent x)) {x : S}
    (hx : ∃ i, e i (edgePoint c) ∈ connectedComponent x) :
    ∃! a : Quotient (Equiv.Perm.SameCycle.setoid τ),
      x ∈ connectedComponent (e a.out (edgePoint c)) := by
  obtain ⟨i, hi⟩ := hx
  have h1 : ∀ a : Quotient (Equiv.Perm.SameCycle.setoid τ),
      x ∈ connectedComponent (e a.out (edgePoint c)) ↔ ⟦i⟧ = a := fun a => by
    conv_rhs => rw [← Quotient.out_eq a, eq_comm, Quotient.eq]
    refine Iff.trans ?_ (h.mem_connectedComponent_iff hc hR hτ hS)
    exact ⟨fun hx => (connectedComponent_eq hx).ge hi, fun hx =>
      ((connectedComponent_eq hi).trans (connectedComponent_eq hx).symm).le mem_connectedComponent⟩
  exact ⟨⟦i⟧, (h1 _).2 rfl, fun a ha => ((h1 a).1 ha).symm⟩

omit [Finite ι] [T2Space S] in
/-- An open and closed part without ends is compact. -/
theorem compactSpace (h : IsEnds R o e) (hR : 1 < R) {V : Opens S} (hV : IsClosed (V : Set S))
    (he : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < R → e i z ∉ V) : CompactSpace V := by
  obtain ⟨r, hr, hr'⟩ := exists_between hR
  have h1 := (h.restrict hR (V := V) hV (κ := Empty) (s := Empty.elim) (f := fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) fun i _ => he i).isCompact r hr hr'
  rw [iUnion_of_empty, compl_empty] at h1
  exact ⟨h1⟩

omit [Finite ι] in
/-- The boundary of a simply connected component without ends is connected. -/
theorem mem_connectedComponentIn_of_component (h : IsEnds R o e) (hR : 1 < R) {x y : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) (hy : y ∈ (𝓡∂ 2).boundary S)
    (hS : SimplyConnectedSpace (connectedComponent x))
    (he : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < R → e i z ∉ connectedComponent x)
    (hxy : y ∈ connectedComponent x) : y ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let V : Opens S := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hb : (𝓡∂ 2).boundary V = Subtype.val ⁻¹' (𝓡∂ 2).boundary S :=
    ModelWithCorners.boundary_open
  exact (mem_connectedComponentIn_boundary_iff (V := V) (x := ⟨x, mem_connectedComponent⟩)
    (y := ⟨y, hxy⟩) isClosed_connectedComponent hx).1
      (mem_connectedComponentIn_boundary (S := V) (hS := hS)
        (hS' := h.compactSpace (V := V) hR isClosed_connectedComponent he) (o.restrictOpens V)
        (hb.ge hx) (hb.ge hy))

/-- Every part of the boundary of a simply connected component with ends begins at an end. -/
theorem exists_mem_connectedComponentIn_of_components (h : IsEnds R o e) (hc : 1 < c) (hR : c < R)
    {x : S} (hS : SimplyConnectedSpace (connectedComponent x))
    (hx' : ∃ i, e i (edgePoint c) ∈ connectedComponent x) (hx : x ∈ (𝓡∂ 2).boundary S) :
    ∃ i, x ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c))) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have h1 : ‖(edgePoint c).1‖ = c := by rw [norm_edgePoint, abs_of_pos (one_pos.trans hc)]
  have h2 : ‖(edgePoint (-c)).1‖ = c := by
    rw [norm_edgePoint, abs_neg, abs_of_pos (one_pos.trans hc)]
  let V : Opens S := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : SimplyConnectedSpace V := hS
  obtain ⟨f, hf, hfe⟩ := h.exists_restrict (V := V) isClosed_connectedComponent
    (hc.trans_eq h1.symm) (h1.trans_lt hR) fun _ => Iff.rfl
  have : Nonempty {i // e i (edgePoint c) ∈ V} := nonempty_subtype.2 hx'
  obtain ⟨i, hi⟩ := hf.exists_mem_connectedComponentIn hc hR
    (x := ⟨x, mem_connectedComponent⟩) (ModelWithCorners.boundary_open.ge hx)
  have h3 := hfe i (edgePoint (-c)) (hc.trans_eq h2.symm) (h2.trans_lt hR)
  have h4 := h.edge_mem_boundary i.1 (u := -c) (by rwa [← norm_edgePoint, h2])
    (by rwa [← norm_edgePoint, h2])
  rw [mem_connectedComponentIn_boundary_iff isClosed_connectedComponent (h3 ▸ h4), h3] at hi
  exact ⟨i, hi⟩

variable {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] [T2Space S'] {R' : ℝ} {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {e' : ι → EuclideanHalfSpace 2 → S'}

/-- **Surfaces with simply connected components** `V j` and `V' j`, whose components have a
boundary, are diffeomorphic rel their ends if corresponding components have the same ends, in the
same order along the boundary. -/
theorem exists_diffeomorph_of_components (h : IsEnds R o e) (h' : IsEnds R' o' e') (hc : 1 < c)
    (hR : c < R) (hR' : c < R') (hσ : ∀ i k, e k (edgePoint c) ∈
      connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c))) →
        e' k (edgePoint c) ∈ connectedComponentIn ((𝓡∂ 2).boundary S') (e' i (edgePoint (-c))))
    {κ : Type*} {V : κ → Opens S} {V' : κ → Opens S'} (hV : ∀ x, ∃! j, x ∈ V j)
    (hV' : ∀ x, ∃! j, x ∈ V' j)
    (hS : ∀ j, SimplyConnectedSpace (V j) ∧ ((𝓡∂ 2).boundary (V j)).Nonempty)
    (hS' : ∀ j, SimplyConnectedSpace (V' j) ∧ ((𝓡∂ 2).boundary (V' j)).Nonempty)
    (hVV' : ∀ i j, e i (edgePoint c) ∈ V j ↔ e' i (edgePoint c) ∈ V' j) :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', o.Preserves o' Φ ∧ (∀ j, ∀ x ∈ V j, Φ x ∈ V' j) ∧
      ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ c → Φ (e i z) = e' i z := by
  have h1 : ‖(edgePoint c).1‖ = c := by rw [norm_edgePoint, abs_of_pos (one_pos.trans hc)]
  have h2 : ‖(edgePoint (-c)).1‖ = c := by
    rw [norm_edgePoint, abs_neg, abs_of_pos (one_pos.trans hc)]
  have hcl : ∀ {T : Type} [TopologicalSpace T] {W : κ → Opens T}, (∀ x, ∃! j, x ∈ W j) →
      ∀ j, IsClosed (W j : Set T) := fun {T} _ W hW j => by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
    obtain ⟨k, hk, -⟩ := hW x
    exact Filter.mem_of_superset ((W k).isOpen.mem_nhds hk) fun y hy hyj =>
      hx ((hW y).unique hy hyj ▸ hk)
  have hφ : ∀ j, ∃ φ : V j ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ V' j,
      (o.restrictOpens (V j)).Preserves (o'.restrictOpens (V' j)) φ ∧
      ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ c → ∀ hi : e i z ∈ V j, (φ ⟨e i z, hi⟩ : S') = e' i z := by
    intro j
    have hs := (hS j).1
    have hs' := (hS' j).1
    obtain ⟨f, hf, hfe⟩ := h.exists_restrict (hcl hV j) (hc.trans_eq h1.symm) (h1.trans_lt hR)
      fun _ => Iff.rfl
    obtain ⟨f', hf', hfe'⟩ := h'.exists_restrict (hcl hV' j) (hc.trans_eq h1.symm) (h1.trans_lt hR')
      fun i => hVV' i j
    have hc2 : 1 < |-c| := by rwa [← norm_edgePoint, h2]
    have h4 : ∀ {r}, c < r → |-c| < r := fun h => by rwa [← norm_edgePoint, h2]
    obtain ⟨φ, hφ, hφf⟩ := hf.exists_diffeomorph hf' (hS j).2 (hS' j).2 hc hR hR' fun i k hik => by
        have h5 := hfe i (edgePoint (-c)) (hc.trans_eq h2.symm) (h2.trans_lt hR)
        have h6 := hfe' i (edgePoint (-c)) (hc.trans_eq h2.symm) (h2.trans_lt hR')
        rw [mem_connectedComponentIn_boundary_iff (hcl hV j)
          (h5 ▸ h.edge_mem_boundary _ hc2 (h4 hR)), h5,
          hfe k _ (hc.trans_eq h1.symm) (h1.trans_lt hR)] at hik
        rw [mem_connectedComponentIn_boundary_iff (hcl hV' j)
          (h6 ▸ h'.edge_mem_boundary _ hc2 (h4 hR')), h6,
          hfe' k _ (hc.trans_eq h1.symm) (h1.trans_lt hR')]
        exact hσ _ _ hik
    refine ⟨φ, hφ, fun i z hz hz' hi => ?_⟩
    have h5 := h.mem_of_mem ⟨hcl hV j, (V j).isOpen⟩ i hz (hz'.trans_lt hR) (hc.trans_eq h1.symm)
      (h1.trans_lt hR) hi
    rw [← hfe' ⟨i, h5⟩ z hz (hz'.trans_lt hR'), ← hφf ⟨i, h5⟩ z hz hz']
    exact congrArg (fun x => (φ x : S')) (Subtype.ext (hfe ⟨i, h5⟩ z hz (hz'.trans_lt hR)).symm)
  choose φ hφ hφe using hφ
  obtain ⟨Φ, hΦ, hΦφ⟩ := Manifold.exists_diffeomorph_of_open_partition o o' V V' hV hV' φ hφ
  refine ⟨Φ, hΦ, fun j x hx => (hΦφ j ⟨x, hx⟩).symm ▸ (φ j _).2, fun i z hz hz' => ?_⟩
  obtain ⟨j, hj, -⟩ := hV (e i z)
  exact (hΦφ j ⟨e i z, hj⟩).trans (hφe j i z hz hz' hj)

end IsEnds

end StatementNotions.OpenModuli
