/-
Nodal data with a smooth curve nearly within are connected.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin

/-!
# Connectedness of nodal data

If a smooth stable curve is nearly within nodal data, the nodal curve is connected: a separation
of the nodal curve would separate the core, and with it every neck and every marked disc, and so
the smooth curve.

## Main results

* `StableMappingClass.Moduli.connectedSpace_glued_of_isNearlyWithin`
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- The normalisation of a stable curve without nodes is connected. -/
theorem connectedSpace_carrier_of_nodes_eq_zero (D : StableNodalCurve g n) (hD : D.nodes = 0) :
    ConnectedSpace D.carrier := by
  have := D.connected
  let r : D.carrier → D.carrier → Prop := fun x y => ∃ k, D.node k = (x, y)
  have hinj : Injective (Quot.mk r) := fun x y h => congrArg
    (Quot.lift id fun a b hab => (Fin.cast hD hab.choose).elim0) h
  have e : Quot r ≃ₜ D.carrier :=
    ((Equiv.ofBijective _ ⟨hinj, Quot.mk_surjective⟩).toHomeomorphOfIsInducing
      (IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_quot_mk hinj fun U hU => by
        rw [← isQuotientMap_quot_mk.isOpen_preimage, hinj.preimage_image]
        exact hU).isInducing).symm
  exact e.surjective.connectedSpace e.continuous

/-- The special point of a coordinate lies in its closed disc, which is connected. -/
theorem isPreconnected_symm_image_closedBall {X σ : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {p : σ → X} {z : σ → OpenPartialHomeomorph X ℂ}
    (hz : IsCoordinateSystem p z) (s : σ) :
    IsPreconnected ((z s).symm '' closedBall 0 1) ∧ p s ∈ (z s).symm '' closedBall 0 1 := by
  obtain ⟨-, hp, hp0, hsub⟩ := hz.1 s
  refine ⟨(convex_closedBall 0 1).isPreconnected.image _ ((z s).continuousOn_symm.mono hsub),
    0, mem_closedBall_self zero_le_one, ?_⟩
  rw [← hp0, (z s).left_inv hp]

/-- **Connectedness.**  If a stable curve without nodes is nearly within the data of a nodal
curve outside discs of a radius at most one, the nodal curve is connected. -/
theorem connectedSpace_glued_of_isNearlyWithin (C : NodalCurve n)
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim C.branch C.mark) z) {r ε : ℝ} (hr1 : r ≤ 1)
    {D : StableNodalCurve g n} (hD : D.nodes = 0) (h : IsNearlyWithin z r ε D) :
    ConnectedSpace C.Glued := by
  obtain ⟨h, U, neck, cap, -, hKU, hh, hinj, -, -, hneck, hcap, hdisj, hcover⟩ := h
  have := connectedSpace_carrier_of_nodes_eq_zero D hD
  have hKc : IsCompact (core z r) := by
    have hopen : IsOpen (⋃ s, (z s).symm '' ball 0 r) := isOpen_iUnion fun s =>
      (z s).isOpen_image_symm_of_subset_target isOpen_ball fun u hu =>
        (hz.1 s).2.2.2 (closedBall_subset_closedBall hr1 (ball_subset_closedBall hu))
    rw [show core z r = (⋃ s, (z s).symm '' ball 0 r)ᶜ by ext x; simp [core]]
    exact hopen.isClosed_compl.isCompact
  have hcont : ContinuousOn h (core z r) := hh.continuousOn.mono hKU
  have hneckc : ∀ k, IsCompact (neck k) := fun k => by
    obtain ⟨a, -, ha, -⟩ | ⟨-, -, P, Q, -, -, hPQ, ⟨a, -, ha, -⟩, ⟨b, -, hb, -⟩⟩ := (hneck k).1
    · exact ha ▸ isCompact_range a.continuous
    · exact hPQ ▸ ha ▸ hb ▸ (isCompact_range a.continuous).union (isCompact_range b.continuous)
  have hcapc : ∀ i, IsCompact (cap i) := fun i => by
    obtain ⟨a, -, ha, -⟩ := (hcap i).1
    exact ha ▸ isCompact_range a.continuous
  have rim_subset : ∀ {s}, rim (z s) r ⊆ core z r := by
    rintro s _ ⟨u, hu, rfl⟩ t ⟨v, hv, he⟩
    have hu1 : u ∈ closedBall (0 : ℂ) 1 :=
      closedBall_subset_closedBall hr1 (sphere_subset_closedBall hu)
    have hv1 : v ∈ closedBall (0 : ℂ) 1 :=
      closedBall_subset_closedBall hr1 (ball_subset_closedBall hv)
    obtain rfl : t = s := by_contra fun hne =>
      disjoint_left.1 (hz.2 hne) (mem_image_of_mem _ hv1) (he ▸ mem_image_of_mem _ hu1)
    rw [(z t).symm.injOn ((hz.1 t).2.2.2 hv1) ((hz.1 t).2.2.2 hu1) he] at hv
    exact absurd (mem_sphere_zero_iff_norm.1 hu) (mem_ball_zero_iff.1 hv).ne
  let p : (Fin C.nodes × Bool) ⊕ Fin n → C.carrier := Sum.elim C.branch C.mark
  -- the part of the curve over a clopen saturated set of the normalisation
  let part : Set C.carrier → Set D.carrier := fun S =>
    h '' (core z r ∩ S) ∪ (⋃ k ∈ {k | C.branch (k, false) ∈ S}, neck k) ∪
      ⋃ i ∈ {i | C.mark i ∈ S}, cap i
  have hrim : ∀ S : Set C.carrier, IsClopen S → ∀ s, ∀ x ∈ rim (z s) r, x ∈ S ↔ p s ∈ S := by
    intro S hS s x hx
    obtain ⟨hpre, hp⟩ := isPreconnected_symm_image_closedBall hz s
    have hxd : x ∈ (z s).symm '' closedBall 0 1 :=
      image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hr1)) hx
    exact ⟨fun h => hpre.subset_isClopen hS ⟨x, hxd, h⟩ hp,
      fun h => hpre.subset_isClopen hS ⟨_, hp, h⟩ hxd⟩
  have hclosed : ∀ S : Set C.carrier, IsClopen S → IsClosed (part S) := fun S hS =>
    (((hKc.inter_right hS.1).image_of_continuousOn (hcont.mono inter_subset_left)).isClosed.union
      ((toFinite _).isClosed_biUnion fun k _ => (hneckc k).isClosed)).union
      ((toFinite _).isClosed_biUnion fun i _ => (hcapc i).isClosed)
  have hsep : ∀ S : Set C.carrier, IsClopen S →
      (∀ k, C.branch (k, true) ∈ S ↔ C.branch (k, false) ∈ S) →
      part S ∩ part Sᶜ = ∅ := by
    intro S hS hsat
    -- a point of the core and of a neck or a cap lies on the corresponding side
    have hcn : ∀ k, ∀ x ∈ core z r, h x ∈ neck k → (x ∈ S ↔ C.branch (k, false) ∈ S) := by
      intro k x hx hxn
      obtain ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩ :=
        (hneck k).2.subset ⟨hxn, mem_image_of_mem h hx⟩
      · obtain rfl : y = x := hinj (hKU (rim_subset hy)) (hKU hx) hyx
        exact hrim S hS _ y hy
      · obtain rfl : y = x := hinj (hKU (rim_subset hy)) (hKU hx) hyx
        exact (hrim S hS _ y hy).trans (hsat k)
    have hcc : ∀ i, ∀ x ∈ core z r, h x ∈ cap i → (x ∈ S ↔ C.mark i ∈ S) := by
      intro i x hx hxn
      obtain ⟨y, hy, hyx⟩ := (hcap i).2.subset ⟨hxn, mem_image_of_mem h hx⟩
      obtain rfl : y = x := hinj (hKU (rim_subset hy)) (hKU hx) hyx
      exact hrim S hS _ y hy
    have hne : ∀ a b, a ≠ b → ∀ y ∈ Sum.elim neck cap a, y ∉ Sum.elim neck cap b :=
      fun a b hab y hy => disjoint_left.1 (hdisj hab) hy
    refine eq_empty_of_forall_notMem fun y ⟨hy, hy'⟩ => ?_
    simp only [part, mem_union, mem_iUnion, mem_image, mem_inter_iff, mem_compl_iff,
      mem_ofPred_eq, exists_prop] at hy hy'
    rcases hy with (⟨x, ⟨hx, hxS⟩, rfl⟩ | ⟨k, hk, hy⟩) | ⟨i, hi, hy⟩
    · rcases hy' with (⟨x', ⟨hx', hxS'⟩, he⟩ | ⟨k', hk', hy'⟩) | ⟨i', hi', hy'⟩
      · exact hxS' ((hinj (hKU hx') (hKU hx) he) ▸ hxS)
      · exact hk' ((hcn k' x hx hy').1 hxS)
      · exact hi' ((hcc i' x hx hy').1 hxS)
    · rcases hy' with (⟨x', ⟨hx', hxS'⟩, rfl⟩ | ⟨k', hk', hy'⟩) | ⟨i', hi', hy'⟩
      · exact hxS' ((hcn k x' hx' hy).2 hk)
      · exact hne (.inl k) (.inl k') (fun he => hk' (Sum.inl_injective he ▸ hk)) y hy hy'
      · exact hne (.inl k) (.inr i') (by simp) y hy hy'
    · rcases hy' with (⟨x', ⟨hx', hxS'⟩, rfl⟩ | ⟨k', hk', hy'⟩) | ⟨i', hi', hy'⟩
      · exact hxS' ((hcc i x' hx' hy).2 hi)
      · exact hne (.inr i) (.inl k') (by simp) y hy hy'
      · exact hne (.inr i) (.inr i') (fun he => hi' (Sum.inr_injective he ▸ hi)) y hy hy'
  have hall : ∀ S, part S ∪ part Sᶜ = univ := by
    intro S
    refine eq_univ_of_forall fun y => ?_
    rcases hcover.symm.subset (mem_univ y) with (⟨x, hx, rfl⟩ | hy) | hy
    · exact (em (x ∈ S)).imp (fun hxS => .inl (.inl ⟨x, ⟨hx, hxS⟩, rfl⟩))
        fun hxS => .inl (.inl ⟨x, ⟨hx, hxS⟩, rfl⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact (em (C.branch (k, false) ∈ S)).imp (fun h' => .inl (.inr (mem_biUnion (x := k) h' hk)))
        fun h' => .inl (.inr (mem_biUnion (x := k) h' hk))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact (em (C.mark i ∈ S)).imp (fun h' => .inr (mem_biUnion (x := i) h' hi))
        fun h' => .inr (mem_biUnion (x := i) h' hi)
  have hnonempty : ∀ S : Set C.carrier, IsClopen S →
      (∀ k, C.branch (k, true) ∈ S ↔ C.branch (k, false) ∈ S) → S.Nonempty →
      (part S).Nonempty := by
    intro S hS hsat ⟨x, hx⟩
    by_cases hxK : x ∈ core z r
    · exact ⟨h x, .inl (.inl ⟨x, ⟨hxK, hx⟩, rfl⟩)⟩
    simp only [core, mem_ofPred_eq, not_forall, not_not] at hxK
    obtain ⟨s, hs⟩ := hxK
    obtain ⟨hpre, hp⟩ := isPreconnected_symm_image_closedBall hz s
    have hxd : x ∈ (z s).symm '' closedBall 0 1 :=
      image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hr1)) hs
    have hps : p s ∈ S := hpre.subset_isClopen hS ⟨x, hxd, hx⟩ hp
    rcases s with ⟨k, b⟩ | i
    · have hk : C.branch (k, false) ∈ S := by cases b; exacts [hps, (hsat k).1 hps]
      obtain ⟨y, hy⟩ : (neck k).Nonempty := by
        obtain ⟨a, -, ha, -⟩ | ⟨-, -, P, Q, -, -, hPQ, ⟨a, -, ha, -⟩, -⟩ := (hneck k).1
        · exact ha ▸ range_nonempty a
        · exact hPQ ▸ (ha ▸ range_nonempty a).mono subset_union_left
      exact ⟨y, .inl (.inr (mem_biUnion (x := k) hk hy))⟩
    · obtain ⟨a, -, ha, -⟩ := (hcap i).1
      exact ⟨_, .inr (mem_biUnion (x := i) hps (ha ▸ mem_range_self
        (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1)))⟩
  have hne : Nonempty C.carrier := by
    obtain ⟨y⟩ := (inferInstance : Nonempty D.carrier)
    rcases hcover.symm.subset (mem_univ y) with (⟨x, -, -⟩ | hy) | hy
    exacts [⟨x⟩, ⟨C.branch ((mem_iUnion.1 hy).choose, false)⟩, ⟨C.mark (mem_iUnion.1 hy).choose⟩]
  have : Nonempty C.Glued := hne.map (Quot.mk _)
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun A hA => ?_
           toNonempty := ‹_› }
  set S := Quot.mk (fun x y : C.carrier => ∃ k, C.node k = (x, y)) ⁻¹' A
  have hS : IsClopen S := hA.preimage continuous_quot_mk
  have hsat : ∀ k, C.branch (k, true) ∈ S ↔ C.branch (k, false) ∈ S := fun k => by
    simp only [S, mem_preimage, NodalCurve.branch]
    exact Iff.of_eq (congrArg (· ∈ A) (Quot.sound ⟨k, rfl⟩).symm)
  have hsat' : ∀ k, C.branch (k, true) ∈ Sᶜ ↔ C.branch (k, false) ∈ Sᶜ := fun k =>
    not_congr (hsat k)
  by_contra! hA'
  obtain ⟨hA0, hA1⟩ := hA'
  obtain ⟨a, ha⟩ := hA0
  obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem A).1 hA1
  obtain ⟨x, rfl⟩ := Quot.mk_surjective a
  obtain ⟨y, rfl⟩ := Quot.mk_surjective b
  have hdisjoint : part S ∩ part Sᶜ = ∅ := hsep S hS hsat
  have hclopen : IsClopen (part S) :=
    ⟨hclosed S hS, by
      rw [← isClosed_compl_iff, show (part S)ᶜ = part Sᶜ from (IsCompl.compl_eq
        ⟨disjoint_iff_inter_eq_empty.2 hdisjoint, codisjoint_iff.2 (hall S)⟩)]
      exact hclosed Sᶜ hS.compl⟩
  rcases isClopen_iff.1 hclopen with h0 | h1
  · exact (hnonempty S hS hsat ⟨x, ha⟩).ne_empty h0
  · refine (hnonempty Sᶜ hS.compl hsat' ⟨y, hb⟩).ne_empty ?_
    rwa [h1, univ_inter] at hdisjoint

end StableMappingClass.Moduli
