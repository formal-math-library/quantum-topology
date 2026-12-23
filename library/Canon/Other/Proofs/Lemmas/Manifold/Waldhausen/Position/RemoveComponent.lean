import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushComponent

/-!
# Removing a component from a crossing position

In a crossing position of a surface and its image a filled pinch with connected part and rim on
the edge fills between a component of the surface and its image, which are open and closed in the
two surfaces. Pushing across it, clear of what lies off both surfaces and reaches the edge, puts
the image of the component onto it and leaves the other components in crossing position.

## Main results

* `Canon.Crossing.Pinch.IsFilling.exists_remove_component`
-/

noncomputable section

open Set Function Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {h : X → ℝ}

/-- A component whose image is paired with it in a filled pinch with rim on the edge is put in
place by an isotopy relative to the edge and to a given closed set off the surfaces, each
component of which meets the edge. -/
theorem Crossing.Pinch.IsFilling.exists_remove_component {S T : Set {x // 0 ≤ h x}}
    {O S' T' : Set X} {C : Crossing S' T' O} {P : C.Pinch}
    {f : (S' ∩ O : Set X) × ℝ → X} (hf : P.IsFilling f) (hh : Continuous h) (hOo : IsOpen O)
    (hsub : {x | 0 ≤ h x} ⊆ O) (hS : Subtype.val ⁻¹' S' = S) (hT : Subtype.val ⁻¹' T' = T)
    (hY : HasPlaneCharts ↥(S' ∩ O)) (hYT : HasPlaneCharts ↥(T' ∩ O)) (hO : HasSpaceChartsOn O)
    (hC : C.IsEdgeAdapted h) (hcirc : ∀ p ∈ S' ∩ T' ∩ O,
      ∃ γ : C(Circle, X), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S' ∩ T' ∩ O)
    (hside : ∀ x ∈ f '' P.region, 0 ≤ h x)
    (hedge : ∀ x ∈ f '' P.region, h x = 0 → ∃ p ∈ P.rim, (p : X) = x)
    (hrim : ∀ p ∈ P.rim, h p = 0) (hQ : IsPreconnected P.part) (hSc : IsClosed S)
    {g : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}} (hgT : g '' S = T) {z : {x // 0 ≤ h x}}
    (hz : ∃ p ∈ P.rim, (p : X) = z) (hgz : g z = z)
    {D : Set {x // 0 ≤ h x}} (hD : IsClosed D) (hDS : Disjoint D (S ∪ T))
    (hDE : ∀ x ∈ D, (connectedComponentIn D x ∩ {x | h x.1 = 0}).Nonempty) :
    ∃ φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel ({x | h x.1 = 0} ∪ D) φ ∧
      ∃ S₀ ⊆ S, z ∈ S₀ ∧ IsClosed S₀ ∧ IsClosed (S \ S₀) ∧ φ '' (g '' S₀) = S₀ ∧
        IsEdgePosition h (S \ S₀) (φ '' (g '' (S \ S₀))) ∧
        (S \ S₀) ∩ φ '' (g '' (S \ S₀)) ⊆ S ∩ T := by
  have hw := P.width_pos
  set W := f '' P.region
  have hWc : IsClosed W := hf.isClosed_image
  have hpartW : ∀ y ∈ P.part, (y : X) ∈ W ∧ (P.pair y : X) ∈ W := fun y hy =>
    ⟨⟨(y, 0), ⟨le_rfl, (P.depth_nonneg_iff y).2 hy⟩, hf.apply_zero y hy⟩,
      ⟨(y, P.depth y), ⟨(P.depth_nonneg_iff y).2 hy, le_rfl⟩, hf.apply_depth y hy⟩⟩
  -- the filled region stays away from the given set
  have hWD : ∀ x ∈ D, (x : X) ∉ W := by
    intro x hx hxW
    have hmid : ∀ y ∈ D, (y : X) ∈ W → (y : X) ∈ interior W := fun y hy hyW => by
      obtain ⟨q, hq, e⟩ := hyW
      have hp := P.mem_part_of_mem_region hq
      have hnS : (y : X) ∉ S' := fun h' => hDS.le_bot ⟨hy, .inl (hS.le h')⟩
      have hnT : (y : X) ∉ T' := fun h' => hDS.le_bot ⟨hy, .inr (hT.le h')⟩
      rw [← e] at hnS hnT ⊢
      refine hf.mem_interior hY hO (hq.1.lt_of_ne fun h0 => hnS ?_)
        (hq.2.lt_of_ne fun h0 => hnT ?_)
      · rw [show q = (q.1, (0 : ℝ)) from Prod.ext rfl h0.symm, hf.apply_zero _ hp]
        exact q.1.2.1
      · rw [show q = (q.1, P.depth q.1) from Prod.ext rfl h0, hf.apply_depth _ hp]
        exact (P.pair q.1).2.1
    obtain ⟨y, hy, hy0⟩ := hDE x hx
    have hyW : (y : X) ∈ interior W :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (u := Subtype.val ⁻¹' interior W) (v := Subtype.val ⁻¹' Wᶜ)
      (isOpen_interior.preimage continuous_subtype_val)
      (hWc.isOpen_compl.preimage continuous_subtype_val)
      (disjoint_left.2 fun w hw hw' => hw' (interior_subset hw :))
      (fun w hw => (em ((w : X) ∈ W)).imp (hmid w (connectedComponentIn_subset _ _ hw)) id)
      ⟨x, mem_connectedComponentIn hx, hmid x hx hxW⟩ hy
    obtain ⟨p, -, e⟩ := hedge y (interior_subset hyW) hy0
    exact hDS.le_bot ⟨connectedComponentIn_subset _ _ hy, .inl (hS.le
      (show (y : X) ∈ S' from e ▸ p.2.1.1))⟩
  have hN : IsOpen (Subtype.val '' D : Set X)ᶜ :=
    ((isClosed_le continuous_const hh).isClosedEmbedding_subtypeVal.isClosedMap D hD).isOpen_compl
  obtain ⟨K, ψ, -, hKN, hψ, hpair, S₁, T₁, C', hC', hY₁, hY₂, hS₁, hT₁, hmeet⟩ :=
    hf.exists_push_component hY hYT hOo hO hh hC hside hedge hrim hN fun x hx ⟨w, hw, e⟩ =>
      hWD w hw (e ▸ hx)
  obtain ⟨φ, hφ, hφψ⟩ := IsIsotopicToIdRel.exists_subtype hψ hh subset_union_right
  -- the part and its partner are open in the two surfaces
  set S₀ : Set {x // 0 ≤ h x} := Subtype.val ⁻¹' (Subtype.val '' P.part)
  set P₀ : Set {x // 0 ≤ h x} := Subtype.val ⁻¹' (Subtype.val '' (P.pair '' P.part))
  have hbase : ∀ p ∈ P.rim, C.crossLeft (p, ⟨0, by simp⟩) ∈ P.band := fun p hp =>
    ⟨(p, ⟨0, by simp⟩), ⟨hp, by simpa using hw⟩, rfl⟩
  have hB : IsOpen (P.part ∪ P.band) := by
    rw [show P.part ∪ P.band = interior P.part ∪ P.band from subset_antisymm
      (union_subset (fun y hy => ?_) subset_union_right)
      (union_subset_union_left _ interior_subset)]
    · exact isOpen_interior.union P.isOpen_band
    by_cases hi : y ∈ interior P.part
    · exact .inl hi
    obtain ⟨⟨p, b⟩, ⟨hp, rfl⟩, rfl⟩ :=
      P.frontier_part ⟨subset_closure hy, hi⟩
    exact .inr (hbase p hp)
  have hband : ∀ y ∈ P.part ∪ P.band, 0 ≤ h y ∨ 0 ≤ h (P.pair y) → y ∈ P.part := by
    rintro y (hy | hy) h0
    · exact hy
    obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hy
    have hs := hf.signs_eq_one hside hedge hC hp (hrim p hp)
    rw [P.pair_crossLeft p hp b hb] at h0
    refine (P.mem_part_iff p hp b hb).2 (h0.elim (fun h1 => ?_) fun h1 => ?_)
    · simpa using (hs ⟨0, by simp⟩ b).1.1 h1
    · simpa using (hs b ⟨0, by simp⟩).1.1 h1
  have hTc : IsClosed T := hgT ▸ g.isClosedMap S hSc
  obtain ⟨G, hG, hGB⟩ := isOpen_induced_iff.1 hB
  obtain ⟨G', hG', hGB'⟩ := isOpen_induced_iff.1
    (isOpen_image_of_planeCharts hY hYT hB P.continuousOn_pair P.injOn_pair)
  have hS₀sub : S₀ ⊆ S := fun x ⟨y, _, e⟩ => hS.le (show (x : X) ∈ S' from e ▸ y.2.1)
  have hP₀sub : P₀ ⊆ T := fun x ⟨y, _, e⟩ => hT.le (show (x : X) ∈ T' from e ▸ y.2.1)
  have hS₀c : IsClosed S₀ :=
    (P.isCompact_part.image continuous_subtype_val).isClosed.preimage continuous_subtype_val
  have hP₀c : IsClosed P₀ :=
    ((P.isCompact_part.image_of_continuousOn (P.continuousOn_pair.mono subset_union_left)).image
      continuous_subtype_val).isClosed.preimage continuous_subtype_val
  have hS₀o : IsClosed (S \ S₀) := by
    convert hSc.inter (hG.isClosed_compl.preimage continuous_subtype_val) using 1
    ext x
    refine ⟨fun ⟨hxS, hx⟩ => ⟨hxS, fun hxG => hx ?_⟩, fun ⟨hxS, hx⟩ => ⟨hxS, ?_⟩⟩
    · let y : ↥(S' ∩ O) := ⟨x, hS.ge hxS, hsub x.2⟩
      exact ⟨y, hband y (hGB.le (show y ∈ Subtype.val ⁻¹' G from hxG)) (.inl x.2), rfl⟩
    · rintro ⟨y, hy, e⟩
      exact hx (show (x : X) ∈ G from e ▸ hGB.ge (.inl hy))
  have hP₀o : IsClosed (T \ P₀) := by
    convert hTc.inter (hG'.isClosed_compl.preimage continuous_subtype_val) using 1
    ext x
    refine ⟨fun ⟨hxT, hx⟩ => ⟨hxT, fun hxG => hx ?_⟩, fun ⟨hxT, hx⟩ => ⟨hxT, ?_⟩⟩
    · obtain ⟨y, hy, e⟩ := hGB'.le
        (show (⟨x, hT.ge hxT, hsub x.2⟩ : ↥(T' ∩ O)) ∈ Subtype.val ⁻¹' G' from hxG)
      exact ⟨P.pair y, ⟨y, hband y hy (.inr (e ▸ x.2)), rfl⟩, congrArg Subtype.val e⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, e⟩
      exact hx (show (x : X) ∈ G' from e ▸ hGB'.ge ⟨y, .inl hy, rfl⟩)
  -- the two are connected and meet at the given point
  have hzS : z ∈ S₀ ∧ z ∈ P₀ := by
    obtain ⟨p, hp, e⟩ := hz
    have hy : C.crossLeft (p, ⟨0, by simp⟩) ∈ P.part :=
      (P.mem_part_iff p hp _ (by simpa using hw)).2 le_rfl
    refine ⟨⟨_, hy, (C.crossLeft_zero p).trans e⟩, ⟨_, ⟨_, hy, rfl⟩, ?_⟩⟩
    rw [P.pair_crossLeft p hp _ (by simpa using hw)]
    exact (C.tube_zero p).trans e
  have hpre : ∀ {A : Set X}, IsPreconnected A → (∀ x ∈ A, 0 ≤ h x) →
      IsPreconnected (Subtype.val ⁻¹' A : Set {x // 0 ≤ h x}) := fun {A} hA hA0 => by
    refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
    have e : (Subtype.val '' (Subtype.val ⁻¹' A : Set {x // 0 ≤ h x})) = A :=
      image_preimage_eq_of_subset fun x hx => ⟨⟨x, hA0 x hx⟩, rfl⟩
    exact (congrArg IsPreconnected e).mpr hA
  have hS₀p : IsPreconnected S₀ := hpre (hQ.image _ continuous_subtype_val.continuousOn)
    (by rintro _ ⟨y, hy, rfl⟩; exact hside _ (hpartW y hy).1)
  have hP₀p : IsPreconnected P₀ := hpre ((hQ.image _ (P.continuousOn_pair.mono
      subset_union_left)).image _ continuous_subtype_val.continuousOn)
    (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hside _ (hpartW y hy).2)
  have hsplit : ∀ {A A' B : Set {x // 0 ≤ h x}}, IsPreconnected B → IsClosed A → IsClosed A' →
      Disjoint A A' → B ⊆ A ∪ A' → z ∈ B → z ∈ A → B ⊆ A := fun hB' hA hA' hd hsub' hzB hzA => by
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hB') _ _ hA hA' hsub' ?_).resolve_right
      fun h' => hd.le_bot ⟨hzA, h' hzB⟩
    rw [hd.inter_eq, inter_empty]
  have hgS₀ : g '' S₀ = P₀ := by
    have h1 : g '' S₀ ⊆ P₀ := hsplit (hS₀p.image g g.continuous.continuousOn) hP₀c hP₀o
      disjoint_sdiff_right (fun x hx => (em (x ∈ P₀)).imp id
        fun h' => ⟨hgT.le (image_mono hS₀sub hx), h'⟩) ⟨z, hzS.1, hgz⟩ hzS.2
    refine h1.antisymm (hsplit hP₀p (g.isClosedMap _ hS₀c) (g.isClosedMap _ hS₀o)
      ((disjoint_image_iff g.injective).2 disjoint_sdiff_right) (fun x hx => ?_) hzS.2
      ⟨z, hzS.1, hgz⟩)
    rw [← image_union, union_sdiff_cancel hS₀sub, hgT]
    exact hP₀sub hx
  have hφP : φ '' P₀ = S₀ := by
    ext x
    constructor
    · rintro ⟨w, ⟨_, ⟨y, hy, rfl⟩, e⟩, rfl⟩
      exact ⟨y, hy, by rw [hφψ, ← e, hpair y hy]⟩
    · rintro ⟨y, hy, e⟩
      exact ⟨⟨P.pair y, hside _ (hpartW y hy).2⟩, ⟨_, ⟨y, hy, rfl⟩, rfl⟩,
        Subtype.ext ((hφψ _).trans ((hpair y hy).trans e))⟩
  have hT₁' : Subtype.val ⁻¹' T₁ = φ '' (g '' (S \ S₀)) := by
    rw [image_sdiff g.injective, hgT, hgS₀, image_sdiff φ.injective, hφP]
    ext x
    refine ⟨fun hx => ?_, fun ⟨⟨w, hw, e⟩, hx⟩ => ?_⟩
    · obtain ⟨⟨w, ⟨hwT, hw0⟩, e⟩, hxQ⟩ := hT₁.le ⟨hx, x.2⟩
      exact ⟨⟨⟨w, hw0⟩, hT.le hwT, Subtype.ext ((hφψ _).trans e)⟩, hxQ⟩
    · exact (hT₁.ge ⟨⟨w, ⟨hT.ge hw, w.2⟩, (hφψ w).symm.trans (congrArg Subtype.val e)⟩, hx⟩).1
  have hS₁' : Subtype.val ⁻¹' S₁ = S \ S₀ := by
    ext x
    exact ⟨fun hx => ⟨hS.le (hS₁.le ⟨hx, x.2⟩).1.1, (hS₁.le ⟨hx, x.2⟩).2⟩,
      fun ⟨hx, hxQ⟩ => (hS₁.ge ⟨⟨hS.ge hx, x.2⟩, hxQ⟩).1⟩
  refine ⟨φ, hφ.mono ?_, S₀, hS₀sub, hzS.1, hS₀c, hS₀o, by rw [hgS₀, hφP],
    ⟨O, S₁, T₁, hOo, hsub, hS₁', hT₁', hY₁, hY₂, ?_, C', hC'⟩, ?_⟩
  · rintro x (hx | hx)
    · exact .inr hx
    · exact .inl fun hK => (hKN hK).1 ⟨x, hx, rfl⟩
  · refine exists_circle_of_isClopen hcirc (fun x hx => (hmeet.le hx).1)
      ⟨C'.isCompact_inter.isClosed.preimage continuous_subtype_val, ?_⟩
    convert (hWc.preimage continuous_subtype_val).isOpen_compl using 1
    ext p
    exact ⟨fun hp => (hmeet.le hp).2, fun hp => hmeet.ge ⟨p.2, hp⟩⟩
  · rw [← hT₁', ← hS₁']
    exact fun x hx =>
      let h' := (hmeet.le ⟨hx, hsub x.2⟩).1
      ⟨hS.le h'.1.1, hT.le h'.1.2⟩

end Canon

end
