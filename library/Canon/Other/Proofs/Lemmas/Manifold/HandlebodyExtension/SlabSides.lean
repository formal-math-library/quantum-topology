import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement

/-!
# The sides of slabs on the two sides of a region

A closed part `P` of the surface whose frontier is among the middle rims of slabs contains or
misses each half rim. If the slabs cut the body into balls, the faces of one ball agree in this:
the sphere of a ball has no point between the two kinds.

## Main results

* `SlabsInBody.sideRim_subset_iff_of_mem_component`;
* `SlabsInBody.sideRim_subset_iff_not`.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ}

/-- The part of the rim of a slab strictly on the side of one of its faces. -/
def sideRim (e : Fin m → Slab → X) (p : Fin m × Bool) : Set X :=
  e p.1 '' {w | ‖(w.1 : E2)‖ = 1 ∧ 0 < (faceLevel p.2 : ℝ) * w.2}

omit [TopologicalSpace X] [T2Space X] in
theorem slabFace_mem_sideRim (e : Fin m → Slab → X) (p : Fin m × Bool)
    {z : closedBall (0 : E2) 1} (hz : ‖(z : E2)‖ = 1) : slabFace e p z ∈ sideRim e p :=
  ⟨(z, faceLevel p.2), ⟨hz, by rw [faceLevel_mul_self]; exact one_pos⟩, rfl⟩

variable {e : Fin m → Slab → X} {U F : Set X} {c : Fin m → Set X}

namespace SlabsInBody

variable (h : SlabsInBody e U F)
include h

omit [T2Space X] in
theorem isPreconnected_sideRim (p : Fin m × Bool) : IsPreconnected (sideRim e p) := by
  refine IsPreconnected.image ?_ _ (h.isEmbedding p.1).continuous.continuousOn
  have hs : IsPreconnected {z : closedBall (0 : E2) 1 | ‖(z : E2)‖ = 1} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have hi : Subtype.val '' {z : closedBall (0 : E2) 1 | ‖(z : E2)‖ = 1} = sphere 0 1 := by
      ext v
      exact ⟨fun ⟨z, hz, e'⟩ => e' ▸ mem_sphere_zero_iff_norm.2 hz,
        fun hv => ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩⟩
    rw [hi]
    exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ _
  have ht : IsPreconnected {t : Icc (-1 : ℝ) 1 | 0 < (faceLevel p.2 : ℝ) * t} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have hi : Subtype.val '' {t : Icc (-1 : ℝ) 1 | 0 < (faceLevel p.2 : ℝ) * t} =
        Icc (-1 : ℝ) 1 ∩ {t | 0 < (faceLevel p.2 : ℝ) * t} :=
      Set.ext fun t => ⟨fun ⟨u, hu, e'⟩ => e' ▸ ⟨u.2, hu⟩, fun ⟨h1, h2⟩ => ⟨⟨t, h1⟩, h2, rfl⟩⟩
    rw [hi]
    exact ((convex_Icc (-1 : ℝ) 1).inter ((convex_Ioi (0 : ℝ)).linear_preimage
      (LinearMap.mulLeft ℝ (faceLevel p.2 : ℝ)))).isPreconnected
  exact hs.prod ht

omit [T2Space X] in
theorem sideRim_subset_surface (p : Fin m × Bool) : sideRim e p ⊆ F := by
  rintro _ ⟨w, hw, rfl⟩
  exact (h.mem_iff _ _).2 hw.1

variable (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i)
include hc

omit [T2Space X] in
theorem disjoint_sideRim_middle (p : Fin m × Bool) : Disjoint (sideRim e p) (⋃ i, c i) := by
  rw [disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ hm
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  rw [← hc i] at hi
  obtain ⟨w', hw', he⟩ := hi
  obtain ⟨-, rfl⟩ := slab_apply_eq h.isEmbedding h.disjoint he
  have h1 := hw.2
  have h2 : ((w'.2 : ℝ)) = 0 := hw'.2
  rw [h2, mul_zero] at h1
  exact lt_irrefl _ h1

omit [T2Space X] in
theorem notMem_middle_of_mem_slabComplement {x : X} (hx : x ∈ slabComplement e U) :
    x ∉ ⋃ i, c i := by
  intro hm
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  rw [← hc i] at hi
  obtain ⟨w, hw, rfl⟩ := hi
  exact hx.2 ((slab_mem_iUnion_slabInterior_iff h.isEmbedding h.disjoint).2 (by simp [hw.2]))

variable {P O : Set X} (hP : IsClosed P) (hO : IsOpen O) (hOP : O ∩ F = P \ ⋃ i, c i)
include hP hO hOP

omit [T2Space X] in
/-- A half rim lies in the region or misses it. -/
theorem sideRim_subset_or_disjoint (p : Fin m × Bool) :
    sideRim e p ⊆ P ∨ Disjoint (sideRim e p) P := by
  have hF := h.sideRim_subset_surface p
  have hcd := disjoint_left.1 (h.disjoint_sideRim_middle hc p)
  refine (isPreconnected_iff_subset_of_disjoint.1 (h.isPreconnected_sideRim p) O Pᶜ hO
    hP.isOpen_compl (fun x hx => ?_) (eq_empty_of_forall_notMem fun x hx => ?_)).imp
    (fun hs x hx => (hOP.subset ⟨hs hx, hF hx⟩).1) fun hs => disjoint_left.2 fun x hx => hs hx
  · by_cases hxP : x ∈ P
    · exact Or.inl (hOP.superset ⟨hxP, hcd hx⟩).1
    · exact Or.inr hxP
  · exact hx.2.2 (hOP.subset ⟨hx.2.1, hF hx.1⟩).1

omit [T2Space X] in
/-- A rim whose middle has the region beside it and the rest of the surface beside it has one
half in the region and the other outside. -/
theorem sideRim_subset_iff_not (j : Fin m) (hjP : c j ⊆ P)
    (hin : (c j ∩ closure (P \ c j)).Nonempty) (hout : (c j ∩ closure (F \ P)).Nonempty) :
    sideRim e (j, true) ⊆ P ↔ ¬ sideRim e (j, false) ⊆ P := by
  obtain ⟨V, hV, hVj⟩ := h.exists_isOpen_slabInterior j
  have hcV : c j ⊆ V := by
    rw [← hc j]
    rintro _ ⟨w, hw, rfl⟩
    exact (hVj.subset ⟨w, by simp [hw.2], rfl⟩).1
  have hcase : ∀ x ∈ V ∩ F, x ∈ c j ∨ x ∈ sideRim e (j, true) ∨ x ∈ sideRim e (j, false) := by
    rintro x ⟨hxV, hxF⟩
    obtain ⟨w, -, rfl⟩ := hVj.superset ⟨hxV, h.subset hxF⟩
    have hn := (h.mem_iff _ _).1 hxF
    rcases lt_trichotomy (0 : ℝ) w.2 with h0 | h0 | h0
    · exact Or.inr (Or.inl ⟨w, ⟨hn, by simpa [faceLevel] using h0⟩, rfl⟩)
    · exact Or.inl (hc j ▸ ⟨w, ⟨hn, h0.symm⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨w, ⟨hn, by simpa [faceLevel] using h0⟩, rfl⟩)
  refine ⟨fun h1 h2 => ?_, fun h2 => by_contra fun h1 => ?_⟩
  · obtain ⟨y, hy, hyc⟩ := hout
    obtain ⟨x, hxV, hx⟩ := mem_closure_iff.1 hyc V hV (hcV hy)
    rcases hcase x ⟨hxV, hx.1⟩ with h' | h' | h'
    exacts [hx.2 (hjP h'), hx.2 (h1 h'), hx.2 (h2 h')]
  · obtain ⟨y, hy, hyc⟩ := hin
    obtain ⟨x, hxV, hx⟩ := mem_closure_iff.1 hyc V hV (hcV hy)
    have hxF : x ∈ F := by
      by_contra hxF
      obtain ⟨l, hl⟩ : ∃ l, x ∈ c l := by
        by_contra hn
        exact hxF (hOP.superset ⟨hx.1, by simpa using hn⟩).2
      rw [← hc l] at hl
      obtain ⟨w, hw, rfl⟩ := hl
      exact hxF ((h.mem_iff _ _).2 hw.1)
    rcases hcase x ⟨hxV, hxF⟩ with h' | h' | h'
    · exact hx.2 h'
    · exact ((h.sideRim_subset_or_disjoint hc hP hO hOP _).resolve_left h1).notMem_of_mem_left
        h' hx.1
    · exact ((h.sideRim_subset_or_disjoint hc hP hO hOP _).resolve_left h2).notMem_of_mem_left
        h' hx.1

/-- The faces of one ball of the complement are on the same side of the region. -/
theorem sideRim_subset_iff_of_mem_component
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    {p q : Fin m × Bool} {z w : closedBall (0 : E2) 1}
    (hpq : slabFace e q w ∈ connectedComponentIn (slabComplement e U) (slabFace e p z)) :
    sideRim e p ⊆ P ↔ sideRim e q ⊆ P := by
  classical
  have hfc : ∀ r v, slabFace e r v ∈ slabComplement e U :=
    slabFace_mem_slabComplement h.isEmbedding h.range_subset h.disjoint
  obtain ⟨ψ⟩ := hball _ (hfc p z)
  set S : Set X := (fun v => (ψ.symm v : X)) '' {v | ‖(v : E3)‖ = 1}
  have hS : IsPreconnected S := by
    refine IsPreconnected.image ?_ _
      (continuous_subtype_val.comp ψ.symm.continuous).continuousOn
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have hi : Subtype.val '' {v : closedBall (0 : E3) 1 | ‖(v : E3)‖ = 1} = sphere 0 1 := by
      ext v
      exact ⟨fun ⟨z, hz, e'⟩ => e' ▸ mem_sphere_zero_iff_norm.2 hz,
        fun hv => ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩⟩
    rw [hi]
    exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ _
  have hface : ∀ r v, slabFace e r v ∈ connectedComponentIn (slabComplement e U)
      (slabFace e p z) → slabFace e r v ∈ S := fun r v hr =>
    ⟨ψ ⟨_, hr⟩, (h.norm_apply_eq_one_iff ψ ⟨_, hr⟩).2 (Or.inr ⟨r, v, rfl⟩), by
      simp only [ψ.symm_apply_apply]⟩
  set inS : Set (Fin m × Bool) := {r | sideRim e r ⊆ P}
  set A : Set X := P ∪ ⋃ r ∈ inS, range (slabFace e r)
  set A' : Set X := F \ O ∪ ⋃ r ∈ inSᶜ, range (slabFace e r)
  have hrange : ∀ r, IsClosed (range (slabFace e r)) := fun r => (isCompact_range
    ((h.isEmbedding r.1).continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have hA : IsClosed A := hP.union ((toFinite _).isClosed_biUnion fun r _ => hrange r)
  have hA' : IsClosed A' :=
    (h.isClosed_surface.sdiff hO).union ((toFinite _).isClosed_biUnion fun r _ => hrange r)
  have hno : ∀ x ∈ slabComplement e U, x ∈ A → x ∈ A' → False := by
    intro x hxC hxA hxA'
    have hxc := h.notMem_middle_of_mem_slabComplement hc hxC
    rcases hxA with hxP | hxA
    · rcases hxA' with hx | hx
      · exact hx.2 (hOP.superset ⟨hxP, hxc⟩).1
      · obtain ⟨r, hr, v, rfl⟩ := mem_iUnion₂.1 hx
        by_cases hF : slabFace e r v ∈ F
        · exact ((h.sideRim_subset_or_disjoint hc hP hO hOP r).resolve_left hr).notMem_of_mem_left
            (slabFace_mem_sideRim e r ((h.mem_iff _ _).1 hF)) hxP
        · exact hF (hOP.superset ⟨hxP, hxc⟩).2
    · obtain ⟨r, hr, v, rfl⟩ := mem_iUnion₂.1 hxA
      rcases hxA' with hx | hx
      · exact hx.2 (hOP.superset ⟨hr (slabFace_mem_sideRim e r ((h.mem_iff _ _).1 hx.1)), hxc⟩).1
      · obtain ⟨r', hr', v', hv'⟩ := mem_iUnion₂.1 hx
        obtain ⟨rfl, -⟩ := slabFace_injective h.isEmbedding h.disjoint hv'
        exact hr' hr
  have hSC : S ⊆ slabComplement e U := by
    rintro _ ⟨v, -, rfl⟩
    exact connectedComponentIn_subset _ _ (ψ.symm v).2
  have hcov : S ⊆ A ∪ A' := by
    rintro x hx
    obtain ⟨v, hv, rfl⟩ := hx
    have h1 := (h.norm_apply_eq_one_iff ψ (ψ.symm v)).1 (by rwa [ψ.apply_symm_apply])
    rcases h1 with hF | ⟨r, hr⟩
    · by_cases hxO : (ψ.symm v : X) ∈ O
      · exact Or.inl (Or.inl (hOP.subset ⟨hxO, hF⟩).1)
      · exact Or.inr (Or.inl ⟨hF, hxO⟩)
    · by_cases hrS : r ∈ inS
      · exact Or.inl (Or.inr (mem_biUnion hrS hr))
      · exact Or.inr (Or.inr (mem_biUnion hrS hr))
  have hfA : ∀ r v, r ∈ inS → slabFace e r v ∈ A := fun r v hr =>
    Or.inr (mem_biUnion hr ⟨v, rfl⟩)
  have hfA' : ∀ r v, r ∉ inS → slabFace e r v ∈ A' := fun r v hr =>
    Or.inr (mem_biUnion hr ⟨v, rfl⟩)
  have hps := hface p z (mem_connectedComponentIn (hfc p z))
  have hqs := hface q w hpq
  change p ∈ inS ↔ q ∈ inS
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS A A' hA hA' hcov
    (eq_empty_of_forall_notMem fun x hx => hno x (hSC hx.1) hx.2.1 hx.2.2) with hs | hs
  · exact ⟨fun _ => by_contra fun hn => hno _ (hfc q w) (hs hqs) (hfA' q w hn),
      fun _ => by_contra fun hn => hno _ (hfc p z) (hs hps) (hfA' p z hn)⟩
  · exact ⟨fun hn => absurd (hs hps) (hno _ (hfc p z) (hfA p z hn)),
      fun hn => absurd (hs hqs) (hno _ (hfc q w) (hfA q w hn))⟩

end SlabsInBody

end Canon
