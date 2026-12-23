import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.InsertSlab
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.MergeSlabs
import Canon.Other.Proofs.Lemmas.Manifold.LocalAgreement
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic

/-!
# A body cut along a slab

The balls left by slabs are relatively open in what is left, as a piece of the complement either
has a face of a slab or is a whole component of the body. So a body less one of the open slabs is
a manifold, bounded by what is left of the surface and the two faces of the slab.

## Main results

* `Canon.SlabsInBody.exists_isOpen_inter_subset`
* `Canon.SlabsInBody.isTopologicalManifoldWithBoundary_cut`
* `Canon.SlabsInBody.image_manifoldBoundary_cut`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ} {U F : Set X}

namespace SlabsInBody

variable {e : Fin m → Slab → X}

/-- Near a point of the complement there are points of its piece alone. -/
theorem exists_isOpen_inter_subset (h : SlabsInBody e U F) {x : X}
    (hx : x ∈ slabComplement e U) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ slabComplement e U ⊆ connectedComponentIn (slabComplement e U) x := by
  classical
  set C := slabComplement e U
  have := h.isManifold.locallyPathConnectedSpace
  obtain ⟨O₁, hO₁, hO₁e⟩ :=
    isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx.1⟩ : U)))
  have hO₁m : ∀ y ∈ O₁ ∩ C, connectedComponentIn U y = connectedComponentIn U x := fun y hy => by
    refine (connectedComponentIn_eq ?_).symm
    rw [connectedComponentIn_eq_image hx.1]
    exact ⟨⟨y, hy.2.1⟩, hO₁e.le hy.1, rfl⟩
  have hxO₁ : x ∈ O₁ := hO₁e.ge (show (⟨x, hx.1⟩ : U) ∈ connectedComponent ⟨x, hx.1⟩ from
    mem_connectedComponent)
  by_cases hs : ∃ i w, e i w ∈ connectedComponentIn U x
  swap
  · refine ⟨O₁, hO₁, hxO₁, fun y hy => ?_⟩
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) (fun z hz => ?_)
      (hO₁m y hy ▸ mem_connectedComponentIn hy.2.1)
    refine ⟨connectedComponentIn_subset _ _ hz, fun hm => ?_⟩
    obtain ⟨i, w, -, rfl⟩ := mem_iUnion.1 hm
    exact hs ⟨i, w, hz⟩
  obtain ⟨i₀, w₀, hw₀⟩ := hs
  set z₀ : closedBall (0 : E2) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  set P : Fin m × Bool → Set X := fun p => connectedComponentIn C (slabFace e p z₀)
  have hmem := slabFace_mem_slabComplement h.isEmbedding h.range_subset h.disjoint
  have hP : ∀ p, IsClosed (P p) := fun p => by
    have : CompactSpace C := isCompact_iff_compactSpace.1 h.isCompact_slabComplement
    rw [show P p = _ from connectedComponentIn_eq_image (hmem p z₀)]
    exact (isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed
  have hcover : ∀ y ∈ C, connectedComponentIn U y = connectedComponentIn U x →
      ∃ p, y ∈ P p := fun y hy hUy => by
    by_contra hn
    push Not at hn
    choose V hVC hyV hV hV' hVd _ using fun p =>
      exists_clopen_part h.isCompact_slabComplement hy (hn p) (hn p)
    set V₀ : Set X := C ∩ ⋂ p, V p
    have hV₀ : IsClosed V₀ := h.isCompact_slabComplement.isClosed.inter
      (isClosed_iInter fun p => (hV p).isClosed)
    have hcl : IsClosed ((⋃ p, C \ V p) ∪ ⋃ i, range (e i)) :=
      (isClosed_iUnion_of_finite fun p => (hV' p).isClosed).union
        (isClosed_iUnion_of_finite fun i => (isCompact_range (h.isEmbedding i).continuous).isClosed)
    have hslab : ∀ i w, e i w ∉ V₀ := fun i w hw => by
      obtain ⟨b, hb⟩ :=
        (slab_mem_slabComplement_iff h.isEmbedding h.range_subset h.disjoint).1 hw.1
      refine disjoint_left.1 (hVd (i, b)) (mem_iInter.1 hw.2 (i, b)) ?_
      rw [show e i w = slabFace e (i, b) w.1 from congrArg (e i) (Prod.ext rfl hb)]
      exact (h.isPreconnected_range_slabFace (i, b)).subset_connectedComponentIn (mem_range_self z₀)
        (range_subset_iff.2 (hmem (i, b))) (mem_range_self w.1)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_connectedComponentIn (F := U) (x := x)) _ _ hV₀ hcl (fun v hv => by
          by_cases hvC : v ∈ C
          · by_cases hv' : ∀ p, v ∈ V p
            · exact .inl ⟨hvC, mem_iInter.2 hv'⟩
            · push Not at hv'
              exact .inr (.inl (mem_iUnion.2 ⟨hv'.choose, hvC, hv'.choose_spec⟩))
          · obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1
              (not_not.1 fun hn' => hvC ⟨connectedComponentIn_subset _ _ hv, hn'⟩)
            exact .inr (.inr (mem_iUnion.2 ⟨i, mem_range_self u⟩)))
        (eq_empty_of_forall_notMem fun v ⟨_, hv, hv'⟩ => by
          rcases hv' with hv' | hv'
          · obtain ⟨p, -, hp⟩ := mem_iUnion.1 hv'
            exact hp (mem_iInter.1 hv.2 p)
          · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hv'
            exact hslab i u hv) with hc | hc
    · exact hslab i₀ w₀ (hc hw₀)
    · rcases hc (hUy ▸ mem_connectedComponentIn hy.1) with hyc | hyc
      · obtain ⟨p, -, hp⟩ := mem_iUnion.1 hyc
        exact hp (hyV p)
      · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hyc
        exact hslab i u ⟨hy, mem_iInter.2 hyV⟩
  refine ⟨O₁ ∩ (⋃ p ∈ {p | x ∉ P p}, P p)ᶜ,
    hO₁.inter ((Set.toFinite _).isClosed_biUnion fun p _ => hP p).isOpen_compl,
    ⟨hxO₁, by simp⟩, fun y hy => ?_⟩
  obtain ⟨p, hp⟩ := hcover y hy.2 (hO₁m y ⟨hy.1.1, hy.2⟩)
  have hxp : x ∈ P p := by_contra fun hn => hy.1.2 (mem_biUnion (show p ∈ {p | x ∉ P p} from hn) hp)
  rw [← connectedComponentIn_eq hxp]
  exact hp

/-- With balls left, the complement of the slabs is a manifold. -/
theorem isTopologicalManifoldWithBoundary_slabComplement [SecondCountableTopology X]
    (h : SlabsInBody e U F)
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1)) :
    IsTopologicalManifoldWithBoundary 3 (slabComplement e U) :=
  isTopologicalManifoldWithBoundary_of_locally_eq fun x hx => by
    obtain ⟨O, hO, hxO, hsub⟩ := h.exists_isOpen_inter_subset hx
    exact ⟨O, connectedComponentIn (slabComplement e U) x, hO, hxO,
      subset_antisymm (fun y hy => ⟨hsub ⟨hy.2, hy.1⟩, hy.2⟩)
        (inter_subset_inter_left _ (connectedComponentIn_subset _ _)),
      (isTopologicalManifoldWithBoundary_closedBall (n := 3)).of_homeomorph
        (hball x hx).some.symm⟩

/-- With balls left, the boundary of the complement is the surface and the faces. -/
theorem mem_manifoldBoundary_slabComplement_iff (h : SlabsInBody e U F)
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    (x : slabComplement e U) :
    x ∈ manifoldBoundary 3 (slabComplement e U) ↔
      (x : X) ∈ F ∨ ∃ p, (x : X) ∈ range (slabFace e p) := by
  obtain ⟨O, hO, hxO, hsub⟩ := h.exists_isOpen_inter_subset x.2
  obtain ⟨ψ⟩ := hball x x.2
  have hxc := mem_connectedComponentIn x.2
  rw [mem_manifoldBoundary_iff_of_inter_eq (B := connectedComponentIn (slabComplement e U) x) hO
      (subset_antisymm (fun y hy => ⟨hsub ⟨hy.2, hy.1⟩, hy.2⟩)
        (inter_subset_inter_left _ (connectedComponentIn_subset _ _))) hxO x.2 hxc,
    ← mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) ψ.isOpenEmbedding,
    mem_manifoldBoundary_closedBall_iff]
  exact h.norm_apply_eq_one_iff ψ ⟨x, hxc⟩

end SlabsInBody

variable {s : Slab → X} {e : Fin m → Slab → X}

/-- Off the other slabs the body less one slab is the complement, and at them it is the body. -/
private theorem cut_locally (h : SlabsInBody (Fin.cons s e : Fin (m + 1) → Slab → X) U F) (x : X) :
    (∃ O, IsOpen O ∧ x ∈ O ∧ x ∉ range s ∧
      (U \ s '' {w | |(w.2 : ℝ)| < 1}) ∩ O = U ∩ O) ∨
    (∃ O, IsOpen O ∧ x ∈ O ∧ (∀ l, x ∉ range (e l)) ∧
      (U \ s '' {w | |(w.2 : ℝ)| < 1}) ∩ O = slabComplement (Fin.cons s e) U ∩ O) := by
  by_cases hxs : x ∈ range s
  · have hd : ∀ l, x ∉ range (e l) := fun l hl => by
      have hd' : Disjoint (range s) (range (e l)) := by
        simpa [Function.onFun] using h.disjoint (Fin.succ_ne_zero l).symm
      exact disjoint_left.1 hd' hxs hl
    refine .inr ⟨(⋃ l, range (e l))ᶜ, (isClosed_iUnion_of_finite fun l => (isCompact_range
      (by simpa using (h.isEmbedding l.succ).continuous)).isClosed).isOpen_compl, ?_, ?_, ?_⟩
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact hd
    · exact hd
    · rw [slabComplement_cons]
      ext y
      simp only [slabComplement, mem_inter_iff, Set.mem_sdiff, mem_iUnion, mem_compl_iff]
      refine ⟨fun ⟨⟨hU, hs⟩, hO⟩ => ⟨⟨⟨hU, fun ⟨l, hl⟩ =>
        hO ⟨l, image_subset_range _ _ hl⟩⟩, hs⟩, hO⟩, fun ⟨⟨⟨hU, _⟩, hs⟩, hO⟩ => ⟨⟨hU, hs⟩, hO⟩⟩
  · refine .inl ⟨(range s)ᶜ, (isCompact_range
      (by simpa using (h.isEmbedding 0).continuous)).isClosed.isOpen_compl, hxs, hxs, ?_⟩
    ext y
    exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, fun hm => hy.2 (image_subset_range _ _ hm)⟩,
      hy.2⟩⟩

/-- A body less one of the open slabs which cut it into balls is a manifold. -/
theorem SlabsInBody.isTopologicalManifoldWithBoundary_cut [SecondCountableTopology X]
    (h : SlabsInBody (Fin.cons s e : Fin (m + 1) → Slab → X) U F)
    (hball : ∀ z ∈ slabComplement (Fin.cons s e) U,
      Nonempty (connectedComponentIn (slabComplement (Fin.cons s e) U) z ≃ₜ closedBall (0 : E3) 1)) :
    IsTopologicalManifoldWithBoundary 3 (U \ s '' {w | |(w.2 : ℝ)| < 1} : Set X) :=
  isTopologicalManifoldWithBoundary_of_locally_eq fun x hx => by
    rcases cut_locally h x with ⟨O, hO, hxO, -, he⟩ | ⟨O, hO, hxO, -, he⟩
    · exact ⟨O, U, hO, hxO, he, h.isManifold⟩
    · exact ⟨O, _, hO, hxO, he, h.isTopologicalManifoldWithBoundary_slabComplement hball⟩

/-- The boundary of a body less one open slab is what is left of the surface and the two faces. -/
theorem SlabsInBody.image_manifoldBoundary_cut
    (h : SlabsInBody (Fin.cons s e : Fin (m + 1) → Slab → X) U F)
    (hball : ∀ z ∈ slabComplement (Fin.cons s e) U,
      Nonempty (connectedComponentIn (slabComplement (Fin.cons s e) U) z ≃ₜ closedBall (0 : E3) 1)) :
    Subtype.val '' manifoldBoundary 3 (U \ s '' {w | |(w.2 : ℝ)| < 1} : Set X) =
      (F \ s '' {w | |(w.2 : ℝ)| < 1}) ∪ s '' {w | |(w.2 : ℝ)| = 1} := by
  set V : Set X := U \ s '' {w | |(w.2 : ℝ)| < 1}
  have hF : ∀ {x} (hx : x ∈ U), (⟨x, hx⟩ : U) ∈ manifoldBoundary 3 U ↔ x ∈ F := fun {x} hx => by
    rw [← h.boundary_eq, Subtype.val_injective.mem_set_image (a := (⟨x, hx⟩ : U))]
  suffices key : ∀ x (hx : x ∈ V), (⟨x, hx⟩ : V) ∈ manifoldBoundary 3 V ↔
      x ∈ F ∨ x ∈ s '' {w | |(w.2 : ℝ)| = 1} by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ((key _ y.2).1 hy).imp (fun h' => ⟨h', y.2.2⟩) id
    · intro hx
      have hxV : x ∈ V := by
        rcases hx with hx | ⟨w, hw, rfl⟩
        · exact ⟨h.subset hx.1, hx.2⟩
        · refine ⟨by simpa using h.range_subset 0 ⟨w, rfl⟩, fun ⟨v, hv, hvw⟩ => ?_⟩
          have : v = w := (h.isEmbedding 0).injective (by simpa using hvw)
          rw [mem_ofPred_eq, this, show |(w.2 : ℝ)| = 1 from hw] at hv
          exact hv.false
      exact ⟨⟨x, hxV⟩, (key x hxV).2 (hx.imp (·.1) id), rfl⟩
  intro x hx
  rcases cut_locally h x with ⟨O, hO, hxO, hxs, he⟩ | ⟨O, hO, hxO, hxe, he⟩
  · rw [mem_manifoldBoundary_iff_of_inter_eq hO he hxO hx hx.1, hF]
    exact ⟨.inl, fun h' => h'.resolve_right fun hm => hxs (image_subset_range _ _ hm)⟩
  · have hxC : x ∈ slabComplement (Fin.cons s e) U := (he.le ⟨hx, hxO⟩).1
    rw [mem_manifoldBoundary_iff_of_inter_eq hO he hxO hx hxC,
      h.mem_manifoldBoundary_slabComplement_iff hball]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨⟨i, b⟩, z, hz⟩
      cases i using Fin.cases with
      | zero => exact ⟨(z, faceLevel b), abs_faceLevel b, by simpa [slabFace] using hz⟩
      | succ l => exact absurd ⟨(z, faceLevel b), by simpa [slabFace] using hz⟩ (hxe l)
    · rintro ⟨⟨z, t⟩, hw, rfl⟩
      obtain ⟨b, rfl⟩ := exists_eq_faceLevel hw
      exact ⟨(0, b), z, by simp [slabFace]⟩

end Canon

end
