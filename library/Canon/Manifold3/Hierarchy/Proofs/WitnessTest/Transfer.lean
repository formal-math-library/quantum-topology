/-
Reading the pieces of the boundary of a cut from lists of sides.
-/
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.PieceTests
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.SideSurfaces
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.Sides

/-!
# Lists of sides read the parts they cover

A list of sides of a cut list spans a part of its space. When that part is a surface, the test
for exact pieces answers for the components of any homeomorphic copy. The two faces of a band
about a connected surface are copies of the surface.

## Main results

* `NormalSurfaces.Haken.Hierarchy.hasNoExactPiece_iff_of_sides`,
  `forall_isEmpty_component_faces_iff`, `isTopologicalManifoldWithBoundary_faces`.
-/

open Set Function Topology Metric NormalSurface TetrahedralGluing Manifold3

namespace NormalSurfaces.Haken.Hierarchy

/-- The spaces of lists of sides lie in the space of the list. -/
theorem tetrahedraSpace_sides_subset {c : ℕ × List (List ℕ)} {m : List (List ℕ)}
    (hm : ∀ u ∈ m, u ∈ sideTriples c) :
    (tetrahedraSpace (c.1, m) : Set (Fin (c.1 + 1) → ℝ)) ⊆ tetrahedraSpace c := by
  intro x hx
  obtain ⟨u, hu, hxu⟩ := (mem_tetrahedraSpace_iff (d := (c.1, m))).1 hx
  obtain ⟨a, b, e, -, -, -, hs, rfl⟩ := mem_sideTriples.1 (hm u hu)
  simp only [isSide, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨i, hi, hq⟩ : ∃ i < (tetraList c).length, isQuadOver (tetraList c) i a b e = true := by
    by_contra! hcon
    have h0 := hs.2.2
    rw [sumBelow_eq, Finset.sum_eq_zero fun i hi => by
      rw [Bool.eq_false_iff.2 (hcon i (Finset.mem_range.1 hi))]; rfl] at h0
    exact zero_ne_one h0
  simp only [isQuadOver, Bool.and_eq_true, decide_eq_true_iff, List.idxOf_lt_length_iff,
    List.getD_eq_getElem _ _ hi] at hq
  obtain ⟨q, hq', hqe⟩ := mem_tetraList.1 (List.getElem_mem hi)
  have hab : ∀ v : Fin (c.1 + 1), (v : ℕ) ∈ [a, b, e] → (v : ℕ) ∈ q := fun v hv => by
    rw [← hqe] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h <;> rw [h]
    exacts [(mem_sortLabels.1 hq.2.1).2, (mem_sortLabels.1 hq.2.2.1).2,
      (mem_sortLabels.1 hq.2.2.2).2]
  refine mem_tetrahedraSpace_iff.2 ⟨q, hq', hxu.1, fun v hv => hxu.2 v fun h => hv ?_⟩
  simp only [memberFace, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  exact hab v h

/-- Listed sides are three different labels within the bound. -/
theorem isTriangleList_sides {c : ℕ × List (List ℕ)} {m : List (List ℕ)}
    (hm : ∀ u ∈ m, u ∈ sideTriples c) : ∀ u ∈ m, u.length = 3 ∧ u.Nodup ∧ ∀ v ∈ u, v ≤ c.1 := by
  intro u hu
  obtain ⟨a, b, e, ha, hb, he, hs, rfl⟩ := mem_sideTriples.1 (hm u hu)
  simp only [isSide, Bool.and_eq_true, decide_eq_true_iff] at hs
  exact ⟨rfl, by simp; omega, by simp [ha, hb, he]⟩

/-- Spaces with homeomorphic components, in one form. -/
theorem forall_isEmpty_component_congr {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace P] (e : X ≃ₜ Y) :
    (∀ x : X, IsEmpty (connectedComponent x ≃ₜ P)) ↔
      ∀ y : Y, IsEmpty (connectedComponent y ≃ₜ P) := by
  have hcc : ∀ x, e '' connectedComponent x = connectedComponent (e x) := fun x => by
    have h := e.image_connectedComponentIn (mem_univ x)
    rwa [connectedComponentIn_univ, image_univ, e.surjective.range_eq, connectedComponentIn_univ]
      at h
  have hφ := fun x => (e.image (connectedComponent x)).trans (Homeomorph.setCongr (hcc x))
  refine ⟨fun h y => ?_, fun h x => ⟨fun ψ => (h (e x)).false ((hφ x).symm.trans ψ)⟩⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  exact ⟨fun ψ => (h x).false ((hφ x).trans ψ)⟩

section Faces

variable {M : Type} [TopologicalSpace M] [T2Space M] (C : Canon.TwoSidedCut M)

/-- One face of the band is open among the two and a copy of the surface. -/
theorem isOpenEmbedding_face {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    IsOpenEmbedding fun t : C.surface =>
      (⟨C.collar (t, σ), (t, σ), ⟨trivial, hσ⟩, rfl⟩ : ↥(C.collar '' (univ ×ˢ {-1, 1}))) := by
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  let f : C.surface → ↥(C.collar '' (univ ×ˢ {-1, 1})) := fun t =>
    ⟨C.collar (t, σ), (t, σ), ⟨trivial, hσ⟩, rfl⟩
  refine ⟨(C.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft σ)).codRestrict
    (C.collar '' (univ ×ˢ {-1, 1})) fun t => ⟨(t, σ), ⟨trivial, hσ⟩, rfl⟩, ?_⟩
  have : range f = (Subtype.val ⁻¹' (C.collar '' (univ ×ˢ {-σ})) :
      Set ↥(C.collar '' (univ ×ˢ {-1, 1})))ᶜ := by
    refine Set.ext fun p => ⟨?_, fun hp => ?_⟩
    · rintro ⟨t, rfl⟩ ⟨⟨u, τ⟩, ⟨-, hτ⟩, he⟩
      have := (Prod.ext_iff.1 (C.isOpenEmbedding.injective he)).2
      rw [mem_singleton_iff.1 hτ] at this
      rcases hσ with rfl | rfl <;> norm_num at this
    · obtain ⟨⟨t, τ⟩, ⟨-, hτ⟩, he⟩ := p.2
      refine ⟨t, Subtype.ext ?_⟩
      rcases hσ with rfl | rfl <;> rcases hτ with h | h <;>
        simp only [mem_singleton_iff] at * <;> subst h
      exacts [he, (hp ⟨(t, 1), ⟨trivial, by simp⟩, he⟩).elim,
        (hp ⟨(t, -1), ⟨trivial, by simp⟩, he⟩).elim, he]
  show IsOpen (range f)
  rw [this]
  exact (((isCompact_univ.prod isCompact_singleton).image
    C.isOpenEmbedding.continuous).isClosed.preimage continuous_subtype_val).isOpen_compl

/-- The faces of the band are two copies of a connected surface. -/
theorem forall_isEmpty_component_faces_iff (hconn : IsConnected C.surface) {P : Type*}
    [TopologicalSpace P] :
    (∀ y : ↥(C.collar '' (univ ×ˢ {-1, 1})), IsEmpty (connectedComponent y ≃ₜ P)) ↔
      IsEmpty (C.surface ≃ₜ P) := by
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hconn
  have hcomp : ∀ (y : ↥(C.collar '' (univ ×ˢ {-1, 1}))) (s : C.surface) (σ : ℝ),
      σ ∈ ({-1, 1} : Set ℝ) → C.collar (s, σ) = y →
        Nonempty (C.surface ≃ₜ connectedComponent y) := by
    intro y s σ hσ hy
    have hf := isOpenEmbedding_face C hσ
    have hy' : (⟨C.collar (s, σ), (s, σ), ⟨trivial, hσ⟩, rfl⟩ :
        ↥(C.collar '' (univ ×ˢ {-1, 1}))) = y := Subtype.ext hy
    exact ⟨hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (Subset.antisymm
      ((isPreconnected_range hf.continuous).subset_connectedComponent ⟨s, hy'⟩)
      (IsClopen.connectedComponent_subset
        ⟨(isCompact_range hf.continuous).isClosed, hf.isOpen_range⟩ ⟨s, hy'⟩)))⟩
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hconn.nonempty
    obtain ⟨φ⟩ := hcomp ⟨_, (⟨s, hs⟩, 1), ⟨trivial, Or.inr rfl⟩, rfl⟩ ⟨s, hs⟩ 1 (Or.inr rfl) rfl
    exact ⟨fun ψ => (h _).false (φ.symm.trans ψ)⟩
  · intro h y
    obtain ⟨⟨s, σ⟩, ⟨-, hσ⟩, hy⟩ := y.2
    obtain ⟨φ⟩ := hcomp y s σ hσ hy
    exact ⟨fun ψ => h.false (φ.trans ψ)⟩

/-- The faces of the band of a proper surface form a surface. -/
theorem isTopologicalManifoldWithBoundary_faces [SecondCountableTopology M]
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface) :
    Canon.IsTopologicalManifoldWithBoundary 2 ↥(C.collar '' (univ ×ˢ {-1, 1})) := by
  refine ⟨inferInstance, inferInstance, fun y => ?_⟩
  obtain ⟨⟨s, σ⟩, ⟨-, hσ⟩, hy⟩ := y.2
  obtain ⟨ψ, hψ⟩ := hS.exists_surfaceChart s
  exact ⟨ψ.lift_openEmbedding (isOpenEmbedding_face C hσ), s, hψ, Subtype.ext hy⟩

end Faces

/-- The part of a homeomorphic copy over a given set, as that set. -/
theorem nonempty_homeomorph_of_forall_mem_iff {E M : Type*} [TopologicalSpace E]
    [TopologicalSpace M] {X A : Set E} {Z B : Set M} (hA : A ⊆ X) (hB : B ⊆ Z) (h : X ≃ₜ Z)
    (hiff : ∀ p : X, (p : E) ∈ A ↔ (h p : M) ∈ B) : Nonempty (A ≃ₜ B) := by
  let f : A → M := fun q => h (inclusion hA q)
  have hf : IsEmbedding f :=
    IsEmbedding.subtypeVal.comp (h.isEmbedding.comp (IsEmbedding.inclusion hA))
  refine ⟨hf.toHomeomorph.trans (Homeomorph.setCongr (Subset.antisymm ?_ fun b hb => ?_))⟩
  · rintro _ ⟨q, rfl⟩
    exact (hiff _).1 q.2
  · obtain ⟨p, hp⟩ := h.surjective ⟨b, hB hb⟩
    refine ⟨⟨p, (hiff p).2 (by rwa [hp])⟩, ?_⟩
    show (h (inclusion hA ⟨(p : E), _⟩) : M) = b
    exact congrArg Subtype.val hp

/-- Lists of sides read the components of the part that they cover. -/
theorem hasNoExactPiece_iff_of_sides {M : Type} [TopologicalSpace M] {c : ℕ × List (List ℕ)}
    {m : List (List ℕ)} (hm : ∀ u ∈ m, u ∈ sideTriples c) {Z B : Set M} (hB : B ⊆ Z)
    (h : tetrahedraSpace c ≃ₜ Z)
    (hiff : ∀ p : tetrahedraSpace c,
      (p : Fin (c.1 + 1) → ℝ) ∈ tetrahedraSpace (c.1, m) ↔ (h p : M) ∈ B)
    (hM : Canon.IsTopologicalManifoldWithBoundary 2 B) :
    (hasNoExactPiece (c.1, m) true = true ↔
        ∀ x : B, IsEmpty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1)) ∧
      (hasNoExactPiece (c.1, m) false = true ↔ ∀ x : B,
        IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_forall_mem_iff (tetrahedraSpace_sides_subset hm) hB h hiff
  rw [hasNoExactPiece_disc_iff (e := (c.1, m)) (isTriangleList_sides (c := c) hm)
      (hM.of_homeomorph e.symm),
    hasNoExactPiece_sphere_iff (e := (c.1, m)) (isTriangleList_sides (c := c) hm)
      (hM.of_homeomorph e.symm)]
  exact ⟨forall_isEmpty_component_congr e, forall_isEmpty_component_congr e⟩

/-- Having no involution passes along homeomorphisms. -/
theorem eq_one_of_mul_self_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : ∀ (y : Y) (g : FundamentalGroup Y y), g * g = 1 → g = 1) (x : X)
    (g : FundamentalGroup X x) (hg : g * g = 1) : g = 1 := by
  refine (FundamentalGroup.map_homeomorph_bijective e x).1 ?_
  rw [map_one]
  exact h _ _ (by rw [← map_mul, hg, map_one])

end NormalSurfaces.Haken.Hierarchy
