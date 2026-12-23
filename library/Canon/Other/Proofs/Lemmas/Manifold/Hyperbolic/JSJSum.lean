import Canon.Other.Proofs.Lemmas.Manifold.GeometricDecomposition
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Interior
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCongruence
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CyclicGroup
import Canon.Other.Proofs.Manifold.Hyperbolic.Volume
import Canon.Other.Proofs.Manifold.JSJ

/-!
# Pieces of a sum of two connected spaces, and a non-Seifert piece of finite volume

A sum of two connected spaces has the two summands as the pieces of the empty family. Hyperbolic
volume is positive. Adding to a hyperbolic manifold a point whose only neighbourhood is the whole
space gives a connected space that is not Seifert fibred and has that manifold as interior.
-/

noncomputable section

open MeasureTheory Set Topology

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A hyperbolic manifold has positive volume. -/
theorem HasHyperbolicVolume.pos {v : ℝ} (h : HasHyperbolicVolume M v) : 0 < v := by
  obtain ⟨hv, Γ, hΓ, s, hs, hsv⟩ := h
  refine hv.lt_of_ne fun hv0 => ?_
  have := hΓ.countable
  rw [← hv0, ENNReal.ofReal_zero] at hsv
  have h0 : UpperHalfSpace3.hyperbolicMeasure (univ : Set UpperHalfSpace3) = 0 := by
    rw [hs.measure_eq_tsum univ]
    refine ENNReal.tsum_eq_zero.2 fun γ => measure_mono_null inter_subset_right hsv
  exact ENNReal.zero_ne_top (h0.symm.trans (top_le_iff.1
    (UpperHalfSpace3.hyperbolicMeasure_strip.symm.le.trans (measure_mono (subset_univ _)))))

theorem decompositionPieces_empty_sum [ConnectedSpace M] [ConnectedSpace N] :
    decompositionPieces (∅ : Set (Set (M ⊕ N))) = {range Sum.inl, range Sum.inr} := by
  have hl : ∀ x : M, connectedComponentIn (univ : Set (M ⊕ N)) (Sum.inl x) = range Sum.inl := by
    intro x
    rw [connectedComponentIn_univ]
    exact (isClopen_range_inl.connectedComponent_subset (mem_range_self x)).antisymm
      ((isConnected_range continuous_inl).subset_connectedComponent (mem_range_self x))
  have hr : ∀ x : N, connectedComponentIn (univ : Set (M ⊕ N)) (Sum.inr x) = range Sum.inr := by
    intro x
    rw [connectedComponentIn_univ]
    exact (isClopen_range_inr.connectedComponent_subset (mem_range_self x)).antisymm
      ((isConnected_range continuous_inr).subset_connectedComponent (mem_range_self x))
  ext P
  simp only [decompositionPieces, sUnion_empty, compl_empty, image_univ, mem_range, Sum.exists,
    mem_insert_iff, mem_singleton_iff, hl, hr, exists_const, eq_comm]

omit [TopologicalSpace M] [TopologicalSpace N] in
theorem range_inl_ne_range_inr [Nonempty M] :
    (range Sum.inl : Set (M ⊕ N)) ≠ range Sum.inr := fun h => by
  obtain ⟨y, hy⟩ := h ▸ mem_range_self (f := (Sum.inl : M → M ⊕ N)) (Classical.arbitrary M)
  exact Sum.inr_ne_inl hy

/-- A left summand is its own image. -/
def inlHomeomorph : M ≃ₜ (range Sum.inl : Set (M ⊕ N)) :=
  IsEmbedding.inl.toHomeomorph

/-- A right summand is its own image. -/
def inrHomeomorph : N ≃ₜ (range Sum.inr : Set (M ⊕ N)) :=
  IsEmbedding.inr.toHomeomorph

/-- A space with one more point, whose only neighbourhood is everything. -/
def WithFocalPoint (X : Type*) : Type _ := Option X

namespace WithFocalPoint

variable {X : Type*} [TopologicalSpace X]

instance : TopologicalSpace (WithFocalPoint X) where
  IsOpen U := ((none : Option X) ∈ U → U = univ) ∧ IsOpen ((some : X → Option X) ⁻¹' U)
  isOpen_univ := ⟨fun _ => rfl, isOpen_univ⟩
  isOpen_inter U V hU hV := ⟨fun h => by rw [hU.1 h.1, hV.1 h.2, univ_inter],
    hU.2.inter hV.2⟩
  isOpen_sUnion S hS := ⟨fun ⟨U, hU, h⟩ => univ_subset_iff.1
      ((hS U hU).1 h ▸ subset_sUnion_of_mem hU),
    by
      convert isOpen_biUnion fun U hU => (hS U hU).2 using 1
      exact preimage_iUnion₂ (f := some) ▸ congrArg (some ⁻¹' ·) sUnion_eq_biUnion⟩

/-- The inclusion. -/
def of (x : X) : WithFocalPoint X := (some x : Option X)

/-- The extra point. -/
def focus : WithFocalPoint X := (none : Option X)

theorem isOpenEmbedding_of : IsOpenEmbedding (of : X → WithFocalPoint X) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_def.2 fun _ h => h.2)
    (Option.some_injective X) fun U hU => ⟨fun ⟨_, _, h⟩ => Option.some_ne_none _ h |>.elim,
      by show IsOpen (some ⁻¹' (some '' U)); rwa [preimage_image_eq _ (Option.some_injective X)]⟩

theorem eq_univ_of_focus_mem {U : Set (WithFocalPoint X)} (hU : IsOpen U) (h : focus ∈ U) :
    U = univ := hU.1 h

theorem connectedSpace : ConnectedSpace (WithFocalPoint X) :=
  { isPreconnected_univ := isPreconnected_iff_subset_of_disjoint.2
      fun U V hU hV huv hd => by
        rcases huv (mem_univ focus) with h | h
        · exact Or.inl (eq_univ_of_focus_mem hU h).ge
        · exact Or.inr (eq_univ_of_focus_mem hV h).ge
    toNonempty := ⟨focus⟩ }

theorem not_separated [Nonempty X] {U V : Set (WithFocalPoint X)} (hU : IsOpen U)
    (h : focus ∈ U) (hV : V.Nonempty) : ¬Disjoint U V := by
  rw [eq_univ_of_focus_mem hU h, univ_disjoint]
  exact hV.ne_empty

theorem not_isSeifertFibred [Nonempty X] :
    ¬IsSeifertFibred (univ : Set (WithFocalPoint X)) := fun h => by
  have := (h.1.1).t2Space
  have : T2Space (WithFocalPoint X) := (Homeomorph.Set.univ _).t2Space
  obtain ⟨U, V, hU, hV, h1, h2, hd⟩ := t2_separation (x := (focus : WithFocalPoint X))
    (y := of (Classical.arbitrary X)) (Option.some_ne_none _).symm
  exact not_separated hU h1 ⟨_, h2⟩ hd

theorem manifoldInterior_eq [Nonempty X] (hX : manifoldInterior 3 X = univ) :
    manifoldInterior 3 (WithFocalPoint X) = range of := by
  refine Subset.antisymm (fun y ⟨e, he⟩ => ?_) ?_
  · rcases (y : Option X) with _ | x
    · have hu := eq_univ_of_focus_mem e.open_source he
      have : T2Space (WithFocalPoint X) := by
        have h := e.toHomeomorphSourceTarget
        rw [hu] at h
        exact ((Homeomorph.Set.univ _).symm.trans h).symm.t2Space
      obtain ⟨U, V, hU, hV, h1, h2, hd⟩ := t2_separation (x := (focus : WithFocalPoint X))
        (y := of (Classical.arbitrary X)) (Option.some_ne_none _).symm
      exact absurd hd (not_separated hU h1 ⟨_, h2⟩)
    · exact mem_range_self x
  · rintro _ ⟨x, rfl⟩
    obtain ⟨e, he⟩ := hX.ge (mem_univ x)
    have : Nonempty X := ⟨x⟩
    refine ⟨(isOpenEmbedding_of.toOpenPartialHomeomorph _).symm.trans e, ?_⟩
    simpa [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] using he

/-- The interior is the manifold one started from. -/
def interiorHomeomorph [Nonempty X] (hX : manifoldInterior 3 X = univ) :
    manifoldInterior 3 (univ : Set (WithFocalPoint X)) ≃ₜ X :=
  (manifoldInteriorHomeomorph 3 (Homeomorph.Set.univ _)).trans
    ((Homeomorph.setCongr (manifoldInterior_eq hX)).trans
      isOpenEmbedding_of.isEmbedding.toHomeomorph.symm)

end WithFocalPoint

/-- There is a connected space that is not Seifert fibred and whose interior has a finite
hyperbolic volume. -/
theorem exists_connected_piece_hasHyperbolicVolume :
    ∃ (M : Type) (_ : TopologicalSpace M), ConnectedSpace M ∧
      ¬IsSeifertFibred (univ : Set M) ∧
        IsHyperbolicThreeManifold (manifoldInterior 3 (univ : Set M)) ∧
        ∃ v, HasHyperbolicVolume (manifoldInterior 3 (univ : Set M)) v := by
  obtain ⟨v, -, hv⟩ := UpperHalfSpace3.Gaussian.exists_pos_hasHyperbolicVolume
  obtain ⟨Γ, hΓ⟩ := hv.isHyperbolicThreeManifold
  have := hΓ.connectedSpace
  have h := hv.congr (WithFocalPoint.interiorHomeomorph hΓ.manifoldInterior_eq_univ).symm
  exact ⟨_, inferInstance, WithFocalPoint.connectedSpace, WithFocalPoint.not_isSeifertFibred,
    h.isHyperbolicThreeManifold, v, h⟩

end Canon
