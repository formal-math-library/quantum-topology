import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.PieceOrientation
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SplitPair

/-!
# Surgery on a banded chain mail glues the three pieces

The manifold presented by the link of a banded placement is glued from the triangulated manifold,
its reverse and the sphere along the spheres round the cells: the three pieces are the manifolds
without the open balls, they meet exactly in the boundary spheres with the same parameters, and
their maps keep the orientations.

## Main results

* `Canon.ChainMail.CellDiscs.isGlued_sphereData`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An open embedding of space carries into the interior of the image of the closed unit ball
exactly the open ball, so the image of the rest is its boundary sphere. -/
theorem exists_sphere_eq_of_mem {X : Type*} [TopologicalSpace X] {d : E → X}
    (hd : IsOpenEmbedding d) {x : X} (hx : x ∈ d '' closedBall 0 1)
    (hx' : x ∉ interior (d '' closedBall 0 1)) : ∃ z ∈ sphere (0 : E) 1, d z = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨z, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun h => ?_),
    rfl⟩
  exact hx' (image_ball_eq_interior hd ▸ mem_image_of_mem d (mem_ball_zero_iff.2 h))

namespace CellDiscs

variable {n : ℕ} [Nontrivial (Fin n)] {T : OrientedSingularManifold (Fin n)}
  {L : SpatialFramedLink} {P : Placement T L} {M : ClosedOrientedManifold 3}
  {h : Space T ≃ₜ M.carrier} (C : CellDiscs P M h)

omit [Nontrivial (Fin n)] in
/-- The placed point of a disc of a tetrahedron is the value of the disc in the sphere. -/
theorem sphereDisc_apply (t : T.Simplex 3) (z : E) :
    C.sphereDisc t z = sphereMap P (C.tet t z) :=
  (sphereMap_of_mem (C.tet_mem t z)).symm

/-- The point of the first piece over a point of the manifold. -/
theorem mem_firstPiece_of_exterior {x : M.carrier}
    (hx : (⟨0, x⟩ : C.sphereData.Parts) ∈ C.sphereData.exterior) : h.symm x ∈ firstPiece T :=
  mem_firstPiece_iff.2 ((C.mem_exterior_zero x).1 hx)

/-- The point of the second piece over a point of the manifold. -/
theorem mem_secondPiece_of_exterior {x : M.carrier}
    (hx : (⟨1, x⟩ : C.sphereData.Parts) ∈ C.sphereData.exterior) : h.symm x ∈ secondPiece T :=
  mem_secondPiece_iff.2 ((C.mem_exterior_one x).1 hx)

/-- A point of the sphere outside the open balls is one of the third piece. -/
theorem mem_thirdPiece_of_exterior {q : SphereThree}
    (hq : (⟨2, q⟩ : C.sphereData.Parts) ∈ C.sphereData.exterior) : q ∈ thirdPiece P :=
  (mem_thirdPiece_iff P).2 ((C.mem_exterior_two q).1 hq)

/-- The manifold presented by a banded chain mail is glued from the three pieces along the
spheres round the cells. -/
theorem isGlued_sphereData (hB : P.IsBanded) (N : ClosedOrientedManifold 3)
    (hN : L.IsSurgeryPresentation N.orientation) : C.sphereData.IsGlued N := by
  obtain ⟨ψ, σ, g⟩ := hN.exists_gluing_along P.hasTubeFramings
  obtain ⟨f₁, f₂, f₃, ⟨hc₁, hi₁⟩, ⟨hc₂, hi₂⟩, ⟨hc₃, hi₃⟩, hcover, h12, h13, h23, hf₁, hf₂, hf₃⟩ :=
    exists_pieces hB (isCellChart_homeomorph h) g
  let f : ∀ a, (C.sphereData.part a).carrier → N.carrier
    | 0 => f₁ ∘ h.symm
    | 1 => f₂ ∘ h.symm
    | 2 => f₃
  have hpart : ∀ a, ContinuousOn (f a)
        (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) a ⁻¹' C.sphereData.exterior) ∧
      InjOn (f a)
        (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) a ⁻¹' C.sphereData.exterior) :=
    fun a => match a with
    | 0 => ⟨hc₁.comp h.symm.continuous.continuousOn fun x hx => C.mem_firstPiece_of_exterior hx,
        hi₁.comp h.symm.injective.injOn fun x hx => C.mem_firstPiece_of_exterior hx⟩
    | 1 => ⟨hc₂.comp h.symm.continuous.continuousOn fun x hx => C.mem_secondPiece_of_exterior hx,
        hi₂.comp h.symm.injective.injOn fun x hx => C.mem_secondPiece_of_exterior hx⟩
    | 2 => ⟨hc₃.mono fun q hq => C.mem_thirdPiece_of_exterior hq,
        hi₃.mono fun q hq => C.mem_thirdPiece_of_exterior hq⟩
  -- a meeting of two pieces is a point of a boundary sphere
  have hmeet : ∀ x ∈ C.sphereData.exterior, ∀ y ∈ C.sphereData.exterior, x.1 < y.1 →
      f x.1 x.2 = f y.1 y.2 → ∃ s b, ∃ v ∈ sphere (0 : E) 1,
        x = C.sphereData.discIn s b v ∧ y = C.sphereData.discIn s (!b) v := by
    rintro ⟨a, x⟩ hx ⟨b, y⟩ hy hab e
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    all_goals obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    all_goals try (simp at hab; done)
    · obtain ⟨hxy, v, hv⟩ := (h12 _ (C.mem_firstPiece_of_exterior hx) _
        (C.mem_secondPiece_of_exterior hy)).1 e
      obtain ⟨z, hz, hze⟩ := exists_sphere_eq_of_mem (C.isOpenEmbedding_vertex v)
        (C.image_vertex v ▸ hv) (C.image_vertex v ▸ (C.mem_exterior_zero x).1 hx v)
      refine ⟨.inl v, true, z, hz, ?_, ?_⟩
      · exact congrArg (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 0)
          (show x = h (C.vertex v z) from ((congrArg h hze).trans (h.apply_symm_apply x)).symm)
      · exact congrArg (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 1)
          (show y = h (C.vertex v z) from
            ((congrArg h (hze.trans hxy)).trans (h.apply_symm_apply y)).symm)
    · exact absurd e (h13 _ (C.mem_firstPiece_of_exterior hx) _ (C.mem_thirdPiece_of_exterior hy))
    · obtain ⟨hq, t, ht⟩ := (h23 _ (C.mem_secondPiece_of_exterior hx) _
        (C.mem_thirdPiece_of_exterior hy)).1 e
      obtain ⟨z, hz, hze⟩ := exists_sphere_eq_of_mem (C.isOpenEmbedding_tet t)
        (C.image_tet t ▸ ht) (C.image_tet t ▸ ((C.mem_exterior_one x).1 hx).2 t)
      refine ⟨.inr t, true, z, hz, ?_, ?_⟩
      · exact congrArg (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 1)
          (show x = h (C.tet t z) from ((congrArg h hze).trans (h.apply_symm_apply x)).symm)
      · exact congrArg (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 2)
          (show y = C.sphereDisc t z by rw [C.sphereDisc_apply, hze]; exact hq)
  -- the two points of a parameter meet
  have hsame : ∀ s b, ∀ v ∈ sphere (0 : E) 1, C.sphereData.discIn s b v ∈ C.sphereData.exterior →
      C.sphereData.discIn s (!b) v ∈ C.sphereData.exterior →
      f _ (C.sphereData.discIn s b v).2 = f _ (C.sphereData.discIn s (!b) v).2 := by
    intro s b v hv
    suffices key : C.sphereData.discIn s true v ∈ C.sphereData.exterior →
        C.sphereData.discIn s false v ∈ C.sphereData.exterior →
        f _ (C.sphereData.discIn s true v).2 = f _ (C.sphereData.discIn s false v).2 by
      cases b
      · exact fun h₁ h₂ => (key h₂ h₁).symm
      · exact key
    intro h₁ h₂
    have hv' : v ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hv
    rcases s with w | t
    · have m₁ : h.symm (h (C.vertex w v)) ∈ firstPiece T := C.mem_firstPiece_of_exterior h₁
      have m₂ : h.symm (h (C.vertex w v)) ∈ secondPiece T := C.mem_secondPiece_of_exterior h₂
      exact (h12 _ m₁ _ m₂).2 ⟨rfl, w, by
        rw [h.symm_apply_apply, ← C.image_vertex]; exact mem_image_of_mem _ hv'⟩
    · have m₁ : h.symm (h (C.tet t v)) ∈ secondPiece T := C.mem_secondPiece_of_exterior h₁
      have m₂ : C.sphereDisc t v ∈ thirdPiece P := C.mem_thirdPiece_of_exterior h₂
      exact (h23 _ m₁ _ m₂).2 ⟨by rw [h.symm_apply_apply]; exact C.sphereDisc_apply t v, t, by
        rw [h.symm_apply_apply, ← C.image_tet]; exact mem_image_of_mem _ hv'⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, x⟩ hx
    rw [ContinuousWithinAt, ← (IsOpenEmbedding.sigmaMk
      (σ := fun a => (C.sphereData.part a).carrier) (i := a)).map_nhdsWithin_preimage_eq,
      Filter.tendsto_map'_iff]
    exact (continuous_sigmaMk (σ := fun _ : Unit => N.carrier) (i := ())).continuousAt.tendsto.comp
      ((hpart a).1 x hx)
  · rintro ⟨u, y⟩ -
    rcases hcover.symm.subset (mem_univ y) with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨q, hq, rfl⟩
    · refine ⟨⟨0, h x⟩, (C.mem_exterior_zero _).2 ?_,
        congrArg (Sigma.mk u) (congrArg f₁ (h.symm_apply_apply x))⟩
      rw [h.symm_apply_apply]
      exact mem_firstPiece_iff.1 hx
    · refine ⟨⟨1, h x⟩, (C.mem_exterior_one _).2 ?_,
        congrArg (Sigma.mk u) (congrArg f₂ (h.symm_apply_apply x))⟩
      rw [h.symm_apply_apply]
      exact mem_secondPiece_iff.1 hx
    · exact ⟨⟨2, q⟩, (C.mem_exterior_two q).2 ((mem_thirdPiece_iff P).1 hq), rfl⟩
  · rintro x hx y hy
    constructor
    · intro e
      replace e : f x.1 x.2 = f y.1 y.2 := congrArg Sigma.snd e
      rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
      · exact Or.inr (hmeet x hx y hy hlt e)
      · obtain ⟨a, x⟩ := x
        obtain ⟨b, y⟩ := y
        dsimp only at heq
        subst heq
        exact Or.inl (congrArg (Sigma.mk a) ((hpart a).2 hx hy e))
      · obtain ⟨s, b, v, hv, hy', hx'⟩ := hmeet y hy x hx hgt e.symm
        exact Or.inr ⟨s, !b, v, hv, hx', by rwa [Bool.not_not]⟩
    · rintro (rfl | ⟨s, b, v, hv, rfl, rfl⟩)
      · rfl
      · exact congrArg (Sigma.mk (β := fun _ : Unit => N.carrier) ()) (hsame s b v hv hx hy)
  · intro a
    refine isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨continuousOn_iff_continuous_domRestrict.1 ((hpart a).1.mono fun x hx =>
        SphereGluingData.mk_mem_exterior_of_mem_interior hx), fun x =>
          (isTopologicallyOrientationPreservingAt_restrict_iff x).2 ?_⟩
    obtain ⟨x, hx⟩ := x
    have hcell : ∀ s b, ∀ z ∈ closedBall (0 : E) 1, (⟨a, x⟩ : C.sphereData.Parts) ≠
        C.sphereData.discIn s b z := fun s b z hz e =>
      SphereGluingData.notMem_interior_of_eq_discIn (mem_closedBall_zero_iff.1 hz) e hx
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    · obtain ⟨x, rfl⟩ := h.surjective x
      refine C.isOrientedCellChart.firstPiece_preserving g hc₁ hi₁ hf₁ fun v hv => ?_
      obtain ⟨z, hz, e⟩ := (C.image_vertex v).symm.subset hv
      exact hcell (.inl v) true z hz (congrArg
        (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 0)
        (show h x = h (C.vertex v z) from (congrArg h e).symm))
    · obtain ⟨x, rfl⟩ := h.surjective x
      refine C.isOrientedCellChart.secondPiece_reversing g hc₂ hi₂ hf₂ (fun v hv => ?_)
        fun t ht => ?_
      · obtain ⟨z, hz, e⟩ := (C.image_vertex v).symm.subset hv
        exact hcell (.inl v) false z hz (congrArg
          (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 1)
          (show h x = h (C.vertex v z) from (congrArg h e).symm))
      · obtain ⟨z, hz, e⟩ := (C.image_tet t).symm.subset ht
        exact hcell (.inr t) true z hz (congrArg
          (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 1)
          (show h x = h (C.tet t z) from (congrArg h e).symm))
    · refine thirdPiece_preserving (isCellChart_homeomorph h) g hc₃ hi₃ hf₃ fun t ht => ?_
      obtain ⟨_, hy, e'⟩ := ht
      obtain ⟨z, hz, rfl⟩ := (C.image_tet t).symm.subset hy
      exact hcell (.inr t) false z hz (congrArg
        (Sigma.mk (β := fun a => (C.sphereData.part a).carrier) 2)
        (show x = C.sphereDisc t z by rw [C.sphereDisc_apply]; exact e'.symm))

end CellDiscs

end Canon.ChainMail

end
