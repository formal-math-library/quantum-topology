/-
Embedded normal surfaces and their vectors.
-/
import Canon.Lemmas.NormalEfficiency.EdgeWeights
import Canon.Lemmas.NormalEfficiency.LinkDiscs
import Canon.Lemmas.NormalEfficiency.RealisedSurface
import Canon.Lemmas.NormalEfficiency.ShrunkRealisation
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.ThreeDIndex.NormalSurface.Embedded

/-!
# Embedded normal surfaces and their vectors

The normal surfaces in a triangulated space are described by their normal coordinates: each of them
has exactly one vector and every vector occurs.  Vertex links, connected surfaces and the Euler
characteristic can be read from the vectors.

## Main results

* `ComparisonTheorems.NormalEfficiency.hasCoordinates_iff`: the coordinates of a normal surface are those
  of its image in the space glued from the whole tetrahedra.
* `ComparisonTheorems.NormalEfficiency.IsNormalSurface.exists_hasCoordinates` and
  `ComparisonTheorems.NormalEfficiency.exists_hasCoordinates`: every normal surface has a vector, and
  every vector is that of a normal surface.
* `ComparisonTheorems.NormalEfficiency.HasCoordinates.unique`: a normal surface has only one vector.
* `ComparisonTheorems.NormalEfficiency.HasCoordinates.isVertexLinking_iff`,
  `ComparisonTheorems.NormalEfficiency.HasCoordinates.connectedSpace_iff` and
  `ComparisonTheorems.NormalEfficiency.HasCoordinates.eulerCharacteristic_eq`.
* `ComparisonTheorems.NormalEfficiency.HasCoordinates.eq_of_isNormallyIsotopic`: normally isotopic
  surfaces have the same vector.
-/

open Set TuraevViro AlgebraicTopology

namespace ComparisonTheorems.NormalEfficiency

open _root_.NormalSurface

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}

/-- The triangles and quadrilaterals of a vector, numbered among the pieces of the ten types. -/
def pieceIndex (N : T.NormalSurface) (t : T.Tet) :
    (Σ a, Fin (N.tri t a)) ⊕ (Σ j, Fin (N.quad t j)) → Σ k : Fin 10, Fin (N.pieceCoordinates (t, k))
  | .inl ⟨a, i⟩ => ⟨a.castLE (by norm_num), i.cast (N.pieceCoordinates_tri t a).symm⟩
  | .inr ⟨j, i⟩ => ⟨(j.natAdd 4).castLE (by norm_num), i.cast (N.pieceCoordinates_quad t j).symm⟩

/-- Every piece of the ten types is exactly one triangle or quadrilateral. -/
theorem bijective_pieceIndex (N : T.NormalSurface) (t : T.Tet) :
    Function.Bijective (pieceIndex N t) := by
  constructor
  · rintro (⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩) h <;>
    · have h1 := congrArg (fun p => p.1.val) h
      simp only [pieceIndex, Fin.val_castLE, Fin.val_natAdd] at h1
      first
      | omega
      | obtain rfl : a = b := Fin.ext (by omega)
        simpa [pieceIndex, Fin.ext_iff] using h
  · rintro ⟨k, i⟩
    by_cases h4 : k.val < 4
    · obtain ⟨a, rfl⟩ : ∃ a : Fin 4, a.castLE (by norm_num) = k := ⟨⟨k, h4⟩, rfl⟩
      exact ⟨.inl ⟨a, i.cast (N.pieceCoordinates_tri t a)⟩, rfl⟩
    by_cases h7 : k.val < 7
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, (j.natAdd 4).castLE (by norm_num) = k :=
        ⟨⟨k.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩
      exact ⟨.inr ⟨j, i.cast (N.pieceCoordinates_quad t j)⟩, rfl⟩
    · obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k :=
        ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
      exact absurd i.pos (by simp [N.pieceCoordinates_octagon])

/-- The squares of the type `j` separate `0` and `j + 1` from the other two vertices. -/
theorem isPieceOfType_square (j : Fin 3) :
    IsPieceOfType ((j.natAdd 4).castLE (by norm_num)) = IsDiscSeparating {0, j.succ} := by
  fin_cases j <;> rfl

/-- **The coordinates of an embedded normal surface** are those of its image in the space glued from
the whole tetrahedra. -/
theorem hasCoordinates_iff (hg : T.HasSamePairings g) {S : Set M} {N : T.NormalSurface} :
    HasCoordinates T S N ↔
      IsNormalSurface T S ∧ g.HasPieceCoordinates (inclusion hg '' S) N.pieceCoordinates := by
  refine and_congr_right fun _ => forall_congr' fun t => ?_
  let e := Equiv.ofBijective _ (bijective_pieceIndex N t)
  have hpart : g.tetrahedronPart t (inclusion hg '' S) = tetrahedronPart T t S :=
    tetrahedronPart_image_inclusion hg t S
  rw [hpart]
  have hty (D : (Σ a, Fin (N.tri t a)) ⊕ (Σ j, Fin (N.quad t j)) → Set (stdSimplex ℝ (Fin 4))) :
      (∀ p, IsPieceOfType (e p).1 (D p)) ↔ (∀ a i, IsDiscSeparating {a} (D (.inl ⟨a, i⟩))) ∧
        ∀ j i, IsDiscSeparating {0, j.succ} (D (.inr ⟨j, i⟩)) := by
    rw [Sum.forall, Sigma.forall, Sigma.forall]
    refine and_congr (forall₂_congr fun a i => ?_) (forall₂_congr fun j i => ?_)
    · exact iff_of_eq (congrFun (TetrahedralGluing.isPieceOfType_corner a) _)
    · exact iff_of_eq (congrFun (isPieceOfType_square j) _)
  constructor
  · rintro ⟨D, h1, h2, hd, hU⟩
    refine ⟨D ∘ e.symm, fun p => ?_, fun p q hpq => hd (e.symm.injective.ne hpq), ?_⟩
    · obtain ⟨p, rfl⟩ := e.surjective p
      simpa using (hty D).2 ⟨h1, h2⟩ p
    · rw [hU]
      exact (e.symm.surjective.iUnion_comp D).symm
  · rintro ⟨D, hD, hd, hU⟩
    obtain ⟨h1, h2⟩ := (hty (D ∘ e)).1 fun p => hD _
    exact ⟨D ∘ e, h1, h2, fun p q hpq => hd (e.injective.ne hpq), by
      rw [hU]; exact (e.surjective.iUnion_comp D).symm⟩

/-- **Every normal surface has a vector.** -/
theorem IsNormalSurface.exists_hasCoordinates {S : Set M} (hS : IsNormalSurface T S) :
    ∃ N, HasCoordinates T S N := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  obtain ⟨N, hN, -⟩ := GluedTetrahedra.NormalSurface.existsUnique_hasPieceCoordinates hg
    (S := inclusion hg '' S) fun t => by
      rw [tetrahedronPart_image_inclusion]
      exact (hS.2 t).1
  exact ⟨N, (hasCoordinates_iff hg).2 ⟨hS, hN⟩⟩

/-- **Every vector is that of a normal surface.** -/
theorem exists_hasCoordinates (N : T.NormalSurface) : ∃ S, HasCoordinates T S N := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  obtain ⟨S, hm, hn, hlt, hx⟩ := exists_realisation hg N
  refine ⟨S, (hasCoordinates_iff hg).2 ⟨⟨hm, fun t => ?_⟩, hx⟩⟩
  have h1 := hn t
  have h2 := hlt t
  rw [tetrahedronPart_image_inclusion] at h1 h2
  exact ⟨h1, fun x hx a _ => h2 x hx a⟩

namespace HasCoordinates

variable {S : Set M} {N : T.NormalSurface}

/-- A normal surface has only one vector. -/
theorem unique {N' : T.NormalSurface} (h : HasCoordinates T S N) (h' : HasCoordinates T S N') :
    N = N' := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  refine (GluedTetrahedra.NormalSurface.existsUnique_hasPieceCoordinates hg
    (S := inclusion hg '' S) fun t => ?_).unique ((hasCoordinates_iff hg).1 h).2
      ((hasCoordinates_iff hg).1 h').2
  rw [tetrahedronPart_image_inclusion]
  exact (h.1.2 t).1

/-- **Vertex-linking normal surfaces** are those with the vector of a vertex link. -/
theorem isVertexLinking_iff (h : HasCoordinates T S N) :
    IsVertexLinking T S ↔ ∃ c, N.IsVertexLink c := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  refine (and_iff_right h.1).trans (exists_congr fun c => ?_)
  rw [isVertexLink_iff_exists_discs ((hasCoordinates_iff hg).1 h).2]
  refine forall_congr' fun t => ?_
  rw [tetrahedronPart_image_inclusion]
  rfl

/-- **Connected normal surfaces** are those with a connected vector. -/
theorem connectedSpace_iff (h : HasCoordinates T S N) : ConnectedSpace S ↔ N.IsConnected := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  have := g.t2Space_space
  rw [← connectedSpace_iff_isConnected hg N ((hasCoordinates_iff hg).1 h).2]
  let e : S ≃ₜ inclusion hg '' S := (isClosedEmbedding_inclusion hg).isEmbedding.homeomorphImage S
  exact ⟨fun _ => e.surjective.connectedSpace e.continuous,
    fun _ => e.symm.surjective.connectedSpace e.symm.continuous⟩

/-- **The Euler characteristic** of a normal surface is read from its vector. -/
theorem eulerCharacteristic_eq (hT : ¬T.HasReversedEdge) (h : HasCoordinates T S N) :
    eulerCharacteristic S = N.eulerChar := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  have := g.t2Space_space
  rw [← eulerCharacteristic_eq_eulerChar hg hT N ((hasCoordinates_iff hg).1 h).2]
  exact eulerCharacteristic_congr
    ((isClosedEmbedding_inclusion hg).isEmbedding.homeomorphImage S)

/-- **The points on an edge** of a normal surface are counted by its vector. -/
theorem encard_inter_simplexSet (hT : ¬T.HasReversedEdge) (h : HasCoordinates T S N) (t : T.Tet)
    (s : TetEdge) : (S ∩ simplexSet T t s.1).encard = N.weightAt t s := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  have hi := (isClosedEmbedding_inclusion hg).injective
  rw [← encard_inter_simplexSet_eq_weightAt (hasNoReversedEdge_of_not_hasReversedEdge hg hT)
    ((hasCoordinates_iff hg).1 h).2, ← hi.injOn.encard_image]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨hS, x, ⟨hx, rfl⟩, hxF⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hS, x, hxF, (inclusion_homeo hg t ⟨x, hx⟩).symm⟩
  · rintro ⟨⟨m, hm, hmz⟩, x, hxF, rfl⟩
    obtain ⟨hx, rfl⟩ := eq_of_inclusion_eq hg hmz
    exact ⟨_, ⟨hm, x, ⟨hx, rfl⟩, hxF⟩, hmz⟩

/-- **Normally isotopic surfaces have the same vector**: they meet every edge equally often. -/
theorem eq_of_isNormallyIsotopic (hT : ¬T.HasReversedEdge) {S' : Set M} {N' : T.NormalSurface}
    (h : HasCoordinates T S N) (h' : HasCoordinates T S' N') (hS : IsNormallyIsotopic T S S') :
    N = N' := by
  obtain ⟨H, -, -, rfl, hF⟩ := hS
  refine eq_of_weightAt_eq fun t s => Nat.cast_injective (R := ℕ∞) ?_
  rw [← h.encard_inter_simplexSet hT, ← h'.encard_inter_simplexSet hT]
  conv_rhs => rw [← hF 1 t s.1, ← image_inter (H 1).injective, (H 1).injective.injOn.encard_image]

end HasCoordinates

end ComparisonTheorems.NormalEfficiency
