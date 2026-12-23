/-
Transport of truncated cuts of bordisms: equivalent bordisms, disjoint unions, reversal.
-/
import Canon.Bordism.DisjointUnion
import Canon.Bordism.Reverse
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.Skein.FiniteGeneration.CutTransport
import Canon.Lemmas.Skein.FiniteGeneration.TruncCut

/-!
# Transport of truncated cuts

A truncated cut of a two-dimensional bordism is carried along a diffeomorphism of bordisms which
respects the collars up to the depths of truncation, in particular along an equivalence of
bordisms when the depths are small; two truncated cuts of the same depths give a truncated cut
of the disjoint union; and a truncated cut of a bordism is one of the reversed bordism.

## Main definitions

* `Skein.ArcSystem.sum A A'`: the arcs of a disjoint union of two one-manifolds.
* `BordismB.TruncCut.mapDiffeomorph T ψ hin hout`: the image of a truncated cut under a
  diffeomorphism which respects the collars up to the depths of truncation.
* `BordismB.TruncCut.sum T T' hin hout`: the truncated cut of a disjoint union.
* `BordismB.TruncCut.reverse T`: the truncated cut of the reversed bordism.

## Main results

* `BordismB.Equiv.exists_truncCut`: equivalent bordisms have the same truncated cuts of small
  depths.
* `BordismB.nonempty_truncCut_reverse`: the reversed bordism has a truncated cut.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

section ArcSystem

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N']

/-- **The arcs of a disjoint union.**  If the one-manifold `N` is cut into arcs at the feet `Q`
and `N'` at the feet `Q'`, the disjoint union of `N` and `N'` is cut into the arcs of both at
the feet of both. -/
def ArcSystem.sum {Q : Set N} {Q' : Set N'} (A : ArcSystem N Q) (A' : ArcSystem N' Q') :
    ArcSystem (N ⊕ N') (Sum.inl '' Q ∪ Sum.inr '' Q') where
  Arc := A.Arc ⊕ A'.Arc
  finiteArc := by
    have := A.finiteArc
    have := A'.finiteArc
    infer_instance
  arc := Sum.elim (fun a => Sum.inl ∘ A.arc a) fun a => Sum.inr ∘ A'.arc a
  injective_arc := by
    rintro (a | a)
    · exact Sum.inl_injective.comp (A.injective_arc a)
    · exact Sum.inr_injective.comp (A'.injective_arc a)
  isLocalDiffeomorph_arc := by
    rintro (a | a) t
    · exact IsLocalDiffeomorphAt.comp (𝓡 1) (N ⊕ N') (A.isLocalDiffeomorph_arc a t)
        (isLocalDiffeomorphAt_inl _)
    · exact IsLocalDiffeomorphAt.comp (𝓡 1) (N ⊕ N') (A'.isLocalDiffeomorph_arc a t)
        (isLocalDiffeomorphAt_inr _)
  disjoint_arc := by
    rintro (a | a) (b | b) hab
    · simp only [Sum.elim_inl, image_comp]
      exact (disjoint_image_iff Sum.inl_injective).2
        (A.disjoint_arc a b fun h => hab (by rw [h]))
    · simp only [Sum.elim_inl, Sum.elim_inr, image_comp]
      exact disjoint_left.2 fun z ⟨_, _, h⟩ ⟨_, _, h'⟩ => Sum.inl_ne_inr (h.trans h'.symm)
    · simp only [Sum.elim_inl, Sum.elim_inr, image_comp]
      exact disjoint_left.2 fun z ⟨_, _, h⟩ ⟨_, _, h'⟩ => Sum.inr_ne_inl (h.trans h'.symm)
    · simp only [Sum.elim_inr, image_comp]
      exact (disjoint_image_iff Sum.inr_injective).2
        (A'.disjoint_arc a b fun h => hab (by rw [h]))
  disjoint_feet := by
    rintro (a | a)
    · simp only [Sum.elim_inl, image_comp]
      refine disjoint_union_right.2 ⟨(disjoint_image_iff Sum.inl_injective).2 (A.disjoint_feet a),
        disjoint_left.2 fun z ⟨_, _, h⟩ ⟨_, _, h'⟩ => Sum.inl_ne_inr (h.trans h'.symm)⟩
    · simp only [Sum.elim_inr, image_comp]
      refine disjoint_union_right.2 ⟨disjoint_left.2 fun z ⟨_, _, h⟩ ⟨_, _, h'⟩ =>
        Sum.inr_ne_inl (h.trans h'.symm),
        (disjoint_image_iff Sum.inr_injective).2 (A'.disjoint_feet a)⟩
  arc_neg_one_mem := by
    rintro (a | a)
    · exact Or.inl ⟨_, A.arc_neg_one_mem a, rfl⟩
    · exact Or.inr ⟨_, A'.arc_neg_one_mem a, rfl⟩
  arc_one_mem := by
    rintro (a | a)
    · exact Or.inl ⟨_, A.arc_one_mem a, rfl⟩
    · exact Or.inr ⟨_, A'.arc_one_mem a, rfl⟩
  union_iUnion_arc := by
    refine eq_univ_of_forall ?_
    rintro (x | x)
    · have hx : x ∈ Q ∪ ⋃ a, A.arc a '' Ioo (-1) 1 := A.union_iUnion_arc ▸ mem_univ x
      rcases hx with hx | hx
      · exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
      · obtain ⟨a, t, ht, rfl⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion.2 ⟨Sum.inl a, t, ht, rfl⟩)
    · have hx : x ∈ Q' ∪ ⋃ a, A'.arc a '' Ioo (-1) 1 := A'.union_iUnion_arc ▸ mem_univ x
      rcases hx with hx | hx
      · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
      · obtain ⟨a, t, ht, rfl⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion.2 ⟨Sum.inr a, t, ht, rfl⟩)
  existsUnique_arc_one := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨a, ha, hau⟩ := A.existsUnique_arc_one q hq
      refine ⟨Sum.inl a, congrArg Sum.inl ha, ?_⟩
      rintro (b | b) hb
      · exact congrArg Sum.inl (hau b (Sum.inl_injective hb))
      · exact absurd hb Sum.inr_ne_inl
    · obtain ⟨a, ha, hau⟩ := A'.existsUnique_arc_one q hq
      refine ⟨Sum.inr a, congrArg Sum.inr ha, ?_⟩
      rintro (b | b) hb
      · exact absurd hb Sum.inl_ne_inr
      · exact congrArg Sum.inr (hau b (Sum.inr_injective hb))

end ArcSystem

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H F']

/-- In a disjoint union, the complement of the union of a part of the first summand and a part
of the second is the union of the complements of the two parts in their summands. -/
theorem compl_image_inl_union_image_inr {α β : Type*} (A : Set α) (B : Set β) :
    (Sum.inl '' A ∪ Sum.inr '' B)ᶜ = Sum.inl '' Aᶜ ∪ Sum.inr '' Bᶜ := by
  ext (x | x)
  · simp
  · simp

namespace CutPiece

/-- The transports of two pieces into the two summands of a disjoint union fit: they cover
nothing in common. -/
theorem fits_map_inl_map_inr (P : CutPiece I F) (P' : CutPiece I F') :
    (P.map (Sum.inl : F → F ⊕ F') Sum.inl_injective (fun _ _ => isLocalDiffeomorphAt_inl _)
      fun _ _ => isLocalDiffeomorphAt_inl _).Fits
    (P'.map (Sum.inr : F' → F ⊕ F') Sum.inr_injective (fun _ _ => isLocalDiffeomorphAt_inr _)
      fun _ _ => isLocalDiffeomorphAt_inr _) := by
  rintro z ⟨hz, hz'⟩
  rw [carrier_map] at hz hz'
  obtain ⟨w, -, rfl⟩ := hz
  obtain ⟨w', -, hw'⟩ := hz'
  exact absurd hw' Sum.inr_ne_inl

/-- **The disjoint union of two pieces**: pieces of cut systems of two surfaces form a piece of
a cut system of the disjoint union of the surfaces, with the cells and the edges of both. -/
def sum (P : CutPiece I F) (P' : CutPiece I F') : CutPiece I (F ⊕ F') :=
  (P.map (Sum.inl : F → F ⊕ F') Sum.inl_injective (fun _ _ => isLocalDiffeomorphAt_inl _)
    fun _ _ => isLocalDiffeomorphAt_inl _).union
  (P'.map (Sum.inr : F' → F ⊕ F') Sum.inr_injective (fun _ _ => isLocalDiffeomorphAt_inr _)
    fun _ _ => isLocalDiffeomorphAt_inr _) (fits_map_inl_map_inr P P')

variable (P : CutPiece I F) (P' : CutPiece I F')

/-- The disjoint union of two pieces covers what the two pieces cover. -/
theorem carrier_sum : (P.sum P').carrier = Sum.inl '' P.carrier ∪ Sum.inr '' P'.carrier := by
  unfold sum
  rw [carrier_union, carrier_map, carrier_map]

/-- A point of the first summand is a vertex of the disjoint union of two pieces exactly when
it is a vertex of the first piece. -/
theorem isVertex_sum_inl (z : F) : (P.sum P').IsVertex (Sum.inl z) ↔ P.IsVertex z := by
  unfold sum
  rw [isVertex_union_iff, isVertex_map_iff]
  exact and_iff_left (isVertex_map_of_notMem_range _ _ _ _ _ fun ⟨w, hw⟩ => Sum.inr_ne_inl hw)

/-- A point of the second summand is a vertex of the disjoint union of two pieces exactly when
it is a vertex of the second piece. -/
theorem isVertex_sum_inr (z : F') : (P.sum P').IsVertex (Sum.inr z) ↔ P'.IsVertex z := by
  unfold sum
  rw [isVertex_union_iff, isVertex_map_iff]
  exact and_iff_right (isVertex_map_of_notMem_range _ _ _ _ _ fun ⟨w, hw⟩ => Sum.inl_ne_inr hw)

/-- The disjoint union of two pieces without rays has no rays. -/
theorem ray_sum_eq_false (h : ∀ a, P.ray a = false) (h' : ∀ a, P'.ray a = false)
    (a : (P.sum P').Edge) : (P.sum P').ray a = false := by
  rcases a with a | a
  · exact h a
  · exact h' a

end CutPiece

end Sum

end Skein

namespace BordismB

open Skein

variable {M N M' N' : ClosedOrientedManifold 1}

/-- **Transport of a truncated cut along a diffeomorphism.**  A diffeomorphism `ψ` between two
bordisms with the same ends which carries collar to collar up to the depths of a truncated cut
`T` of the first carries `T` to a truncated cut of the second, of the same depths and with the
same feet: the charts of the cells and of the edges are followed by `ψ`. -/
def TruncCut.mapDiffeomorph {W W' : BordismB M N} (T : TruncCut W)
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier)
    (hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 ≤ T.depthIn →
      ψ (W.inCollar p) = W'.inCollar p)
    (hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 ≤ T.depthOut →
      ψ (W.outCollar p) = W'.outCollar p) : TruncCut W' where
  depthIn := T.depthIn
  depthOut := T.depthOut
  depthIn_pos := T.depthIn_pos
  depthOut_pos := T.depthOut_pos
  feetIn := T.feetIn
  feetOut := T.feetOut
  arcsIn := T.arcsIn
  arcsOut := T.arcsOut
  piece := T.piece.map ψ ψ.injective (fun _ _ => ψ.isLocalDiffeomorph _)
    fun _ _ => ψ.isLocalDiffeomorph _
  ray_eq_false := T.ray_eq_false
  carrier_eq := by
    have hc : ∀ A : Set W.carrier, ψ '' Aᶜ = (ψ '' A)ᶜ := fun A => image_compl_eq ψ.bijective
    rw [CutPiece.carrier_map, T.carrier_eq, hc, image_union, image_image, image_image]
    congr 2
    · exact image_congr fun p hp => hin p (le_of_lt hp)
    · exact image_congr fun p hp => hout p (le_of_lt hp)
  isVertex_inCollar q hq := by
    rw [← hin _ (Manifold.halfLineCoord_mk_of_nonneg T.depthIn_pos.le).le]
    exact (T.piece.isVertex_map_iff ψ ψ.injective _ _ _).2 (T.isVertex_inCollar q hq)
  isVertex_outCollar q hq := by
    rw [← hout _ (Manifold.halfLineCoord_mk_of_nonneg T.depthOut_pos.le).le]
    exact (T.piece.isVertex_map_iff ψ ψ.injective _ _ _).2 (T.isVertex_outCollar q hq)

/-- **Equivalent bordisms have the same truncated cuts of small depths.**  For two equivalent
bordisms there is `ε > 0` such that every truncated cut of the first with depths smaller than
`ε` gives a truncated cut of the second with the same depths and the same feet. -/
theorem Equiv.exists_truncCut {W W' : BordismB M N} (h : W.Equiv W') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T : TruncCut W, T.depthIn < ε → T.depthOut < ε →
      ∃ T' : TruncCut W', T'.depthIn = T.depthIn ∧ T'.depthOut = T.depthOut ∧
        T'.feetIn = T.feetIn ∧ T'.feetOut = T.feetOut := by
  obtain ⟨ψ, -, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩⟩ := h
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun T hT hT' => ?_⟩
  exact ⟨T.mapDiffeomorph ψ
    (fun p hp => hin p (lt_of_le_of_lt hp (lt_of_lt_of_le hT (min_le_left _ _))))
    (fun p hp => hout p (lt_of_le_of_lt hp (lt_of_lt_of_le hT' (min_le_right _ _)))),
    rfl, rfl, rfl, rfl⟩

/-- **The truncated cut of a disjoint union.**  Truncated cuts of two bordisms with the same
depths form a truncated cut of the disjoint union of the bordisms, with the same depths: the
feet, the arcs, the cells and the edges are those of both. -/
def TruncCut.sum {W : BordismB M N} {W' : BordismB M' N'} (T : TruncCut W) (T' : TruncCut W')
    (hin : T'.depthIn = T.depthIn) (hout : T'.depthOut = T.depthOut) : TruncCut (W.sum W') where
  depthIn := T.depthIn
  depthOut := T.depthOut
  depthIn_pos := T.depthIn_pos
  depthOut_pos := T.depthOut_pos
  feetIn := Sum.inl '' T.feetIn ∪ Sum.inr '' T'.feetIn
  feetOut := Sum.inl '' T.feetOut ∪ Sum.inr '' T'.feetOut
  arcsIn := T.arcsIn.sum T'.arcsIn
  arcsOut := T.arcsOut.sum T'.arcsOut
  piece := T.piece.sum T'.piece
  ray_eq_false := CutPiece.ray_sum_eq_false _ _ T.ray_eq_false T'.ray_eq_false
  carrier_eq := by
    have h1 := Manifold.image_sumCollar W.inCollar W'.inCollar
      {t : EuclideanHalfSpace 1 | t.1 0 < T.depthIn}
    have h2 := Manifold.image_sumCollar W.outCollar W'.outCollar
      {t : EuclideanHalfSpace 1 | t.1 0 < T.depthOut}
    have key : (T.piece.sum T'.piece).carrier =
        (Manifold.sumCollar W.inCollar W'.inCollar '' {q | q.1 ∈ {t | t.1 0 < T.depthIn}} ∪
          Manifold.sumCollar W.outCollar W'.outCollar ''
            {q | q.1 ∈ {t | t.1 0 < T.depthOut}})ᶜ := by
      rw [h1, h2, union_union_union_comm, ← image_union, ← image_union,
        compl_image_inl_union_image_inr, CutPiece.carrier_sum, T.carrier_eq, T'.carrier_eq, hin,
        hout]
      rfl
    exact key
  isVertex_inCollar := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (CutPiece.isVertex_sum_inl _ _ _).2 (T.isVertex_inCollar q hq)
    · exact (CutPiece.isVertex_sum_inr _ _ _).2 (hin ▸ T'.isVertex_inCollar q hq)
  isVertex_outCollar := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (CutPiece.isVertex_sum_inl _ _ _).2 (T.isVertex_outCollar q hq)
    · exact (CutPiece.isVertex_sum_inr _ _ _).2 (hout ▸ T'.isVertex_outCollar q hq)

/-- **The truncated cut of the reversed bordism.**  A truncated cut of a bordism is a truncated
cut of the bordism with the opposite orientation, whose ends have exchanged their roles: the
same cells and edges, with the depths, the feet and the arcs of the two ends exchanged. -/
def TruncCut.reverse {W : BordismB M N} (T : TruncCut W) : TruncCut W.reverse where
  depthIn := T.depthOut
  depthOut := T.depthIn
  depthIn_pos := T.depthOut_pos
  depthOut_pos := T.depthIn_pos
  feetIn := T.feetOut
  feetOut := T.feetIn
  arcsIn := T.arcsOut
  arcsOut := T.arcsIn
  piece := T.piece
  ray_eq_false := T.ray_eq_false
  carrier_eq := by
    rw [union_comm]
    exact T.carrier_eq
  isVertex_inCollar := T.isVertex_outCollar
  isVertex_outCollar := T.isVertex_inCollar

/-- A bordism with a truncated cut has a truncated cut after reversal. -/
theorem nonempty_truncCut_reverse {W : BordismB M N} (T : TruncCut W) :
    Nonempty (TruncCut W.reverse) :=
  ⟨T.reverse⟩

end BordismB
