import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModifiedFrames

/-!
# Modifications by loops and their frames

The class of a modification of a bundle with a frame on the disc is that of a loop if and only if
its source has a frame on the disc that differs from the given one by the loop.

## Main definitions and results

* `SatakeTheory.HeckeSlices.IsLoopFrame`: such frames.
* `SatakeTheory.HeckeSlices.exists_isLoopFrame_iff`: they exist for the loops with the class.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement
open scoped MonObj

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {R A : CommAlgCat.{u} k} {x : specOver R ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
  (σ : DiscFrame hV hs hx P) (M : Modification A (oneTuple x) P)

/-- A frame on the disc of the source of a modification differs from that of the target by a loop on
the punctured disc. -/
structure IsLoopFrame (g : LoopGroup k H A) (τ : discOver k A ⟶ M.source.tot) : Prop where
  comp_proj : τ ≫ M.source.proj = seriesDisc hV hs (le_preimage_paramTuple hx M.map)
  comp_eq : puncturedDiscInclusion k A ≫ τ =
    lift (sourceFrame σ M) (loopSection k H A g) ≫ M.source.act

/-- **Modifications by loops** are those with such a frame. -/
theorem exists_isLoopFrame_iff {g : LoopGroup k H A} :
    (∃ τ, IsLoopFrame σ M g τ) ↔ modificationClass σ M = loopTorsorClass k H A g := by
  have hinv : loopSection k H A g⁻¹ = (loopSection k H A g)⁻¹ :=
    map_inv (MonoidHom.mk' (loopSection k H A) (loopSection_mul k H A)) g
  refine ⟨fun ⟨τ, hτ, h⟩ ↦ onDisc_toClass_eq_ofSection _ τ hτ _ ?_, fun h ↦ ?_⟩
  · rw [h, ← GrpObj.RightAction.act_mul, hinv, mul_inv_cancel, GrpObj.RightAction.act_one_point]
  · have := SatakeTheory.CoarseFunctor.DiscCover.flat_hopfGroup (k := k) (H := H)
    let Q := SchemeTorsor.trivial (hopfGroup k H) (discOver k A)
    let ν : discOver k A ⟶ Q.tot := lift (𝟙 _) 1
    let t : puncturedDiscOver k A ⟶ Q.tot :=
      lift (puncturedDiscInclusion k A ≫ ν) (loopSection k H A g⁻¹) ≫ Q.act
    have hν : ν ≫ Q.proj = 𝟙 _ := lift_fst _ _
    have ht : t ≫ Q.proj = puncturedDiscInclusion k A ≫ 𝟙 _ :=
      (act_lift_proj _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hν))
    obtain ⟨τ, hτ, h'⟩ := exists_frame_of_map_onDisc (g := 𝟙 A) ht (sourceFrame_proj σ M)
      (by
        rw [CategoryTheory.Functor.map_id]
        exact (onDisc_toClass_eq_ofSection ht ν hν _ rfl).trans h.symm) hν rfl
    refine ⟨τ, hτ, ?_⟩
    rw [puncturedDiscOverMap_id, Category.id_comp] at h'
    rw [← h', ← GrpObj.RightAction.act_mul, hinv, inv_mul_cancel,
      GrpObj.RightAction.act_one_point]

end SatakeTheory.HeckeSlices

end
