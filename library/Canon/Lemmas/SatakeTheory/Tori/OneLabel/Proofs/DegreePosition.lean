import Canon.Lemmas.LanglandsTheory.Tori.Position
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionDegree
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CocharacterCoordinates
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LocalPoints

/-!
# The position of a modification from its degrees

For a torus the position of a rational modification is the difference of the degrees of its two
bundles along the coordinates.

## Main results

* `SatakeTheory.Tori.exists_hasPositionShape`: a rational point of the Grassmannian has a position.
* `SatakeTheory.Tori.hasPositionShape_of_degrees`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open AlgebraicGeometry.SchemeTorsor LanglandsSpectral SatakeTheory.HeckeKernel

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ} {C : RootedGrassmannianPoint k H X 0}

/-- **A rational point of the Grassmannian of a torus has a position.** -/
theorem exists_hasPositionShape (hT : Function.Injective P.torus)
    (e : k ≃ₐ[k] C.point.chain.algebra) : ∃ l, HasPositionShape C P l := by
  have : IsDomain C.point.chain.algebra := e.symm.toMulEquiv.isDomain _
  obtain ⟨s, hs⟩ := exists_disc_section (C.point.chain.discOn Set.univ) (punctured_discOn C) e
    (C.point.chain.torsor ((ChainPoint.endNode C.isHecke).around Set.univ))
  obtain ⟨b, hb, -⟩ := ChainMoves.existsUnique_isMove C.startNode_le_offNode
    ((ChainPoint.endNode C.isHecke).around_le_offPoints _) C.frame_proj hs
  obtain ⟨g, hg, l, hl⟩ := exists_positionShape_of_isMove hT hs hb ⊥
  exact ⟨l, hl C (𝟙 C) ((isUnit_map_iff e.symm g).1 (isUnit_iff_ne_zero.2 fun h =>
    hg ((EmbeddingLike.map_eq_zero_iff (f := e.symm)).1 h)))⟩

variable {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {τ : ColourOperation.{u + 1}}
  {e' : C.point.chain.operation = ColourOperation.toFactorisation.obj τ}
  (x : CrossChain A ⟨τ, C.point.chain, e'⟩)
  [IsReduced (testScheme A.algebra).left] [Subsingleton (testScheme A.algebra).left]
  {c₀ c₁ : GlobalCut A.operation}
  (h₀ : c₀.1 ≤ x.operation.lift (ColourChain.node ⟨τ, C.point.chain, e'⟩
    ((ChainPoint.startNode C.isHecke).around Set.univ)))
  (h₁ : c₁.1 ≤ x.operation.lift (ColourChain.node ⟨τ, C.point.chain, e'⟩
    ((ChainPoint.endNode C.isHecke).around Set.univ)))
  {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {n d : Fin r → ℤ}

include h₀ h₁ in
/-- **For a torus the position is the difference of the degrees** along the coordinates. -/
theorem hasPositionShape_of_degrees (hT : Function.Injective P.torus)
    (e : k ≃ₐ[k] C.point.chain.algebra)
    (hn : ∀ i, P.cocharacterHom l (coordinate f i (.single 1 1)) = AddMonoidAlgebra.single (n i) 1)
    (hd : ∀ i, HasFibreDegree (characterTorsor (coordinate f i) (cutWhole A c₀)).characterLine
      (d i + n i))
    (hd' : ∀ i, HasFibreDegree (characterTorsor (coordinate f i) (cutWhole A c₁)).characterLine
      (d i)) : HasPositionShape C P l := by
  have : Nontrivial C.point.chain.algebra := e.symm.surjective.nontrivial
  obtain ⟨l', hl⟩ := exists_hasPositionShape hT e
  obtain rfl : l = l' := cocharacter_ext f fun i => by
    obtain ⟨m, hm⟩ := exists_pairing (P := P) l' (coordinate f i)
    rw [hn, hm, add_left_cancel (degree_eq_add_of_shape x h₀ h₁ hl hm (hd i) (hd' i))]
  exact hl

end SatakeTheory.Tori

end
