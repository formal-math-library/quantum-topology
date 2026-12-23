import Canon.Lemmas.Links3.Proofs.QuantumInvariant.BrodaLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FirstBetti
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.NodeValue
import Canon.ReshetikhinTuraev.ColourSum

/-!
# Nullities and sums over colourings in the calculus of handles

For the dichromatic invariant of a four-manifold the proofs count the 1-handles by the nullity of a
linking matrix and evaluate a framed link in the 3-sphere with a weight for each colour of each
component.  The first number is the official nullity.  The second is the official sum over the
colourings when the weights are the dimensions of the simple objects.

## Main results

* `Published3.Links.HandleSums.oneHandleCount_eq`: the number of 1-handles.
* `Published3.Links.HandleSums.isColourSum_iff`: the sum over the colourings.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped Manifold

namespace Published3.Links.HandleSums

/-- **The number of 1-handles** read on a framed link is the nullity of the linking matrix of the
framed link of the 3-sphere that it gives, with any numbering of its components. -/
theorem oneHandleCount_eq {F : Canon.SpatialFramedLink} {n : ℕ} (e : Fin n ≃ Fin F.numComponents) :
    HandleCalculus.oneHandleCount F =
      Knot.linkingNullity (Knot.IntFramedLink.ofPeriodOne F e).toSphere := by
  rw [← BrodaLink.linkingNullity_eq, Canon.SpatialFramedLink.linkingNullity,
    Canon.rank_map_intCast]
  exact congrArg _ (Canon.IntegralForm.sigPos_add_sigPos_neg_eq_rank F.isSymm_linkingMatrix)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFusionCategory k C]
  [Finite (Canon.SimpleClass C)]

open TensorCat in
/-- **The sum over the colourings.**  With the dimensions of the simple objects as weights on every
component, the weighted sum of a framed link in the 3-sphere is the only scalar that is its
colour sum for the family of the simple objects, one from each class. -/
theorem isColourSum_iff [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out]
    {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (z : k) :
    ReshetikhinTuraev.IsColourSum k (otherTwist C) (fun a : SimpleClass C => a.out) L z ↔
      z = HandleCalculus.linkSum (fun _ (s : Canon.SimpleClass C) => Canon.qdim k s.rep) L := by
  obtain ⟨F, a, hF⟩ := HandleCalculus.exists_spatialModel L
  obtain ⟨d, hd⟩ := F.exists_isNumberedDiagram
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w},
      Braid.IsFramedClosure w L e → ReshetikhinTuraev.braidClosureValue.kirbySum k (otherTwist C)
        (fun a : SimpleClass C => a.out) w =
          HandleCalculus.linkSum (fun _ (s : Canon.SimpleClass C) => Canon.qdim k s.rep) L := by
    rintro n w e ⟨f, L₁, hf, hiso, he, hfr⟩
    rw [HandleCalculus.linkSum_eq _ hF hd]
    refine BrodaLink.kirbySum_eq_colouringSum (F := F) a k (f := e)
      ⟨f, L₁, hf, hF.isotopic.symm.trans hiso, he, fun i => (hF.framing i).symm.trans (hfr i)⟩
      hd.isComponentLabelled hd.representsFramed
  refine ⟨?_, ?_⟩
  · rintro ⟨-, n, w, e, hw, rfl⟩
    exact key hw
  · rintro rfl
    obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
    exact ⟨isRibbon_otherTwist C, n, w, e, hw, (key hw).symm⟩

end Published3.Links.HandleSums
