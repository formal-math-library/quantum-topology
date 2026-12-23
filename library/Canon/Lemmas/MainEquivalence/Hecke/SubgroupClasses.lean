import Canon.Lemmas.MainEquivalence.Hecke.InducedClass
import Canon.Lemmas.MainEquivalence.Hecke.SeveralPoints
import Canon.Lemmas.MainEquivalence.Hecke.SubgroupArcs
import Canon.Lemmas.SatakeTheory.PointWindow.LevelClass

/-!
# Classes of modifications for a closed subgroup

A modification of a bundle for a closed subgroup has the class of a loop of the subgroup if the
induced modification for the group has the class of this loop.

## Main result

* `SatakeTheory.MainEquivalence.hasClass_of_induced`
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {J : Ideal H} [J.IsHopfIdeal k]
  [Algebra.FinitePresentation k (H ⧸ J)]
  {P : BunPoint X (hopfGroup k (H ⧸ J))} {I : Type u} [Fintype I] {A : CommAlgCat.{u} k}

/-- **Classes for a closed subgroup** are determined by those for the group, among classes of
loops. -/
theorem hasClass_of_induced {F : I → FramedPoint P} (hF : AreApart fun i => (F i).point)
    {M : Modification A (fun i => (F i).point) P.torsor} {i : I}
    {g g' : LoopGroup k (H ⧸ J) A} (hg : (F i).HasClass M (loopTorsorClass k (H ⧸ J) A g))
    (hg' : ((F i).induced (groupMap (Bialgebra.Quotient.mkBialgHom (R := k) J))).HasClass
      (M.induced (groupMap (Bialgebra.Quotient.mkBialgHom (R := k) J)))
        (loopTorsorClass k H A (subgroupPoints J g'))) :
    (F i).HasClass M (loopTorsorClass k (H ⧸ J) A g') := by
  obtain ⟨a, ha⟩ := OneLabel.loopTorsorClass_eq_iff.1 ((existsUnique_hasClass (fun i =>
    (F i).induced _) hF (M.induced _) i).unique hg.induced hg')
  obtain ⟨a', ha'⟩ := mem_range_toLoopGroup_of_subgroupPoints (g := g⁻¹ * g')
    ⟨a, by rw [map_mul, map_inv]; exact eq_inv_mul_of_mul_eq ha⟩
  rwa [← OneLabel.loopTorsorClass_eq_iff.2 ⟨a', by rw [ha', mul_inv_cancel_left]⟩]

end SatakeTheory.MainEquivalence

end
