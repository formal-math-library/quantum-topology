import Canon.Lemmas.LanglandsTheory.GrassmannianModels.PointModel
import Canon.Lemmas.LanglandsTheory.PointsDescend.Roots
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.FirstFrames

/-!
# Points of the Grassmannian descend

A point of the Beilinson–Drinfeld Grassmannian with a square root of its relative determinant comes
from one over a subalgebra of finite type: its chain of bundles does, with the trivialisation, and
then the square root.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Theorem 3.1.3.

## Main results

* `MainEquivalence.exists_grassmannianPoint_descend`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory
  SatakeTheory
open LanglandsTheory.GrassmannianModels
open LanglandsStatement.FactorisationOperation (colour)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}

/-- **Points of the Grassmannian** come from points over subalgebras of finite type. -/
theorem exists_grassmannianPoint_descend (hH : IsReductive k H)
    (A : RootedGrassmannianPoint k H X n) :
    ∃ (a : RootedGrassmannianPoint k H X n) (m : a ⟶ A),
      Algebra.FiniteType k a.point.chain.algebra ∧ Function.Injective m.hom.chain.map.hom := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨S, C, F, hop, hal, hS, hF₁, -, hF⟩ := exists_chain_model hμ A
  have hAp : IsParallel A.point.chain.operation := ⟨A.isHecke, A.not_precedes⟩
  have hC : IsParallel C.operation := (congrArg IsParallel hop).mpr hAp
  obtain ⟨s, hs, hs'⟩ := exists_frame_of_frameDescends F (L := Set.univ) (L' := Set.univ)
    (ChainPoint.startNode hC.isHecke) (ChainPoint.startNode A.isHecke) (t := A.frame) hF
    (lift_nodes_of_eqToHom hop hF₁ hC.isHecke A.isHecke).1.symm
  have h₁ : pushFirstFrame F hC A.isHecke ⟨s, hs⟩ = ⟨A.frame, A.frame_proj⟩ :=
    pullSection_eq_iff.2 (hs' (start_le_lift hC.isHecke A.isHecke hC.not_precedes _))
  have : IsIso F.operation := hF₁ ▸ inferInstance
  obtain ⟨B, m, g, hB, hBt, hinj, hgm, hg⟩ := exists_rootedChainPoint_descend
    (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
    (fun P _ _ _ e => (RunMul.exists_bijective_runCompositeMap hH P e).imp fun _ h => h.2)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e') A.point F
    (hal ▸ (Subalgebra.fg_iff_finiteType S).1 hS)
  have hB' : IsParallel B.chain.operation := (congrArg IsParallel hB).mpr hC
  let t := pushFirstFrame g hC hB'.isHecke ⟨s, hs⟩
  have ht : pushFirstFrame (RootedChainPoint.Hom.chain m) hB' A.isHecke t =
      ⟨A.frame, A.frame_proj⟩ :=
    (pushFirstFrame_pushFirstFrame g _ hC hB' A.isHecke _).trans
      ((congrFun (pushFirstFrame_congr hgm hC A.isHecke) _).trans h₁)
  refine ⟨⟨B, hB.trans (hop.trans A.operation_eq), t.1, t.2⟩, ⟨m, ?_, pullSection_eq_iff.1 ht⟩,
    hBt, hinj⟩
  have h := congrArg ChainPoint.Hom.operation hgm
  change g.operation ≫ (RootedChainPoint.Hom.chain m).operation = F.operation at h
  rw [hg, hF₁] at h
  exact ((eqToHom_comp_iff _ _ _).1 h).trans (eqToHom_trans _ _)

end MainEquivalence

end
