import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.InverseComposite

/-!
# A formal map of the inverse of a first or second move followed by one of the move

The inclusion of a first or second move is that of a retract, and Bar-Natan's map back splits it;
so that map followed by it is homotopic to the identity: the inverse maps are homotopy inverses.

## Main results

* `Canon.LinkHomology.ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_inverse_comp_one`,
  `Canon.LinkHomology.ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_inverse_comp_two`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory VirtualTangleDiagram

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'}
  {ψ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD}

/-- Where entries split after `ψ`, after `ψ ≫ φ` they are those of `φ`. -/
theorem sum_comp_inverse_comp {r : ℤ} {B : (ofLinkDiagram D).Layer r}
    (E : ∀ A : (ofLinkDiagram D').Layer r, StateHom k hD hD' (layerState B) (layerState A))
    (h : ∀ B₁, ∑ A, E A ≫ chainEntry k hD' hD ψ r A B₁ = chainEntry k hD hD (𝟙 _) r B B₁)
    (B' : (ofLinkDiagram D').Layer r) :
    ∑ A, E A ≫ chainEntry k hD' hD' (ψ ≫ φ) r A B' = chainEntry k hD hD' φ r B B' := by
  simp only [chainEntry_comp, Preadditive.comp_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun C _ => ?_).trans
    (sum_chainEntry_id_comp (fun C => chainEntry k hD hD' φ r C B') B)
  rw [← h C, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun A _ => (Category.assoc _ _ _).symm

/-- A splitting followed by the inclusion of a retract is homotopic to the identity. -/
theorem nonempty_homotopy_comp_of_split
    (R : DeformationRetraction (edgeMatrix k hD') (edgeMatrix k hD))
    (hR : IsDegreeZero k hD hD' R.g)
    (hφ : ∀ r B B', chainEntry k hD hD' φ r B B' = R.g (layerState B) (layerState B'))
    (hψ : ∀ r B B₁, ∑ A, R.g (layerState B) (layerState A) ≫ chainEntry k hD' hD ψ r A B₁ =
      chainEntry k hD hD (𝟙 _) r B B₁) : Nonempty (Homotopy (ψ ≫ φ) (𝟙 _)) := by
  classical
  refine nonempty_homotopy_of_comp_left R fun i r B' => ?_
  by_cases hi : (ofLinkDiagram D).stateDegree i = r
  · let B : (ofLinkDiagram D).Layer r := ⟨i, hi⟩
    show ∑ A, R.g (layerState B) (layerState A) ≫ chainEntry k hD' hD' (ψ ≫ φ) r A B' =
      ∑ A, R.g (layerState B) (layerState A) ≫ chainEntry k hD' hD' (𝟙 _) r A B'
    exact ((sum_comp_inverse_comp _ (fun B₁ => hψ r B B₁) B').trans (hφ r B B')).trans
      (sum_comp_chainEntry_id (fun A : (ofLinkDiagram D').Layer r =>
        (R.g (layerState B) (layerState A) : StateHom k hD hD' (layerState B) (layerState A)))
          B').symm
  · refine Finset.sum_congr rfl fun A _ => ?_
    have h0 := hR i A.1 fun e => hi ((e.trans (add_zero _)).symm.trans A.2)
    exact ((congrArg (· ≫ _) h0).trans Limits.zero_comp).trans
      ((congrArg (· ≫ _) h0).trans Limits.zero_comp).symm

namespace ReidemeisterMove.IsFormalMoveMap

/-- A formal map of the inverse of a first move followed by one of the move is homotopic to the
identity. -/
theorem nonempty_homotopy_inverse_comp_one {M : ReidemeisterOneData D D'}
    (hφ : (one M).IsFormalMoveMap k hD hD' φ) (hψ : (one M).IsFormalInverseMoveMap k hD hD' ψ) :
    Nonempty (Homotopy (ψ ≫ φ) (𝟙 _)) := by
  obtain ⟨R, ⟨hg, -⟩, -, -, he⟩ := M.exists_retraction k hD hD'
  exact nonempty_homotopy_comp_of_split R hg (fun r B B' => (hφ r B B').trans (he _ _).symm)
    fun r B B₁ => (Finset.sum_congr rfl fun A _ => congrArg (· ≫ _) (he _ _)).trans
      (hψ.split_one r B B₁)

/-- A formal map of the inverse of a second move followed by one of the move is homotopic to the
identity. -/
theorem nonempty_homotopy_inverse_comp_two {M : ReidemeisterTwoData D D'}
    (hφ : (two M).IsFormalMoveMap k hD hD' φ) (hψ : (two M).IsFormalInverseMoveMap k hD hD' ψ) :
    Nonempty (Homotopy (ψ ≫ φ) (𝟙 _)) := by
  obtain ⟨R, ⟨hg, -⟩, -, -, he⟩ := M.exists_retraction k hD hD'
  exact nonempty_homotopy_comp_of_split R hg (fun r B B' => (hφ r B B').trans (he _ _).symm)
    fun r B B₁ => (Finset.sum_congr rfl fun A _ => congrArg (· ≫ _) (he _ _)).trans
      (hψ.split_two r B B₁)

end ReidemeisterMove.IsFormalMoveMap

end Canon.LinkHomology
