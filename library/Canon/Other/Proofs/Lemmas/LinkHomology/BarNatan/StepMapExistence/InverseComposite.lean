import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.StepUniqueness

/-!
# A formal map of a move followed by one of its inverse

The composite of any formal map of a Reidemeister move with any formal map of the inverse move
agrees with the identity on the states that span the common retract, so it is homotopic to it.

## Main results

* `Canon.LinkHomology.ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory VirtualTangleDiagram

variable {k : Type*} [CommRing k] {D D' D'' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {hD'' : (ofLinkDiagram D'').IsPlanar}

/-- The entries of a composite. -/
theorem chainEntry_comp (φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD')
    (ψ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D'').bracket k hD'') (r : ℤ)
    (B : (ofLinkDiagram D).Layer r) (B'' : (ofLinkDiagram D'').Layer r) :
    chainEntry k hD hD'' (φ ≫ ψ) r B B'' =
      ∑ A, chainEntry k hD hD' φ r B A ≫ chainEntry k hD' hD'' ψ r A B'' :=
  Mat_.comp_apply (φ.f r) (ψ.f r) B B''

/-- A sum of entries against the identity is the entry there. -/
theorem sum_comp_chainEntry_id {r : ℤ} {S : Finset (Fin D''.numCrossings)}
    (x : ∀ A : (ofLinkDiagram D).Layer r, StateHom k hD'' hD S (layerState A))
    (B : (ofLinkDiagram D).Layer r) :
    ∑ A, x A ≫ chainEntry k hD hD (𝟙 _) r A B = x B := by
  classical
  let X := ((ofLinkDiagram D).bracket k hD).X r
  refine (Finset.sum_eq_single B (fun A _ hA => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · exact (congrArg (x A ≫ ·) (Mat_.id_apply_of_ne X A B hA)).trans Limits.comp_zero
  · exact (congrArg (x B ≫ ·) (Mat_.id_apply_self X B)).trans (Category.comp_id _)

/-- A sum of entries of the identity against others is the entry there. -/
theorem sum_chainEntry_id_comp {r : ℤ} {S : Finset (Fin D''.numCrossings)}
    (x : ∀ A : (ofLinkDiagram D).Layer r, StateHom k hD hD'' (layerState A) S)
    (B : (ofLinkDiagram D).Layer r) :
    ∑ A, chainEntry k hD hD (𝟙 _) r B A ≫ x A = x B := by
  classical
  let X := ((ofLinkDiagram D).bracket k hD).X r
  refine (Finset.sum_eq_single B (fun A _ hA => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · exact (congrArg (· ≫ x A) (Mat_.id_apply_of_ne X B A (Ne.symm hA))).trans Limits.zero_comp
  · exact (congrArg (· ≫ x B) (Mat_.id_apply_self X B)).trans (Category.id_comp _)

/-- A formal map of a move followed by one of its inverse is homotopic to the identity. -/
theorem ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp {m : ReidemeisterMove D D'}
    {φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'}
    {ψ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD}
    (hφ : m.IsFormalMoveMap k hD hD' φ) (hψ : m.IsFormalInverseMoveMap k hD hD' ψ) :
    Nonempty (Homotopy (φ ≫ ψ) (𝟙 _)) := by
  classical
  cases m with
  | one M =>
    exact ⟨Homotopy.ofEq (eq_of_chainEntry_eq fun r B B₁ => (chainEntry_comp φ ψ r B B₁).trans
      ((Finset.sum_congr rfl fun A _ => congrArg (· ≫ _) (hφ r B A)).trans
        ((hψ : (one M).IsFormalInverseMoveMap k hD hD' ψ).split_one r B B₁)))⟩
  | two M =>
    exact ⟨Homotopy.ofEq (eq_of_chainEntry_eq fun r B B₁ => (chainEntry_comp φ ψ r B B₁).trans
      ((Finset.sum_congr rfl fun A _ => congrArg (· ≫ _) (hφ r B A)).trans
        ((hψ : (two M).IsFormalInverseMoveMap k hD hD' ψ).split_two r B B₁)))⟩
  | three M =>
    obtain ⟨Z, dZ, R, R', -, -, -, hZ⟩ := M.exists_retraction_pair k hD hD'
    refine nonempty_homotopy_of_rows R M.InSummand _ (fun B A hB hne => ?_)
      (fun z => (hZ z).imp fun _ h => h.1) fun r B B₁ hB => ?_
    · cases hl : M.leftLink B A with
      | none => rfl
      | some l =>
        exact absurd (congrArg (fun n : ℕ => (n : ℤ) - _)
          ((M.card_eq_of_link hB).1 A fun e => Option.some_ne_none l (hl.symm.trans e))) hne
    · refine Eq.trans ?_ ((hψ r B B₁ hB).trans (sum_comp_chainEntry_id (fun A =>
        linkEntry k hD hD (layerState B) (layerState A)
          (M.leftLink (layerState B) (layerState A))) B₁).symm)
      simp only [chainEntry_comp, Preadditive.comp_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A' _ => ?_
      rw [← hφ r B A' hB, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun A _ => (Category.assoc _ _ _).symm
  | mirrorThree M =>
    obtain ⟨Z, dZ, R, R', -, -, -, hZ⟩ := M.exists_mirror_retraction_pair k hD hD'
    refine nonempty_homotopy_of_columns (hE := hD) R (fun J => M.InSummand Jᶜ)
      (fun A J => mirrorEntry k hD hD A J (M.leftLink Jᶜ Aᶜ)) (fun A J hJ hne => ?_)
      (fun z => (hZ z).imp fun _ h => h.1) fun r B J hJ => ?_
    · cases hl : M.leftLink Jᶜ Aᶜ with
      | none => simp [mirrorEntry, linkEntry]
      | some l =>
        have hc : Aᶜ.card = Jᶜ.card := (M.card_eq_of_link hJ).1 _ fun e =>
          Option.some_ne_none l (hl.symm.trans e)
        rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin] at hc
        have h₁ := Finset.card_le_univ A
        have h₂ := Finset.card_le_univ J
        rw [Fintype.card_fin] at h₁ h₂
        refine absurd (congrArg (fun n : ℕ => (n : ℤ) - _) (?_ : A.card = J.card)) hne
        change D.numCrossings - A.card = D.numCrossings - J.card at hc
        change A.card ≤ D.numCrossings at h₁
        omega
    · refine Eq.trans ?_ ((hφ r B J hJ).trans (sum_chainEntry_id_comp (fun A =>
        mirrorEntry k hD hD (layerState A) (layerState J)
          (M.leftLink (oppositeState J) (oppositeState A))) B).symm)
      simp only [chainEntry_comp, Preadditive.sum_comp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A' _ => ?_
      refine Eq.trans ?_ (congrArg (chainEntry k hD hD' φ r B A' ≫ ·) (hψ r A' J hJ))
      rw [Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun A _ => Category.assoc _ _ _

end Canon.LinkHomology
