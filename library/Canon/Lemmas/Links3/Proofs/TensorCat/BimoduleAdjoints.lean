import Canon.Lemmas.Links3.Proofs.TensorCat.BimoduleAdjunction

/-!
# Adjoints of centred bimodules

A centred bimodule category has adjoints, in the sense of `Canon.CenteredBimodule.HasAdjoints`,
when it is a left adjoint and a right adjoint of centred bimodule categories.  This agrees with the
official adjunctions `BraidedDualizability.BimoduleAdjunction` in the whole Morita 4-category of
braided tensor categories.

## Main results

* `Published3.Links.BimoduleAdjoints.hasAdjoints_iff`: a centred bimodule category has adjoints in
  one sense exactly when it has them in the other.
-/

open PrTensor BraidedDualizability

open Canon.Bridge.PrTensorCells

universe u

namespace Published3.Links.BimoduleAdjoints

/-- **Adjoints of centred bimodules.**  A centred bimodule category has adjoints exactly when it has
a right adjoint and a left adjoint for the official adjunctions. -/
theorem hasAdjoints_iff {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}
    (M : CenteredBimod C D) :
    (centered M).HasAdjoints ↔
      (∃ N : CenteredBimod D C, Nonempty (BimoduleAdjunction (⊤ : SubBrTens k)
        (X := ⟨A, trivial⟩) (Y := ⟨B, trivial⟩) (C := ⟨C, trivial⟩) (D := ⟨D, trivial⟩)
        ⟨M, trivial⟩ ⟨N, trivial⟩)) ∧
      ∃ N : CenteredBimod D C, Nonempty (BimoduleAdjunction (⊤ : SubBrTens k)
        (X := ⟨A, trivial⟩) (Y := ⟨B, trivial⟩) (C := ⟨D, trivial⟩) (D := ⟨C, trivial⟩)
        ⟨N, trivial⟩ ⟨M, trivial⟩) := by
  have h {C D : CentralAlg A B} (M : CenteredBimod C D) (N : CenteredBimod D C) :=
    BimoduleAdjunction.nonempty_bimoduleAdjunction_iff_centered M N
  constructor
  · rintro ⟨⟨N, hN⟩, P, hP⟩
    obtain ⟨N, rfl⟩ := BimoduleAdjoints.exists_centered_eq N
    obtain ⟨P, rfl⟩ := BimoduleAdjoints.exists_centered_eq P
    exact ⟨⟨N, (h M N).2 hN⟩, P, (h P M).2 hP⟩
  · exact fun ⟨⟨N, hN⟩, P, hP⟩ => ⟨⟨_, (h M N).1 hN⟩, _, (h P M).1 hP⟩

end Published3.Links.BimoduleAdjoints
