import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChildLevels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.MovedDemotion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage.Taut

/-!
# Levels in a window along the stages of a decomposition

Children along sheets and demotions keep levels in a window up to moves that fix the knot, as long
as something is left to fill.

## Main results

* `Canon.Sutured.hasMovedLevels_of_stage`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {K : Knot} {W : Window K} {P Q : Piece SphereThree} {φ : SphereThree → ℂ}

/-- A piece has filled sutures when a child has. -/
theorem Piece.IsChild.filled_nonempty (hP : P.IsChild φ Q) (hf : Q.filled.Nonempty) :
    P.filled.Nonempty := by
  obtain ⟨ε, -, -, -, -, hfill⟩ := hP
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, -, hy⟩ := (hfill x (Q.filled_subset hx)).1 hx
  rcases hy with hy | ⟨-, c, -, -, -, -, hc, -⟩
  exacts [⟨y, hy⟩, ⟨_, hc 1⟩]

/-- **Levels along stages.** A stage with filled sutures has moved levels when the first piece
has. -/
theorem hasMovedLevels_of_stage {P₀ : Piece SphereThree} (ht : P₀.IsTaut)
    (hlev : HasMovedLevels W P₀) (hP : IsStage P₀ P) (hf : P.filled.Nonempty) :
    HasMovedLevels W P := by
  induction hP with
  | refl => exact hlev
  | @child R R' χ hR hs hm hn hb htaut hsut hc ih =>
    have hfR := Piece.IsChild.filled_nonempty hc hf
    obtain ⟨Ψ, R₁, hΨ, hsame, hlev₁⟩ := ih hfR
    obtain ⟨Ψ', R₂, hΨ', hsame', hlev₂⟩ := hlev₁.exists_children hsame ((hR.isTaut ht).comap Ψ)
      (hs.comap Ψ) (hm.comap Ψ) (hn.comap Ψ) (hb.comap Ψ) (fun S hS => by
        have hc' := hS.comap (hs.comap Ψ) Ψ.symm
        rw [Piece.comap_comap_symm, show (χ ∘ Ψ) ∘ Ψ.symm = χ from
          funext fun y => congrArg χ (Ψ.apply_symm_apply y)] at hc'
        have h' := (htaut _ hc').comap Ψ
        rwa [Piece.comap_symm_comap] at h') (fun S hS => by
        have hc' := hS.comap (hs.comap Ψ) Ψ.symm
        rw [Piece.comap_comap_symm, show (χ ∘ Ψ) ∘ Ψ.symm = χ from
          funext fun y => congrArg χ (Ψ.apply_symm_apply y)] at hc'
        exact nonempty_of_nonempty_preimage (f := Ψ.symm) (hsut (S.comap Ψ.symm) hc'))
      (hfR.preimage Ψ.toHomeomorph.surjective) (hc.comap hs Ψ)
    refine ⟨Ψ'.trans Ψ, R₂, fun x hx => ?_, ?_, hlev₂⟩
    · show Ψ (Ψ' x) = x
      rw [hΨ' x hx, hΨ x hx]
    · rw [← Piece.comap_comap]; exact hsame'
  | demote hR hd ih =>
    exact (ih (hf.mono hd.2.2.subset)).of_isDemotion (hR.isTaut ht) hf hd

end Canon.Sutured

end
