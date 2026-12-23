/-
One-strand moves between strands with good plans.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellPlanMove
import Canon.Lemmas.Skein.ChebyshevFrobenius.StrandMove

/-!
# One-strand moves between strands with good plans

Two strands of the cube with good plans in a triangular cell (`Skein.KCF.IsPlanStrand`) which
lies in the standard ball and misses the rest of a picture are the two strands of a one-strand
move of the picture (`Skein.KCF.IsStrandMove`): both are, in the coordinates of the cell, strips
which are joined to the flat strip.

* `Skein.KCF.isStrandMove_of_isPlanStrand`: the move in a triangular cell.
* `Skein.KCF.isStrandMove_slab`: the move in a slab between a floor and a ceiling.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery

variable {R : ℝ × ℝ → ℝ × ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}
  {σ₀ σ₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {δ₀ δ₁ : ℝ} {Z : Set (EuclideanSpace ℝ (Fin 3))}

/-- **A one-strand move in a triangular cell.**  Two strands with good plans in a triangular
cell which lies in the standard ball and misses the rest `Z` of the picture are the strands of
a one-strand move. -/
theorem isStrandMove_of_isPlanStrand (hR : ContDiff ℝ ∞ R) (hG : ContDiff ℝ ∞ G)
    (hRinj : Function.Injective R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    (hGz : ∀ p, 0 < fderiv ℝ G p (EuclideanSpace.single 2 1))
    (hsub : triangularChart R G '' standardBall ⊆ standardBall)
    (h₀ : IsPlanStrand R G σ₀ δ₀) (h₁ : IsPlanStrand R G σ₁ δ₁)
    (hZ : Disjoint Z (triangularChart R G '' standardBall)) :
    IsStrandMove (triangularChart R G) σ₀ σ₁ Z := by
  obtain ⟨S₀, hS₀, hΓ₀, hiso₀⟩ := h₀.exists_strip hR hG hRinj hRdet hGz fun j => j.elim0
  obtain ⟨S₁, hS₁, hΓ₁, hiso₁⟩ := h₁.exists_strip hR hG hRinj hRdet hGz fun j => j.elim0
  exact ⟨(isOrientedBall_triangular hR hG hRinj hRdet hGz).1, hsub, hZ,
    S₀, S₁, _, hS₀, hS₁, hiso₀.trans hiso₁.symm, hΓ₀, hΓ₁⟩

variable {f g : ℝ × ℝ → ℝ}

/-- **A one-strand move in a slab.**  Two strands with good plans in the slab over the plan `R`
between a floor `f` and a ceiling `g`, which lies in the standard ball and misses the rest `Z`
of the picture, are the strands of a one-strand move. -/
theorem isStrandMove_slab (hR : ContDiff ℝ ∞ R) (hRinj : Function.Injective R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfg : ∀ q, f q < g q)
    (hsub : triangularChart R (betweenHeight (f ∘ R) (g ∘ R)) '' standardBall ⊆ standardBall)
    (h₀ : IsPlanStrand R (betweenHeight (f ∘ R) (g ∘ R)) σ₀ δ₀)
    (h₁ : IsPlanStrand R (betweenHeight (f ∘ R) (g ∘ R)) σ₁ δ₁)
    (hZ : Disjoint Z (triangularChart R (betweenHeight (f ∘ R) (g ∘ R)) '' standardBall)) :
    IsStrandMove (triangularChart R (betweenHeight (f ∘ R) (g ∘ R))) σ₀ σ₁ Z := by
  refine isStrandMove_of_isPlanStrand hR (contDiff_betweenHeight (hf.comp hR) (hg.comp hR))
    hRinj hRdet (fun p => ?_) hsub h₀ h₁ hZ
  rw [fderiv_betweenHeight_single (hf.comp hR) (hg.comp hR)]
  have := hfg (R (p 0, p 1))
  simp only [Function.comp_apply]
  linarith

end Skein.KCF
