import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.KoszulMoves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelClosing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebComplex

/-!
# The homology of the closed webs of a coloured braid word

The cohomology of the closed webs is the Koszul homology of the cohomology of the open webs, and the
maps of the letters are compatible. So the homology of the complex of the closed webs is that of the
complex of Koszul homologies, which closes the complex of bimodules of the open webs.

## Main results

* `WebsterWilliamson.LevelWebs.nonempty_homology_equiv_termwiseHomology`
-/

open Soergel

noncomputable section

universe w

namespace WebsterWilliamson.LevelWebs

open QuotientStack

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {k K : Type} [Field k] [CommRing K]
  {T₀ T : FlagTheory.{w} k K} {G₀ : T₀.Grading} {G : T.Grading} {l : ℤ}
  {C : T₀.KoszulClasses G₀ G (∑ r, μ r) l} {D₀ : T₀.PivotImage} {D : T.PivotImage}

/-- The maps of the letters respect the classes of the Koszul cycles. -/
theorem letterMap_mem (hC : C.RespectsImages D₀ D) (t : Fin w.length) (I J : Levels μ w)
    {x : Finset (Fin (∑ r, μ r)) → T₀.H (((opened.flagsAt outerEdges).web I).stack k)}
    {y : T.H (((closed.flagsAt closingEdge).web I).stack k)}
    (hx : x ∈ (isClosing_closing I).cycles T₀ l) (hxy : (x, y) ∈ (isClosing_closing I).classes C) :
    (((opened.flagsAt outerEdges).letterMap D₀ t I J).compLeft _ x,
      (closed.flagsAt closingEdge).letterMap D t I J y) ∈ (isClosing_closing J).classes C := by
  unfold LevelWebs.letterMap WebsterWilliamson.letterMap
  split_ifs with ht h h
  · exact (isClosing_closingMove h).raise_mem C hC hx hxy
  · exact zero_mem _
  · exact (isClosing_closingMove h).lower_mem C hx hxy
  · exact zero_mem _

variable {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ} {M : GradedBimoduleComplex K wl wr}
  {el : Fin (∑ r, μ r) → ι} {er : Fin (∑ r, μ r) → κ}

/-- **The homology of the closed webs**, after the strands of the closing edge are split: let the
terms of a complex of bimodules be the cohomology of the open webs. Then the homology of the complex
of the closed webs is that of the complex of the Koszul homologies. -/
theorem nonempty_homology_equiv_termwiseHomology (hC : C.RespectsImages D₀ D)
    (hwl : ∀ s, wl (el s) = 2)
    (e : M.carrier ≃ₗ[K] ∀ I : Levels μ w, T₀.H (((opened.flagsAt outerEdges).web I).stack k))
    (hd : ∀ m, e (M.d m) = levelDiff ((opened.flagsAt outerEdges).letterMap D₀) (e m))
    (hP : ∀ p b m, m ∈ M.piece p b ↔ e m ∈ levelPiece (fun _ ↦ G₀.piece _) p b)
    (hl : ∀ s m I, e (M.xl (el s) m) I = T₀.mul ((isClosing_closing I).left k s) (e m I))
    (hr : ∀ s m I, e (M.xr (er s) m) I = T₀.mul ((isClosing_closing I).right k s) (e m I))
    (p b : ℤ) : Nonempty (M.termwiseHomology el er l p b ≃ₗ[K]
      ((closed : LevelWebs μ w).flagsAt closingEdge).homology D G p b) := by
  refine nonempty_levelHomology_equiv_termwiseHomology hwl e hd hP
    (θ := fun I s ↦ T₀.mul ((isClosing_closing I).left k s) -
      T₀.mul ((isClosing_closing I).right k s))
    (C := fun I ↦ (isClosing_closing I).classes C) (fun s m I ↦ ?_) (fun I ↦ ?_)
    (fun t I J p x hx y hxy ↦ letterMap_mem hC t I J ?_ hxy) p b
  · rw [LinearMap.sub_apply, map_sub, Pi.sub_apply, hl, hr, LinearMap.sub_apply]
  · exact C.isKoszulHomology ((isClosing_closing I).map k)
      ((isOpen_flagsAt_outerEdges I).isOverOpenWeb k)
  · exact ⟨mem_koszulChains.2 fun B ↦ ⟨fun _ ↦ trivial, (mem_koszulChains.1 hx.1 B).2⟩, hx.2⟩

end WebsterWilliamson.LevelWebs
