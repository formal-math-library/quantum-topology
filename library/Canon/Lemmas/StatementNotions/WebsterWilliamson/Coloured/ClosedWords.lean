import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.StrandsMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RingDegrees
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordEquiv
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosedHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingEdge
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FiniteCohomology
import Canon.Lemmas.Soergel.Singular.Hochschild.Strands

/-!
# The coloured homology is the cohomology of the closed webs

The complex of a coloured braid word, extended to the polynomials in all strands, is the total
complex of the cohomology of the open webs in which the strands of the outer edges are split. So
its Hochschild homology is the cohomology of the closed webs.

## Main results

* `WebsterWilliamson.LevelWebs.exists_strandsEquiv`: the complex of a word.
* `WebsterWilliamson.LevelWebs.nonempty_colouredHomology_equiv`: the coloured homology.
-/

open Soergel Soergel.Singular

noncomputable section

universe w

namespace WebsterWilliamson.LevelWebs

open QuotientStack

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {k K : Type} [Field k] [Field K]
  {T : FlagTheory.{w} k K} (u : T.UnitClass) (D : T.PivotImage) (G : T.Grading)
  (hu : ∀ S, u.one S ∈ G.piece S 0)

include hu in
/-- **The complex of a coloured braid word**, extended to all strands, is the total complex of the
cohomology of the open webs in which the strands of the outer edges are split. -/
theorem exists_strandsEquiv : ∃ e : (strandsComplex rfl (sum_endColours μ rfl w)
      (braidComplex K μ w)).carrier ≃ₗ[K]
        ∀ I : Levels μ w, T.H (((opened.flagsAt outerEdges).web I).stack k),
    (∀ m, e ((strandsComplex _ _ (braidComplex K μ w)).d m) =
      levelDiff ((opened.flagsAt outerEdges).letterMap D) (e m)) ∧
    (∀ p b m, m ∈ (strandsComplex _ _ (braidComplex K μ w)).piece p b ↔
      e m ∈ levelPiece (fun I ↦ G.piece (((opened.flagsAt outerEdges).web I).stack k)) p b) ∧
    (∀ s m I, e ((strandsComplex _ _ (braidComplex K μ w)).xl s m) I =
      T.mul ((isClosing_closing I).left k s) (e m I)) ∧
    ∀ s m I, e ((strandsComplex _ _ (braidComplex K μ w)).xr s m) I =
      T.mul ((isClosing_closing I).right k s) (e m I) := by
  obtain ⟨e₀, he₀⟩ := exists_isWordTerms (k := K) (μ := μ) rfl w
  obtain ⟨e, he⟩ := he₀.exists_isStrandsTerms
  obtain ⟨c, hc⟩ := exists_isStrandsMap μ w u D
  obtain ⟨e', h₁, h₂⟩ := he.exists_equiv (fun I ↦ u.ringEquiv (isOpen_flagsAt_outerEdges I)) c hc
    fun t I J h ↦ by
      rw [Levels.IsStep] at h
      simp only [letterMap, WebsterWilliamson.letterMap]
      split_ifs at h ⊢ <;> rfl
  refine ⟨e', fun m ↦ (h₂ m).symm, fun p b m ↦ (mem_levelPiece_iff e'
    (fun I ↦ G.isInternal _) fun {m p b} hm ↦ ?_).symm, fun s m I ↦ ?_, fun s m I ↦ ?_⟩
  · refine Submodule.mem_pi.2 fun I _ ↦ ?_
    obtain ⟨r, hr⟩ := h₁ I
    rw [hr]
    split_ifs with hb
    · exact Submodule.smul_mem _ _
        (G.ringEquiv_mem hu (isOpen_flagsAt_outerEdges I) ((he.mem hm I).1 hb.symm))
    · rw [(he.mem hm I).2 (Ne.symm hb), map_zero, smul_zero]
      exact zero_mem _
  · obtain ⟨r, hr⟩ := h₁ I
    refine (hr _).trans (.trans ?_ (congrArg (T.mul ((isClosing_closing I).left k s)) (hr m)).symm)
    refine (congrArg (fun x ↦ r • u.ringEquiv (isOpen_flagsAt_outerEdges I) x) (he.xl s m I)).trans
      (.trans ?_ ((T.mul _).map_smul_of_tower r _).symm)
    exact congrArg (r • ·) (u.mul_ringEquiv (isOpen_flagsAt_outerEdges I) _ _).symm
  · obtain ⟨r, hr⟩ := h₁ I
    refine (hr _).trans (.trans ?_ (congrArg (T.mul ((isClosing_closing I).right k s)) (hr m)).symm)
    refine (congrArg (fun x ↦ r • u.ringEquiv (isOpen_flagsAt_outerEdges I) x) (he.xr s m I)).trans
      (.trans ?_ ((T.mul _).map_smul_of_tower r _).symm)
    exact congrArg (r • ·) (u.mul_ringEquiv (isOpen_flagsAt_outerEdges I) _ _).symm


variable {T' : FlagTheory.{w} k K} {D' : T'.PivotImage} {G' : T'.Grading} {l : ℤ}
  {C : T.KoszulClasses G G' (∑ r, μ r) l}

variable {u D G}

include hu in
/-- **The coloured homology is the cohomology of the closed webs.** -/
theorem nonempty_colouredHomology_equiv (hC : C.RespectsImages D D') (h : endColours w μ = μ)
    {p₀ : ℤ} (hG : ∀ S, ∀ p < p₀, G'.piece S p = ⊥) (i j : ℤ) :
    Nonempty (colouredHomology K μ w h i j l ≃ₗ[K]
      (closed : LevelWebs μ w).homology D' G' j i) := by
  have (I : Levels μ w) (p : ℤ) : Module.Finite K (G'.piece ((closed.web I).stack k) p) :=
    C.finite_piece hu (isOpen_flagsAt_outerEdges I) ((isClosing_closing I).map k) p
  obtain ⟨c, hc⟩ := exists_pieceBound_braidComplex K μ w
  obtain ⟨e, hd, hP, hl, hr⟩ := exists_strandsEquiv (μ := μ) (w := w) u D G hu
  have key := finrank_homology_closed_eq (k := k) D' G' h (b := i) (p₀ := min p₀ (-c))
    (fun I p hp ↦ hG _ p (hp.trans_le (min_le_left _ _)))
    (g := fun p ↦ Module.finrank K (colouredHomology K μ w h i p l)) (fun p hp ↦ ?_)
    (fun p ↦ ?_) j
  · have := finite_colouredHomology K μ w h i j l
    have := finite_levelHomology (f := (closed : LevelWebs μ w).letterMap D')
      (P := fun I ↦ G'.piece ((closed.web I).stack k)) j i
    exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq key.symm
  · have : Subsingleton (colouredHomology K μ w h i p l) :=
      hc.subsingleton_termwiseHomology (colourVarAt μ) (endVarAt μ w h)
      (fun x ↦ (colourWeight_pos μ x).le) l (p := p) (b := i)
        (.inl (by have := hp.trans_le (min_le_right _ _); omega))
    exact Module.finrank_zero_of_subsingleton
  · obtain ⟨e'⟩ := nonempty_homology_equiv_termwiseHomology hC (el := id) (er := id) (fun _ ↦ rfl) e
      hd hP hl hr p i
    exact e'.finrank_eq.symm.trans (finrank_termwiseHomology_strandsComplex h _ hc l p i)

end WebsterWilliamson.LevelWebs
