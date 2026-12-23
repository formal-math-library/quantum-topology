import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterMapWebs
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelTerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RingDegrees
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordEquiv

/-!
# The complex of a word is the cohomology of the open webs

The complex of a coloured braid word is defined by bimodules. It is the total complex of the
cohomology of the open webs for all levels of the letters. The differentials of the letters are
inverse and direct images for the correspondences between neighbouring levels.

## Main results

* `WebsterWilliamson.LevelWebs.exists_braidComplex_equiv`: the isomorphism. It respects both degrees
  and the classes of the strands at both ends.
-/

open Soergel Soergel.Singular

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

variable {k K : Type} [Field k] [Field K] {T : FlagTheory.{w} k K} (u : T.UnitClass)

namespace LevelWebs

/-- The cohomology of the open web is its ring. -/
def ringEquiv (I : Levels μ w) :
    (levelWeb (∑ r, μ r) μ w I).ring K ≃ₗ[K] T.H ((opened.web I).stack k) :=
  u.ringEquiv (W := levelWeb _ μ w I) (isOpen_openWeb _)

variable (D : T.PivotImage) (G : T.Grading) (hu : ∀ S, u.one S ∈ G.piece S 0)

include hu in
/-- **The complex of a coloured braid word** is the total complex of the cohomology of the open webs
for all levels of the letters. -/
theorem exists_braidComplex_equiv : ∃ e : (braidComplex K μ w).carrier ≃ₗ[K]
      ∀ I : Levels μ w, T.H ((opened.web I).stack k),
    (∀ m, e ((braidComplex K μ w).d m) = levelDiff (opened.letterMap D) (e m)) ∧
    (∀ p b m, m ∈ (braidComplex K μ w).piece p b ↔
      e m ∈ levelPiece (fun I ↦ G.piece ((opened.web I).stack k)) p b) ∧
    ∀ m I x, e m I = ringEquiv u I x →
      (∀ y, e ((braidComplex K μ w).xl y m) I = ringEquiv u I (levelWeb.leftVar K rfl I y * x)) ∧
      ∀ y, e ((braidComplex K μ w).xr y m) I = ringEquiv u I (levelWeb.rightVar K rfl I y * x) := by
  obtain ⟨e, he⟩ := exists_isWordTerms (k := K) (μ := μ) rfl w
  obtain ⟨c, hc⟩ := exists_isLetterMap μ w u D
  obtain ⟨e', h₁, h₂⟩ := he.exists_equiv (ringEquiv u) c hc fun t I J h ↦ by
    rw [Levels.IsStep] at h
    simp only [letterMap, WebsterWilliamson.letterMap]
    split_ifs at h ⊢ <;> rfl
  refine ⟨e', fun m ↦ (h₂ m).symm, fun p b m ↦ (mem_levelPiece_iff e'
    (fun I ↦ G.isInternal _) fun {m p b} hm ↦ ?_).symm, fun m I x hx ↦ ?_⟩
  · refine Submodule.mem_pi.2 fun I _ ↦ ?_
    obtain ⟨r, hr⟩ := h₁ I
    rw [hr]
    split_ifs with hb
    · exact Submodule.smul_mem _ _
        (G.ringEquiv_mem (W := levelWeb _ μ w I) hu _ ((he.mem hm I).1 hb.symm))
    · rw [(he.mem hm I).2 (Ne.symm hb), map_zero, smul_zero]
      exact zero_mem _
  · obtain ⟨r, hr⟩ := h₁ I
    obtain rfl : (r : K) • e m I = x :=
      (ringEquiv u I).injective (((map_smul (ringEquiv u I) (r : K) _).trans (hr m).symm).trans hx)
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · rw [hr, he.xl, mul_smul_comm, map_smul]
      rfl
    · rw [hr, he.xr, mul_smul_comm, map_smul]
      rfl

end LevelWebs

end WebsterWilliamson
