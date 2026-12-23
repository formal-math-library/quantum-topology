/-
Closed braids in the framed skein of the annulus as classes of loops of configurations.
-/
import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.Braid.ConfLoop.Jump
import Canon.Lemmas.Homfly.FramedSkein.LoopBands

/-!
# The closed braid of a word and loops of configurations

The bands of any loop of configurations that reads a word give, in the framed skein of the
thickened annulus, the closed braid of the word.  So the closed braid depends on the braid of the
word alone and does not change when the word is rotated.

## Main results

* `SkeinStructure.AnnulusClosure.loopClass_eq_of_readsOn`: a loop that reads a word has the class
  of its closed braid.
* `SkeinStructure.AnnulusClosure.closure_eq_mk_band`: the closure as the bands of such a loop.
* `SkeinStructure.AnnulusClosure.closure_congr`,
  `SkeinStructure.AnnulusClosure.closure_append_comm`:
  dependence on the braid, and rotation.
-/

noncomputable section

namespace SkeinStructure.AnnulusClosure

open Set Braid Braid.ClosedBraid Skein Homfly
open scoped Manifold ContDiff

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- A loop of configurations that reads a word over one turn has the class of the closed braid of
the word. -/
theorem loopClass_eq_of_readsOn (h : IsConfLoop π r z) {w : List (Fin (n - 1) × Bool)}
    {ι : Fin n ≃ Fin n} (hread : ReadsOn r z w ι 0 (2 * Real.pi)) :
    LoopBands.loopClass h = LoopBands.wordClass w := by
  have hh := ConfHomotopic.refl h
  have hread₁ := hread.relabel ι
  rw [Equiv.symm_trans_self] at hread₁
  have hc₁ := h.relabel ι
  rw [ReadsOn.trans_trans_eq_strandPerm hh hread] at hc₁
  obtain ⟨Φ, hΦ, hΦs, hhom⟩ :=
    ReadsOn.confHomotopic hc₁ (isConfLoop_strandPos w) hread₁ (readsOn_strandPos w)
  have hhom' := hhom.trans
    (ConfHomotopic.comp_reparam (isConfLoop_strandPos w) hΦ hΦs).symm
  exact (LoopBands.loopClass_relabel h ι hc₁).symm.trans
    (LoopBands.loopClass_eq_of_confHomotopic hhom' hc₁ (isConfLoop_strandPos w))

variable {R : Type*} [CommRing R] (a z₀ δ : R)

/-- **The closure through a loop.**  If a loop of configurations is homotopic to one that reads
the word, its bands of a good width through base slots are the closed braid of the word. -/
theorem closure_eq_mk_band {r' z' : Fin n → ℝ → ℝ} (h : IsConfLoop π r z)
    (hh : ConfHomotopic π r z r' z') {w : List (Fin (n - 1) × Bool)} {ι : Fin n ≃ Fin n}
    (hread : ReadsOn r' z' w ι 0 (2 * Real.pi)) {ε : ℝ} (hε : LoopBands.IsWidth r z ε) {m : ℕ}
    {f : Fin m → Fin n} (hf : LoopBands.IsBase π f) :
    FramedAnnulus.closure a z₀ δ w =
      FramedSkein.mk (thickenedOrientation annulusOrientation) a z₀ δ
        (fun c => LoopBands.band π r z ε (f c)) (LoopBands.isBandFamily h hε hf) :=
  FramedSkein.mk_congr _ a z₀ δ ((LoopBands.mk_band_eq_wordClass w).trans
    (((LoopBands.mk_eq_loopClass h hε hf).trans
      ((LoopBands.loopClass_eq_of_confHomotopic hh h hh.isConfLoop_right).trans
        (loopClass_eq_of_readsOn hh.isConfLoop_right hread))).symm))

/-- The closure depends only on the braid of the word. -/
theorem closure_congr {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    FramedAnnulus.closure a z₀ δ w = FramedAnnulus.closure a z₀ δ w' :=
  FramedSkein.mk_congr _ a z₀ δ (LoopBands.mk_band_eq_of_mk_eq h)

/-- The closure of a product of two words does not depend on their order. -/
theorem closure_append_comm (u v : List (Fin (n - 1) × Bool)) :
    FramedAnnulus.closure a z₀ δ (u ++ v) = FramedAnnulus.closure a z₀ δ (v ++ u) :=
  FramedSkein.mk_congr _ a z₀ δ ((LoopBands.mk_band_eq_wordClass _).trans
    ((BraidGroup.wordInvariant_rotate LoopBands.wordClass LoopBands.wordClass_rotate u v).trans
      (LoopBands.mk_band_eq_wordClass _).symm))

end SkeinStructure.AnnulusClosure
