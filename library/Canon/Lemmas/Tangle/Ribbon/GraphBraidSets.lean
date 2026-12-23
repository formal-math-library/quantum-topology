/-
A framed tangle with the oriented image and the framing of a braid of graphs belongs to the
class of the braid.
-/
import Canon.Lemmas.Tangle.GraphBraid.Product
import Canon.Lemmas.Tangle.GraphBraid.Circles
import Canon.Lemmas.Tangle.GraphBraid.Levels
import Canon.Lemmas.Tangle.MorseTransfer
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.FramedClass
import Canon.Lemmas.Tangle.WordExamples

/-!
# Braids of graphs given by their sets

The classes of braids of graphs are computed for the parametrised tangles
`FramedTangleB.graphBraid`. A framed tangle that comes out of a cut of a larger tangle is known
only through its box, its oriented image and its framing. This file shows that these determine
the class:

* `TangleB.IsGraphBraid.eq_of_orientedCarrier_eq`: a tangle with the oriented image of a braid
  of `n` graphs has `n` arcs and no closed component;
* `TangleB.FramedHom.IsClassOf.of_graphBraid_sets`: a framed tangle with the box, the oriented
  image and the framing of a braid of graphs is a member of every class of which the braid is a
  member.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ}

/-- A tangle in the box of a braid of `n` graphs, with the oriented image of the braid, has `n`
arcs and no closed component. -/
theorem IsGraphBraid.eq_of_orientedCarrier_eq (h : IsGraphBraid W H P) (d : Fin n → Bool)
    {a k : ℕ} {X : TangleB a k} (hw : X.width = W) (hh : X.height = H)
    (hoc : X.orientedCarrier = ⋃ i, Curve.graphRays H (P i) (d i)) : a = n ∧ k = 0 := by
  have hH := h.height_pos
  have hoc' : (h.tangle d).orientedCarrier = X.orientedCarrier :=
    (h.orientedCarrier_tangle d).trans hoc.symm
  have hcar : X.carrier = (h.tangle d).carrier := by
    rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, hoc']
  have hk : k = 0 := h.eq_zero_of_carrier_subset (T := X) fun p hp => by
    rw [hcar] at hp
    obtain ⟨i, z, hz, rfl⟩ := (h.mem_carrier_tangle d).1 hp
    exact ⟨hz, i, rfl⟩
  have hinj0 : ∀ i k, (P i 0).1 = (P k 0).1 → i = k := fun i k e =>
    h.inj i k 0 ⟨le_rfl, hH.le⟩ (Prod.ext e ((h.bot i).trans (h.bot k).symm))
  have hinjH : ∀ i k, (P i H).1 = (P k H).1 → i = k := fun i k e =>
    h.inj i k H ⟨hH.le, le_rfl⟩ (Prod.ext e ((h.top i).trans (h.top k).symm))
  obtain ⟨l₀, hl₀⟩ := h.exists_isLevelWord_tangle d hinj0
  obtain ⟨l₁, hl₁⟩ := h.exists_isLevelWord_tangle d hinjH
  have hwin : ∀ (p v : ℝ × ℝ × ℝ), ((p, v) ∈ (h.tangle d).orientedCarrier ↔
      (p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)), v) ∈ X.orientedCarrier) := fun p v => by
    have e : p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p := add_zero p
    rw [e, hoc']
  have hwidth : (h.tangle d).width = W := h.tangle_width d
  have hheight : (h.tangle d).height = H := h.tangle_height d
  have t₀ : X.IsLevelWord 0 X.width 0 l₀ := by
    have key := hl₀.of_orientedCarrier_window (S := X) (dx := 0) (dz := 0)
      (by rw [hwidth]; exact h.width_pos.le) fun p v _ _ _ => hwin p v
    rw [hwidth] at key
    rw [hw]
    simpa using key
  have t₁ : X.IsLevelWord 0 X.width X.height l₁ := by
    have key := hl₁.of_orientedCarrier_window (S := X) (dx := 0) (dz := 0)
      (by rw [hwidth]; exact h.width_pos.le) fun p v _ _ _ => hwin p v
    rw [hwidth] at key
    rw [hw, hh]
    simpa using key
  have e₀ : X.botWord = (h.tangle d).botWord := by
    rw [← t₀.eq_botWord]
    exact IsLevelWord.eq_botWord hl₀
  have e₁ : X.topWord = (h.tangle d).topWord := by
    rw [← t₁.eq_topWord]
    refine IsLevelWord.eq_topWord ?_
    rw [hheight]
    exact hl₁
  have h1 := X.length_topWord_add_length_botWord
  have h2 := (h.tangle d).length_topWord_add_length_botWord
  rw [e₀, e₁] at h1
  exact ⟨by omega, hk⟩

namespace FramedHom

variable {θ : Fin n → ℝ → ℝ}

/-- **A braid of graphs given by its sets.** A framed tangle in the box of a braid of graphs,
with the oriented image and the framing of the braid, is a member of every class of which the
braid is a member. -/
theorem IsClassOf.of_graphBraid_sets {v w : List Bool} {f : FramedHom v w}
    {h : IsGraphBraid W H P} {hθ : IsGraphFraming H θ} {d : Fin n → Bool}
    (hf : f.IsClassOf (FramedTangleB.graphBraid h hθ d)) {a k : ℕ} {X : FramedTangleB a k}
    (hw : X.width = W) (hh : X.height = H)
    (hoc : X.orientedCarrier = ⋃ i, Curve.graphRays H (P i) (d i))
    (hfr : X.framing = ⋃ i, Curve.graphFrames H (P i) (θ i)) : f.IsClassOf X := by
  obtain ⟨rfl, rfl⟩ := h.eq_of_orientedCarrier_eq d hw hh hoc
  have hr : X.IsReparam (FramedTangleB.graphBraid h hθ d) :=
    FramedTangleB.isReparam_of_orientedCarrier_eq_of_framing_eq hw hh
      (hoc.trans (h.orientedCarrier_tangle d).symm)
      (hfr.trans (FramedTangleB.framing_graphBraid h hθ d).symm)
  exact hf.of_freeEndIsotopic hr.fixedEndIsotopic.symm.isotopic.freeEndIsotopic

end FramedHom

end TangleB
