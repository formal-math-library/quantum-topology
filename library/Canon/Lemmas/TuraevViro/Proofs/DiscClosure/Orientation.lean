/-
The orientation of the complex of a closure by discs.
-/
import Canon.Lemmas.Perm.NeighbourSwaps
import Canon.Lemmas.SimplicialComplex.OnFinsuppOrientation
import Canon.Lemmas.TuraevViro.Simplicial.StairOrientation

/-!
# The orientation of the complex of a closure by discs

A closure by discs `S : TuraevViro.DiscClosure K P v` has a triangle on the left of exactly one of
the two directions of each of its sides.  This orients `K`, and `P` holds the positive ones of the
increasing lists of the vertices of a triangle.

## Main results

* `TuraevViro.DiscClosure.exists_orientation`: the orientation.
-/

noncomputable section

namespace TuraevViro.DiscClosure

open PreAbstractSimplicialComplex Finset

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {S : DiscClosure K P v} {a b c : Fin n}

/-- A triangle is to the left of an edge in exactly one direction. -/
theorem isLeft_swap (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hf : {a, b, c} ∈ K.faces) :
    S.IsLeft b a c ↔ ¬ S.IsLeft a b c :=
  ⟨IsLeft.not_swap, (isLeft_or S hab hac.symm hbc.symm hf).resolve_left⟩

theorem isLeft_rotate : S.IsLeft b c a ↔ S.IsLeft a b c :=
  ⟨fun h => h.rotate.rotate, IsLeft.rotate⟩

variable (S)

include S in
open Geometry.SimplicialComplex in
/-- **The complex of a closure by discs is oriented**: its positively ordered triangles are those of
an orientation. -/
theorem exists_orientation :
    ∃ ω : (onFinsupp (𝕜 := ℝ) K).Orientation 2, ∀ t : Fin 3 → Fin n, StrictMono t →
      univ.image t ∈ K.faces → (t ∈ P ↔ ω.toFun (basisList t) = 1) := by
  have hperm (f : Fin 3 → Fin n) (hf : Function.Injective f) (hfK : univ.image f ∈ K.faces)
      (π : Equiv.Perm (Fin 3)) : S.IsLeft ((f ∘ π) 0) ((f ∘ π) 1) ((f ∘ π) 2) ↔
        (S.IsLeft (f 0) (f 1) (f 2) ↔ Equiv.Perm.sign π = 1) := by
    refine Equiv.Perm.comp_iff_of_swap (R := fun f => S.IsLeft (f 0) (f 1) (f 2)) (fun σ i => ?_) π
    have hg : Function.Injective (f ∘ σ) := hf.comp σ.injective
    have hgK : {(f ∘ σ) 0, (f ∘ σ) 1, (f ∘ σ) 2} ∈ K.faces := by
      rw [← image_univ_fin_three, ← image_image, image_univ_equiv]
      exact hfK
    have key : S.IsLeft ((f ∘ σ) 1) ((f ∘ σ) 0) ((f ∘ σ) 2) ↔
        ¬ S.IsLeft ((f ∘ σ) 0) ((f ∘ σ) 1) ((f ∘ σ) 2) :=
      isLeft_swap (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide)) hgK
    fin_cases i
    · exact key
    · exact isLeft_rotate.symm.trans (isLeft_rotate.symm.trans key)
  refine ⟨Orientation.ofLists (fun f => S.IsLeft (f 0) (f 1) (f 2)) hperm ?_, fun t ht htK => ?_⟩
  · intro f g hf hfK hg hgK h0 h
    have h1 : f 1 = g 1 := h 0
    have h2 : f 2 = g 2 := h 1
    rw [image_univ_fin_three] at hfK hgK
    have hf' := isLeft_swap (S := S) (hf.ne (by decide : (0 : Fin 3) ≠ 1))
      (hf.ne (by decide : (0 : Fin 3) ≠ 2)) (hf.ne (by decide : (1 : Fin 3) ≠ 2)) hfK
    have hg' := isLeft_swap (S := S) (hg.ne (by decide : (0 : Fin 3) ≠ 1))
      (hg.ne (by decide : (0 : Fin 3) ≠ 2)) (hg.ne (by decide : (1 : Fin 3) ≠ 2)) hgK
    rw [← h1, ← h2] at hg' ⊢
    constructor
    · exact fun hF hG => h0 (hF.rotate.eq hG.rotate)
    · intro hG
      by_contra hF
      exact h0 ((hf'.2 hF).rotate.rotate.eq (hg'.2 hG).rotate.rotate)
  · rw [Orientation.ofLists_basisList ht.injective htK]
    obtain ⟨hP, h⟩ | ⟨hP, h⟩ := isLeft_of_strictMono S ht htK
    · exact iff_of_true hP h
    · exact iff_of_false hP (isLeft_rotate.2 h).not_swap

end TuraevViro.DiscClosure

end
