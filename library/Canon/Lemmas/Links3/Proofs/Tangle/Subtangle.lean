/-
Some strings of a string link or of a singular string link.
-/
import Canon.Lemmas.Tangle.ResolutionIsotopy
import Canon.Lemmas.Tangle.Tube.ExtendedString
import Canon.Published2.Subtangle
import Canon.Published3.Tangle.ImmersedStringLink
import Canon.Published3.Tangle.Subtangle

/-!
# Some strings of a string link

## Main results

* `Published3.Links.dropArcs_eq_subtangle`: the tangle formed by some arcs of a tangle.
* `Published3.Links.dropStrands_eq_singularSublink`: the singular string link formed by some
  strings.
* `Published3.Links.isStrands_iff`: the strings of an immersed string link.
-/

open Set

namespace Published3.Links

open TangleB

variable {n m k : ℕ}

/-- **Some arcs of a tangle** without closed components form the official subtangle. -/
theorem dropArcs_eq_subtangle (T : TangleB n 0) (f : Fin m → Fin n) (hf : Function.Injective f) :
    T.dropArcs f hf = Published2.subtangle T ⟨f, hf⟩ (Function.Embedding.refl _) := by
  unfold dropArcs ofStrands Published2.subtangle
  congr 1
  exact funext fun j => j.elim0

/-- **Some strings of a singular string link** that carry all double points form the official
singular string link, in which the double points keep their numbers. -/
theorem dropStrands_eq_singularSublink {p : Fin n → ℝ} (K : SingularStringLink p k)
    (f : Fin m → Fin n) (hf : Function.Injective f) (g : Fin k → Bool → Fin m)
    (hg : ∀ j b, f (g j b) = (K.branch j b).1) :
    K.dropStrands f hf g hg = singularSublink K ⟨f, hf⟩ (Function.Embedding.refl _)
      fun j => iff_of_true ⟨j, rfl⟩ fun b => ⟨g j b, hg j b⟩ := by
  unfold SingularStringLink.dropStrands singularSublink
  congr 1
  refine funext₂ fun j b => Prod.ext (hf ?_) rfl
  exact (hg j b).trans (Function.Embedding.left_inv_of_invOfMemRange ⟨f, hf⟩
    ⟨(K.branch j b).1, g j b, hg j b⟩).symm

/-- **The strings of an immersed string link**: the proofs demand besides that the box has a
positive height and that the ends lie over the open unit interval. -/
theorem isStrands_iff {p : Fin n → ℝ} {h : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ} :
    Tube.IsStrands p h γ ↔ IsImmersedStringLink p h γ ∧ 0 < h ∧ ∀ i, p i ∈ Ioo (0 : ℝ) 1 :=
  ⟨fun H => ⟨⟨H.contDiff, H.deriv_ne_zero, H.zero, H.one, H.mem_openBox⟩, H.height_pos,
    H.point_mem⟩, fun ⟨H, h1, h2⟩ => ⟨h1, h2, H.zero, H.one, H.contDiff, H.deriv_ne_zero,
      H.mem_openBox⟩⟩

end Published3.Links
