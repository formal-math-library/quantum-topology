/-
Framed tangles without closed components: the tangle and the framing numbers determine the class.
-/
import Canon.Lemmas.Tangle.FramedNormalForm
import Canon.Lemmas.Tangle.FramedProductIsotopy

/-!
# Isotopies of framed arcs

An isotopy with fixed ends carries every arc to the arc with the same initial point, and keeps its
framing number. For tangles without closed components the converse holds as well: the isotopy
class of the tangle and the framing numbers of its arcs determine the isotopy class.

## Main results

* `FramedTangleB.FixedEndIsotopic.framingNumber_eq_of_arc_zero_eq`.
* `FramedTangleB.fixedEndIsotopic_of_toTangleB`.
-/

open Set

namespace FramedTangleB

variable {a c : ℕ}

/-- An isotopy with fixed ends keeps the framing numbers, the arcs being matched by their initial
points. -/
theorem FixedEndIsotopic.framingNumber_eq_of_arc_zero_eq {T T' : FramedTangleB a c}
    (h : T.FixedEndIsotopic T') {i j : Fin a} (hij : T.arc i 0 = T'.arc j 0) :
    T.framingNumber i = T'.framingNumber j := by
  obtain ⟨F, ⟨⟨-, -, hF, -⟩, hFν, -⟩, hfix, ⟨σ₀, τ₀, φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, h₁, h₁', -⟩⟩ := h
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hσ : σ₁ (σ₀ i) = j := by
    have a1 := (h₁.2.2.1 (σ₀ i)).2.2.2 0 m0
    have a2 := (h₀.2.2.1 i).2.2.2 0 m0
    rw [(h₁.2.2.1 (σ₀ i)).2.1] at a1
    rw [(h₀.2.2.1 i).2.1] at a2
    exact (T'.arc_injective _ _ 0 m0 0 m0
      (a1.trans ((hfix 1 (σ₀ i)).1.trans (a2.trans hij)))).1
  rw [← hσ, framingNumber_eq_of_isReparamVia h₁ h₁' (σ₀ i),
    framingNumber_eq_of_family F (σ₀ i) (hF _) (hFν _) 0 1]
  exact (framingNumber_eq_of_isReparamVia h₀ h₀' i).symm

/-- **Framed tangles without closed components** are isotopic with fixed ends when their tangles
are and the arcs that start at the same points have the same framing numbers. -/
theorem fixedEndIsotopic_of_toTangleB {T T' : FramedTangleB a 0}
    (h : T.toTangleB.FixedEndIsotopic T'.toTangleB)
    (hfr : ∀ i j, T.arc i 0 = T'.arc j 0 → T.framingNumber i = T'.framingNumber j) :
    T.FixedEndIsotopic T' := by
  obtain ⟨S, hS, hv, -⟩ := T.exists_fixedEndIsotopic_normal
  obtain ⟨S', hS', hv', -⟩ := T'.exists_fixedEndIsotopic_normal
  obtain ⟨P, hP, hSP, -⟩ := exists_fixedEndIsotopic_of_toTangle
    (hS.toTangleB.symm.trans (h.trans hS'.toTangleB)) hv hv'
  have hTP := hS.trans hSP
  refine hTP.trans ((fixedEndIsotopic_of_framingNumber_eq hP (fun j => j.elim0) fun j => ?_).trans
    hS'.symm)
  obtain ⟨σ, hσ⟩ := hTP.exists_perm_endPoint
  obtain ⟨σ', hσ'⟩ := hS'.exists_perm_endPoint
  have h1 : T.arc (σ.symm j) 0 = P.arc j 0 := by
    simpa [TangleB.endPoint] using (hσ (σ.symm j, false)).symm
  have h2 : T'.arc (σ'.symm j) 0 = S'.arc j 0 := by
    simpa [TangleB.endPoint] using (hσ' (σ'.symm j, false)).symm
  rw [← hTP.framingNumber_eq_of_arc_zero_eq h1, ← hS'.framingNumber_eq_of_arc_zero_eq h2]
  refine hfr _ _ (h1.trans (Eq.trans ?_ h2.symm))
  exact congrArg (fun U : TangleB a 0 => U.arc j 0) hP

end FramedTangleB
