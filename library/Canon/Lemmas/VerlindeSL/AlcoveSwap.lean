import Canon.Lemmas.KazhdanWenzl.WordPathSwap
import Canon.Lemmas.VerlindeSL.AlcoveIdem

/-!
# The swap of two path idempotents of alcove diagrams

Let `ν` be an alcove diagram with two different predecessors `μ`, `μ'` that have a common
predecessor `κ`, and let `r` be a path of alcove diagrams to `κ`. The standard tableaux of the
paths `r·μ·ν` and `r·μ'·ν` are exchanged by the exchange of their last two entries, and the
axial distance `d` of these entries satisfies `2 ≤ |d| ≤ l - 2`. So the swap identity of the
path idempotents on words (`QuantumGroup.OqSL.pathIdem_swap`) applies, and its factor
`t [d - 1] [d + 1] / [d] ^ 2` does not vanish at a parameter `t = q ^ 2` of order `l`.

* `VerlindeSL.exists_alcoveIdem_swap`: the last generator carries the image of the idempotent
  of `r·μ·ν` to that of `r·μ'·ν` and back, with a nonzero factor.
-/

open CategoryTheory QuantumGroup KazhdanWenzl HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ}

/-- **Swap inside the alcove.** For alcove diagrams `κ ⊂ μ, μ' ⊂ ν` with `μ ≠ μ'` and a path `r`
of alcove diagrams to `κ`, the last generator of the Hecke algebra carries the image of the
idempotent of the path `r·μ·ν` to that of `r·μ'·ν` and back, up to a nonzero factor. -/
theorem exists_alcoveIdem_swap (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (κ : Alc n l m) (μ μ' : Alc n l (m + 1)) (ν : Alc n l (m + 2)) (h₁ : Alc.edge n l m κ μ)
    (h₂ : Alc.edge n l (m + 1) μ ν) (h₁' : Alc.edge n l m κ μ')
    (h₂' : Alc.edge n l (m + 1) μ' ν) (hμ : μ ≠ μ') (r : PieriPath (Alc.edge n l) m κ) :
    ∃ γ : ℂ, γ ≠ 0 ∧
      alcoveIdem q n l (m + 2) ν ⟨⟨μ, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩ ≫
          OqSL.heckeEnd q n (m + 2) (HeckeAlgebraB.T _ _ (n := m + 2) ⟨m, Nat.lt_succ_self m⟩) ≫
          alcoveIdem q n l (m + 2) ν ⟨⟨μ', h₂'⟩, ⟨⟨κ, h₁'⟩, r⟩⟩ ≫
          OqSL.heckeEnd q n (m + 2) (HeckeAlgebraB.T _ _ (n := m + 2) ⟨m, Nat.lt_succ_self m⟩) ≫
          alcoveIdem q n l (m + 2) ν ⟨⟨μ, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩ =
        γ • alcoveIdem q n l (m + 2) ν ⟨⟨μ, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩ := by
  obtain ⟨hd, hswap, hle⟩ := Alc.pathStd_swap hn hnl.le h₂ h₂' hμ ⟨⟨κ, h₁⟩, r⟩ ⟨⟨κ, h₁'⟩, r⟩
    (by rw [Alc.trunc_pathStd, Alc.trunc_pathStd])
  have hS := Alc.isRegular_pathStd (t := q ^ 2) hl hnl.le (μ := ν) ⟨⟨μ, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩
  have hS' := Alc.isRegular_pathStd (t := q ^ 2) hl hnl.le (μ := ν) ⟨⟨μ', h₂'⟩, ⟨⟨κ, h₁'⟩, r⟩⟩
  rw [hswap] at hS'
  have key := OqSL.pathIdem_swap q n hS ⟨m, by omega⟩ (by simp) hd hS'
  obtain ⟨d, hdd⟩ : ∃ d : ℤ, d =
      (Alc.pathStd n l (μ := ν) ⟨⟨μ, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩).content ⟨m + 1, by omega⟩ -
        (Alc.pathStd n l (μ := ν) ⟨⟨μ, h₂⟩, ⟨⟨κ, h₁⟩, r⟩⟩).content ⟨m, by omega⟩ := ⟨_, rfl⟩
  have hd2 : d ≤ -2 ∨ 2 ≤ d := by
    rw [hdd]
    exact le_abs'.1 hd
  have hle2 : -((l : ℤ) - 2) ≤ d ∧ d ≤ (l : ℤ) - 2 := by
    rw [hdd]
    exact abs_le.1 hle
  have hq : ∀ e : ℤ, e ≠ 0 → |e| < (l : ℤ) → qnum (q ^ 2) e ≠ 0 := fun e he0 he =>
    qnum_ne_zero_of_abs_lt hl he0 he
  refine ⟨(q : ℂ) ^ 2 * qnum (q ^ 2) (d - 1) * qnum (q ^ 2) (d + 1) / qnum (q ^ 2) d ^ 2,
    div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 q.ne_zero) (hq _ ?_ ?_)) (hq _ ?_ ?_))
      (pow_ne_zero 2 (hq _ ?_ ?_)), ?_⟩
  · omega
  · rw [abs_lt]
    omega
  · omega
  · rw [abs_lt]
    omega
  · omega
  · rw [abs_lt]
    omega
  · unfold alcoveIdem alcoveElt
    rw [hswap, hdd]
    exact key

end VerlindeSL
