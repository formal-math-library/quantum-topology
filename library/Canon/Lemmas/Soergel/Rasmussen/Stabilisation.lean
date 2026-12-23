import Canon.Lemmas.Soergel.Rasmussen.BalancedModel
import Canon.Lemmas.Soergel.Rasmussen.BalancedRestrict
import Canon.Lemmas.Soergel.Rasmussen.TowerBalanced
import Canon.Lemmas.Soergel.Rasmussen.Shift
import Canon.Lemmas.Soergel.Rasmussen.StabilisationStrict

/-!
# Stabilisation for the filtered complexes

The Markov stabilisation of a braid word adds a strand and a crossing of the last two strands.
On the side of complexes of bimodules: for a complex `M` over `m + 1` variables, the model
`Fp x y M[y]` (`Fm x y M[y]`) of the tensor product of the complex of the positive (negative)
crossing of the last two strands with the complex `M[y]` with one variable added has, up to
shifts of the indices, the same filtered complex as `M` from the second page on.

The proof composes three steps. The strict chain maps of
`Canon/Lemmas/Soergel/Rasmussen/StabilisationStrict.lean` compare the model of the crossing with
the cone `Soergel.BimoduleComplex.lastCone` of the difference of the left multiplications by the
last two variables on `M[y]`, a complex over the first `m + 1` variables; that cone is homotopy
equivalent to a shift of `M` (`Soergel.HtpyEquiv.coneEval`: evaluation of the new variable); and
a shift of the degrees is a shift of the indices (`Soergel.BimoduleComplex.e2Equiv_rasBFC_shift`).

* `Soergel.BimoduleComplex.isBalanced_lastCone`: the cone `lastCone X a c e` of a balanced
  complex is balanced.
* `Soergel.BimoduleComplex.e2Equiv_rasBFC_Fp_extend`, `e2Equiv_rasBFC_Fm_extend`: stabilisation
  by a positive and by a negative crossing.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

open KhovanovRozansky.Rasmussen

variable {k : Type} [CommRing k] {n : ℕ}

/-- The cone of the difference of the left multiplications by a variable and by the last
variable on a balanced complex, on which the last variable acts alike on both sides, is
balanced. -/
theorem isBalanced_lastCone {X : BimoduleComplex k (n + 1)} {N : ℕ} (h : X.IsBalanced N)
    (hX : X.xl (Fin.last n) = X.xr (Fin.last n)) (a : Fin n) (c e : ℤ) :
    (lastCone X a c e).IsBalanced N :=
  IsBalanced.twist ((h.restrict hX).shift c e) ((h.restrict hX).shift (c - 2) (e + 1)) _

/-- **Stabilisation, positive crossing.** The filtered complex of the model of a positive
crossing of the last two strands on a complex with a variable added is that of the complex,
with the indices shifted, up to isomorphisms on the second page. -/
theorem e2Equiv_rasBFC_Fp_extend {m : ℕ} (M : BimoduleComplex k (m + 1)) (N : ℕ)
    (hM : M.IsBalanced N)
    (hP : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).rasBFC N hP (t₀ + 2)
      (u₀ - 1 - 2 * N) (q₀ + 2)) (M.rasBFC N hM t₀ u₀ q₀) := by
  have hC : (lastCone M.extend (Fin.last m) 1 0).IsBalanced N :=
    isBalanced_lastCone hM.extend M.extend_xl_last_eq_xr_last _ _ _
  have h₁ := e2Equiv_rasBFC_lastCone_Fp M.extend M.extend_xl_last_eq_xr_last N hC hP
    (t₀ + 1) (u₀ - 1) q₀
  have h₂ := (HtpyEquiv.coneEval M (Fin.last m) 1 0).homotopyEquivalent.e2Equiv_rasBFC N hC
    (hM.shift (1 - 2) (0 + 1)) (t₀ + 1) (u₀ - 1) q₀
  have h₃ := e2Equiv_rasBFC_shift M (1 - 2) (0 + 1) N hM (t₀ + 1) (u₀ - 1) q₀
  rw [show t₀ + 1 - (0 + 1) = t₀ by ring, show u₀ - 1 - (1 - 2) = u₀ by ring] at h₃
  rw [show t₀ + 1 + 1 = t₀ + 2 by ring] at h₁
  exact h₁.symm.trans (h₂.trans h₃)

/-- **Stabilisation, negative crossing.** The filtered complex of the model of a negative
crossing of the last two strands on a complex with a variable added is that of the complex,
with the indices shifted, up to isomorphisms on the second page. -/
theorem e2Equiv_rasBFC_Fm_extend {m : ℕ} (M : BimoduleComplex k (m + 1)) (N : ℕ)
    (hM : M.IsBalanced N)
    (hP : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).rasBFC N hP t₀
      (u₀ - 1) q₀) (M.rasBFC N hM t₀ u₀ q₀) := by
  have hC : (lastCone M.extend (Fin.last m) 1 (-1)).IsBalanced N :=
    isBalanced_lastCone hM.extend M.extend_xl_last_eq_xr_last _ _ _
  have h₁ := e2Equiv_rasBFC_Fm_lastCone M.extend M.extend_xl_last_eq_xr_last N hC hP
    t₀ (u₀ - 1) q₀
  have h₂ := (HtpyEquiv.coneEval M (Fin.last m) 1 (-1)).homotopyEquivalent.e2Equiv_rasBFC N hC
    (hM.shift (1 - 2) (-1 + 1)) t₀ (u₀ - 1) q₀
  have h₃ := e2Equiv_rasBFC_shift M (1 - 2) (-1 + 1) N hM t₀ (u₀ - 1) q₀
  rw [show t₀ - (-1 + 1) = t₀ by ring, show u₀ - 1 - (1 - 2) = u₀ by ring] at h₃
  exact h₁.trans (h₂.trans h₃)

end BimoduleComplex

end Soergel
