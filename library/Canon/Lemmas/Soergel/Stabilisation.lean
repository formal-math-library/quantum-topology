import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.ExtensionWords
import Canon.Lemmas.Soergel.StabilisationCone

/-!
# The second Markov move for triply graded homology

Adding a strand to a braid word on `n` strands, together with a crossing of the last two
strands, shifts the triply graded homology of its Rouquier complex:

* `Soergel.nonempty_tripleHomology_rouquierEH_stabilisation_pos`: for a positive crossing the
  part of tridegree `(i, p, b)` of the new word is the part of tridegree `(i - 1, p + 1, b - 1)`
  of the old one;
* `Soergel.nonempty_tripleHomology_rouquierEH_stabilisation_neg`: for a negative crossing it is
  the part of tridegree `(i, p + 1, b)`.

The Rouquier complex of the new word is the model `Fp` or `Fm` of the crossing on the Rouquier
complex `M` of the old word with a variable added (`htpyEquiv_rouquierEH_map_extend`); its
triply graded homology is that of the cone of `x_a - y` on `M[y]` over the old variables
(`HHH.nonempty_linearEquiv_Fp_last`, `HHH.nonempty_linearEquiv_Fm_last`), and this cone
retracts onto a shift of `M` (`BimoduleComplex.HtpyEquiv.coneEval`).
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k]

/-- The triply graded homology, in the cohomological grading, of the model of a positive
crossing of the last two strands on a complex with a variable added. -/
theorem HHH.nonempty_linearEquiv_Fp_extend {m : ℕ} (M : BimoduleComplex k (m + 1)) (a j b : ℤ) :
    Nonempty (HHH (Fp (Fin.last m).castSucc (Fin.last (m + 1)) M.extend) a j b ≃ₗ[k]
      HHH M (a + 1) j (b - 1)) := by
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_Fp_last M.extend M.extend_xl_last_eq_xr_last a j b
  obtain ⟨e₂⟩ := (HtpyEquiv.coneEval M (Fin.last m) 1 0).homotopyEquivalent.nonempty_linearEquiv_HHH
    a j b
  obtain ⟨e₃⟩ := Crossing.HHH_shift_nonempty_linearEquiv M (1 - 2) (0 + 1) a j b
  rw [show a - (1 - 2) = a + 1 by ring, show b - (0 + 1) = b - 1 by ring] at e₃
  exact ⟨e₁.trans (e₂.trans e₃)⟩

/-- The triply graded homology, in the cohomological grading, of the model of a negative
crossing of the last two strands on a complex with a variable added. -/
theorem HHH.nonempty_linearEquiv_Fm_extend {m : ℕ} (M : BimoduleComplex k (m + 1)) (a j b : ℤ) :
    Nonempty (HHH (Fm (Fin.last m).castSucc (Fin.last (m + 1)) M.extend) a j b ≃ₗ[k]
      HHH M (a + 3) (j - 1) b) := by
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_Fm_last M.extend M.extend_xl_last_eq_xr_last a j b
  obtain ⟨e₂⟩ :=
    (HtpyEquiv.coneEval M (Fin.last m) 1 (-1)).homotopyEquivalent.nonempty_linearEquiv_HHH
      (a + 2) (j - 1) b
  obtain ⟨e₃⟩ := Crossing.HHH_shift_nonempty_linearEquiv M (1 - 2) (-1 + 1) (a + 2) (j - 1) b
  rw [show a + 2 - (1 - 2) = a + 3 by ring, show b - (-1 + 1) = b by ring] at e₃
  exact ⟨e₁.trans (e₂.trans e₃)⟩

/-- **The second Markov move, positive crossing.** Adding a strand to a braid word on `n`
strands and a positive crossing of the last two strands shifts the triply graded homology of
the Rouquier complex: the part of tridegree `(i, p, b)` for the new word is the part of
tridegree `(i - 1, p + 1, b - 1)` for the old one. -/
theorem nonempty_tripleHomology_rouquierEH_stabilisation_pos (n : ℕ) (hn : 0 < n)
    (w : List (Fin (n - 1) × Bool)) (i p b : ℤ) :
    Nonempty (tripleHomology (rouquierEH k (n + 1)
        (((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), true) ::
          w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))) i p b ≃ₗ[k]
      tripleHomology (rouquierEH k n w) (i - 1) (p + 1) (b - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e₀ := HHH.equivTripleHomology (rouquierEH k (m + 1 + 1)
    (((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), true) ::
      w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 + 1 - 1)), x.2)))
    (p - 2 * ((m : ℤ) + 2 - i)) ((m : ℤ) + 2 - i) b
  obtain ⟨e₁⟩ := (htpyEquiv_positiveEH_tensor_of (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
    (htpyEquiv_rouquierEH_map_extend k (m + 1) w)).homotopyEquivalent.nonempty_linearEquiv_HHH
    (p - 2 * ((m : ℤ) + 2 - i)) ((m : ℤ) + 2 - i) b
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_Fp_extend (rouquierEH k (m + 1) w)
    (p - 2 * ((m : ℤ) + 2 - i)) ((m : ℤ) + 2 - i) b
  have e₃ := HHH.equivTripleHomology (rouquierEH k (m + 1) w)
    (p - 2 * ((m : ℤ) + 2 - i) + 1) ((m : ℤ) + 2 - i) (b - 1)
  rw [show (((m + 1 + 1 : ℕ) : ℤ)) - ((m : ℤ) + 2 - i) = i by push_cast; ring,
    show p - 2 * ((m : ℤ) + 2 - i) + 2 * ((m : ℤ) + 2 - i) = p by ring] at e₀
  rw [show (((m + 1 : ℕ) : ℤ)) - ((m : ℤ) + 2 - i) = i - 1 by push_cast; ring,
    show p - 2 * ((m : ℤ) + 2 - i) + 1 + 2 * ((m : ℤ) + 2 - i) = p + 1 by ring] at e₃
  exact ⟨e₀.symm.trans (e₁.trans (e₂.trans e₃))⟩

/-- **The second Markov move, negative crossing.** Adding a strand to a braid word on `n`
strands and a negative crossing of the last two strands shifts the triply graded homology of
the Rouquier complex: the part of tridegree `(i, p, b)` for the new word is the part of
tridegree `(i, p + 1, b)` for the old one. -/
theorem nonempty_tripleHomology_rouquierEH_stabilisation_neg (n : ℕ) (hn : 0 < n)
    (w : List (Fin (n - 1) × Bool)) (i p b : ℤ) :
    Nonempty (tripleHomology (rouquierEH k (n + 1)
        (((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), false) ::
          w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))) i p b ≃ₗ[k]
      tripleHomology (rouquierEH k n w) i (p + 1) b) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e₀ := HHH.equivTripleHomology (rouquierEH k (m + 1 + 1)
    (((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), false) ::
      w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 + 1 - 1)), x.2)))
    (p - 2 * ((m : ℤ) + 2 - i)) ((m : ℤ) + 2 - i) b
  obtain ⟨e₁⟩ := (htpyEquiv_negativeEH_tensor_of (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
    (htpyEquiv_rouquierEH_map_extend k (m + 1) w)).homotopyEquivalent.nonempty_linearEquiv_HHH
    (p - 2 * ((m : ℤ) + 2 - i)) ((m : ℤ) + 2 - i) b
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_Fm_extend (rouquierEH k (m + 1) w)
    (p - 2 * ((m : ℤ) + 2 - i)) ((m : ℤ) + 2 - i) b
  have e₃ := HHH.equivTripleHomology (rouquierEH k (m + 1) w)
    (p - 2 * ((m : ℤ) + 2 - i) + 3) ((m : ℤ) + 2 - i - 1) b
  rw [show (((m + 1 + 1 : ℕ) : ℤ)) - ((m : ℤ) + 2 - i) = i by push_cast; ring,
    show p - 2 * ((m : ℤ) + 2 - i) + 2 * ((m : ℤ) + 2 - i) = p by ring] at e₀
  rw [show (((m + 1 : ℕ) : ℤ)) - ((m : ℤ) + 2 - i - 1) = i by push_cast; ring,
    show p - 2 * ((m : ℤ) + 2 - i) + 3 + 2 * ((m : ℤ) + 2 - i - 1) = p + 1 by ring] at e₃
  exact ⟨e₀.symm.trans (e₁.trans (e₂.trans e₃))⟩

end Soergel
