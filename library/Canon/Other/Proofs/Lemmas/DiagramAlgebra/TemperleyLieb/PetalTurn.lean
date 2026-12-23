import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.CapKill
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalRows

/-!
# A turn in a bundle ends with a cup

A row of pairs of diagrams of which one is not straight strands ends with a cup at neighbouring
places of one bundle.

## Main results

* `Canon.TL.exists_petalMatching_eq_comp_cupAt`
-/

noncomputable section

namespace Canon

open CategoryTheory Function Sum
open PlanarMatching (petalSize petalMatching petalPlace)

namespace PlanarMatching

/-- Neighbouring numbers in a bundle are neighbouring points of the row. -/
theorem val_petalPlace_succ : ∀ {g : ℕ} (a : Fin g → ℕ) (j : Fin g) (s : Bool) {i i' : Fin (a j)},
    (i' : ℕ) = i + 1 → (petalPlace a j s i' : ℕ) = petalPlace a j s i + 1
  | 0, _, j, _, _, _, _ => j.elim0
  | g + 1, a, j, s, i, i', h => by
    induction j using Fin.lastCases with
    | last =>
      cases s <;> simp only [val_petalPlace_last_false, val_petalPlace_last_true, h, add_assoc]
    | cast j =>
      simp only [val_petalPlace_castSucc]
      exact val_petalPlace_succ (fun j => a j.castSucc) j s h

end PlanarMatching

namespace TL

variable {R : Type*} [CommRing R] {δ : R} {g : ℕ}

/-- A row with a bundle that is not straight strands ends with a cup inside that bundle. -/
theorem exists_petalMatching_eq_comp_cupAt {a : Fin g → ℕ}
    {X : ∀ j, PlanarMatching (a j) (a j) × PlanarMatching (a j) (a j)}
    (h : ∃ j, (X j).1 ≠ PlanarMatching.id (a j) ∨ (X j).2 ≠ PlanarMatching.id (a j)) :
    ∃ (j : Fin g) (s : Bool) (k : Fin (a j)) (n : ℕ) (hn : petalSize a = n + 2) (i : Fin (n + 1))
      (D : PlanarMatching (petalSize a) n), (k : ℕ) + 2 ≤ a j ∧
        (i : ℕ) = petalPlace a j s k ∧
        diagram δ (petalMatching X) = diagram δ D ≫ diagram δ (PlanarMatching.cupAt i) ≫
          eqToHom (of_congr hn.symm) := by
  obtain ⟨j, s, hj⟩ : ∃ j, ∃ s : Bool,
      (if s then (X j).2 else (X j).1) ≠ PlanarMatching.id (a j) := by
    obtain ⟨j, hj | hj⟩ := h
    exacts [⟨j, false, hj⟩, ⟨j, true, hj⟩]
  obtain ⟨k, k', hk, hpart⟩ := PlanarMatching.exists_adjacent_top_of_ne_id _ hj
  have htop := PlanarMatching.petalMatching_partner X j s (inr k)
  rw [hpart, Sum.map_inr, Sum.map_inr] at htop
  have hsucc := PlanarMatching.val_petalPlace_succ a j s hk
  obtain ⟨n, hn⟩ : ∃ n, petalSize a = n + 2 :=
    ⟨petalSize a - 2, by have := (petalPlace a j s k').isLt; omega⟩
  have hi : (petalPlace a j s k : ℕ) < n + 1 := by
    have := (petalPlace a j s k').isLt
    omega
  have hc : ∀ {N : ℕ} (e : N = n + 2) (M : PlanarMatching (petalSize a) N) {p p' : Fin N},
      (p : ℕ) = petalPlace a j s k → (p' : ℕ) = p + 1 → M.partner (inr p) = inr p' →
      ∃ D : PlanarMatching (petalSize a) n, diagram δ M =
        diagram δ D ≫ diagram δ (PlanarMatching.cupAt ⟨_, hi⟩) ≫ eqToHom (of_congr e.symm) := by
    rintro N rfl M p p' hp hp' hM
    obtain ⟨D, hD⟩ := exists_diagram_eq_comp_cupAt_of_adjacent (δ := δ) M ⟨_, hi⟩ (by
      rw [show (⟨_, hi⟩ : Fin (n + 1)).castSucc = p from Fin.ext hp.symm,
        show (⟨_, hi⟩ : Fin (n + 1)).succ = p' from Fin.ext (by simp; omega)]
      exact hM)
    exact ⟨D, by rw [hD, eqToHom_refl, Category.comp_id]⟩
  obtain ⟨D, hD⟩ := hc hn _ rfl hsucc htop
  exact ⟨j, s, k, n, hn, ⟨_, hi⟩, D, by have := k'.isLt; omega, rfl, hD⟩

end TL

end Canon

end
