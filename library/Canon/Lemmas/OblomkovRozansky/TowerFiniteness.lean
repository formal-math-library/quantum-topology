/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.RootModuleFiniteness
import Canon.Lemmas.OblomkovRozansky.TowerStep
import Mathlib.RingTheory.Adjoin.FG

/-!
# Finiteness on the towers of frames

On a tower of frames over the triples with a cover carried from the triples, the homology of the
forms of every finite module is finite-dimensional in every weight as soon as it is so for the
free modules of rank one over the bottom of the tower.

## Main results

* `OblomkovRozansky.finiteDimensional_homology_tower`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace LocalizedCech

namespace OblomkovRozansky

variable {n l : ℕ} {ι : Type}

/-- The torus of a copy after the first fixes a cover carried from the triples. -/
theorem weight_pull_towerTriple_copyFormsTorus (φ : (freeTripleSpace n).CoverFamily ι)
    (ks : List (Fin l)) (k : Fin l) (i : ι) (x : Fin n → ℂˣ) :
    (CoverFamily.pull (towerTriple ks) φ).weight i (copyFormsTorus k.succ x).1.1 = 1 := by
  show φ.weight i ((towerTriple ks).torusHom _) = 1
  rw [show (towerTriple ks).torusHom (copyFormsTorus (ℓ := l + 1) k.succ x).1.1 = 1 from
    Prod.ext (funext fun _ => by
      show Function.update (1 : Fin (l + 1) → Fin n → ℂˣ) k.succ x 0 = 1
      rw [Function.update_of_ne (Fin.succ_ne_zero k).symm]
      rfl) rfl, map_one]

/-- **Finiteness on towers.** -/
theorem finiteDimensional_homology_tower [LinearOrder ι]
    (φ : (freeTripleSpace n).CoverFamily ι) (I : Finset ι)
    (hbottom : ∀ C : RootCoefficients n (l + 1), Module.finrank ℂ C.carrier = 1 →
      (∀ r, C.operator r = 0) → ∀ c, FiniteDimensional ℂ
        (((C.baseChange (frameTower n l [])).formsModule
          (CoverFamily.pull (towerTriple []) φ)).Homology I c))
    (ks : List (Fin l)) (hks : ks.Nodup) (M : RootModule (frameTower n l ks))
    (c : FormsTorus n (l + 1) →* ℂˣ) :
    FiniteDimensional ℂ
      ((M.formsModule (CoverFamily.pull (towerTriple ks) φ)).Homology I c) := by
  induction ks generalizing c with
  | nil =>
    have : IsNoetherianRing (frameTower n l []).ring :=
      isNoetherianRing_of_fg (fg_frameTower _)
    exact RootModule.finiteDimensional_homology _ I hbottom M c
  | cons k ks ih =>
    have : IsNoetherianRing (frameTower n l (k :: ks)).ring :=
      isNoetherianRing_of_fg (fg_frameTower _)
    obtain ⟨hk, hks'⟩ := List.nodup_cons.1 hks
    refine RootModule.finiteDimensional_homology _ I (fun C hC hop c => ?_) M c
    exact finiteDimensional_homology_frame (S := frameTower n l ks) (C := C)
      (CoverFamily.pull (towerTriple ks) φ) (Fin.succ_ne_zero k).symm
      (fun h hh hs z => (smul_tower_congr ks (h' := 1) (hh 0 (Fin.succ_ne_zero k).symm)
        (fun j hj => hh j.succ fun e => hk (Fin.succ_injective _ e ▸ hj)) hs z).trans
          (one_smul _ z))
      (weight_pull_towerTriple_copyFormsTorus φ ks k) I
      (fun C' c => ih hks' (C'.baseChange _) c) hC hop c

end OblomkovRozansky
