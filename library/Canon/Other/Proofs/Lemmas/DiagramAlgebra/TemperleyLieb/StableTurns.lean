import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapBeside
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableClosure

/-!
# Turns between strands as stable tangles

Behind `k` strands the cup and the cap of stable tangles are the stable tangles of the diagrams
with a cup or a cap at the place `k`, so a turn stacked on a stable tangle turns back its morphism
from no points.

## Main results

* `Canon.TL.sh_cup_stableStrands`, `Canon.TL.sh_cap_stableStrands`
* `Canon.TL.stableClose_sh_cup_mul`, `Canon.TL.stableClose_sh_cap_mul`
-/

noncomputable section

namespace Canon.TL

open CategoryTheory PlanarMatching

section Ring

variable {R : Type*} [CommRing R] {δ : R}

/-- A cup at the place `k` among `n` further strands. -/
theorem sh_cup_stableStrands {n k : ℕ} (hk : k < n + 1) :
    (stableStrands δ).sh k (stableStrands δ).cup =
      stableOf (diagram δ (cupAt (n := n) ⟨k, hk⟩)) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, by omega⟩
  have h : nestedCup 1 = cupAt (n := 0) 0 := by decide +kernel
  show (stableStrands δ).sh k (stableOf (diagram δ (nestedCup 1))) = _
  rw [sh_stableOf, h, ← stableOf_padRight (k := r) rfl rfl, padRight_apply, castHom_rfl,
    tensorHom_id_diagram, tensorHom_diagram_id, ← id_tensor_cupAt_tensor_id, ← castHom_diagram,
    stableOf_castHom]

/-- A cap at the place `k` among `n` further strands. -/
theorem sh_cap_stableStrands {n k : ℕ} (hk : k < n + 1) :
    (stableStrands δ).sh k (stableStrands δ).cap =
      stableOf (diagram δ (capAt (n := n) ⟨k, hk⟩)) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, by omega⟩
  have h : nestedCap 1 = capAt (n := 0) 0 := by decide +kernel
  show (stableStrands δ).sh k (stableOf (diagram δ (nestedCap 1))) = _
  rw [sh_stableOf, h, ← stableOf_padRight (k := r) rfl rfl, padRight_apply, castHom_rfl,
    tensorHom_id_diagram, tensorHom_diagram_id, ← id_tensor_capAt_tensor_id, ← castHom_diagram,
    stableOf_castHom]

end Ring

variable {K : Type*} [Field K] {δ : K} (hδ : δ ≠ 0)

/-- A cup stacked on a stable tangle turns back its morphism. -/
theorem stableClose_sh_cup_mul {n k : ℕ} (hk : k < n + 1) (x : StableTangle δ) :
    stableClose hδ (n + 2) ((stableStrands δ).sh k (stableStrands δ).cup * x) =
      stableClose hδ n x ≫ diagram δ (cupAt (n := n) ⟨k, hk⟩) := by
  rw [sh_cup_stableStrands hk, stableClose_stableOf_mul]

/-- A cap stacked on a stable tangle closes two points of its morphism. -/
theorem stableClose_sh_cap_mul {n k : ℕ} (hk : k < n + 1) (x : StableTangle δ) :
    stableClose hδ n ((stableStrands δ).sh k (stableStrands δ).cap * x) =
      stableClose hδ (n + 2) x ≫ diagram δ (capAt (n := n) ⟨k, hk⟩) := by
  rw [sh_cap_stableStrands hk, stableClose_stableOf_mul]

end Canon.TL

end
