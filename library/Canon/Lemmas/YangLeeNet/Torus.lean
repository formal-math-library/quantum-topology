import Canon.Lemmas.YangLeeNet.Hexagon
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# String nets on honeycomb tori

The honeycomb torus of `a × b` cells has the vertices `A(i, j)` and `B(i, j)` and, in each cell,
three edges `(k, i, j)`: from `A(i, j)` to `B(i, j)`, to `B(i - 1, j)` and to `B(i, j - 1)`. The
face `(i, j)` is the hexagon with the corners `A(i, j)`, `B(i, j)`, `A(i + 1, j)`,
`B(i + 1, j - 1)`, `A(i + 1, j - 1)` and `B(i, j - 1)`.

* `face`: the hexagons.
* `stringNets`: the functions of the labellings that vanish off the admissible labellings.
* `groundStates`: the string nets on which every loop is multiplication by `d`.
-/

namespace YangLeeNet

/-- The edges of the honeycomb torus of `a × b` cells. -/
abbrev TorusEdge (a b : ℕ) : Type := Fin 3 × ZMod a × ZMod b

variable {a b : ℕ}

/-- The sides of the face `(i, j)`. -/
def faceSide (f : ZMod a × ZMod b) : Fin 6 → TorusEdge a b :=
  ![(0, f.1, f.2), (1, f.1 + 1, f.2), (2, f.1 + 1, f.2), (0, f.1 + 1, f.2 - 1),
    (1, f.1 + 1, f.2 - 1), (2, f.1, f.2)]

/-- The legs at the corners of the face `(i, j)`, the `k`-th between the sides `k` and
`k + 1`. -/
def faceLeg (f : ZMod a × ZMod b) : Fin 6 → TorusEdge a b :=
  ![(2, f.1, f.2 + 1), (0, f.1 + 1, f.2), (1, f.1 + 2, f.2 - 1), (2, f.1 + 1, f.2 - 1),
    (0, f.1, f.2 - 1), (1, f.1, f.2)]

private theorem one_ne_zero_zmod {n : ℕ} (hn : n ≠ 1) : (1 : ZMod n) ≠ 0 := by
  rcases n with _ | _ | n
  · exact (one_ne_zero : (1 : ℤ) ≠ 0)
  · exact absurd rfl hn
  · have : Fact (1 < n + 1 + 1) := ⟨by omega⟩
    exact one_ne_zero

/-- The six sides of a face are distinct. -/
theorem faceSide_injective (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b) :
    Function.Injective (faceSide f) := by
  have h1 := one_ne_zero_zmod ha
  have h2 := one_ne_zero_zmod hb
  obtain ⟨i, j⟩ := f
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [faceSide, Prod.ext_iff, sub_eq_add_neg]

/-- No leg of a face is one of its sides. -/
theorem faceLeg_ne_faceSide (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b) (x y : Fin 6) :
    faceLeg f x ≠ faceSide f y := by
  have h1 := one_ne_zero_zmod ha
  have h2 := one_ne_zero_zmod hb
  obtain ⟨i, j⟩ := f
  have h3 : i + 2 = i + 1 + 1 := by ring
  intro h
  fin_cases x <;> fin_cases y <;>
    simp [faceSide, faceLeg, h3, Prod.ext_iff, sub_eq_add_neg] at h <;> simp_all

/-- The hexagon around the face `(i, j)`, on a torus that has no direction with one cell. -/
def face (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b) : Hexagon (TorusEdge a b) where
  side := faceSide f
  leg := faceLeg f
  side_injective := faceSide_injective ha hb f
  leg_ne_side := faceLeg_ne_faceSide ha hb f

/-- Whether a labelling of the edges is admissible at every vertex. -/
def IsAdmissible (c : TorusEdge a b → Bool) : Prop :=
  ∀ i j, admissible (c (0, i, j)) (c (1, i, j)) (c (2, i, j)) = true ∧
    admissible (c (0, i, j)) (c (1, i + 1, j)) (c (2, i, j + 1)) = true

instance [NeZero a] [NeZero b] : DecidablePred (IsAdmissible (a := a) (b := b)) := fun _ => by
  unfold IsAdmissible
  infer_instance

variable (a b) in
/-- The functions of the labellings that vanish off the admissible ones. -/
def stringNets (K : Type*) [CommRing K] : Submodule K ((TorusEdge a b → Bool) → K) where
  carrier := {f | ∀ c, ¬IsAdmissible c → f c = 0}
  add_mem' := fun hf hg c hc => by simp [hf c hc, hg c hc]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun r f hf c hc => by simp [hf c hc]

/-- The string nets that every face fixes. -/
noncomputable def groundStates {K : Type*} [CommRing K] (p : Param K) (ha : a ≠ 1) (hb : b ≠ 1) :
    Submodule K ((TorusEdge a b → Bool) → K) :=
  stringNets a b K ⊓ ⨅ f, LinearMap.ker ((face ha hb f).loop p - p.d • LinearMap.id)

end YangLeeNet
