/-
Elements of the Weyl group that fix a point of the torus and regular points near it.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Mathlib.Data.Complex.Basic

/-!
# Elements of the Weyl group that fix regular points near a point

## Main definitions

* `StatementNotions.GenusOne.pointWeylGroup`: the Weyl group of the centraliser of a point of the
  torus.
* `StatementNotions.GenusOne.FixesRegular`: an element of the Weyl group fixes a point of the torus
  and regular points near it.
-/

open QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.GenusOne

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- The reflections in the roots with the value `1` at a point of the torus generate the Weyl group
of the centraliser of this point. -/
def pointWeylGroup (G : ReductiveDatum I Λ) (s : Multiplicative Λ →* ℂˣ) :
    Subgroup (Λ ≃ₗ[ℤ] Λ) :=
  Subgroup.closure ((rootDatum G).reflection '' {β | s (.ofAdd ((rootDatum G).root β)) = 1})

/-- The element `v` of the Weyl group fixes the point `s` of the torus and regular points near it:
for each root with the value `1` at `s` it fixes a weight that is not orthogonal to this root. -/
structure FixesRegular (G : ReductiveDatum I Λ) (s : Multiplicative Λ →* ℂˣ)
    (v : Λ ≃ₗ[ℤ] Λ) : Prop where
  mem : v ∈ Subgroup.closure (Set.range (rootDatum G).reflection)
  apply_point : ∀ x, s (.ofAdd (v x)) = s (.ofAdd x)
  exists_fixed : ∀ β, s (.ofAdd ((rootDatum G).root β)) = 1 →
    ∃ l, v l = l ∧ (rootDatum G).coroot' β l ≠ 0

/-- The Weyl group of the centraliser fixes the point. -/
theorem apply_point_of_mem_pointWeylGroup {G : ReductiveDatum I Λ} {s : Multiplicative Λ →* ℂˣ}
    {u : Λ ≃ₗ[ℤ] Λ} (hu : u ∈ pointWeylGroup G s) (x : Λ) : s (.ofAdd (u x)) = s (.ofAdd x) := by
  have h {β} (hβ : s (.ofAdd ((rootDatum G).root β)) = 1) (x : Λ) :
      s (.ofAdd ((rootDatum G).reflection β x)) = s (.ofAdd x) := by
    rw [RootPairing.reflection_apply, ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, hβ, one_zpow,
      div_one]
  induction hu using Subgroup.closure_induction'' generalizing x with
  | mem u hu =>
    obtain ⟨β, hβ, rfl⟩ := hu
    exact h hβ x
  | one => rfl
  | mul u v _ _ hu hv => exact (hu _).trans (hv x)
  | inv_mem u hu =>
    obtain ⟨β, hβ, rfl⟩ := hu
    exact h hβ x

end StatementNotions.GenusOne
