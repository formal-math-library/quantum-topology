/-
Closed surfaces which carry the fundamental group of the same space.
-/
import Canon.Lemmas.FurtherTheory.HandleCycles.Existence
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Presentation

/-!
# Surfaces with the same fundamental group

Closed orientable surfaces with isomorphic fundamental groups are homeomorphic: the homomorphisms
to a group of order two count the handles.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.nonempty_homeomorph_of_mulEquiv`
* `ComparisonTheorems.RegularNeighbourhood.nonempty_homeomorph_of_bijective`: surfaces with bijections
  onto the fundamental group of one space.
-/

open Surface

namespace ComparisonTheorems.RegularNeighbourhood

/-- There are `4 ^ g` homomorphisms from the group of a closed surface of genus `g` to a group of
order two. -/
theorem card_surfaceGroup_monoidHom (g : ℕ) :
    Nat.card (surfaceGroup g →* Multiplicative (ZMod 2)) = 4 ^ g := by
  have hrel (χ : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (ZMod 2)) :
      χ (surfaceRelator g) = 1 := by
    rw [surfaceRelator, map_list_prod]
    refine List.prod_eq_one fun a ha => ?_
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply, map_mul, map_inv] at ha
    obtain ⟨i, rfl⟩ := ha
    simp [mul_inv_cancel_comm]
  let F : (surfaceGroup g →* Multiplicative (ZMod 2)) ≃
      (Fin g ⊕ Fin g → Multiplicative (ZMod 2)) :=
    { toFun := fun χ i => χ (.of i)
      invFun := fun f => PresentedGroup.toGroup (f := f) fun r hr => by
        rw [Set.mem_singleton_iff.1 hr, hrel]
      left_inv := fun χ => PresentedGroup.ext fun i => by simp
      right_inv := fun f => funext fun i => by simp }
  rw [Nat.card_congr F]
  simp [← two_mul, pow_mul]

/-- **Closed surfaces with the same fundamental group** are homeomorphic. -/
theorem nonempty_homeomorph_of_mulEquiv {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {g h : ℕ} (hS : IsOfType S g 0 0) (hT : IsOfType T h 0 0) {x : S} {y : T}
    (e : FundamentalGroup S x ≃* FundamentalGroup T y) : Nonempty (S ≃ₜ T) := by
  obtain ⟨a⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x
  obtain ⟨b⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hT y
  have hc := Nat.card_congr
    (((a.symm.trans e).trans b).monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2)))
  rw [card_surfaceGroup_monoidHom, card_surfaceGroup_monoidHom] at hc
  obtain rfl : g = h := Nat.pow_right_injective (by norm_num) hc
  obtain ⟨u⟩ := FurtherTheory.nonempty_homeomorph_standard hS
  obtain ⟨v⟩ := FurtherTheory.nonempty_homeomorph_standard hT
  exact ⟨u.trans v.symm⟩

/-- **Closed surfaces which carry the fundamental group of one space** are homeomorphic. -/
theorem nonempty_homeomorph_of_bijective {X S T : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [TopologicalSpace S] [TopologicalSpace T] {g h : ℕ} (hS : IsOfType S g 0 0)
    (hT : IsOfType T h 0 0) {i : C(S, X)} {j : C(T, X)} {x : S} {y : T}
    (hi : Function.Bijective (FundamentalGroup.map i x))
    (hj : Function.Bijective (FundamentalGroup.map j y)) : Nonempty (S ≃ₜ T) :=
  nonempty_homeomorph_of_mulEquiv hS hT <| (MulEquiv.ofBijective _ hi).trans <|
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _).trans
      (MulEquiv.ofBijective _ hj).symm

end ComparisonTheorems.RegularNeighbourhood
