/-
The Euler characteristic of a space cut along a collar given by a flow.
-/
import Canon.Lemmas.FundamentalGroup.FlowCollar
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# A collar given by a flow and the Euler characteristic

Let a flow carry a closed set `C` into its interior in every positive time.  The space is covered
by two open sets that deform onto the complement of the interior of `C` and onto `C`, and their
intersection deforms onto the frontier, so `χ(X) = χ(X ∖ int C) + χ(C) - χ(∂C)`.

## Main results

* `AlgebraicTopology.eulerCharacteristic_of_flow`: the formula.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- A set onto which a larger set deforms, keeping it fixed, is homotopy equivalent to it. -/
def homotopyEquivOfDeformation {A U : Set X} (hAU : A ⊆ U) (H : C(U × I, U))
    (h0 : ∀ x, H (x, 0) = x) (h1 : ∀ x, (H (x, 1) : X) ∈ A)
    (hA : ∀ x : U, (x : X) ∈ A → ∀ t, H (x, t) = x) : ContinuousMap.HomotopyEquiv A U where
  toFun := ContinuousMap.inclusion hAU
  invFun := ⟨fun x => ⟨H (x, 1), h1 x⟩, (continuous_subtype_val.comp
    (H.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  left_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id A)
    ext a
    exact congrArg (fun u : U => (u : X)) (hA (Set.inclusion hAU a) a.2 1)
  right_inv := ContinuousMap.Homotopic.symm ⟨
    { toFun := fun q => H (q.2, q.1)
      continuous_toFun := H.continuous.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := fun x => h0 x
      map_one_left := fun _ => rfl }⟩

/-- Let a flow carry a closed set into its interior in every positive time, and let the
complement of its interior, the set and its frontier have homology of finite type.  Then
`χ(X) = χ(X ∖ int C) + χ(C) - χ(∂C)`. -/
theorem eulerCharacteristic_of_flow {θ : ℝ → X → X} {C : Set X}
    (hθ : Continuous fun q : ℝ × X => θ q.1 q.2) (hθ0 : ∀ x, θ 0 x = x)
    (hθadd : ∀ s t x, θ (s + t) x = θ s (θ t x)) (hC : IsClosed C)
    (hin : ∀ t, 0 < t → MapsTo (θ t) C (interior C)) {N : ℕ}
    (fA : IsHomologyFinite ↥(interior C)ᶜ N) (fC : IsHomologyFinite C N)
    (fB : IsHomologyFinite (frontier C) N) :
    eulerCharacteristic X = eulerCharacteristic ↥(interior C)ᶜ + eulerCharacteristic C -
      eulerCharacteristic (frontier C) := by
  obtain ⟨U, V, hUo, hVo, hUV, hAU, hCV, hBE, HU, HV, HE, ⟨h0U, h1U, hfA⟩, ⟨h0V, h1V, hfC⟩,
    h0E, h1E, hfB⟩ := exists_deformations_of_flow hθ hθ0 hθadd hC hin
  let eU := homotopyEquivOfDeformation hAU HU h0U h1U hfA
  let eV := homotopyEquivOfDeformation hCV HV h0V h1V hfC
  let eE := homotopyEquivOfDeformation hBE HE h0E h1E hfB
  rw [(IsHomologyFinite.of_cover U V (by rw [hUo.interior_eq, hVo.interior_eq, hUV])
    (fA.of_homotopyEquiv eU.symm) (fC.of_homotopyEquiv eV.symm) (fB.of_homotopyEquiv eE.symm)).2,
    eulerCharacteristic_eq_of_homotopyEquiv eU, eulerCharacteristic_eq_of_homotopyEquiv eV,
    eulerCharacteristic_eq_of_homotopyEquiv eE]

end AlgebraicTopology

end
