import Canon.Other.Proofs.Lemmas.FiniteType.LMO.YGraphVanishing

/-!
# The LMO invariant is of finite type

When every step of the Y-graph filtration lies in the span of the alternating sums over as many
Borromean insertions, the parts of degree at most `d / 2` of the LMO invariant vanish on the step
`d + 1`.

## Main results

* `Canon.yGraphFiltration_le_ker_lmo`
* `Canon.isFiniteTypeHomologySphereInvariant_comp_lmo`
-/

noncomputable section

namespace Canon

open BraidGroup FiniteType

variable {Z : HomologySphereClass → ℕ → TrivalentSpace ℚ}

/-- The part `N` of the LMO invariant vanishes on the step `d` once `2N < d`, granted the spanning
of the filtration by insertions and the invariance of `Ω_n`. -/
theorem yGraphFiltration_le_ker_lmo
    (hgeo : ∀ d, yGraphFiltration ℚ d ≤ Submodule.span ℚ (insertionBrackets d))
    (hinv : ∀ N, 0 < N → ∀ (L L' : SpatialFramedLink) (M M' : ClosedOrientedManifold 3),
      L.IsSurgeryPresentation M.orientation → L'.IsSurgeryPresentation M'.orientation →
        AreOrientedHomeomorphic M.orientation M'.orientation →
          ∀ x x', LMO.IsOmega N L x → LMO.IsOmega N L' x' → x = x')
    (hZ : ∀ M : OrientedHomologySphere, M.IsLMOInvariant (Z (Quot.mk _ M)))
    {N d : ℕ} (hNd : 2 * N < d) :
    yGraphFiltration ℚ d ≤ LinearMap.ker (Finsupp.linearCombination ℚ fun c => Z c N) := by
  refine (hgeo d).trans (Submodule.span_le.2 ?_)
  rintro x ⟨n, φ, β, g, rfl⟩
  exact linearCombination_lmo_classMap_insertionProduct_eq_zero hinv hZ hNd φ β g

/-- A functional of the parts of degree at most `d / 2` has degree `d`, granted the vanishing of
these parts. -/
theorem isFiniteTypeHomologySphereInvariant_comp_lmo
    (hvan : ∀ N d, 2 * N < d →
      yGraphFiltration ℚ d ≤ LinearMap.ker (Finsupp.linearCombination ℚ fun c => Z c N))
    (d : ℕ) (f : TrivalentSpace ℚ →ₗ[ℚ] ℚ) :
    IsFiniteTypeHomologySphereInvariant (yGraphFiltration ℚ) d
      (f ∘ₗ Finsupp.linearCombination ℚ fun c => ∑ j ∈ Finset.range (d / 2 + 1), Z c j) := by
  refine ⟨Or.inr (Or.inr rfl), fun x hx => ?_⟩
  have h : Finsupp.linearCombination ℚ (fun c => ∑ j ∈ Finset.range (d / 2 + 1), Z c j) =
      ∑ j ∈ Finset.range (d / 2 + 1), Finsupp.linearCombination ℚ fun c => Z c j := by
    ext a
    simp
  rw [LinearMap.mem_ker, LinearMap.comp_apply, h, LinearMap.sum_apply, Finset.sum_eq_zero, map_zero]
  intro j hj
  rw [Finset.mem_range] at hj
  exact LinearMap.mem_ker.1 (hvan j (d + 1) (by omega) hx)

end Canon
