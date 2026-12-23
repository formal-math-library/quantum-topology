import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.Main

/-!
# Tree vectors are graph-like elements

For a row of loops of colours `a` and a coloured binary tree `T` on their sticks,
`Canon.BHMVPlanar.treeVector` is a vector of the state space of the boundary of the standard
handlebody.  `WRT.IsGraphLikeElement` describes a skein of the thickened disc with holes for a small
colouring of a lollipop tree in that disc.  A diffeomorphism of the disc with holes onto the planar
region of the standard handlebody carries skeins to vectors, `Canon.BHMVPlanar.transferVector`.

## Main results

* `exists_transferVector_eq`: after such a diffeomorphism the graph-like element of a small
  colouring is obtained from the tree vector whose loops have half the colours of their sticks,
  multiplied by the loops round the holes as in the definition of graph-like elements.
* `exists_transferVector_eq_smul_treeVector`: when the loops themselves have half the colours of
  their sticks, the graph-like element is a multiple of the tree vector.
-/

open Set
open Canon.BHMVPlanar
open scoped Manifold ContDiff

namespace Published3.Links.GraphLikeElements

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F) {g nV nE m : ℕ}
  {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- A linear map that carries each factor `a i` to an operator `T i` carries a product of powers of
the factors to the product of the powers of the operators. -/
theorem apply_list_prod_pow_mul {R M : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module ℂ M]
    (Ψ : R →ₗ[ℂ] M) {ι : Type*} (a : ι → R) (T : ι → Module.End ℂ M)
    (h : ∀ i y, Ψ (a i * y) = T i (Ψ y)) (n : ι → ℕ) (y : R) : ∀ l : List ι,
    Ψ ((l.map fun i => a i ^ n i).prod * y) = (l.map fun i => T i ^ n i).prod (Ψ y)
  | [] => by simp
  | i :: l => by
    have hpow (k : ℕ) (w : R) : Ψ (a i ^ k * w) = (T i ^ k) (Ψ w) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_assoc, h, ih, pow_succ', Module.End.mul_apply]
    rw [List.map_cons, List.prod_cons, mul_assoc, hpow, apply_list_prod_pow_mul Ψ a T h n y l,
      List.map_cons, List.prod_cons, Module.End.mul_apply]

/-- **Graph-like elements are made of tree vectors**: let `G` be a lollipop tree without marked
points and `A` a primitive root of unity of order `2 (2 m + 1)`. There are a diffeomorphism `ψ` onto
the planar region, an order `π` of the loops and a bijection `E` between the small colourings and
the coloured trees of a bracketing, with the colours of the loops and of the sticks, such that `ψ`
carries the graph-like element of a small colouring `σ` to the tree vector of `E σ` whose loops have
half the colours of their sticks, multiplied at each loop by the power of `h⁻¹ (z + 2)` and by the
power of `h` in the definition of the element. -/
theorem exists_transferVector_eq (hG : WRT.IsLollipopTree G loop)
    (hc : ∀ v, (G.halfEdges v).card ≠ 1) (hm : 1 ≤ m) {A : ℂˣ}
    (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {δ : ℂ}
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0) :
    ∃ (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g)
      (hψ : Canon.IsOrientationPreserving o.toOther
        (Canon.Skein.Torus.planeManifoldOrientation.restrict (planarRegion g)) ψ)
      (τ : Canon.Bracketing) (π : Fin g ≃ Fin g)
      (E : WRT.lollipopColourings G loop (2 * m + 1) ≃ TreeColouring τ m g),
      (∀ σ t, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t)) ∧
        (E σ).1.2.leafColour t = WRT.stickColour G loop σ.1 (π t)) ∧
      ∀ (σ : WRT.lollipopColourings G loop (2 * m + 1))
        (x : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A),
        WRT.IsGraphLikeElement G loop o A σ.1 x →
          transferVector ψ o hψ A x = WRT.lollipopFactor G loop A σ.1 •
            ((List.ofFn fun i => ((1 - (A : ℂ) ^ 2)⁻¹ •
              (stateMul g ℂ A (loopVector A hδ0 (π.symm i)) + 2)) ^
                (σ.1 (loop i) - WRT.stickColour G loop σ.1 i / 2)).prod :
              Module.End ℂ (Canon.bhmvStateSpace ℂ A [g]))
              (treeVector A hδ0 (E σ).halfLoops (E σ).1.2) := by
  obtain ⟨ψ, hψ, τ, π, E, -, hE, hloop, hhalf⟩ :=
    WRT.hasStandardModel_of_isLollipopTree (o := o) (hG.closed hc) hm hord hδ hδ0
  refine ⟨ψ, hψ, τ, π, E, fun σ t => ⟨(hE σ).1 t, (hE σ).2 t⟩, fun σ x hx => ?_⟩
  obtain ⟨-, z, y, hz, hy, rfl⟩ := hx
  rw [map_smul, List.ofFn_eq_map, List.ofFn_eq_map, ← hhalf σ y hy]
  refine congrArg _ (apply_list_prod_pow_mul (transferVector ψ o hψ A) _ _ (fun i w => ?_) _ y _)
  rw [smul_mul_assoc, map_smul, add_mul, map_add, transferVector_mul, hloop i _ (hz i), two_mul,
    map_add, LinearMap.smul_apply, LinearMap.add_apply, ← two_nsmul, Module.End.ofNat_apply]

/-- **Tree vectors are graph-like elements**: there are a diffeomorphism `ψ`, an order `π` of the
loops and a bijection `E` as in `exists_transferVector_eq` such that, for each small colouring `σ`
whose loops have half the colours of their sticks, `ψ` carries the graph-like element of `σ` to a
multiple of the tree vector with the colours of `σ`. -/
theorem exists_transferVector_eq_smul_treeVector (hG : WRT.IsLollipopTree G loop)
    (hc : ∀ v, (G.halfEdges v).card ≠ 1) (hm : 1 ≤ m) {A : ℂˣ}
    (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {δ : ℂ}
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0) :
    ∃ (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g)
      (hψ : Canon.IsOrientationPreserving o.toOther
        (Canon.Skein.Torus.planeManifoldOrientation.restrict (planarRegion g)) ψ)
      (τ : Canon.Bracketing) (π : Fin g ≃ Fin g)
      (E : WRT.lollipopColourings G loop (2 * m + 1) ≃ TreeColouring τ m g),
      (∀ σ t, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t)) ∧
        (E σ).1.2.leafColour t = WRT.stickColour G loop σ.1 (π t)) ∧
      ∀ (σ : WRT.lollipopColourings G loop (2 * m + 1)),
        (∀ i, σ.1 (loop i) = WRT.stickColour G loop σ.1 i / 2) →
        ∀ x, WRT.IsGraphLikeElement G loop o A σ.1 x →
          transferVector ψ o hψ A x =
            WRT.lollipopFactor G loop A σ.1 • treeVector A hδ0 (E σ).1.1 (E σ).1.2 := by
  obtain ⟨ψ, hψ, τ, π, E, hE, h⟩ := exists_transferVector_eq o hG hc hm hord hδ hδ0
  refine ⟨ψ, hψ, τ, π, E, hE, fun σ hσ x hx => ?_⟩
  have hloops : (E σ).halfLoops = (E σ).1.1 := funext fun t => Fin.ext <| by
    rw [(hE σ t).1, hσ, ← (hE σ t).2]
    rfl
  rw [h σ x hx, hloops]
  simp [hσ]

end Published3.Links.GraphLikeElements
