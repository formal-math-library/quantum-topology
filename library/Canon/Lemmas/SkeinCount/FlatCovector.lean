/-
The covectors along which the two half-spaces leave the real three-space.
-/
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.SkeinCount.FlatModel

/-!
# The flat chain and covectors

For every form on `ℂ³` which vanishes on `ℝ³` and makes the covector of `∂/∂x₃` of `i ∂/∂x₃`, the
two half-spaces over `ℝ³` start along the rays of this covector and its negative.
-/

open scoped Manifold ContDiff

namespace SkeinsOnBranes.Flat

/-- The half-spaces start along the covectors. -/
theorem exists_covector {f : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (h0 : ∀ v w : EuclideanSpace ℝ (Fin 3), f ![real v, real w] = 0)
    (h1 : ∀ w : EuclideanSpace ℝ (Fin 3), f ![real w, mulI (real field)] = inner ℝ field w)
    (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) (ν : EuclideanSpace ℝ (Fin 4))
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (boundaryParam m) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : EuclideanSpace ℝ (Fin 3),
      f ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real (Sum.elim id id m) w,
        -mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) chainMap (boundaryParam m) ν] =
      Sum.elim (fun _ => 1) (fun _ => -1) m * r * inner ℝ field w := by
  obtain ⟨r, u, hr, hu⟩ := exists_inward m ν hν
  have hd (v : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real (Sum.elim id id m) v = real v := by
    rw [mfderiv_eq_fderiv, real.fderiv]
    rfl
  refine ⟨r, hr, fun w => ?_⟩
  have key (a b c : Fin 3 → ℂ) (t : ℝ) : f ![a, t • b + c] = t * f ![a, b] + f ![a, c] := by
    have h (v : Fin 3 → ℂ) : (![a, v] : Fin 2 → Fin 3 → ℂ) = Function.update ![a, 0] 1 v := by
      ext i; fin_cases i <;> rfl
    rw [h, f.map_update_add, f.map_update_smul, ← h, ← h, smul_eq_mul]
  refine (congrArg₂ (fun a b : Fin 3 → ℂ => f ![a, b]) (hd w) (hu.trans
    (congrArg₂ (fun a b => _ • mulI a + b) (hd field) (hd u)))).trans ((key _ _ _ _).trans ?_)
  rw [h0, h1, add_zero]

/-- So they do with further parts added to the chain. -/
theorem exists_covector_sum {f : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (h0 : ∀ v w : EuclideanSpace ℝ (Fin 3), f ![real v, real w] = 0)
    (h1 : ∀ w : EuclideanSpace ℝ (Fin 3), f ![real w, mulI (real field)] = inner ℝ field w)
    {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 4) P] [IsManifold (𝓡∂ 4) ∞ P]
    (g : P → Fin 3 → ℂ) (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))
    (ν : EuclideanSpace ℝ (Fin 4))
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (Sum.inl (boundaryParam m) : Chain ⊕ P) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : EuclideanSpace ℝ (Fin 3),
      f ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real (Sum.elim id id m) w,
        -mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (Sum.elim chainMap g) (Sum.inl (boundaryParam m)) ν] =
      Sum.elim (fun _ => 1) (fun _ => -1) m * r * inner ℝ field w := by
  have h2 := (Manifold.isOutwardPointing_iff_apply_zero_neg (W := Chain ⊕ P) _ ν).1 hν
  obtain ⟨r, hr, h⟩ := exists_covector h0 h1 m ν
    ((Manifold.isOutwardPointing_iff_apply_zero_neg _ ν).2
      ⟨(Manifold.Orientation.isBoundaryPoint_inl_iff _).1 h2.1, h2.2⟩)
  exact ⟨r, hr, fun w => Eq.trans (congrArg (fun a : Fin 3 → ℂ => f ![_, -a])
    (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (Sum.elim chainMap g) _).symm ν)) (h w)⟩

end SkeinsOnBranes.Flat
