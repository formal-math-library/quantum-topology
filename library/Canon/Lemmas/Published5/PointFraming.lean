/-
Framed functions on a point.
-/
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Published5.FramedFunction
import Canon.Lemmas.Published5.GraphFamily
import Canon.Tangle.Higher.Framing

/-!
# Framed functions on a point

Every function on a point is a framed function, with a nondegenerate critical point of index `0`.

## Main results

* `Published5.exists_framedFunction_point`: the function with a given value.
* `Published5.nonneg_of_isKTypical_point`: its index.
* `Published5.isSmoothEmbedding_point`: the point in a vector space.
* `Published5.exists_pointBord`: the point as a bordism of dimension `0`.
-/

open Set Manifold
open scoped Manifold ContDiff

namespace Published5

open HigherBord HigherTangle

/-- A point is a critical point of every function on it. -/
theorem not_isRegularPoint_point (g : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); 𝓘(ℝ), ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 0)) : ¬ IsRegularPoint (𝓡 0) 𝓘(ℝ) g x := by
  rw [isRegularPoint_iff_fderiv_ne_zero (g.contMDiff.contDiff.differentiable (by simp) _), not_not]
  exact Subsingleton.elim _ _

/-- The framed functions on a point are `k`-typical only for `k ≥ 0`. -/
theorem nonneg_of_isKTypical_point {G : FramedFunction (𝓡 0) (EuclideanSpace ℝ (Fin 0))} {k : ℤ}
    (h : G.IsKTypical k) : 0 ≤ k := by
  rcases h 0 (not_isRegularPoint_point _ _) with ⟨-, h1⟩ | ⟨j, h1, -⟩ <;> omega

/-- Every function on a point is a framed function. -/
theorem exists_framedFunction_point (t : ℝ) :
    ∃ G : FramedFunction (𝓡 0) (EuclideanSpace ℝ (Fin 0)), ∀ x, G.toFun x = t := by
  let g : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); 𝓘(ℝ), ℝ⟯ := ⟨fun _ => t, contMDiff_const⟩
  have h1 : ∀ x, morseIndex (𝓡 0) g x = 0 := fun x => by
    have h := morseIndex_le_finrank (I := 𝓡 0) (g : EuclideanSpace ℝ (Fin 0) → ℝ) x
    rw [← morseIndex_eq_morseIndexB, finrank_euclideanSpace_fin] at h
    exact Nat.le_zero.1 h
  exact ⟨⟨g, fun x => Or.inr ⟨BoundarylessManifold.isInteriorPoint, Or.inl
    ((isNondegenerateCriticalPoint_iff_fderiv_ne g x).2
      ⟨Subsingleton.elim _ _, fun u hu => (hu (Subsingleton.elim _ _)).elim⟩)⟩,
    fun _ _ _ => 0, fun x _ i => (Fin.cast (h1 x) i).elim0⟩, fun _ => rfl⟩

/-- There are no birth-death points on a point. -/
theorem not_isBirthDeathPoint_point {f : EuclideanSpace ℝ (Fin 0) → ℝ}
    {x : EuclideanSpace ℝ (Fin 0)} {j : ℕ} : ¬ IsBirthDeathPoint (𝓡 0) f x j := by
  rintro ⟨n, e, -⟩
  have h := Module.finrank_eq_card_basis e
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at h
  omega

/-- A point in a vector space is an embedded `ℝ^0`. -/
theorem isSmoothEmbedding_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (b : V) :
    IsSmoothEmbedding (𝓡 0) 𝓘(ℝ, V) ∞ fun _ : EuclideanSpace ℝ (Fin 0) => b :=
  isSmoothEmbedding_of_section (π := 0) contDiff_const fun _ => Subsingleton.elim _ _

/-- A set with one point is the image of `ℝ^0`. -/
theorem mem_iff_mem_range_point {V : Type*} {S : Set V} {p : V} (hS : S = {p}) (b : S) (u : V) :
    u ∈ S ↔ u ∈ range fun _ : EuclideanSpace ℝ (Fin 0) => (b : V) := by
  subst hS
  obtain ⟨b, rfl⟩ := b
  exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

/-- The point at the level `c` between the intervals `[0, 1/4]` and `[3/4, 1]`, as a bordism of
dimension `0`. -/
theorem exists_pointBord {c : ℝ} (h1 : 1 / 4 < c) (h2 : c < 3 / 4) :
    ∃ σ : PBordSimplex 0 0 (0 + 1) (fun _ => 1) 0, σ.I = (fun _ => cupIntervals) ∧
      ∀ s, fibre σ.M s = {EuclideanSpace.single (Sum.inr 0) c} := by
  obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_gapPoint c h1 h2
  refine ⟨σ, hI, fun s => ?_⟩
  ext v
  change (_, _, s) ∈ σ.M ↔ _
  rw [hM, mem_singleton_iff]
  constructor
  · intro h
    ext i
    rcases i with i | i
    · exact i.elim0
    · obtain rfl : i = 0 := Fin.eq_zero i
      exact h.trans (by simp)
  · rintro rfl
    simp

end Published5
