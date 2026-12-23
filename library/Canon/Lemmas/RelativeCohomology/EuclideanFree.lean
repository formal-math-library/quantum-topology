/-
`H^n(ℝ^n, ℝ^n ∖ 0)` is free on the canonical generator.
-/
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Canon.Lemmas.RelativeCohomology.LineCrossProduct
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The cohomology of Euclidean space relative to the complement of the origin

The cross product with `e` is bijective, and splitting off the last coordinate is a
homeomorphism of pairs, so by induction on `n` the module `H^n(ℝ^n, ℝ^n ∖ 0; R)` is free on
`e_n`, and the source's statement that `e_n` is a generator holds in every dimension.

## Main results

* `AlgebraicTopology.relativeCohomology.bijective_map_euclideanSplitLast`.
* `AlgebraicTopology.relativeCohomology.existsUnique_eq_smul_euclideanGenerator`.
* `AlgebraicTopology.relativeCohomology.euclideanGenerator_ne_zero`.
-/

universe w

namespace AlgebraicTopology

namespace relativeCohomology

variable (R : Type w) [CommRing R]

/-- Splitting off the last coordinate is a homeomorphism of the pair `(ℝ^(n+1), ℝ^(n+1) ∖ 0)`
with the product of `(ℝ^n, ℝ^n ∖ 0)` and `(ℝ, ℝ ∖ 0)`. -/
theorem bijective_map_euclideanSplitLast (n m : ℕ) :
    Function.Bijective (map R R m (euclideanSplitLast n) (mapsTo_euclideanSplitLast n)) := by
  refine bijective_map_of_inverse R R m _
    ⟨fun p => Fin.snoc p.1 p.2, continuous_pi fun i => ?_⟩ _ (fun p hp h0 => ?_)
    (ContinuousMap.ext fun x => funext fun i => ?_)
    (ContinuousMap.ext fun p => Prod.ext (funext fun i => ?_) ?_)
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact continuous_snd
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp continuous_fst
  · have h0' : (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ) = 0 := h0
    rcases hp with hp | hp
    · exact hp (funext fun i => by simpa using congrFun h0' i.castSucc)
    · exact hp (by simpa using congrFun h0' (Fin.last n))
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [euclideanSplitLast]
  · simp [euclideanSplitLast]
  · simp [euclideanSplitLast]

/-- **`H^n(ℝ^n, ℝ^n ∖ 0; R)` is free on `e_n`**: every class is a multiple of the canonical
generator, with a unique multiplier. -/
theorem existsUnique_eq_smul_euclideanGenerator (n : ℕ) :
    ∀ c : relativeCohomology R (Fin n → ℝ) R ({0}ᶜ : Set (Fin n → ℝ)) n,
      ∃! r : R, c = r • euclideanGenerator R n := by
  induction n with
  | zero =>
    rw [euclideanGenerator_zero]
    exact existsUnique_eq_smul_unitClass R compl_zero_eq_empty_of_fin_zero
  | succ n ih =>
    have hA := isOpen_preimage_fst_of_isOpen (X := Fin n → ℝ) (A := ({0}ᶜ : Set (Fin n → ℝ)))
      isOpen_compl_singleton ({0}ᶜ : Set ℝ)
    have hB := isOpen_preimage_snd_of_isOpen (Y := ℝ) ({0}ᶜ : Set (Fin n → ℝ))
      (B := ({0}ᶜ : Set ℝ)) isOpen_compl_singleton
    have hf : Function.Bijective ((crossProduct R hA hB).flip (lineGenerator R) :
        relativeCohomology R (Fin n → ℝ) R ({0}ᶜ : Set (Fin n → ℝ)) n →ₗ[R] _) := by
      have h := bijective_crossProduct_stepClass R (X := Fin n → ℝ)
        (S := ({0}ᶜ : Set (Fin n → ℝ))) isOpen_compl_singleton n
      have he : ⇑((crossProduct R hA hB).flip (lineGenerator R) :
          relativeCohomology R (Fin n → ℝ) R ({0}ᶜ : Set (Fin n → ℝ)) n →ₗ[R] _) =
          Neg.neg ∘ fun a => crossProduct R hA hB a
            (stepClass R continuous_id id_ne_zero_of_mem_compl_zero) := by
        funext a
        rw [LinearMap.flip_apply, lineGenerator_eq_neg_stepClass, map_neg]
        rfl
      rw [he]
      exact neg_involutive.bijective.comp h
    intro c
    have hs : (-1 : R) ^ n * (-1) ^ n = 1 := pow_mul_pow_eq_one n (by norm_num)
    obtain ⟨r, hr, hu⟩ := existsUnique_eq_smul_map_of_bijective R _
      (bijective_map_euclideanSplitLast R n (n + 1))
      (fun c' => existsUnique_eq_smul_map_of_bijective R _ hf ih c') ((-1 : R) ^ n • c)
    rw [euclideanGenerator_succ]
    refine ⟨r, ?_, fun t ht => hu t ?_⟩
    · exact ((congrArg (· • c) hs).trans (one_smul R c)).symm.trans
        ((mul_smul _ _ c).trans ((congrArg _ hr).trans (smul_comm _ r _)))
    · exact (congrArg _ ht).trans ((smul_comm _ t _).trans
        (congrArg (t • ·) ((smul_smul _ _ _).trans (by rw [hs, one_smul]; rfl))))

/-- The canonical generator is not zero over a ring that is not zero. -/
theorem euclideanGenerator_ne_zero [Nontrivial R] (n : ℕ) : euclideanGenerator R n ≠ 0 := by
  intro h
  obtain ⟨r, -, huniq⟩ := existsUnique_eq_smul_euclideanGenerator R n 0
  have h0 := huniq 0 (zero_smul R _).symm
  have h1 := huniq 1 (show (0 : relativeCohomology R _ R _ n) = (1 : R) • _ by rw [one_smul, h])
  exact one_ne_zero (h1.trans h0.symm)

end relativeCohomology

end AlgebraicTopology
