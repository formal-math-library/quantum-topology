import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorWord
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Singular
import Canon.Other.Proofs.Lemmas.QuantumGroup.PowerTwist

/-!
# Prefix idempotents from full twists

Let `L` and `Z` be summands of `Y` and `c` an endomorphism of `Y ⊗ Y` that preserves `Z ⊗ Z` and
whose square preserves `L ⊗ Z`. The letters of the words on sectors, compressed to `L ⊗ Z^{⊗n}`,
are the loop of the first factor round `L` and the morphisms of `Z` at neighbouring and at single
factors. If the full twist of `Y^{⊗(m+1)}` acts on the image of each colouring of the singular
vectors of `L ⊗ Z^{⊗m}` by scalars that separate the weights, then the word of the interpolation
projection keeps the singular vectors of one weight and kills the others.

## Main definitions

* `Canon.WeightRepresentation.compressedPrefixWord`: the word in the compressed letters.

## Main results

* `Canon.WeightRepresentation.isPrefixIdempotent_compressedPrefixWord`
* `Canon.WeightRepresentation.prefixLift_compressedPrefixWord`
-/

noncomputable section

open CategoryTheory Finsupp
open scoped TensorProduct

namespace Canon

universe u

/-- The word of a prefix depends only on the loop and on the letters inside the prefix. -/
theorem prefixWord_congr {K A W R : Type*} [Field K] [Ring A] [Algebra K A] [Fintype R]
    (s : ℕ → Finset W) (θ : ∀ m, (Fin m → R) → W → K) {l l' : A} {P P' : ℕ → A}
    {col col' : R → ℕ → A} {m : ℕ} (hl : 0 < m → l = l') (hP : ∀ i, i + 1 < m → P i = P' i)
    (hcol : ∀ r j, j < m → col r j = col' r j) (ν : W) :
    prefixWord s θ l P col m ν = prefixWord s θ l' P' col' m ν := by
  have hloop : ∀ i, i < m → loopCrossing l P i = loopCrossing l' P' i := fun i hi => by
    induction i with
    | zero => exact hl (by omega)
    | succ i ih => rw [loopCrossing_succ, loopCrossing_succ, ih (by omega), hP i hi]
  have h₁ : fullLoop l P m = fullLoop l' P' m := by
    rw [fullLoop, fullLoop, List.map_congr_left fun i hi => hloop i (List.mem_range.1 hi)]
  have h₂ : (colourProduct col : (Fin m → R) → A) = colourProduct col' := funext fun r => by
    simp only [colourProduct, fun j : Fin m => hcol (r j) j j.2]
  simp only [prefixWord, h₁, h₂]

namespace WeightRepresentation

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  {Y Z L : WeightRepresentation D.weightLattice q}
  {R : Type} [Fintype R] (iL : L ⟶ Y) (iZ : Z ⟶ Y) (pL : Y ⟶ L) (pZ : Y ⟶ Z)

/-- The word of the interpolation projection on a weight of the first `m` factors, in the
compressed letters on `L ⊗ Z^{⊗n}`. -/
def compressedPrefixWord (c : Y.tensor Y ⟶ Y.tensor Y) (cZ : Z.tensor Z ⟶ Z.tensor Z)
    (gZ : R → (Z ⟶ Z)) (s : ℕ → Finset (I → ℤ)) (θ : ∀ m, (Fin m → R) → (I → ℤ) → k) (n m : ℕ)
    (ν : I → ℤ) : CategoryTheory.End (L.tensor (Z.tensorPower n)) :=
  prefixWord s θ (prefixLoop iL iZ pL pZ c n)
    (fun i => tensorLeftHom L _ (pairSeq cZ n i))
    (fun r j => tensorLeftHom L _ (singleSeq (gZ r) n j)) m ν

variable {iL iZ pL pZ} {c : Y.tensor Y ⟶ Y.tensor Y} {cZ : Z.tensor Z ⟶ Z.tensor Z}
  {gZ : R → (Z ⟶ Z)} {s : ℕ → Finset (I → ℤ)} {θ : ∀ m, (Fin m → R) → (I → ℤ) → k}

omit [Fintype R] in
/-- A morphism on the right of `L` and one more factor. -/
theorem tensorAssocHom_tensorLeftHom {U W : WeightRepresentation D.weightLattice q}
    (f : CategoryTheory.End U) :
    tensorAssocHom L U W (tensorLeftHom L U f) = tensorLeftHom L _ (tensorRightHom W U f) :=
  hom_ext (TensorProduct.ext (LinearMap.ext fun _ => TensorProduct.ext' fun _ _ => rfl))

variable (hZ : iZ ≫ pZ = 𝟙 Z)
include hZ

/-- The word of a prefix at one more factor is its extension. -/
theorem compressedPrefixWord_succ {n m : ℕ} (h : m ≤ n) (ν : I → ℤ) :
    tensorAssocHom L _ Z (compressedPrefixWord iL iZ pL pZ c cZ gZ s θ n m ν) =
      compressedPrefixWord iL iZ pL pZ c cZ gZ s θ (n + 1) m ν := by
  rw [compressedPrefixWord, map_prefixWord]
  refine prefixWord_congr s θ (fun hm => (prefixLoop_succ hZ (by omega)).symm) (fun i hi => ?_)
    (fun r j hj => ?_) ν
  · rw [tensorAssocHom_tensorLeftHom, ← pairSeq_succ cZ (show i + 1 < n by omega)]
    rfl
  · rw [tensorAssocHom_tensorLeftHom, ← singleSeq_succ (gZ r) (show j < n by omega)]
    rfl

/-- The extension of the word at the prefix is the word at all factors. -/
theorem prefixLift_compressedPrefixWord (m : ℕ) (ν : I → ℤ) : ∀ n, m ≤ n →
    prefixLift (fun j μ => compressedPrefixWord iL iZ pL pZ c cZ gZ s θ j j μ) m ν n =
      compressedPrefixWord iL iZ pL pZ c cZ gZ s θ n m ν
  | 0, h => by
    obtain rfl : m = 0 := by omega
    exact if_pos rfl
  | n + 1, h => by
    rcases eq_or_ne m (n + 1) with rfl | hne
    · exact if_pos rfl
    have hlift := prefixLift_compressedPrefixWord m ν n (by omega)
    rw [show prefixLift (fun j μ => compressedPrefixWord iL iZ pL pZ c cZ gZ s θ j j μ) m ν
      (n + 1) = _ from (if_neg hne).trans (if_pos (by omega : m ≤ n)), hlift]
    exact compressedPrefixWord_succ hZ (by omega) ν

variable {c₂ : L.tensor Z ⟶ L.tensor Z} (hL : iL ≫ pL = 𝟙 L)
  (hcL : tensorHom iL iZ ≫ c ≫ c = c₂ ≫ tensorHom iL iZ)
  (hcZ : tensorHom iZ iZ ≫ c = cZ ≫ tensorHom iZ iZ)
include hL hcL hcZ

open Classical in
/-- The words of the prefixes keep the singular vectors of one weight and kill the others, if the
full twist acts on their coloured images by scalars that separate the weights. -/
theorem isPrefixIdempotent_compressedPrefixWord (hg : ∑ r, gZ r = 𝟙 Z) {l : I → ℤ} {n : ℕ}
    (hθ : ∀ m ≤ n, ∀ r, Set.InjOn (θ m r) (s m))
    (hs : ∀ m ≤ n, ∀ μ, singular (L.tensor (Z.tensorPower m)) (l + μ) ≠ ⊥ → μ ∈ s m)
    (htw : ∀ m ≤ n, ∀ r μ, ∀ x ∈ singular (L.tensor (Z.tensorPower m)) (l + μ),
      (prefixTwist c (m + 1) (m + 1)).toLinearMap ((prefixIncl iL iZ m).toLinearMap
          ((tensorLeftHom L _ (prefixColour gZ m r)).toLinearMap x)) =
        θ m r μ • (prefixIncl iL iZ m).toLinearMap
          ((tensorLeftHom L _ (prefixColour gZ m r)).toLinearMap x)) :
    IsPrefixIdempotent (fun j ν => compressedPrefixWord iL iZ pL pZ c cZ gZ s θ j j ν) l n := by
  intro m hm ν μ x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨fun _ => map_zero _, fun _ => map_zero _⟩
  have hμ : μ ∈ s m := hs m hm μ fun e => hx0 ((Submodule.eq_bot_iff _).1 e x hx)
  have hinj : Function.Injective (prefixIncl iL iZ m).toLinearMap :=
    Function.LeftInverse.injective (g := (prefixRet pL pZ m).toLinearMap) fun y =>
      congrArg (fun f => f.toLinearMap y) (prefixIncl_comp_prefixRet hL hZ m)
  have hcol : ∀ r : Fin m → R, colourProduct
      (fun r' j => tensorLeftHom L _ (singleSeq (gZ r') m j)) r =
        tensorLeftHom L _ (prefixColour gZ m r) := fun r => by
    rw [colourProduct, prefixColour, map_list_prod, List.map_ofFn]
    rfl
  have key : (compressedPrefixWord iL iZ pL pZ c cZ gZ s θ m m ν).toLinearMap x =
      if μ = ν then x else 0 := by
    by_cases hν : ν ∈ s m
    swap
    · rw [compressedPrefixWord, prefixWord, if_neg hν,
        if_neg (fun e : μ = ν => hν (e ▸ hμ))]
      rfl
    rw [compressedPrefixWord, prefixWord, if_pos hν]
    change endHom _ (interpolationProjection _ _ _ _ ν) x = _
    rw [map_interpolationProjection]
    refine (interpolationProjection_apply (hθ m hm) hμ ?_ fun r => ?_).trans ?_
    · have hsum := LinearMap.congr_fun (congrArg (fun f => endHom _ (tensorLeftHom L _ f))
        (sum_prefixColour gZ (N := m) hg le_rfl)) x
      simp only [hcol]
      rw [map_sum, map_sum, LinearMap.sum_apply, map_one, map_one, Module.End.one_apply] at hsum
      exact hsum
    · rw [hcol]
      refine hinj ?_
      rw [map_smul]
      refine Eq.trans ?_ (htw m hm r μ x hx)
      exact (congrArg (fun f => f.toLinearMap ((tensorLeftHom L _
        (prefixColour gZ m r)).toLinearMap x))
        (prefixIncl_comp_prefixTwist hcL hcZ hL hZ (le_refl m))).symm
    · congr
  exact ⟨fun e => key.trans (if_pos e), fun e => key.trans (if_neg e)⟩

end WeightRepresentation

end Canon
