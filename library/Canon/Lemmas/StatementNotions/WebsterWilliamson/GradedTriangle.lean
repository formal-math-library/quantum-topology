import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedSteps

/-!
# Complexes of graded pieces in nonnegative degrees

A complex that is cut into distinguished triangles is a complex of graded pieces. In particular a map
is the complex of graded pieces of its fibre.

## Main results

* `WebsterWilliamson.isGradedComplex_of_natSteps`
* `WebsterWilliamson.isGradedComplex_of_distTriang`
-/

open CategoryTheory Limits Pretriangulated ZeroObject

noncomputable section

namespace WebsterWilliamson

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {F : C} {K : CochainComplex C ℤ}

/-- A complex in nonnegative degrees that is cut into distinguished triangles is a complex of graded
pieces. -/
theorem isGradedComplex_of_natSteps (hK : ∀ p < 0, IsZero (K.X p)) (S : ℕ → C)
    (a : ∀ n : ℕ, S n ⟶ K.X n) (b : ∀ n : ℕ, K.X n ⟶ S (n + 1))
    (c : ∀ n, S (n + 1) ⟶ (S n)⟦(1 : ℤ)⟧) (h : ∀ n, Triangle.mk (a n) (b n) (c n) ∈ distTriang C)
    (hd : ∀ n, b n ≫ a (n + 1) = K.d n ↑(n + 1)) (s : ℕ) (hs : ∀ n ≥ s, IsZero (S n)) :
    IsGradedComplex (S 0) K := by
  let S' : ℤ → C
    | .negSucc n => (S 0)⟦Int.negSucc n⟧
    | .ofNat n => S n
  let a' : ∀ p, S' p ⟶ K.X p
    | .negSucc _ => 0
    | .ofNat n => a n
  let b' : ∀ p, K.X p ⟶ S' (p + 1)
    | .negSucc _ => 0
    | .ofNat n => b n
  let c' : ∀ p, S' (p + 1) ⟶ (S' p)⟦(1 : ℤ)⟧
    | .negSucc 0 => (shiftFunctorCompIsoId C (Int.negSucc 0) 1 (by lia)).inv.app (S 0)
    | .negSucc (n + 1) =>
      (shiftFunctorAdd' C (Int.negSucc (n + 1)) 1 (Int.negSucc n) (by lia)).hom.app (S 0)
    | .ofNat n => c n
  refine isGradedComplex_of_steps S' a' b' c' (fun p ↦ ?_) (fun p ↦ ?_) 0 s hK (fun p hp ↦ ?_)
    ((shiftFunctorZero C ℤ).symm.app _)
  · match p with
    | .negSucc 0 =>
      exact (Triangle.distinguished_iff_of_isZero₂ _ (hK (Int.negSucc 0) (by lia))).2
        (inferInstanceAs (IsIso
          ((shiftFunctorCompIsoId C (Int.negSucc 0) 1 (by lia)).inv.app (S 0))))
    | .negSucc (n + 1) =>
      exact (Triangle.distinguished_iff_of_isZero₂ _ (hK (Int.negSucc (n + 1)) (by lia))).2
        (inferInstanceAs (IsIso ((shiftFunctorAdd' C (Int.negSucc (n + 1)) 1 (Int.negSucc n)
          (by lia)).hom.app (S 0))))
    | .ofNat n => exact h n
  · match p with
    | .negSucc n => exact (hK _ (by lia)).eq_of_src _ _
    | .ofNat n => exact hd n
  · match p, hp with
    | .ofNat n, hp => exact hs n (by lia)
    | .negSucc n, hp => exact absurd hp (by lia)

/-- A map is the complex of graded pieces of its fibre. -/
theorem isGradedComplex_of_distTriang (hK : ∀ p, p ≠ 0 → p ≠ 1 → IsZero (K.X p)) {f : F ⟶ K.X 0}
    {h : K.X 1 ⟶ F⟦(1 : ℤ)⟧} (hT : Triangle.mk f (K.d 0 1) h ∈ distTriang C) :
    IsGradedComplex F K := by
  let S : ℕ → C
    | 0 => F
    | 1 => K.X 1
    | _ + 2 => 0
  have hK' (n : ℕ) : IsZero (K.X ↑(n + 2)) := hK _ (by lia) (by lia)
  exact isGradedComplex_of_natSteps (fun p hp ↦ hK p (by lia) (by lia)) S
    (fun | 0 => f | 1 => 𝟙 _ | _ + 2 => 0) (fun | 0 => K.d 0 1 | _ + 1 => 0)
    (fun | 0 => h | _ + 1 => 0)
    (fun
      | 0 => hT
      | 1 => contractible_distinguished _
      | n + 2 => (Triangle.distinguished_iff_of_isZero₂ _ (hK' n)).2
        ((isZero_zero C).isIso ((shiftFunctor C 1).map_isZero (isZero_zero C)) _))
    (fun | 0 => Category.comp_id _ | n + 1 => (hK' n).eq_of_tgt _ _) 2
    fun | n + 2, _ => isZero_zero C

end WebsterWilliamson
