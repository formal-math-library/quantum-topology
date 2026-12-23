/-
The relation of the curves of classes (1,0) and (-1,k) from traces on braids round an axis.
-/
import Canon.Lemmas.SkeinStructure.SlopeRelations.CrossingSum
import Canon.Lemmas.SkeinStructure.SlopeRelations.SlopeInduction
import Canon.Lemmas.SkeinStructure.TorusCurves.Commutator
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum

/-!
# The relation `[P_(1,0), P_(-1,k)] = (s^k - s⁻ᵏ) P_(0,k)`

Suppose given, for each number of strands, a trace on braids round an axis with values in the
skein algebra of the torus which satisfies the skein relation, sends stacks to products, sends
the single backward strand to `P_(-1,1)` and a braid away from the axis to the decoration of the
curve of class `(0, 1)` by its closure.  The matrix `(1 0; 1 1)` carries the pair
`(1,0), (-1,k)` to `(1,1), (-1,k-1)`, and there the relation is the telescope of the crossings.

## Main results

* `SkeinStructure.SlopeRelations.slope_bracket_det_one`: curves of determinant `1`.
* `SkeinStructure.SlopeRelations.slope_bracket_neg_one`: the relation.
-/

noncomputable section

namespace SkeinStructure.SlopeRelations

open Matrix Braid Garside Finset Homfly Homfly.TorusAlgebra EllipticHall

variable {K : Type*} [Field K] {v s : Kˣ}

/-- Slope elements of vectors of determinant `1` have commutator `(s - s⁻¹)` times the element of
the sum. -/
theorem slope_bracket_det_one {x y : ℤ × ℤ} (h : x.1 * y.2 - x.2 * y.1 = 1)
    {P Q S : TorusAlgebra v s} (hP : IsSlopePowerSum v s x P) (hQ : IsSlopePowerSum v s y Q)
    (hS : IsSlopePowerSum v s (x + y) S) :
    P * Q - Q * P = ((s : K) - ↑s⁻¹) • S := by
  obtain ⟨p, q⟩ := x
  obtain ⟨r, w⟩ := y
  rw [isSlopePowerSum_eq_slopeBand v s (isCoprime_of_det_eq_one h).1 hP,
    isSlopePowerSum_eq_slopeBand v s (isCoprime_of_det_eq_one h).2 hQ,
    isSlopePowerSum_eq_slopeBand v s (isCoprime_add_of_det_eq_one h)
      (show IsSlopePowerSum v s (p + r, q + w) S from hS)]
  exact slopeBand_commutator _ _ _ h

/-- **The relation `[P_(1,0), P_(-1,k)] = {k} P_(0,k)`.** -/
theorem slope_bracket_neg_one (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    {G : ℕ → Type*} [∀ n, Group (G n)] (ι : ∀ n, BraidGroup (n + 1) →* G n) (X : ∀ n, G n)
    (f : ∀ n, G n → TorusAlgebra v s)
    (hf : ∀ n g h, f n (g * h) = f n (h * g))
    (hX : ∀ n, X (n + 1) * ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1) *
        ι (n + 1) (BraidGroup.σNat (n + 2) 0) =
      ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1) *
        ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1))
    (hXs : ∀ n i, 0 < i → i < n → X n * ι n (BraidGroup.σNat (n + 1) i) =
      ι n (BraidGroup.σNat (n + 1) i) * X n)
    (hskein : ∀ n i, i < n → ∀ g h, f n (g * ι n (BraidGroup.σNat (n + 1) i) * h) -
      f n (g * (ι n (BraidGroup.σNat (n + 1) i))⁻¹ * h) = ((s : K) - ↑s⁻¹) • f n (g * h))
    (hbase : IsSlopePowerSum v s (-1, 1) (f 0 (X 0)⁻¹))
    (hclosure : ∀ (γ : SpecialLinearGroup (Fin 2) ℤ), γ 0 0 = 0 → γ 1 0 = 1 →
      ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
        f n (ι n (BraidGroup.mk (n + 1) (FreeGroup.mk w))) =
          decorate _ _ _ γ (FramedAnnulus.closure _ _ _ w))
    (hstill : ∀ (n : ℕ) (P₀ : TorusAlgebra v s), IsSlopePowerSum v s (0, 1) P₀ →
      f (n + 1) ((ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) l)) n)⁻¹ *
          (X (n + 1))⁻¹) =
        P₀ * f n ((ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n)⁻¹ * (X n)⁻¹) ∧
      f (n + 1) ((ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) (l + 1))) n)⁻¹ *
          (ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1) *
            ι (n + 1) (BraidGroup.σNat (n + 2) 0))⁻¹) =
        f n ((ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n)⁻¹ * (X n)⁻¹) * P₀)
    (hturn : ∀ (n : ℕ) (P₁ : TorusAlgebra v s), IsSlopePowerSum v s (1, 1) P₁ →
      f (n + 1) (descProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) l)) (n + 1) *
          X (n + 1) * ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) l)) (n + 1) *
          ((ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) l)) n)⁻¹ * (X (n + 1))⁻¹)) =
        P₁ * f n ((ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n)⁻¹ * (X n)⁻¹) ∧
      f (n + 1) (X (n + 1) *
          ((ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) (l + 1))) n)⁻¹ *
            (ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1) *
              ι (n + 1) (BraidGroup.σNat (n + 2) 0))⁻¹)) =
        f n ((ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n)⁻¹ * (X n)⁻¹) * P₁)
    {k : ℕ} (hk : 0 < k) {P Q S : TorusAlgebra v s} (hP : IsSlopePowerSum v s (1, 0) P)
    (hQ : IsSlopePowerSum v s (-1, (k : ℤ)) Q) (hS : IsSlopePowerSum v s (0, (k : ℤ)) S) :
    P * Q - Q * P = qDiff s k • S := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    rw [slope_bracket_det_one (x := (1, 0)) (y := (-1, 1)) (by norm_num) hP (by simpa using hQ)
      (by simpa using hS)]
    simp [qDiff, Units.val_inv_eq_inv_val]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  -- the elements `P_(-1, m + 1)` and the still and turning strands
  choose W hW _ using fun m : ℕ => existsUnique_isSlopePowerSum v s
    (x := ((-1 : ℤ), (m : ℤ) + 1)) (by simp) fun j hj _ => pow_two_mul_ne_one hs j hj
  obtain ⟨P₀, hP₀, -⟩ := existsUnique_isSlopePowerSum v s (x := ((0 : ℤ), (1 : ℤ)))
    (by simp) fun j hj _ => pow_two_mul_ne_one hs j hj
  have hz : IsUnit ((s : K) - ↑s⁻¹) := isUnit_iff_ne_zero.2 fun h => qDiff_ne_zero s hs
    one_ne_zero (by simpa [qDiff, Units.val_inv_eq_inv_val] using h)
  have hWn : ∀ m, f m ((ascProd (fun l => ι m (BraidGroup.σNat (m + 1) l)) m)⁻¹ * (X m)⁻¹) = W m :=
    apply_backwardTurn_eq _ ι X f hz hf hXs hskein P₀ W
      (isSlopePowerSum_unique v s hbase (by simpa using hW 0))
      (fun m => by
        have hadd : ((0 : ℤ), (1 : ℤ)) + (-1, (m : ℤ) + 1) = (-1, ((m + 1 : ℕ) : ℤ) + 1) := by
          rw [Prod.mk_add_mk]; push_cast; norm_num; ring
        exact slope_bracket_det_one (x := (0, 1)) (y := (-1, (m : ℤ) + 1)) (by norm_num) hP₀
          (hW m) (hadd ▸ hW (m + 1)))
      (fun m => (hstill m P₀ hP₀).1) (fun m => (hstill m P₀ hP₀).2)
  -- the shear fixing `(0, 1)`
  set γ : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ with hγ
  set e := mappingClassAlgEquiv (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) γ with he
  have hvec : ∀ a b : ℤ, moveVec γ (a, b) = (a, a + b) := fun a b => by simp [moveVec, hγ]
  have heP : IsSlopePowerSum v s (1, 1) (e P) := by
    simpa [hvec, he] using mappingClassAlgEquiv_slopePowerSum v s hP γ
  have heQ : e Q = W n := isSlopePowerSum_unique v s
    (mappingClassAlgEquiv_slopePowerSum v s hQ γ)
    (by rw [hvec]; convert hW n using 2; push_cast; ring)
  have heS : e S = S := isSlopePowerSum_unique v s
    (mappingClassAlgEquiv_slopePowerSum v s hS γ) (by rw [hvec]; simpa using hS)
  -- the commutator in the sheared position
  set g : SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ with hg
  have hS' : S = decorate _ _ _ g (FramedAnnulus.powerSum v s (n + 2)) :=
    isSlopePowerSum_unique v s hS
      (isSlopePowerSum_decorate v s g (k := n + 2) (by omega) (by simp [hg])
        fun j hj _ => pow_two_mul_ne_one hs j hj)
  have key := bracket_eq_smul_sum_crossingWord ((s : K) - ↑s⁻¹) ι X f n (hf _) (hX n)
    (hXs (n + 1)) (hskein (n + 1)) (e P) (W n)
    ((hturn n _ heP).1.trans (by rw [hWn])) ((hturn n _ heP).2.trans (by rw [hWn]))
  simp only [hclosure g (by simp [hg]) (by simp [hg])] at key
  apply e.injective
  rw [map_sub, map_mul, map_mul, map_smul, heQ, heS, key, hS']
  exact smul_sum_map_closure_crossingWord v s hs (by omega) _

end SkeinStructure.SlopeRelations
