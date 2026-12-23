/-
The relation of the curves of classes (1,0) and (0,2) from traces on braids round an axis.
-/
import Canon.Lemmas.SkeinStructure.SlopeRelations.BasicRelation
import Canon.Lemmas.SkeinStructure.SlopeRelations.DoubleCurve
import Canon.Lemmas.SkeinStructure.SlopeRelations.PowerSumTwo
import Canon.Lemmas.SkeinStructure.TorusSkein.Brackets

/-!
# The relation `[P_(1,0), P_(0,2)] = (s² - s⁻²) P_(1,2)`

Suppose given, for each number of strands, a trace on braids round an axis with values in the
skein algebra of the torus which satisfies the skein relation, sends stacks to products, sends
the single forward strand to `P_(1,1)` and a braid away from the axis to the decoration of the
curve of class `(0, 1)` by its closure.  The relation is then the evaluation of the stacks of the
forward strand with the closure of `σ₁`.

## Main results

* `SkeinStructure.SlopeRelations.slope_bracket_doubled`: the relation.
-/

noncomputable section

namespace SkeinStructure.SlopeRelations

open Matrix Braid Garside Homfly Homfly.TorusAlgebra EllipticHall

variable {K : Type*} [Field K] {v s : Kˣ}

/-- **The relation `[P_(1,0), P_(0,2)] = {2} P_(1,2)`.** -/
theorem slope_bracket_doubled (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    {G : ℕ → Type*} [∀ n, Group (G n)] (ι : ∀ n, BraidGroup (n + 1) →* G n) (X : ∀ n, G n)
    (f : ∀ n, G n → TorusAlgebra v s)
    (hf : ∀ n g h, f n (g * h) = f n (h * g))
    (hXs : ∀ n i, 0 < i → i < n → X n * ι n (BraidGroup.σNat (n + 1) i) =
      ι n (BraidGroup.σNat (n + 1) i) * X n)
    (hskein : ∀ n i, i < n → ∀ g h, f n (g * ι n (BraidGroup.σNat (n + 1) i) * h) -
      f n (g * (ι n (BraidGroup.σNat (n + 1) i))⁻¹ * h) = ((s : K) - ↑s⁻¹) • f n (g * h))
    (hbase : IsSlopePowerSum v s (1, 1) (f 0 (X 0)))
    (hclosure : ∀ (γ : SpecialLinearGroup (Fin 2) ℤ), γ 0 0 = 0 → γ 1 0 = 1 →
      ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
        f n (ι n (BraidGroup.mk (n + 1) (FreeGroup.mk w))) =
          decorate _ _ _ γ (FramedAnnulus.closure _ _ _ w))
    (hstill : ∀ (n : ℕ) (P₀ : TorusAlgebra v s), IsSlopePowerSum v s (0, 1) P₀ →
      f (n + 1) (ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1) *
          ι (n + 1) (BraidGroup.σNat (n + 2) 0) *
          ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) (l + 1))) n) =
        f n (X n * ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n) * P₀ ∧
      f (n + 1) (X (n + 1) * ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) l)) n) =
        P₀ * f n (X n * ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n))
    (hturn : ∀ P₁ : TorusAlgebra v s, IsSlopePowerSum v s (1, 1) P₁ →
      f 2 (ι 2 (BraidGroup.σNat 3 1) * ι 2 (BraidGroup.σNat 3 0) * X 2 *
          ι 2 (BraidGroup.σNat 3 0) * ι 2 (BraidGroup.σNat 3 1) * ι 2 (BraidGroup.σNat 3 0)) =
        P₁ * f 1 (ι 1 (BraidGroup.σNat 2 0)) ∧
      f 2 (X 2 * ι 2 (BraidGroup.σNat 3 1)) = f 1 (ι 1 (BraidGroup.σNat 2 0)) * P₁)
    {P Q S : TorusAlgebra v s} (hP : IsSlopePowerSum v s (1, 0) P)
    (hQ : IsSlopePowerSum v s (0, 2) Q) (hS : IsSlopePowerSum v s (1, 2) S) :
    P * Q - Q * P = qDiff s 2 • S := by
  classical
  let W : ℤ × ℤ → TorusAlgebra v s :=
    fun x => if h : x = 0 then 0 else (existsUnique_isSlopePowerSum v s h fun j hj _ => pow_two_mul_ne_one hs j hj).exists.choose
  have hW : ∀ x, x ≠ 0 → IsSlopePowerSum v s x (W x) := fun x hx => by
    simp only [W, dif_neg hx]
    exact (existsUnique_isSlopePowerSum v s hx fun j hj _ => pow_two_mul_ne_one hs j hj).exists.choose_spec
  have hW0 : W 0 = 0 := dif_pos rfl
  have hdet : ∀ x y, EllipticHall.det x y = 1 → SatisfiesBracket s W x y := fun x y h => by
    have hne : ∀ {a b : ℤ × ℤ}, a.1 * b.2 - a.2 * b.1 = 1 → a ≠ 0 := fun hab he => by
      simp [he] at hab
    have hxy : x.1 * y.2 - x.2 * y.1 = 1 := h
    have hy : y ≠ 0 := fun he => by simp [he] at hxy
    have hsum : x + y ≠ 0 := hne (b := y) (by simp; linear_combination hxy)
    unfold SatisfiesBracket
    rw [h, slope_bracket_det_one hxy (hW x (hne hxy)) (hW y hy) (hW _ hsum)]
    simp [qDiff]
  have hz : IsUnit ((s : K) - ↑s⁻¹) := isUnit_iff_ne_zero.2 fun h => qDiff_ne_zero s hs
    one_ne_zero (by simpa [qDiff, Units.val_inv_eq_inv_val] using h)
  have h2 : QuantumGroup.qInt s 2 ≠ (0 : K) := fun h => qDiff_ne_zero s hs (n := 2)
      (by norm_num) (by
    have : (QuantumGroup.qInt s 2 : K) * qDiff s 1 = qDiff s 2 := by
      simp [QuantumGroup.qInt, Finset.sum_range_succ, qDiff, show Int.sign 2 = 1 from rfl]
      field_simp
      ring
    rw [← this, h, zero_mul])
  have hforward : ∀ m, f m (X m * ascProd (fun l => ι m (BraidGroup.σNat (m + 1) l)) m) =
      W (1, (m : ℤ) + 1) :=
    apply_forwardTurn_eq _ ι X f hz hf hXs hskein (W (0, 1)) (fun m => W (1, (m : ℤ) + 1))
      (isSlopePowerSum_unique v s hbase (by simpa using hW (1, 1) (by simp)))
      (fun m => by
        have hadd : ((1 : ℤ), (m : ℤ) + 1) + (0, 1) = (1, ((m + 1 : ℕ) : ℤ) + 1) := by
          rw [Prod.mk_add_mk]; push_cast; norm_num
        exact slope_bracket_det_one (x := (1, (m : ℤ) + 1)) (y := (0, 1)) (by norm_num)
          (hW _ (by simp)) (hW _ (by simp)) (hadd ▸ hW _ (by simp)))
      (fun m => (hstill m _ (hW _ (by simp))).1) (fun m => (hstill m _ (hW _ (by simp))).2)
  set g : SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ with hg
  have hc : f 1 (ι 1 (BraidGroup.σNat 2 0)) =
      decorate _ _ _ g (FramedAnnulus.closure _ _ _ (n := 2) [((0 : Fin (2 - 1)), true)]) := by
    rw [← hclosure g (by simp [hg]) (by simp [hg])]
    congr 2
  have hpow : ∀ k : ℕ, 0 < k → decorate _ _ _ g (FramedAnnulus.powerSum v s k) = W (0, (k : ℤ)) :=
    fun k hk => isSlopePowerSum_unique v s (isSlopePowerSum_decorate v s g hk (by simp [hg]) fun j hj _ => pow_two_mul_ne_one hs j hj)
      (hW _ (by simp; omega))
  have hmove : ∀ γ : SpecialLinearGroup (Fin 2) ℤ, ∃ φ : TorusAlgebra v s →ₐ[K] TorusAlgebra v s,
      ∀ x, φ (W x) = W (moveVec γ x) := fun γ => ⟨(mappingClassAlgEquiv _ _ _ γ).toAlgHom,
          fun x => by
    by_cases hx : x = 0
    · simp [hx, hW0]
    · exact isSlopePowerSum_unique v s (mappingClassAlgEquiv_slopePowerSum v s (hW x hx) γ)
        (hW _ (moveVec_ne_zero γ hx))⟩
  have key := SatisfiesBracket.doubled_of_skein (s := s) (P := W) h2 hmove hdet (f 2) (hf 2)
    (X := X 2) (T₁ := ι 2 (BraidGroup.σNat 3 0)) (T₂ := ι 2 (BraidGroup.σNat 3 1))
    ((artinFamily_map (ι 2)).braid 0 (by norm_num)) (hXs 2 1 one_pos (by norm_num))
    (fun a => by simpa using hskein 2 0 (by norm_num) a 1)
    (fun a => by simpa using hskein 2 1 (by norm_num) a 1)
    (c := f 1 (ι 1 (BraidGroup.σNat 2 0)))
    (hturn _ (hW _ (by simp))).1 (hturn _ (hW _ (by simp))).2
    (by simpa [ascProd_succ, ascProd_zero, mul_assoc] using hforward 2)
    (by
      have h := (hstill 1 _ (hW (0, 1) (by simp))).2
      rw [hforward 1] at h
      simpa [ascProd_succ, ascProd_zero] using h)
    (by
      have h := qInt_smul_map_powerSum_two v s h2 (decorateAlgHom _ _ _ g) (by
        simp only [decorateAlgHom, AlgHom.ofLinearMap_apply,
          ← hclosure g (by simp [hg]) (by simp [hg]) 1]
        have h' := hskein 1 0 one_pos 1 1
        simp only [one_mul, mul_one] at h'
        rwa [← map_inv, BraidGroup.σNat_of_lt (show 0 < 2 - 1 by norm_num),
          show (BraidGroup.σ ⟨0, by norm_num⟩ : BraidGroup 2)⁻¹ =
            BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), false)]) from (map_inv _ _).symm,
          ← map_one (ι 1), show (1 : BraidGroup 2) = BraidGroup.mk 2 (FreeGroup.mk []) from
            (map_one (BraidGroup.mk 2)).symm] at h')
      simp only [decorateAlgHom, AlgHom.ofLinearMap_apply, hpow 2 (by norm_num),
          hpow 1 one_pos] at h
      rw [hc]
      simpa using h)
  rw [isSlopePowerSum_unique v s hP (hW (1, 0) (by simp)),
    isSlopePowerSum_unique v s hQ (hW (0, 2) (by simp)),
    isSlopePowerSum_unique v s hS (hW (1, 2) (by simp))]
  simpa [SatisfiesBracket, EllipticHall.det] using key

end SkeinStructure.SlopeRelations

end
