import Canon.Lemmas.StatementNotions.ClusterRealisation.QuantumDilog
import Canon.Lemmas.StatementNotions.ClusterRealisation.UniversalIntertwining
import Canon.StatementNotions.ClusterRealisation.UniversalRMatrix

/-!
# The quasi R-matrix and the coproducts in the completed tensor square

The quasi R-matrix is a power series, the product over the positive roots, and it carries the
coproducts of the generators, conjugated by the Cartan factor, to the opposite ones.

## Main results

* `StatementNotions.ClusterRealisation.quasiR_eq_ofPowerSeries`: the quasi R-matrix as a power series.
* `StatementNotions.ClusterRealisation.quasiR_mul_E`, `quasiR_mul_F`, `commute_quasiR`: the equations
  for the generators `E i`, `F i` and for the Cartan generators.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation QuantumGroup.TypeAStraightening
  QuasiRFactorisation TensorProduct

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {A : Type*} [Ring A] [Algebra k A]

/-- The root vectors of elements in degree one. -/
theorem rootVectors_single (x : Fin n → A) (i j : Fin n) {d : ℕ} (hd : (i : ℕ) + d = j) :
    intervalRootVectorE q (fun l => HahnSeries.single (1 : ℤ) (x l)) i j =
        HahnSeries.single ((d + 1 : ℕ) : ℤ) (intervalRootVectorE q x i j) ∧
      intervalRootVectorF q (fun l => HahnSeries.single (1 : ℤ) (x l)) i j =
        HahnSeries.single ((d + 1 : ℕ) : ℤ) (intervalRootVectorF q x i j) := by
  have h : (fun l => HahnSeries.single (1 : ℤ) (x l)) =
      fun l => HahnSeries.ofPowerSeriesAlg ℤ k (PowerSeries.monomial 1 (x l)) :=
    funext fun l => (ofPowerSeries_monomial 1 (x l)).symm
  have hm := map_intervalRootVector q (HahnSeries.ofPowerSeriesAlg ℤ k)
    (fun l => PowerSeries.monomial 1 (x l)) i j
  rw [h, ← hm.1, ← hm.2, intervalRootVectorE_eq_rootVec q (linearTerms_apply x) i j hd,
    intervalRootVectorF_eq_rootVec q (linearTerms_apply x) i j hd, rootVec_linearTerms,
    intervalRootVectorE_eq_rootVec q (extendZero_apply x) i j hd,
    intervalRootVectorF_eq_rootVec q (extendZero_apply x) i j hd, ← LinearMap.map_smul_of_tower,
    ← LinearMap.map_smul_of_tower]
  exact ⟨ofPowerSeries_monomial _ _, ofPowerSeries_monomial _ _⟩

/-- The values of the root vectors `E_α` and `F_α` in series are single terms in the degree that is
the height of the root, up to sign. -/
theorem gradedMap_rootVectors (f : BorelDouble k q n →ₐ[k] A) (i j : Fin n) {d : ℕ}
    (hd : (i : ℕ) + d = j) :
    gradedMap 1 f (intervalRootVectorE q (BorelDouble.E k q n) i j) =
        HahnSeries.single ((d + 1 : ℕ) : ℤ) (f (intervalRootVectorE q (BorelDouble.E k q n) i j)) ∧
      gradedMap (-1) f (intervalRootVectorF q (BorelDouble.F k q n) i j) =
        HahnSeries.single ((d + 1 : ℕ) : ℤ)
          (f (intervalRootVectorF q (BorelDouble.F k q n) i j)) := by
  have hE : (fun l => gradedMap 1 f (BorelDouble.E k q n l)) =
      fun l => HahnSeries.single (1 : ℤ) (f (BorelDouble.E k q n l)) :=
    funext fun l => gradedMap_gen 1 f (.E l)
  have hF : (fun l => gradedMap (-1) f (BorelDouble.F k q n l)) =
      fun l => HahnSeries.single (1 : ℤ) (f (BorelDouble.F k q n l)) :=
    funext fun l => gradedMap_gen (-1) f (.F l)
  rw [(map_intervalRootVector q (gradedMap 1 f) _ i j).1, (map_intervalRootVector q f _ i j).1,
    (map_intervalRootVector q (gradedMap (-1) f) _ i j).2, (map_intervalRootVector q f _ i j).2,
    hE, hF]
  exact ⟨(rootVectors_single _ i j hd).1, (rootVectors_single _ i j hd).2⟩

variable (k q n)

/-- The first tensor factor in the extension of the tensor square. -/
noncomputable abbrev leftFactor := (LogExtension.of q
    (fun i : Fin n => BorelDouble.K k q n i ⊗ₜ[k] (1 : BorelDouble k q n))
    fun i => (1 : BorelDouble k q n) ⊗ₜ[k] BorelDouble.K' k q n i).comp
  Algebra.TensorProduct.includeLeft

/-- The second tensor factor in the extension of the tensor square. -/
noncomputable abbrev rightFactor := (LogExtension.of q
    (fun i : Fin n => BorelDouble.K k q n i ⊗ₜ[k] (1 : BorelDouble k q n))
    fun i => (1 : BorelDouble k q n) ⊗ₜ[k] BorelDouble.K' k q n i).comp
  Algebra.TensorProduct.includeRight

/-- The two tensor factors commute. -/
theorem commute_factors (x y : BorelDouble k q n) :
    Commute (leftFactor k q n x) (rightFactor k q n y) := by
  simp [Commute, SemiconjBy, ← map_mul]

/-- The quasi R-matrix is a power series. -/
theorem quasiR_eq_ofPowerSeries (hq : IsGeneric (q : k)) : quasiR k q n =
    HahnSeries.ofPowerSeries ℤ _ (rootSeries (leftFactor k q n) (rightFactor k q n)) := by
  rw [quasiR, rootSeries, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r hr => ?_)
  obtain ⟨d, hd⟩ : ∃ d, (r.1 : ℕ) + d = r.2 := by
    simp only [normalOrdering, List.mem_flatMap, List.mem_map, List.mem_filter] at hr
    obtain ⟨i, -, j, ⟨-, hij⟩, rfl⟩ := hr
    exact Nat.exists_eq_add_of_le (by simpa using hij) |>.imp fun _ h => h.symm
  have h : ofTensorSquare k q n (-(intervalRootVectorE q (BorelDouble.E k q n) r.1 r.2 ⊗ₜ[k]
      intervalRootVectorF q (BorelDouble.F k q n) r.1 r.2)) =
        HahnSeries.ofPowerSeries ℤ _ (PowerSeries.monomial (2 * ((r.2 : ℕ) - r.1 + 1))
          (-(leftFactor k q n (intervalRootVectorE q (BorelDouble.E k q n) r.1 r.2) *
            rightFactor k q n (intervalRootVectorF q (BorelDouble.F k q n) r.1 r.2)))) := by
    rw [map_neg, ofTensorSquare, Algebra.TensorProduct.lift_tmul,
      (gradedMap_rootVectors (leftFactor k q n) r.1 r.2 hd).1,
      (gradedMap_rootVectors (rightFactor k q n) r.1 r.2 hd).2, HahnSeries.single_mul_single,
      map_neg, map_neg, ofPowerSeries_monomial]
    congr 3
    omega
  rw [h, quantumDilog_ofPowerSeries hq]
  · rfl
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial,
      if_neg (by omega)]

variable {k q n}

/-- A pair of generators in its degree. -/
theorem ofTensorSquare_gen_tmul_gen (a b : BorelDouble.Gen n) :
    ofTensorSquare k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ
        BorelDouble.mk k q n (FreeAlgebra.ι k b)) =
      HahnSeries.single (genHeight a - genHeight b)
        (leftFactor k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a)) *
          rightFactor k q n (BorelDouble.mk k q n (FreeAlgebra.ι k b))) := by
  rw [ofTensorSquare, Algebra.TensorProduct.lift_tmul, gradedMap_gen, gradedMap_gen,
    HahnSeries.single_mul_single, one_mul, neg_one_mul, sub_eq_add_neg]

/-- A generator in the first factor in its degree. -/
theorem ofTensorSquare_gen_tmul_one (a : BorelDouble.Gen n) :
    ofTensorSquare k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ 1) =
      HahnSeries.single (genHeight a)
        (leftFactor k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a))) := by
  rw [ofTensorSquare, Algebra.TensorProduct.lift_tmul, gradedMap_gen, map_one, mul_one, one_mul]

/-- A generator in the second factor in its degree. -/
theorem ofTensorSquare_one_tmul_gen (a : BorelDouble.Gen n) :
    ofTensorSquare k q n (1 ⊗ₜ BorelDouble.mk k q n (FreeAlgebra.ι k a)) =
      HahnSeries.single (-genHeight a)
        (rightFactor k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a))) := by
  rw [ofTensorSquare, Algebra.TensorProduct.lift_tmul, gradedMap_gen, map_one, one_mul,
    neg_one_mul]

/-- Laurent series with terms in the degrees `-1` and `1` as shifted power series. -/
theorem single_neg_one_add_single_one (x y : A) :
    HahnSeries.single (-1 : ℤ) x + HahnSeries.single (1 : ℤ) y =
      HahnSeries.single (-1 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ A
        (PowerSeries.monomial 0 x + PowerSeries.monomial 2 y) := by
  rw [map_add, ofPowerSeries_monomial, ofPowerSeries_monomial, mul_add,
    HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, one_mul]
  rfl

/-- The shift of degrees is central. -/
theorem commute_single_one (d : ℤ) (x : HahnSeries ℤ A) :
    Commute (HahnSeries.single d (1 : A)) x := by
  ext i
  rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_mul_single, one_mul, mul_one]

/-- The quasi R-matrix moves `1 ⊗ E i + E i ⊗ K' i` to `1 ⊗ E i + E i ⊗ K i`. -/
theorem quasiR_mul_E (hq : IsGeneric (q : k)) (i : Fin n) :
    quasiR k q n * ofTensorSquare k q n (1 ⊗ₜ BorelDouble.E k q n i +
        BorelDouble.E k q n i ⊗ₜ BorelDouble.K' k q n i) =
      ofTensorSquare k q n (1 ⊗ₜ BorelDouble.E k q n i +
        BorelDouble.E k q n i ⊗ₜ BorelDouble.K k q n i) * quasiR k q n := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ _)
    (rootSeries_mul_right (commute_factors k q n) hq i)
  rw [RingHom.map_mul, RingHom.map_mul, ← quasiR_eq_ofPowerSeries k q n hq] at h
  have hg : ∀ a, genHeight a = 0 → ofTensorSquare k q n (1 ⊗ₜ BorelDouble.E k q n i +
      BorelDouble.E k q n i ⊗ₜ BorelDouble.mk k q n (FreeAlgebra.ι k a)) =
        HahnSeries.single (-1 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ _
          (PowerSeries.monomial 0 (rightFactor k q n (BorelDouble.E k q n i)) +
            PowerSeries.monomial 2 (leftFactor k q n (BorelDouble.E k q n i) *
              rightFactor k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a)))) := fun a ha => by
    rw [← single_neg_one_add_single_one, map_add, BorelDouble.E, ofTensorSquare_one_tmul_gen,
      ofTensorSquare_gen_tmul_gen, ha]
    rfl
  rw [BorelDouble.K', BorelDouble.K, hg _ rfl, hg _ rfl, ← mul_assoc,
    ← (commute_single_one (-1) (quasiR k q n)).eq, mul_assoc, mul_assoc]
  exact congrArg _ h

/-- The quasi R-matrix moves `F i ⊗ 1 + K i ⊗ F i` to `F i ⊗ 1 + K' i ⊗ F i`. -/
theorem quasiR_mul_F (hq : IsGeneric (q : k)) (i : Fin n) :
    quasiR k q n * ofTensorSquare k q n (BorelDouble.F k q n i ⊗ₜ 1 +
        BorelDouble.K k q n i ⊗ₜ BorelDouble.F k q n i) =
      ofTensorSquare k q n (BorelDouble.F k q n i ⊗ₜ 1 +
        BorelDouble.K' k q n i ⊗ₜ BorelDouble.F k q n i) * quasiR k q n := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ _)
    (rootSeries_mul_left (commute_factors k q n) hq i)
  rw [RingHom.map_mul, RingHom.map_mul, ← quasiR_eq_ofPowerSeries k q n hq] at h
  have hg : ∀ a, genHeight a = 0 → ofTensorSquare k q n (BorelDouble.F k q n i ⊗ₜ 1 +
      BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ BorelDouble.F k q n i) =
        HahnSeries.single (-1 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ _
          (PowerSeries.monomial 0 (leftFactor k q n (BorelDouble.F k q n i)) +
            PowerSeries.monomial 2 (rightFactor k q n (BorelDouble.F k q n i) *
              leftFactor k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a)))) := fun a ha => by
    rw [← single_neg_one_add_single_one, map_add, BorelDouble.F, ofTensorSquare_gen_tmul_one,
      ofTensorSquare_gen_tmul_gen, ha, (commute_factors k q n _ _).eq]
    rfl
  rw [BorelDouble.K', BorelDouble.K, hg _ rfl, hg _ rfl, ← mul_assoc,
    ← (commute_single_one (-1) (quasiR k q n)).eq, mul_assoc, mul_assoc]
  exact congrArg _ h

/-- An element in degree zero that commutes with a series commutes with its quantum dilogarithm. -/
theorem commute_quantumDilog {a : A} {u : HahnSeries ℤ A}
    (h : Commute (HahnSeries.single 0 a) u) :
    Commute (HahnSeries.single 0 a) (quantumDilog q u) := by
  ext d
  rw [HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_mul_single_zero]
  show a * (if (0 : ℤ) ≤ d then _ else 0) = (if (0 : ℤ) ≤ d then _ else 0) * a
  split_ifs
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (HahnSeries.coeff · d) (h.pow_right j).eq
    simp only [HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_mul_single_zero] at this
    rw [mul_smul_comm, smul_mul_assoc, this]
  · rw [mul_zero, zero_mul]

/-- The weight of a product is the product of the weights. -/
theorem weight_mul {κ r s : A} {a b : k} (hr : κ * r = a • (r * κ)) (hs : κ * s = b • (s * κ)) :
    κ * (r * s) = (a * b) • (r * s * κ) := by
  rw [← mul_assoc, hr, smul_mul_assoc, mul_assoc, hs, mul_smul_comm, smul_smul, mul_assoc]

/-- Root vectors `E_α` and `F_α` of elements of opposite weights have opposite weights. -/
theorem exists_smul_rootVectors {B : Type*} [Ring B] [Algebra k B] {x : Fin n → A} {y : Fin n → B}
    {κ : A} {κ' : B} {c : Fin n → kˣ} (hx : ∀ l, κ * x l = (c l : k) • (x l * κ))
    (hy : ∀ l, κ' * y l = (((c l)⁻¹ : kˣ) : k) • (y l * κ')) (i j : Fin n) :
    ∃ a : kˣ, κ * intervalRootVectorE q x i j = (a : k) • (intervalRootVectorE q x i j * κ) ∧
      κ' * intervalRootVectorF q y i j =
        ((a⁻¹ : kˣ) : k) • (intervalRootVectorF q y i j * κ') := by
  have hfold : ∀ (L : List (Fin n)) (r : A) (r' : B) (a : kˣ), κ * r = (a : k) • (r * κ) →
      κ' * r' = ((a⁻¹ : kˣ) : k) • (r' * κ') → ∃ a : kˣ,
        κ * L.foldl (fun r l => ((q : k) - (q⁻¹ : kˣ))⁻¹ • (r * x l - (q : k) • (x l * r))) r =
          (a : k) • (L.foldl (fun r l => ((q : k) - (q⁻¹ : kˣ))⁻¹ •
            (r * x l - (q : k) • (x l * r))) r * κ) ∧
        κ' * L.foldl (fun r l => ((q : k) - (q⁻¹ : kˣ))⁻¹ •
            (y l * r - ((q⁻¹ : kˣ) : k) • (r * y l))) r' =
          ((a⁻¹ : kˣ) : k) • (L.foldl (fun r l => ((q : k) - (q⁻¹ : kˣ))⁻¹ •
            (y l * r - ((q⁻¹ : kˣ) : k) • (r * y l))) r' * κ') := by
    intro L
    induction L with
    | nil => exact fun r r' a h h' => ⟨a, h, h'⟩
    | cons l L ih =>
      intro r r' a h h'
      refine ih _ _ (a * c l) ?_ ?_
      · rw [mul_smul_comm, mul_sub, mul_smul_comm, weight_mul h (hx l), weight_mul (hx l) h]
        simp only [smul_mul_assoc, sub_mul, smul_sub, smul_smul, Units.val_mul]
        congr 2 <;> ring
      · rw [mul_smul_comm, mul_sub, mul_smul_comm, weight_mul h' (hy l), weight_mul (hy l) h']
        simp only [smul_mul_assoc, sub_mul, smul_sub, smul_smul, mul_inv, Units.val_mul]
        congr 2 <;> ring
  rw [intervalRootVectorE, intervalRootVectorF, List.foldl_map, List.foldl_map]
  exact hfold _ _ _ _ (hx i) (hy i)

/-- The quasi R-matrix commutes with `κ ⊗ κ` for a Cartan generator `κ`. -/
theorem commute_quasiR {a : BorelDouble.Gen n} {c : Fin n → kˣ}
    (hE : ∀ l, BorelDouble.mk k q n (FreeAlgebra.ι k a) * BorelDouble.E k q n l =
      (c l : k) • (BorelDouble.E k q n l * BorelDouble.mk k q n (FreeAlgebra.ι k a)))
    (hF : ∀ l, BorelDouble.mk k q n (FreeAlgebra.ι k a) * BorelDouble.F k q n l =
      (((c l)⁻¹ : kˣ) : k) • (BorelDouble.F k q n l * BorelDouble.mk k q n (FreeAlgebra.ι k a))) :
    Commute (ofTensorSquare k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ
      BorelDouble.mk k q n (FreeAlgebra.ι k a))) (quasiR k q n) := by
  refine Commute.list_prod_right _ _ fun u hu => ?_
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hu
  obtain ⟨b, h, h'⟩ := exists_smul_rootVectors (q := q) hE hF r.1 r.2
  have hc := congrArg (ofTensorSquare k q n) (show
    (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ[k] BorelDouble.mk k q n (FreeAlgebra.ι k a)) *
        -(intervalRootVectorE q (BorelDouble.E k q n) r.1 r.2 ⊗ₜ[k]
          intervalRootVectorF q (BorelDouble.F k q n) r.1 r.2) =
      -(intervalRootVectorE q (BorelDouble.E k q n) r.1 r.2 ⊗ₜ[k]
          intervalRootVectorF q (BorelDouble.F k q n) r.1 r.2) *
        (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ[k]
          BorelDouble.mk k q n (FreeAlgebra.ι k a)) by
    rw [mul_neg, neg_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      h, h', smul_tmul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul])
  rw [map_mul, map_mul] at hc
  have hs := ofTensorSquare_gen_tmul_gen (k := k) (q := q) a a
  rw [sub_self] at hs
  rw [hs] at hc ⊢
  exact commute_quantumDilog hc

end StatementNotions.ClusterRealisation
