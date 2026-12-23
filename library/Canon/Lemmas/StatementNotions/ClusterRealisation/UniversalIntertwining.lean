import Canon.Lemmas.FurtherTheory.ClusterRealisation.CoproductIntertwining

/-!
# The quasi R-matrix and the coproducts, in every algebra

Let `L` and `R` be two maps of `D_q(𝔟)` to an algebra whose images commute.  In power series over
this algebra, in a variable that counts weights, the product of the quantum dilogarithms of the
`-L E_α R F_α` over the positive roots carries the images of the coproducts of `E i` and `F i`,
after conjugation by the Cartan factor, to those of the opposite coproducts.

## Main definitions

* `StatementNotions.ClusterRealisation.rootSeries`: the product over the positive roots.

## Main results

* `StatementNotions.ClusterRealisation.rootSeries_mul_right`,
  `StatementNotions.ClusterRealisation.rootSeries_mul_left`: the two equations.
-/

open QuantumGroup QuantumGroup.ClusterRealisation QuantumGroup.TypeAStraightening
  QuasiRFactorisation NoncommutativeDilog FurtherTheory.ClusterRealisation PowerSeries

namespace StatementNotions.ClusterRealisation

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- Elements of an algebra, one for each node, in degree one of the power series over it. -/
noncomputable abbrev linearTerms (g : Fin n → B) : ℕ → B⟦X⟧ :=
  extendZero fun i => monomial 1 (g i)

/-- The term of a node. -/
theorem linearTerms_apply (g : Fin n → B) (i : Fin n) : linearTerms g i = monomial 1 (g i) :=
  extendZero_apply _ i

/-- The terms have no constant coefficient. -/
theorem constantCoeff_linearTerms (g : Fin n → B) (l : ℕ) :
    constantCoeff (linearTerms g l) = 0 := by
  rw [linearTerms, extendZero]
  split_ifs
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg zero_ne_one]
  · exact map_zero _

/-- Commuting elements give commuting terms. -/
theorem commute_linearTerms {g : Fin n → B} {y : B} (m : ℕ) (h : ∀ i, Commute (g i) y) (l : ℕ) :
    Commute (linearTerms g l) (monomial m y) := by
  rw [linearTerms, extendZero]
  split_ifs
  · show _ * _ = _ * _
    rw [monomial_mul_monomial, monomial_mul_monomial, (h _).eq, add_comm]
  · exact Commute.zero_left _

/-- The quantum Serre relations pass to the terms. -/
theorem isChainSerre_linearTerms {g : Fin n → B}
    (hc : ∀ i j : Fin n, (i : ℕ) + 1 < j → Commute (g i) (g j))
    (hs : ∀ i j : Fin n, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
      g i ^ 2 * g j + g j * g i ^ 2 = ((q : k) + (q⁻¹ : kˣ)) • (g i * g j * g i)) :
    IsChainSerre (q : k) (linearTerms g) := by
  refine isChainSerre_extendZero _ (fun i j h => ?_) fun i j h => ?_
  · show _ * _ = _ * _
    rw [monomial_mul_monomial, monomial_mul_monomial, (hc i j h).eq]
  · have := hs i j h
    rw [sq, ← mul_assoc, Units.val_inv_eq_inv_val] at this
    simp only [monomial_mul_monomial, ← map_add, this, LinearMap.map_smul_of_tower]

/-- Elements that act on others as `E i`, `K i`, `K' i` on the lowering generators. -/
theorem isRaising_linearTerms {g : Fin n → B} {i : Fin n} {x κ κ' : B}
    (hne : ∀ j ≠ i, Commute x (g j))
    (hself : x * g i - g i * x = ((q : k) - (q⁻¹ : kˣ)) • (κ - κ'))
    (hK : ∀ j, κ * g j = ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (g j * κ))
    (hK' : ∀ j, κ' * g j = ((q ^ CartanMatrix.A n i j : kˣ) : k) • (g j * κ')) :
    IsRaising (q : k) (linearTerms g) i (monomial 1 x) (monomial 2 κ) (monomial 2 κ') := by
  have hz : ∀ l, n ≤ l → linearTerms g l = 0 := fun l hl => extendZero_of_le _ hl
  have h0 : ∀ y : B, constantCoeff (monomial 2 y) = 0 := fun y => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg (by omega)]
  refine ⟨fun j hj => ?_, ?_, ⟨h0 κ, fun j => ?_⟩, h0 κ', fun j => ?_⟩
  · rcases Nat.lt_or_ge j n with h | h
    · show _ * _ = _ * _
      rw [linearTerms_apply g ⟨j, h⟩, monomial_mul_monomial, monomial_mul_monomial,
        (hne ⟨j, h⟩ fun e => hj (congrArg Fin.val e)).eq]
    · rw [hz j h]
      exact Commute.zero_right _
  · rw [linearTerms_apply, monomial_mul_monomial, monomial_mul_monomial, ← map_sub, hself,
      LinearMap.map_smul_of_tower, map_sub, Units.val_inv_eq_inv_val]
  · rcases Nat.lt_or_ge j n with h | h
    · rw [linearTerms_apply g ⟨j, h⟩, monomial_mul_monomial, monomial_mul_monomial, hK,
        letterScalar_eq_cartan q i ⟨j, h⟩, LinearMap.map_smul_of_tower]
    · simp [hz j h]
  · rcases Nat.lt_or_ge j n with h | h
    · rw [linearTerms_apply g ⟨j, h⟩, monomial_mul_monomial, monomial_mul_monomial, hK',
        letterScalar_eq_cartan q i ⟨j, h⟩, LinearMap.map_smul_of_tower, smul_smul, ← Units.val_mul,
        ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
    · simp [hz j h]

/-- The root vectors of the terms. -/
theorem rootVec_linearTerms (g : Fin n → B) (a d : ℕ) : rootVec (q : k) (linearTerms g) a d =
    monomial (d + 1) (rootVec (q : k) (extendZero g) a d) := by
  have h : ∀ l, linearTerms g l = monomial 1 (extendZero g l) := fun l => by
    rw [linearTerms, extendZero, extendZero]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  induction d with
  | zero => exact h a
  | succ d ih =>
    rw [rootVec, rootVec, ih, h, qComm, qComm, monomial_mul_monomial, monomial_mul_monomial,
      add_comm 1, map_sub, LinearMap.map_smul_of_tower]

/-- The variable raises the degrees of two terms. -/
theorem X_mul_terms (x y : B) :
    (X : B⟦X⟧) * (monomial 0 x + monomial 2 y) = monomial 1 x + monomial (1 + 2) y := by
  rw [X_eq, mul_add, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]

section Double

variable (L R : BorelDouble k q n →ₐ[k] B)

/-- The product, over the positive roots `α` in the normal ordering, of the quantum dilogarithms of
the `-L E_α R F_α`, each in twice the height of its root. -/
noncomputable def rootSeries : B⟦X⟧ :=
  ((normalOrdering n).map fun r => dilog (q : k) (monomial (2 * ((r.2 : ℕ) - r.1 + 1))
    (-(L (intervalRootVectorE q (BorelDouble.E k q n) r.1 r.2) *
      R (intervalRootVectorF q (BorelDouble.F k q n) r.1 r.2))))).prod

/-- The product over the roots is that over the root vectors of the two families of terms. -/
theorem rootSeries_eq_theta : rootSeries L R =
    theta (q : k) (linearTerms fun i => L (BorelDouble.E k q n i))
      (linearTerms fun i => R (BorelDouble.F k q n i)) n := by
  rw [theta_eq_prod, rootSeries, map_normalOrdering _ (fun a d => rootFactor (q : k)
    (linearTerms fun i => L (BorelDouble.E k q n i))
      (linearTerms fun i => R (BorelDouble.F k q n i)) a d)]
  intro i j d hd
  have hE := (map_intervalRootVector q L (BorelDouble.E k q n) i j).1
  have hF := (map_intervalRootVector q R (BorelDouble.F k q n) i j).2
  rw [rootFactor, lowerRootVector, rootVec_linearTerms, rootVec_linearTerms, hE, hF,
    intervalRootVectorE_eq_rootVec q (extendZero_apply fun i => L (BorelDouble.E k q n i)) i j hd,
    intervalRootVectorF_eq_rootVec q (extendZero_apply fun i => R (BorelDouble.F k q n i)) i j hd]
  have hc : ((q : k) - (q⁻¹ : kˣ))⁻¹ * (-((q : k)⁻¹) * ((q : k) - (q⁻¹ : kˣ))⁻¹) =
      -((q : k)⁻¹) * (((q : k) - (q : k)⁻¹) ^ 2)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, sq, mul_inv]
    ring
  rw [smul_mul_smul_comm, ← mul_pow, hc, map_neg, mul_smul_comm (β := B⟦X⟧), monomial_mul_monomial,
    LinearMap.map_smul_of_tower, show 2 * (((i, j).2 : ℕ) - ((i, j).1 : ℕ) + 1) = d + 1 + (d + 1) by
      simp only
      omega]

/-- The relations of `D_q(𝔟)` among the images of the generators. -/
theorem image_relations (φ : BorelDouble k q n →ₐ[k] B) :
    IsChainSerre (q : k) (linearTerms fun i => φ (BorelDouble.E k q n i)) ∧
      IsChainSerre (q : k) (linearTerms fun i => φ (BorelDouble.F k q n i)) := by
  constructor
  · refine isChainSerre_linearTerms (fun i j h => Commute.map (show _ = _ by
      simpa [BorelDouble.E] using BorelDouble.mk_eq_of_rel
        (.comm_E (k := k) (q := q) i j (BorelDouble.cartan_far (Or.inl h)))) φ) fun i j h => ?_
    have := congrArg φ (BorelDouble.mk_eq_of_rel
      (.serre_E (k := k) (q := q) i j (BorelDouble.cartan_adjacent h)))
    simp only [map_add, map_mul, map_smul, map_pow] at this
    exact this
  · refine isChainSerre_linearTerms (fun i j h => Commute.map (show _ = _ by
      simpa [BorelDouble.F] using BorelDouble.mk_eq_of_rel
        (.comm_F (k := k) (q := q) i j (BorelDouble.cartan_far (Or.inl h)))) φ) fun i j h => ?_
    have := congrArg φ (BorelDouble.mk_eq_of_rel
      (.serre_F (k := k) (q := q) i j (BorelDouble.cartan_adjacent h)))
    simp only [map_add, map_mul, map_smul, map_pow] at this
    exact this

variable {L R} (hLR : ∀ x y, Commute (L x) (R y))
include hLR

/-- The two families of terms commute. -/
theorem commute_terms (a b : ℕ) :
    Commute (linearTerms (fun i => L (BorelDouble.E k q n i)) a)
      (linearTerms (fun i => R (BorelDouble.F k q n i)) b) := by
  rcases Nat.lt_or_ge b n with h | h
  · rw [show linearTerms (fun i => R (BorelDouble.F k q n i)) b = monomial 1
      (R (BorelDouble.F k q n ⟨b, h⟩)) from extendZero_apply _ ⟨b, h⟩]
    exact commute_linearTerms 1 (fun i => hLR _ _) a
  · rw [show linearTerms (fun i => R (BorelDouble.F k q n i)) b = 0 from extendZero_of_le _ h]
    exact Commute.zero_right _

variable (hq : IsGeneric (q : k))
include hq

/-- The product over the roots moves the image of `E i` under the second map by the term in `K i`
and that in `K' i`. -/
theorem rootSeries_mul_right (i : Fin n) :
    rootSeries L R * (monomial 0 (R (BorelDouble.E k q n i)) +
        monomial 2 (L (BorelDouble.E k q n i) * R (BorelDouble.K' k q n i))) =
      (monomial 0 (R (BorelDouble.E k q n i)) +
        monomial 2 (L (BorelDouble.E k q n i) * R (BorelDouble.K k q n i))) * rootSeries L R := by
  have rel : ∀ {a b}, BorelDouble.Rel k q n a b →
      R (BorelDouble.mk k q n a) = R (BorelDouble.mk k q n b) :=
    fun h => congrArg R (BorelDouble.mk_eq_of_rel h)
  have main := (CanIntertwine.mk hq (image_relations L).1 (image_relations R).2 (commute_terms hLR)
    (commute_linearTerms 1 fun _ => hLR _ (BorelDouble.E k q n i))
    (commute_linearTerms 2 fun _ => hLR _ (BorelDouble.K k q n i))
    (commute_linearTerms 2 fun _ => hLR _ (BorelDouble.K' k q n i)) (constantCoeff_linearTerms _)
    (isRaising_linearTerms (fun j hj => ?_) ?_ (fun j => ?_) fun j => ?_)).mul_theta i.isLt
  · rw [← rootSeries_eq_theta, linearTerms_apply, monomial_mul_monomial,
      monomial_mul_monomial] at main
    refine X_mul_cancel ?_
    rw [← mul_assoc, X_mul, mul_assoc, ← mul_assoc X, X_mul_terms, X_mul_terms]
    exact main.symm
  · have := rel (.E_F_ne i j hj.symm)
    rwa [map_mul, map_mul, map_mul, map_mul] at this
  · have := rel (.E_F i)
    simp only [map_mul, map_sub, map_smul] at this
    exact this
  · have := rel (.K_F i j)
    simp only [map_mul, map_smul] at this
    exact this
  · have := rel (.K'_F i j)
    simp only [map_mul, map_smul] at this
    exact this

/-- The product over the roots moves the image of `F i` under the first map by the term in `K i` and
that in `K' i`. -/
theorem rootSeries_mul_left (i : Fin n) :
    rootSeries L R * (monomial 0 (L (BorelDouble.F k q n i)) +
        monomial 2 (R (BorelDouble.F k q n i) * L (BorelDouble.K k q n i))) =
      (monomial 0 (L (BorelDouble.F k q n i)) +
        monomial 2 (R (BorelDouble.F k q n i) * L (BorelDouble.K' k q n i))) * rootSeries L R := by
  have rel : ∀ {a b}, BorelDouble.Rel k q n a b →
      L (BorelDouble.mk k q n a) = L (BorelDouble.mk k q n b) :=
    fun h => congrArg L (BorelDouble.mk_eq_of_rel h)
  have main := (CanIntertwine.mk hq (image_relations R).2 (image_relations L).1
    (fun a b => (commute_terms hLR b a).symm)
    (commute_linearTerms 1 fun _ => (hLR (BorelDouble.F k q n i) _).symm)
    (commute_linearTerms 2 fun _ => (hLR (BorelDouble.K' k q n i) _).symm)
    (commute_linearTerms 2 fun _ => (hLR (BorelDouble.K k q n i) _).symm)
    (constantCoeff_linearTerms _)
    (isRaising_linearTerms (fun j hj => ?_) ?_ (fun j => ?_) fun j => ?_)).mul_theta i.isLt
  · rw [theta_comm fun a b => (commute_terms hLR b a).symm, ← rootSeries_eq_theta,
      linearTerms_apply, monomial_mul_monomial, monomial_mul_monomial] at main
    refine X_mul_cancel ?_
    rw [← mul_assoc, X_mul, mul_assoc, ← mul_assoc X, X_mul_terms, X_mul_terms]
    exact main.symm
  · have := rel (.E_F_ne j i hj)
    rw [map_mul, map_mul, map_mul, map_mul] at this
    exact this.symm
  · have := rel (.E_F i)
    simp only [map_mul, map_sub, map_smul] at this
    refine (neg_sub _ _).symm.trans ((congrArg Neg.neg this).trans ?_)
    rw [← smul_neg, neg_sub]
    rfl
  · have := rel (.K'_E i j)
    simp only [map_mul, map_smul] at this
    exact this
  · have := rel (.K_E i j)
    simp only [map_mul, map_smul] at this
    exact this

end Double

end StatementNotions.ClusterRealisation
