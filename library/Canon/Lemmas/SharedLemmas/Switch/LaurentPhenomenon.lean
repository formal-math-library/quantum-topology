import Canon.Lemmas.SharedLemmas.Switch.LaurentPhenomenon.Principal
import Canon.Lemmas.Cluster.SemifieldSeed.Basic

/-!
# The Laurent phenomenon for cluster algebras with coefficients in a semifield

Every seed with coefficients in a semifield is an image of the pair with principal coefficients of
its exchange matrix, when each variable of the pair is divided by a suitable element of the
semifield, and mutations preserve this. So the Laurent phenomenon with principal coefficients gives
it for all coefficients. The mutations of pairs are `Cluster.SkewSymmetrizableSeed.mutationAt`.

## Main results

* `Cluster.clusterVariables_subset_laurentRing_switched`: the Laurent phenomenon.
-/

namespace SharedLemmas

open Cluster SkewSymmetrizableSeed ClusterAlgebra Matrix

section Monomials

variable {P : Type*} [CommGroup P] {m : ℕ}

/-- A monomial is the quotient of its parts with positive and with negative exponents. -/
theorem prod_zpow_max (g : Fin m → P) (b : Fin m → ℤ) :
    ∏ u, g u ^ max (b u) 0 = (∏ u, g u ^ max (-b u) 0) * ∏ u, g u ^ b u := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← zpow_add]
  congr 1
  omega

/-- The monomials of the columns of a mutated matrix. -/
theorem prod_zpow_matrixMutation {ex : Finset (Fin m)} (g : Fin m → P) (B : Matrix (Fin m) ex ℤ)
    {j k : ex} (hk : B k k = 0) (hj : j ≠ k) (z : P) :
    ∏ u, Function.update g k ((∏ u, g u ^ max (-B u k) 0) * z / g k) u ^
        matrixMutation (fun i : ex => (i : Fin m)) B k u j =
      (∏ u, g u ^ B u j) * (∏ u, g u ^ B u k) ^ max (B k j) 0 * z ^ (-B k j) := by
  set D := ∏ u, g u ^ max (-B u k) 0 with hD
  have h : ∀ u, Function.update g k (D * z / g k) u ^
      matrixMutation (fun i : ex => (i : Fin m)) B k u j =
      g u ^ B u j * (g u ^ max (B u k) 0) ^ B k j * (g u ^ B u k) ^ max (-B k j) 0 *
        if u = k then (D * z) ^ (-B k j) else 1 := fun u => by
    rcases eq_or_ne u k with rfl | hu
    · rw [matrixMutation_of_eq _ _ _ _ _ (Or.inl rfl), Function.update_self, if_pos rfl, hk]
      simp [mul_comm, div_eq_mul_inv, mul_zpow]
    · rw [matrixMutation_of_ne _ _ _ _ _ hu hj, Function.update_of_ne hu, if_neg hu, mul_one,
        zpow_add, zpow_add, zpow_mul, zpow_mul]
  have hmax : max (B k j) 0 = B k j + max (-B k j) 0 := by omega
  simp only [h, Finset.prod_mul_distrib, Finset.prod_zpow, prod_zpow_max, ← hD,
    Fintype.prod_ite_eq']
  rw [hmax, zpow_add, mul_zpow, mul_zpow, zpow_neg D]
  simp [mul_comm, mul_left_comm, mul_assoc]

end Monomials

variable {n : ℕ} {K : Type*} [Field K] [Algebra (LaurentRing (n + n)) K]
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- The seed `T` with coefficients in a semifield is the image of the pair `U` under `π`, when each
variable is divided by a value of `g`; the frozen variables become `1`. -/
structure IsSpecialization (π : LaurentRing (n + n) →+* F) (g : Fin (n + n) → P)
    (U : (Fin (n + n) → K) × Matrix (Fin (n + n)) (mutableLabels n) ℤ)
    (T : SemifieldSeed P F (Fin n)) : Prop where
  /-- The exchange matrix is the principal part. -/
  matrix_eq : ∀ i j, U.2 (Fin.castAdd n i) (mutableEquiv n j) = T.B i j
  /-- The coefficients are the monomials of the columns. -/
  prod_eq : ∀ j, ∏ u, g u ^ U.2 u (mutableEquiv n j) = T.y j
  /-- The variables are the images of those of the pair. -/
  map_eq : ∀ u r, algebraMap _ K r = U.1 u → π r = SemifieldSeed.coeff (g u) * Fin.append T.x 1 u

namespace IsSpecialization

variable {π : LaurentRing (n + n) →+* F} {g : Fin (n + n) → P}
  {U : (Fin (n + n) → K) × Matrix (Fin (n + n)) (mutableLabels n) ℤ} {T : SemifieldSeed P F (Fin n)}

/-- The image of a mutated variable. -/
theorem map_mutationAt (h : IsSpecialization π g U T)
    (hinj : Function.Injective (algebraMap (LaurentRing (n + n)) K))
    (hU : ∀ u, ∃ r, algebraMap (LaurentRing (n + n)) K r = U.1 u) (k : Fin n)
    {r : LaurentRing (n + n)}
    (hr : algebraMap _ K r = (mutationAt (mutableEquiv n k) U.1 U.2).1 (Fin.castAdd n k)) :
    π r = SemifieldSeed.coeff ((∏ u, g u ^ max (-U.2 u (mutableEquiv n k)) 0) * (T.y k + 1) /
      g (Fin.castAdd n k)) * T.exchangeVariable k := by
  choose q hq using hU
  have hq' := fun u => h.map_eq u (q u) (hq u)
  have hk := hq' (Fin.castAdd n k)
  rw [Fin.append_left] at hk
  have hx := T.algebraicIndependent.ne_zero k
  have hc : ∀ p : P, (SemifieldSeed.coeff p : F) ≠ 0 := fun p =>
    ((Group.isUnit p).map SemifieldSeed.coeff).ne_zero
  have hne : U.1 (Fin.castAdd n k) ≠ 0 := by
    rw [← hq, map_ne_zero_iff _ hinj]
    exact fun e => mul_ne_zero (hc _) hx (hk.symm.trans (e ▸ map_zero π))
  have hrel : r * q (Fin.castAdd n k) = ∏ u, q u ^ (U.2 u (mutableEquiv n k)).toNat +
      ∏ u, q u ^ (-U.2 u (mutableEquiv n k)).toNat := hinj <| by
    simp only [map_mul, map_add, map_prod, map_pow, hq, hr, mutationAt, coe_mutableEquiv,
      Function.update_self]
    exact div_mul_cancel₀ _ hne
  have hmax := prod_zpow_max g fun u => U.2 u (mutableEquiv n k)
  set D : P := ∏ u, g u ^ max (-U.2 u (mutableEquiv n k)) 0 with hD
  simp only [← Int.toNat_eq_max, zpow_natCast, h.prod_eq] at hD hmax
  have hπ := congrArg π hrel
  simp only [map_mul, map_add, map_prod, map_pow, hk, hq', mul_pow, Finset.prod_mul_distrib] at hπ
  simp only [← map_pow, ← map_prod, hmax, ← hD] at hπ
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, h.matrix_eq, Pi.one_apply,
    one_pow, Finset.prod_const_one, mul_one, map_mul] at hπ
  have hg : (SemifieldSeed.coeff (D * (T.y k + 1) / g (Fin.castAdd n k)) : F) *
      SemifieldSeed.coeff (g (Fin.castAdd n k)) = SemifieldSeed.coeff D *
        SemifieldSeed.coeff (T.y k + 1) := by
    rw [← map_mul, div_mul_cancel, map_mul]
  have hE : SemifieldSeed.coeff (T.y k + 1) * T.x k * T.exchangeVariable k =
      SemifieldSeed.coeff (T.y k) * ∏ i, T.x i ^ (T.B i k).toNat +
        ∏ i, T.x i ^ (-T.B i k).toNat := mul_div_cancel₀ _ (mul_ne_zero (hc _) hx)
  refine mul_right_cancel₀ (mul_ne_zero (hc (g (Fin.castAdd n k))) hx) ?_
  linear_combination hπ - SemifieldSeed.coeff D * hE - T.exchangeVariable k * T.x k * hg

/-- A mutation of a seed is an image of the mutation of the pair. -/
theorem exists_mutate (h : IsSpecialization π g U T)
    (hinj : Function.Injective (algebraMap (LaurentRing (n + n)) K))
    (hU : ∀ u, ∃ r, algebraMap (LaurentRing (n + n)) K r = U.1 u) (k : Fin n) :
    ∃ g' : Fin (n + n) → P,
      IsSpecialization π g' (mutationAt (mutableEquiv n k) U.1 U.2) (T.mutate k) := by
  have hkk : U.2 (Fin.castAdd n k) (mutableEquiv n k) = 0 := (h.matrix_eq k k).trans (T.B_self k)
  refine ⟨Function.update g (Fin.castAdd n k)
      ((∏ u, g u ^ max (-U.2 u (mutableEquiv n k)) 0) * (T.y k + 1) / g (Fin.castAdd n k)),
    fun i j => ?_, fun j => ?_, fun u r hr => ?_⟩
  · simp only [mutationAt, SemifieldSeed.mutate, matrixMutation, of_apply, coe_mutableEquiv, id_eq,
      (Fin.castAdd_injective n n).eq_iff, (mutableEquiv n).apply_eq_iff_eq, h.matrix_eq]
  · rcases eq_or_ne j k with rfl | hj
    · rw [T.mutate_y_self, ← h.prod_eq, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [show (mutationAt (mutableEquiv n j) U.1 U.2).2 u (mutableEquiv n j) = _ from
        matrixMutation_of_eq _ _ _ _ _ (Or.inr rfl), zpow_neg]
      rcases eq_or_ne u (Fin.castAdd n j) with rfl | hu
      · rw [hkk, zpow_zero, zpow_zero]
      · rw [Function.update_of_ne hu]
    · refine (prod_zpow_matrixMutation g U.2 hkk ((mutableEquiv n).injective.ne hj) _).trans ?_
      rw [h.prod_eq, h.prod_eq, coe_mutableEquiv, h.matrix_eq]
      exact (if_neg hj).symm
  · rcases eq_or_ne u (Fin.castAdd n k) with rfl | hu
    · rw [h.map_mutationAt hinj hU k hr, Function.update_self, Fin.append_left]
      exact congrArg _ (Function.update_self k (T.exchangeVariable k) T.x).symm
    · rw [Function.update_of_ne hu, h.map_eq u r (hr.trans (Function.update_of_ne hu _ _))]
      induction u using Fin.addCases with
      | left i =>
        rw [Fin.append_left, Fin.append_left]
        exact congrArg _ (Function.update_of_ne (fun e => hu (congrArg _ e)) _ _).symm
      | right s => rw [Fin.append_right, Fin.append_right]

end IsSpecialization

/-- A seed is an image of the pair with principal coefficients of its exchange matrix, under a map
to the Laurent polynomials in its cluster. -/
theorem exists_isSpecialization (hinj : Function.Injective (algebraMap (LaurentRing (n + n)) K))
    (S : SemifieldSeed P F (Fin n)) : ∃ (π : LaurentRing (n + n) →+* F) (g : Fin (n + n) → P),
      (∀ r, π r ∈ S.laurentRing) ∧ IsSpecialization π g (principalPair K S.B) S := by
  have hx := S.algebraicIndependent.ne_zero
  let t : Fin (n + n) → (S.laurentRing)ˣ := Fin.append
    (fun i => ⟨⟨S.x i, Algebra.subset_adjoin (.inl ⟨i, rfl⟩)⟩,
      ⟨(S.x i)⁻¹, Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩, Subtype.ext (mul_inv_cancel₀ (hx i)),
      Subtype.ext (inv_mul_cancel₀ (hx i))⟩)
    (fun s => Units.map ((algebraMap (MonoidAlgebra ℤ P) S.laurentRing).toMonoidHom.comp
      (MonoidAlgebra.of ℤ P)) (toUnits (S.y s)))
  let χ : Multiplicative (Fin (n + n) → ℤ) →* S.laurentRing :=
    { toFun := fun a => (∏ u, t u ^ a.toAdd u : (S.laurentRing)ˣ)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }
  let π : LaurentRing (n + n) →+* F := S.laurentRing.val.toRingHom.comp
    (AddMonoidAlgebra.lift ℤ S.laurentRing _ χ).toRingHom
  refine ⟨π, Fin.append 1 S.y, fun r => SetLike.coe_mem _,
    fun i j => Fin.append_left (S.B · j) _ i, fun j => ?_, fun u r hr => ?_⟩
  · simp only [principalPair, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
      mutableVertex_mutableEquiv, Pi.one_apply, one_zpow, Finset.prod_const_one, one_mul]
    simp [Pi.single_apply, apply_ite]
  · have hπ : π r = t u := by
      have ht : ∏ v, t v ^ (Pi.single u 1 : Fin (n + n) → ℤ) v = t u := by
        simp [Pi.single_apply, apply_ite]
      rw [hinj hr, ← ht]
      simp [π, χ]
    rw [hπ]
    induction u using Fin.addCases with
    | left i => simp [t]
    | right s =>
      rw [Fin.append_right, Fin.append_right, Pi.one_apply, mul_one]
      exact congrArg (fun z : (S.laurentRing)ˣ => (z : F)) (Fin.append_right _ _ s)

end SharedLemmas

namespace Cluster

open ClusterAlgebra SharedLemmas

universe u v

/-- **The Laurent phenomenon**, proved with `Cluster.SkewSymmetrizableSeed.mutationAt`. -/
theorem clusterVariables_subset_laurentRing_switched {P : Type u} [CoefficientSemifield P]
    {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F] {n : ℕ}
    (S₀ S : SemifieldSeed P F (Fin n)) (hS : S₀.Reachable S) :
    S₀.clusterVariables ⊆ (S.laurentRing : Set F) := by
  rintro _ hz
  obtain ⟨T, hT, i, rfl⟩ := SemifieldSeed.mem_clusterVariables.1 hz
  replace hT := hS.symm.trans hT
  clear hz
  let K := FractionRing (LaurentRing (n + n))
  have hinj := IsFractionRing.injective (LaurentRing (n + n)) K
  obtain ⟨π, g₀, hπ, h₀⟩ := exists_isSpecialization hinj S
  obtain ⟨U, g, hU, hg⟩ : ∃ U g, SkewSymmetrizableSeed.LabelledReachable (principalPair K S.B) U ∧
      IsSpecialization π g U T := by
    induction hT with
    | refl => exact ⟨_, g₀, .refl, h₀⟩
    | tail _ hstep ih =>
      obtain ⟨k, rfl⟩ := hstep
      obtain ⟨U, g, hU, hg⟩ := ih
      obtain ⟨g', hg'⟩ := hg.exists_mutate hinj (exists_algebraMap_eq S.skewSymmetrizable hU) k
      exact ⟨_, g', hU.tail ⟨_, rfl⟩, hg'⟩
  obtain ⟨r, hr⟩ := exists_algebraMap_eq S.skewSymmetrizable hU (Fin.castAdd n i)
  have hx : T.x i = SemifieldSeed.coeff (g (Fin.castAdd n i))⁻¹ * π r := by
    rw [hg.map_eq _ r hr, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, Fin.append_left]
  exact hx ▸ mul_mem (S.laurentRing.algebraMap_mem _) (hπ r)

end Cluster
