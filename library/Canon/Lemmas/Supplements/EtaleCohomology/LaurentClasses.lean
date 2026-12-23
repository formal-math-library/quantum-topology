import Canon.Lemmas.Supplements.EtaleCohomology.BoundedFlasque
import Canon.Lemmas.Supplements.EtaleCohomology.FiniteClasses
import Canon.Lemmas.Supplements.EtaleCohomology.Fork
import Canon.Lemmas.Supplements.EtaleCohomology.KummerTower
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Finite cohomology of products with the punctured line

Let `E` be an algebra over an algebraically closed field `k` and `N` an integer that is invertible
in `k`. The limit of the tower of the Kummer coverings of the punctured line has no cohomology, and
the cohomology of the punctured line over `E` is the homotopy equaliser of the identity and of an
automorphism of this limit. So it is finite, if the cohomology of `E` is finite.

## Main results

* `EtaleCohomology.isEquiv_toTensorRight_towerLimit`: the limit has no cohomology over `E`.
* `EtaleCohomology.HasFiniteClasses.tensor_laurent`: finiteness for the punctured line over `E`.
-/

universe u v

open CategoryTheory MonoidalCategory LaurentPolynomial TensorProduct Algebra.TensorProduct
open StatementNotions StatementNotions.EtaleCohomology StatementNotions.EtaleCohomology.FunctorComplex
open ComparisonTheorems.GeometricCanonicalBasis

namespace Supplements.EtaleCohomology

section TorsionComplex

variable {k : Type u} [CommRing k] {J : FlasqueComplex.{u, v} k} {N : ℕ}

theorem isBoundedFlasque_torsionComplex : IsBoundedFlasque (J.torsionComplex N) where
  isFlasque := J.isFlasque_torsionComplex N
  exists_eq_zero := ⟨-1, fun _ hn ↦ FlasqueComplex.torsionComplex_eq_zero (by omega)⟩

theorem isExactAt_torsionComplex_of_lt {n : ℤ} (hn : n < -1) (E : CommAlgCat.{u} k) :
    (J.torsionComplex N).IsExactAt n E := fun x _ ↦
  ⟨0, (map_zero _).trans (FlasqueComplex.torsionComplex_eq_zero (by omega) E x).symm⟩

variable {R : Type u} [CommRing R] [Algebra k R]

theorem isExactAt_torsionComplex_natCast {n : ℕ} (h : ∀ x : J.obj (n + 1) R, N • x = 0 →
    J.d (n + 1) R x = 0 → J.IsTorsionBoundary N (n + 1) x) :
    (J.torsionComplex N).IsExactAt n (.of k R) := fun x hx ↦ by
  obtain ⟨y, hNy, hy⟩ := h x.1 x.2 (congr_arg Subtype.val hx)
  exact ⟨⟨y, hNy⟩, Subtype.ext hy⟩

theorem isExactAt_torsionComplex_of_isTorsionAcyclic (h : J.IsTorsionAcyclic N R) {n : ℤ}
    (hn : n ≠ -1) : (J.torsionComplex N).IsExactAt n (.of k R) := by
  obtain hn | hn := hn.lt_or_gt
  · exact isExactAt_torsionComplex_of_lt hn _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    exact isExactAt_torsionComplex_natCast (h n)

end TorsionComplex

section Fork

variable {k : Type u} [CommRing k] {L B : CommAlgCat.{u} k} {i : L ⟶ B} {γ : B ⟶ B}

theorem tensoringRight_comp (h : i ≫ γ = i) : (tensoringRight (CommAlgCat.{u} k)).map i ≫
    (tensoringRight _).map γ = (tensoringRight _).map i ≫ 𝟙 _ := by
  rw [← Functor.map_comp, h, Category.comp_id]

/-- The complex of a fork of algebras is flasque. -/
theorem IsBoundedFlasque.fork {G : FunctorComplex.{v} (CommAlgCat.{u} k)} (hG : IsBoundedFlasque G)
    (h : i ≫ γ = i) : IsBoundedFlasque (fork G (tensoringRight_comp h)) where
  isFlasque n := ((hG.isFlasque _).tensorRight L).prod
    (((hG.isFlasque _).tensorRight B).prod ((hG.isFlasque n).tensorRight B))
  exists_eq_zero := by
    obtain ⟨n₀, h⟩ := hG.exists_eq_zero
    exact ⟨n₀ - 2, fun n hn E x ↦ Prod.ext (h _ (by omega) _ x.1)
      (Prod.ext (h _ (by omega) _ x.2.1) (h _ (by omega) _ x.2.2))⟩

end Fork

variable {k : Type u} [Field k] [IsAlgClosed k] {J : UnitsResolution.{u, v} k} {N : ℕ}
  (hN : (N : k) ≠ 0)

include hN

/-- An algebra has the same cohomology of roots of unity as the limit of the tower over it. -/
theorem isEquiv_toTensorRight_towerLimit (E : CommAlgCat.{u} k) :
    IsEquiv (J.torsionComplex N) (toObj (toTensorRight (towerLimit k N)) E) := by
  have hN0 : N ≠ 0 := fun h ↦ hN (by rw [h, Nat.cast_zero])
  refine (isExact_cone_iff _).1 ((isBoundedFlasque_torsionComplex.cone _).isExact_of_isLocalRing
    (A := E) fun C _ _ _ _ _ _ ↦ (isExact_cone_iff _).2 ?_)
  have hNC : IsUnit (N : C) := by simpa using hN.isUnit.map (algebraMap k C)
  refine FlasqueComplex.isTorsionEquiv_iff.1 (J.isTorsionEquiv_of_isTorsionAcyclic
    (f := includeLeft) hN0 (J.isTorsionAcyclic_of_hasEtaleSections hN0 hNC)
    (isTorsionAcyclic_towerLimit hN) (fun x _ h ↦ ?_) fun y hy ↦ ?_)
  · exact includeLeft_injective (algebraMap k (towerLimit k N)).injective (h.trans (map_one _).symm)
  · obtain ⟨y, rfl⟩ := IsUnit.of_pow_eq_one hy hN0
    have hy : y ^ N = 1 := Units.ext hy
    obtain ⟨ξ, hξ, h⟩ := exists_constant_eq_towerLimit (J := J) hN (x := J.ε _ (.ofMul y))
      (by rw [← map_nsmul, ← ofMul_pow, hy, ofMul_one, map_zero]) ((J.d_eq_zero_iff _).2 ⟨_, rfl⟩)
    have hξ : ξ.toMul ^ N = 1 := hξ
    refine ⟨algebraMap k C ξ.toMul, ?_, ?_⟩
    · rw [← map_pow, ← Units.val_pow_eq_pow_val, hξ, Units.val_one, map_one]
    · exact (AlgHom.commutes _ _).trans
        (congr_arg (fun u ↦ (u.toMul : C ⊗[k] towerLimit k N)) (J.ε_injective _ h))

section StrictlyLocal

variable {C : Type u} [CommRing C] [IsLocalRing C] [HasEtaleSections C] [Algebra k C]

theorem isExactAt_torsionComplex_laurent {n : ℤ} (hn : n ≠ -1) (hn' : n ≠ 0) :
    (J.torsionComplex N).IsExactAt n (.of k (C ⊗[k] k[T;T⁻¹])) := by
  obtain hn | hn := hn.lt_or_gt
  · exact isExactAt_torsionComplex_of_lt hn _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by simpa using hn')
    exact isExactAt_torsionComplex_natCast fun x hNx hx ↦ isTorsionBoundary_laurent hN hNx hx

/-- The cohomology of the punctured line over a strictly local algebra is the homotopy equaliser of
two maps of the cohomology of the limit of the tower. -/
theorem isExact_fork_of_isLocalRing {ζ : kˣ} (hζ : IsPrimitiveRoot ζ N)
    {γ : towerLimit k N →ₐ[k] towerLimit k N}
    (h : CommAlgCat.ofHom (towerMap k N 0) ≫ CommAlgCat.ofHom γ =
      CommAlgCat.ofHom (towerMap k N 0))
    (hγ : ∀ v : J.obj 0 k[T;T⁻¹],
      J.map 0 γ (rootDifference N v 0) = rootDifference N v 0 - constant J _ (.ofMul ζ)) :
    IsExact (fork (J.torsionComplex N) (tensoringRight_comp h)) (.of k C) := by
  have hN0 : N ≠ 0 := fun h ↦ hN (by rw [h, Nat.cast_zero])
  have : NeZero N := ⟨hN0⟩
  have : Nontrivial (C ⊗[k] towerLimit k N) :=
    (includeLeft_injective (S := k) (A := C)
      (algebraMap k (towerLimit k N)).injective).nontrivial
  have hB {n : ℤ} (hn : n ≠ -1) := isExactAt_torsionComplex_of_isTorsionAcyclic
    (isTorsionAcyclic_towerLimit (J := J) hN (C := C)) hn
  -- the Kummer class of the coordinate and its primitive at the limit
  obtain ⟨v, hv⟩ := J.exists_nsmul_eq hN0 (J.ε k[T;T⁻¹] (.ofMul (coordinate k)))
  let v' : J.obj 0 (C ⊗[k] k[T;T⁻¹]) := J.map 0 includeRight v
  let w : J.obj 0 (C ⊗[k] towerLimit k N) := J.map 0 includeRight (rootDifference N v 0)
  let γ' : C ⊗[k] towerLimit k N →ₐ[k] C ⊗[k] towerLimit k N :=
    Algebra.TensorProduct.map (.id k C) γ
  have hNv : N • J.d 0 _ v' = 0 := by
    rw [← map_nsmul, ← map_nsmul, hv, J.map_ε, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩]
  have hNw : N • w = 0 := by rw [← map_nsmul, nsmul_rootDifference hv 0, map_zero]
  have hw : J.map 1 (baseTowerMap N C 0) (J.d 0 _ v') = J.d 0 _ w := map_baseTowerMap_d v 0
  have hγ' : γ'.comp (baseTowerMap N C 0) = baseTowerMap N C 0 :=
    (Algebra.TensorProduct.map_comp _ _ _ _).symm.trans
      (congr_arg (Algebra.TensorProduct.map (.id k C)) (congr_arg CommAlgCat.Hom.hom h))
  have hγw : J.map 0 γ' w = w - constant J _ (.ofMul ζ) := by
    rw [← J.map_comp, show γ'.comp includeRight = includeRight.comp γ from AlgHom.ext fun _ ↦ rfl,
      J.map_comp, hγ, map_sub, map_constant]
  intro n
  by_cases h₁ : n = -1
  · obtain rfl := h₁
    refine isExactAt_fork (isExactAt_torsionComplex_laurent hN (by omega) (by omega))
      (hB (by omega)) fun z hz ↦ ?_
    obtain ⟨ξ, hξ, h'⟩ := exists_constant_eq_towerLimit hN z.2 (congr_arg Subtype.val hz)
    replace hξ : N • -ξ = 0 := by rw [neg_nsmul, hξ, neg_zero]
    obtain ⟨m, -, hm⟩ := (IsPrimitiveRoot.coe_units_iff.2 hζ).eq_pow_of_pow_eq_one
      (congr_arg Units.val (show (-ξ).toMul ^ N = 1 from hξ))
    replace hm : m • Additive.ofMul ζ = -ξ := Units.ext hm
    refine ⟨⟨m • J.d 0 _ v', ?_⟩, ⟨m • w, ?_⟩, 0, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
    · change N • m • J.d 0 _ v' = 0
      rw [smul_comm, hNv, smul_zero]
    · change N • m • w = 0
      rw [smul_comm, hNw, smul_zero]
    · change J.d 1 _ (m • J.d 0 _ v') = 0
      rw [map_nsmul, J.d_d, smul_zero]
    · change J.map 1 (baseTowerMap N C 0) (m • J.d 0 _ v') = J.d 0 _ (m • w)
      rw [map_nsmul, hw, map_nsmul]
    · rw [map_zero, add_zero, ← h']
      change J.map 0 γ' (m • w) - J.map 0 (.id k _) (m • w) = constant J _ ξ
      rw [map_nsmul, hγw, J.map_id, ← smul_sub, sub_sub_cancel_left, smul_neg, ← map_nsmul, hm,
        map_neg, neg_neg]
  by_cases h₂ : n = -2
  · obtain rfl := h₂
    refine isExactAt_fork_iff.2 fun x y z hx hy hz ↦ ?_
    obtain rfl := FlasqueComplex.torsionComplex_eq_zero (by omega) _ z
    rw [map_zero, add_zero] at hz
    obtain ⟨m, a, hNa, ha⟩ := exists_d_add_zsmul_eq_laurent hN hv x.2 (congr_arg Subtype.val hx)
    let y' : J.obj 0 (C ⊗[k] towerLimit k N) := y.1
    replace hy : J.map 1 (baseTowerMap N C 0) x.1 = J.d 0 _ y' := congr_arg Subtype.val hy
    replace hz : J.map 0 γ' y' = y' :=
      (sub_eq_zero.1 (congr_arg Subtype.val hz)).trans (J.map_id 0 y')
    obtain ⟨ξ, hξ, h'⟩ := exists_constant_eq_towerLimit hN
      (x := y' - J.map 0 (baseTowerMap N C 0) a - m • w) (by
        rw [smul_sub, smul_sub, ← map_nsmul, hNa, smul_comm, hNw, smul_zero, map_zero, sub_zero,
          sub_zero]
        exact y.2) (by
        rw [map_sub, map_sub, ← hy, ← ha, map_add, map_add, map_zsmul, map_zsmul, hw, map_zsmul,
          J.d_map 0 (baseTowerMap N C 0)]
        abel)
    rw [eq_comm, sub_sub, sub_eq_iff_eq_add] at h'
    rw [h', map_add, map_constant, map_add, ← J.map_comp, hγ', map_zsmul, hγw, smul_sub,
      add_left_cancel_iff, add_left_cancel_iff, sub_eq_self] at hz
    obtain ⟨m, rfl⟩ : (N : ℤ) ∣ m := (hζ.zpow_eq_one_iff_dvd m).1
      (constant_injective (J := J) (R := C ⊗[k] towerLimit k N) (a₁ := m • .ofMul ζ) (a₂ := 0)
        (by rw [map_zsmul, hz, map_zero]))
    have hmN {A : Type v} [AddCommGroup A] {t : A} (ht : N • t = 0) : ((N : ℤ) * m) • t = 0 := by
      rw [mul_comm, mul_smul, natCast_zsmul, ht, smul_zero]
    refine ⟨⟨a + constant J _ ξ, ?_⟩, 0, 0, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
    · change N • (a + constant J _ ξ) = 0
      rw [smul_add, hNa, ← map_nsmul, hξ, map_zero, add_zero]
    · change J.d 0 _ (a + constant J _ ξ) = x.1
      rw [← ha, map_add, map_add, d_constant, map_zsmul, hmN hNv]
    · refine (congr_arg Subtype.val ((congr_arg _ (map_zero _)).trans (sub_zero _))).trans ?_
      change J.map 0 (baseTowerMap N C 0) (a + constant J _ ξ) = y'
      rw [h', map_add, map_constant, hmN hNw, add_zero, add_comm]
    · rw [map_zero, map_zero, map_zero, sub_zero, add_zero]
  by_cases h₃ : n = -3
  · obtain rfl := h₃
    refine isExactAt_fork_iff.2 fun x y z hx hy hz ↦ ?_
    obtain rfl := FlasqueComplex.torsionComplex_eq_zero (by omega) _ y
    obtain rfl := FlasqueComplex.torsionComplex_eq_zero (by omega) _ z
    obtain ⟨ξ, hξ, h'⟩ := exists_constant_eq_laurent hN x.2 (congr_arg Subtype.val hx)
    replace hy : J.map 0 (baseTowerMap N C 0) x.1 = 0 :=
      congr_arg Subtype.val (hy.trans (map_zero _))
    rw [← h', map_constant, map_eq_zero_iff _ constant_injective] at hy
    refine ⟨0, 0, 0, Subtype.ext ?_, ?_, ?_⟩
    · rw [map_zero, ← h', hy, map_zero]
      rfl
    · rw [map_zero, map_zero, sub_zero]
    · rw [map_zero, map_zero, map_zero, sub_zero, add_zero]
  refine isExactAt_fork (isExactAt_torsionComplex_laurent hN (by omega) (by omega))
    (hB (by omega)) fun z hz ↦ ?_
  obtain ⟨c, hc⟩ := hB h₁ z hz
  exact ⟨0, 0, c, map_zero _, by rw [map_zero, map_zero],
    by rw [map_zero, map_zero, sub_zero, zero_add]; exact hc⟩

end StrictlyLocal

/-- The number of cohomology classes of roots of unity of the punctured line over an algebra. -/
theorem hasClassesLE_tensor_laurent {E : CommAlgCat.{u} k} {n : ℤ} {m m' : ℕ}
    (h : HasClassesLE (J.torsionComplex N) (n + 1) m E)
    (h' : HasClassesLE (J.torsionComplex N) n m' E) :
    HasClassesLE (J.torsionComplex N) (n + 1) (m * m') (E ⊗ .of k k[T;T⁻¹]) := by
  have hN0 : N ≠ 0 := fun h ↦ hN (by rw [h, Nat.cast_zero])
  have : NeZero (N : k) := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k N
  replace hζ : IsPrimitiveRoot (hζ.isUnit hN0).unit N := IsPrimitiveRoot.coe_units_iff.1 hζ
  obtain ⟨γ, h₁, hγ⟩ := exists_rotation J hN0 hζ.pow_eq_one
  replace h₁ : CommAlgCat.ofHom (towerMap k N 0) ≫ CommAlgCat.ofHom γ =
      CommAlgCat.ofHom (towerMap k N 0) := CommAlgCat.hom_ext h₁
  have key : IsExact (fork (J.torsionComplex N) (tensoringRight_comp h₁)) E :=
    (isBoundedFlasque_torsionComplex.fork h₁).isExact_of_isLocalRing (A := E)
      fun C _ _ _ _ _ _ ↦ isExact_fork_of_isLocalRing hN hζ h₁ hγ
  have hB := isEquiv_toTensorRight_towerLimit (J := J) hN E
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact hasClassesLE_of_fork (key n) (hB.hasClassesLE_iff.1 h) (hB.hasClassesLE_iff.1 h')

/-- **Finiteness for the punctured line over an algebra.** -/
theorem HasFiniteClasses.tensor_laurent {E : CommAlgCat.{u} k}
    (h : HasFiniteClasses (J.torsionComplex N) E) :
    HasFiniteClasses (J.torsionComplex N) (E ⊗ .of k k[T;T⁻¹]) where
  exists_hasClassesLE n := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, hm⟩ := h.1 (n + 1)
    obtain ⟨m', hm'⟩ := h.1 n
    exact ⟨_, hasClassesLE_tensor_laurent hN hm hm'⟩
  exists_forall_ge := by
    obtain ⟨b, hb⟩ := h.2
    refine ⟨b + 1, fun n hn ↦ ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact hasClassesLE_tensor_laurent hN (hb _ (by omega)) (hb n (by omega))

end Supplements.EtaleCohomology
