/-
Generators and relations of the quantum loop algebra.
-/
import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.QuantumGroup.QuantumAffineBorel

/-!
# Generators and relations of the quantum loop algebra

The images of the Drinfeld generators in the quantum loop algebra, indexed by all integers with
`h_{i,0} = 0`, their relations, and the universal property: families in an algebra with these
relations give an algebra map out of the quantum loop algebra.

## Main definitions

* `QuantumAffine.Loop.xgen`, `hgen`, `kgen`, `phiGen`: the generators and the Cartan series.
* `QuantumAffine.Loop.Realisation`: families with the relations of the quantum loop algebra.
* `QuantumAffine.Loop.Realisation.hom`: the algebra map that they define.
-/

namespace QuantumGroup.QuantumAffine.Loop

open FreeAlgebra

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The generator `x^s_{i,r}` of the quantum loop algebra. -/
noncomputable def xgen (s : ℤˣ) (i : I) (r : ℤ) : QuantumLoop C q :=
  toLoop C q (x C q s i r)

/-- The generator `h_{i,r}` of the quantum loop algebra, zero for `r = 0`. -/
noncomputable def hgen (i : I) (r : ℤ) : QuantumLoop C q :=
  if hr : r = 0 then 0 else toLoop C q (h C q i ⟨r, hr⟩)

/-- The generator `k_i` of the quantum loop algebra, as a unit. -/
noncomputable def kgen (i : I) : (QuantumLoop C q)ˣ :=
  kImage (toLoop C q) i

/-- The coefficient `φ^s_{i,n}` in the quantum loop algebra. -/
noncomputable def phiGen (s : ℤˣ) (i : I) (n : ℤ) : QuantumLoop C q :=
  toLoop C q (phi C q s i n)

/-- The structure constant of `[h_{i,r}, x^+_{j,l}]`. -/
noncomputable def hCoeff (i j : I) (r : ℤ) : ℂ :=
  (r : ℂ)⁻¹ * qInt (qPow C q i) (r * C.cartan i j)

variable {C q}

/-- `c^{1/2}` is `1` in the quantum loop algebra. -/
theorem toLoop_cHalf : toLoop C q (cHalf C q 1) = 1 := by
  rw [← map_one (toLoop C q)]
  exact RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩

/-- The quotient map to the quantum loop algebra is surjective. -/
theorem toLoop_surjective : Function.Surjective (toLoop C q) :=
  RingQuot.mkAlgHom_surjective ℂ _

/-- The image of `h_{i,r}`. -/
theorem hgen_of_ne (i : I) {r : ℤ} (hr : r ≠ 0) :
    hgen C q i r = toLoop C q (h C q i ⟨r, hr⟩) :=
  dif_neg hr

/-- The value `h_{i,0} = 0`. -/
@[simp]
theorem hgen_zero (i : I) : hgen C q i 0 = 0 :=
  dif_pos rfl

/-- `hCoeff` vanishes at zero. -/
@[simp]
theorem hCoeff_zero (i j : I) : hCoeff C q i j 0 = 0 := by
  simp [hCoeff]

/-- The image of `k_i^s`. -/
theorem toLoop_k (s : ℤˣ) (i : I) :
    toLoop C q (k C q s i) = ((kgen C q i ^ (s : ℤ) : (QuantumLoop C q)ˣ) : QuantumLoop C q) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [kgen, kImage_val]
  · simp [kgen, kImage_inv_val]

/-- The `k_i` commute. -/
theorem kgen_comm (i j : I) : Commute (kgen C q i) (kgen C q j) :=
  kImage_comm _ i j

/-- `k_i` commutes with `h_{j,r}`. -/
theorem kgen_comm_hgen (i j : I) (r : ℤ) : Commute (kgen C q i : QuantumLoop C q)
    (hgen C q j r) := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [hgen_of_ne j hr, kgen, kImage_val]
    exact (show Commute (k C q 1 i) _ from k_mul_h_comm i j ⟨r, hr⟩).map _

/-- `k_i x^s_{j,r} = q_i^{s a_ij} x^s_{j,r} k_i`. -/
theorem kgen_mul_xgen (s : ℤˣ) (i j : I) (r : ℤ) :
    (kgen C q i : QuantumLoop C q) * xgen C q s j r =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (xgen C q s j r * kgen C q i) := by
  rw [kgen, kImage_val, xgen, ← map_mul, k_mul_x, map_smul, map_mul]

/-- The `h_{i,r}` commute. -/
theorem hgen_comm (i j : I) (r t : ℤ) : Commute (hgen C q i r) (hgen C q j t) := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases ht : t = 0
  · simp [ht]
  have hrel := congrArg (toLoop C q) (mk_eq_of_rel (C := C) (q := q)
    (u := freeH i ⟨r, hr⟩ * freeH j ⟨t, ht⟩ - freeH j ⟨t, ht⟩ * freeH i ⟨r, hr⟩) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, ⟨r, hr⟩, ⟨t, ht⟩, rfl, rfl⟩))
  rw [hgen_of_ne i hr, hgen_of_ne j ht, Commute, SemiconjBy, ← sub_eq_zero]
  simp only [h, ← map_mul, ← map_sub]
  rw [hrel]
  split_ifs
  · rw [map_smul, map_smul, map_sub, map_sub,
      show toLoop C q (mk C q (freeCPow _)) = 1 from map_cHalfPow toLoop_cHalf _,
      show toLoop C q (mk C q (freeCPow _)) = 1 from map_cHalfPow toLoop_cHalf _, sub_self,
      smul_zero]
  · rw [map_zero, map_zero]

/-- `[h_{i,r}, x^s_{j,l}]`. -/
theorem hgen_commutator_xgen (s : ℤˣ) (i j : I) (r l : ℤ) :
    hgen C q i r * xgen C q s j l - xgen C q s j l * hgen C q i r =
      (((s : ℤ) : ℂ) * hCoeff C q i j r) • xgen C q s j (r + l) := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [hgen_of_ne i hr, xgen, map_h_commutator_x toLoop_cHalf, hCoeff, ← mul_assoc]
    rfl

/-- The exchange of two currents. -/
theorem xgen_exchange (s : ℤˣ) (i j : I) (r l : ℤ) :
    xgen C q s i (r + 1) * xgen C q s j l -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (xgen C q s j l * xgen C q s i (r + 1)) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (xgen C q s i r * xgen C q s j (l + 1)) -
        xgen C q s j (l + 1) * xgen C q s i r := by
  have hrel := congrArg (toLoop C q) (mk_eq_of_rel (C := C) (q := q)
    (u := freeX s i (r + 1) * freeX s j l -
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s j l * freeX s i (r + 1)))
    (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨s, i, j, r, l, rfl, rfl⟩))
  simpa [xgen, x] using hrel

/-- `[x^+_{i,r}, x^-_{i,l}]`. -/
theorem xgen_commutator (i : I) (r l : ℤ) :
    xgen C q 1 i r * xgen C q (-1) i l - xgen C q (-1) i l * xgen C q 1 i r =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
        (phiGen C q 1 i (r + l) - phiGen C q (-1) i (r + l)) :=
  map_x_commutator toLoop_cHalf i r l

/-- `x^+_{i,r}` and `x^-_{j,l}` commute for `i ≠ j`. -/
theorem xgen_commute_of_ne {i j : I} (hij : i ≠ j) (r l : ℤ) :
    Commute (xgen C q 1 i r) (xgen C q (-1) j l) :=
  (show Commute (x C q 1 i r) _ from x_mul_x_of_ne hij r l).map _

/-- An element that commutes with the `k_i` and the `h_{i,r}` commutes with the `φ^s_{i,n}`. -/
theorem commute_phiGen {a : QuantumLoop C q}
    (hk : ∀ i, Commute a (kgen C q i : QuantumLoop C q)) (hh : ∀ i r, Commute a (hgen C q i r))
    (s : ℤˣ) (i : I) (n : ℤ) : Commute a (phiGen C q s i n) := by
  have hmem : phiGen C q s i n ∈ Subalgebra.centralizer ℂ ({a} : Set (QuantumLoop C q)) := by
    have h1 : freePhi C q s i n ∈
        (Subalgebra.centralizer ℂ ({a} : Set (QuantumLoop C q))).comap
          ((toLoop C q).comp (mk C q)) := by
      refine (Algebra.adjoin_le ?_ : _ ≤ _) (freePhi_mem_adjoin (C := C) (q := q) s i n)
      rintro _ (⟨⟨u, j⟩, rfl⟩ | ⟨⟨j, r⟩, rfl⟩)
      · refine (Subalgebra.mem_comap _ _ _).2 ((Subalgebra.mem_centralizer_iff ℂ).2 ?_)
        rintro _ rfl
        rw [AlgHom.comp_apply, show mk C q (freeK u j) = k C q u j from rfl, toLoop_k]
        exact ((hk j).units_zpow_right (u : ℤ)).eq
      · refine (Subalgebra.mem_comap _ _ _).2 ((Subalgebra.mem_centralizer_iff ℂ).2 ?_)
        rintro _ rfl
        rw [AlgHom.comp_apply, show mk C q (freeH j r) = h C q j r from rfl,
          ← hgen_of_ne (C := C) (q := q) j r.2]
        exact (hh j r).eq
    exact h1
  exact (Subalgebra.mem_centralizer_iff ℂ).1 hmem a rfl

/-- The `φ^s_{i,n}` commute with the `h_{j,r}`. -/
theorem hgen_comm_phiGen (s : ℤˣ) (i j : I) (r n : ℤ) :
    Commute (hgen C q j r) (phiGen C q s i n) :=
  commute_phiGen (fun l => (kgen_comm_hgen l j r).symm) (fun l t => hgen_comm j l r t) s i n

/-- The `φ^s_{i,n}` commute with the `k_j`. -/
theorem kgen_comm_phiGen (s : ℤˣ) (i j : I) (n : ℤ) :
    Commute (kgen C q j : QuantumLoop C q) (phiGen C q s i n) :=
  commute_phiGen (fun l => by
    have := congrArg Units.val (kgen_comm (C := C) (q := q) j l).eq
    simpa [Commute, SemiconjBy] using this) (fun l t => kgen_comm_hgen j l t) s i n

/-- The `φ^s_{i,n}` commute. -/
theorem phiGen_comm (s u : ℤˣ) (i j : I) (n m : ℤ) :
    Commute (phiGen C q s i n) (phiGen C q u j m) :=
  commute_phiGen (fun l => (kgen_comm_phiGen s i l n).symm)
    (fun l t => (hgen_comm_phiGen s i l t n).symm) u j m

/-- `φ^s_{i,0} = k_i^s`. -/
theorem phiGen_zero (s : ℤˣ) (i : I) :
    phiGen C q s i 0 = ((kgen C q i ^ (s : ℤ) : (QuantumLoop C q)ˣ) : QuantumLoop C q) := by
  rw [phiGen, phi_zero, toLoop_k]

/-- `φ^s_{i,n} = 0` for `s n < 0`. -/
theorem phiGen_eq_zero {s : ℤˣ} (i : I) {n : ℤ} (hn : (s : ℤ) * n < 0) :
    phiGen C q s i n = 0 := by
  rw [phiGen, phi_eq_zero i hn, map_zero]

/-- The Cartan series as exponentials. -/
theorem phiGen_eq_expCoeff (s : ℤˣ) (i : I) {n : ℤ} (hn : 0 ≤ (s : ℤ) * n) :
    phiGen C q s i n = ((kgen C q i ^ (s : ℤ) : (QuantumLoop C q)ˣ) : QuantumLoop C q) *
      expCoeff (fun m : ℕ => (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
        hgen C q i ((s : ℤ) * m)) ((s : ℤ) * n).toNat := by
  rw [phiGen, phi, freePhi, if_pos hn, map_mul, map_mul,
    show mk C q (freeK s i) = k C q s i from rfl, toLoop_k, map_expCoeff, map_expCoeff]
  congr 2
  funext m
  by_cases hm : m = 0
  · simp [hm]
  · rw [dif_neg hm, map_smul, map_smul,
      hgen_of_ne (C := C) (q := q) i (mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm))]
    rfl

variable (C q) in
/-- The Drinfeld–Serre expression in a family of currents. -/
noncomputable def serreExpr {A : Type*} [Ring A] [Algebra ℂ A] (y : I → ℤ → A) (i j : I) {m : ℕ}
    (r : Fin m → ℤ) (l : ℤ) : A :=
  ∑ π : Equiv.Perm (Fin m), ∑ t ∈ Finset.range (m + 1),
    ((-1 : ℂ) ^ t * qBinomial (qPow C q i) m t) •
      (((List.ofFn fun p => y i (r (π p))).take t).prod * y j l *
        ((List.ofFn fun p => y i (r (π p))).drop t).prod)

/-- Algebra maps preserve the Drinfeld–Serre expression. -/
theorem map_serreExpr {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (y : I → ℤ → A) (i j : I) {m : ℕ} (r : Fin m → ℤ) (l : ℤ) :
    f (serreExpr C q y i j r l) = serreExpr C q (fun a b => f (y a b)) i j r l := by
  simp only [serreExpr, map_sum, map_smul, map_mul, map_list_prod, List.map_take, List.map_drop,
    List.map_ofFn, Function.comp_def]

/-- The Drinfeld–Serre relations. -/
theorem serreExpr_xgen (s : ℤˣ) {i j : I} (hij : i ≠ j) (r : Fin (C.serreExp i j) → ℤ) (l : ℤ) :
    serreExpr C q (xgen C q s) i j r l = 0 := by
  have hrel := congrArg (toLoop C q) (mk_eq_of_rel (C := C) (q := q)
    (u := freeSerre C q s i j r l) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨s, i, j, r, l, hij, rfl, rfl⟩))
  rw [map_zero, map_zero, ← AlgHom.comp_apply,
    show freeSerre C q s i j r l = serreExpr C q (fun a b => freeX s a b) i j r l from rfl,
    map_serreExpr] at hrel
  exact hrel

variable (C q) in
/-- The coefficient `φ^s_{i,n}` of a family of units and Cartan modes. -/
noncomputable def realPhi {A : Type*} [Ring A] [Algebra ℂ A] (ku : I → Aˣ) (hh : I → ℤ → A)
    (s : ℤˣ) (i : I) (n : ℤ) : A :=
  if 0 ≤ (s : ℤ) * n then
    ((ku i ^ (s : ℤ) : Aˣ) : A) *
      expCoeff (fun m : ℕ => (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
        hh i ((s : ℤ) * m)) ((s : ℤ) * n).toNat
  else 0

variable (C q) in
/-- Families in an algebra with the relations of the quantum loop algebra. -/
structure Realisation (A : Type*) [Ring A] [Algebra ℂ A] where
  /-- The currents. -/
  x : ℤˣ → I → ℤ → A
  /-- The Cartan modes. -/
  h : I → ℤ → A
  /-- The `k_i`. -/
  k : I → Aˣ
  k_comm : ∀ i j, Commute (k i) (k j)
  k_h : ∀ i j r, r ≠ 0 → Commute (k i : A) (h j r)
  h_h : ∀ i j r t, r ≠ 0 → t ≠ 0 → Commute (h i r) (h j t)
  k_x : ∀ s i j r, (k i : A) * x s j r =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s j r * k i)
  h_x : ∀ s i j r l, r ≠ 0 → h i r * x s j l - x s j l * h i r =
    (((s : ℤ) : ℂ) * hCoeff C q i j r) • x s j (r + l)
  exchange : ∀ s i j r l,
    x s i (r + 1) * x s j l -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s j l * x s i (r + 1)) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s i r * x s j (l + 1)) -
        x s j (l + 1) * x s i r
  commutator : ∀ i r l, x 1 i r * x (-1) i l - x (-1) i l * x 1 i r =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (realPhi C q k h 1 i (r + l) - realPhi C q k h (-1) i (r + l))
  commute_of_ne : ∀ i j r l, i ≠ j → Commute (x 1 i r) (x (-1) j l)
  serre : ∀ (s : ℤˣ) (i j : I) (r : Fin (C.serreExp i j) → ℤ) (l : ℤ), i ≠ j →
    serreExpr C q (x s) i j r l = 0

/-- The Cartan series of the generators. -/
theorem realPhi_gen (s : ℤˣ) (i : I) (n : ℤ) :
    realPhi C q (kgen C q) (hgen C q) s i n = phiGen C q s i n := by
  unfold realPhi
  split_ifs with hn
  · exact (phiGen_eq_expCoeff s i hn).symm
  · exact (phiGen_eq_zero i (not_le.1 hn)).symm

namespace Realisation

variable {A : Type*} [Ring A] [Algebra ℂ A] (R : Realisation C q A)

/-- The values of a realisation on the free generators. -/
noncomputable def value : Gen I → A
  | .inl (s, i, r) => R.x s i r
  | .inr (.inl (i, r)) => R.h i r
  | .inr (.inr (.inl (s, i))) => ((R.k i ^ (s : ℤ) : Aˣ) : A)
  | .inr (.inr (.inr _)) => 1

/-- A power of `c` goes to `1`. -/
theorem lift_freeCPow (n : ℤ) : FreeAlgebra.lift ℂ R.value (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split_ifs <;> simp [map_pow, value]

/-- The free Cartan series goes to that of the realisation. -/
theorem lift_freePhi (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ R.value (freePhi C q s i n) = realPhi C q R.k R.h s i n := by
  unfold freePhi realPhi
  split_ifs with hn
  · rw [map_mul, map_expCoeff]
    refine congrArg₂ (· * ·) (by simp [freeK, value]) ?_
    unfold expCoeff
    refine Finset.sum_congr rfl fun l _ => congrArg _ (congrArg _ (congrArg (· ^ l) ?_))
    ext m
    by_cases hm : m = 0 <;> simp [hm, freeH, value]
  · exact map_zero _

/-- The values respect the relations. -/
theorem lift_value_rel (u v : FreeAlgebra ℂ (Gen I)) (huv : Rel C q u v) :
    FreeAlgebra.lift ℂ R.value u = FreeAlgebra.lift ℂ R.value v := by
  rcases huv with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp [freeC, value]
  · simp [freeC, value]
  · simp only [freeK, map_mul, map_one, FreeAlgebra.lift_ι_apply, value]
    rw [← Units.val_mul, ← zpow_add, Units.val_neg, add_neg_cancel, zpow_zero, Units.val_one]
  · simp only [freeK, map_mul, FreeAlgebra.lift_ι_apply, value, Units.val_one, zpow_one]
    exact congrArg Units.val (R.k_comm i j).eq
  · simp only [freeK, freeH, map_mul, FreeAlgebra.lift_ι_apply, value, Units.val_one, zpow_one]
    exact (R.k_h i j r r.2).eq
  · simp only [freeK, freeX, map_mul, map_smul, FreeAlgebra.lift_ι_apply, value, Units.val_one,
      zpow_one]
    exact R.k_x s i j r
  · rw [map_sub, map_mul, map_mul]
    simp only [freeH, FreeAlgebra.lift_ι_apply, value]
    rw [(R.h_h i j r t r.2 t.2).eq, sub_self]
    split_ifs
    · rw [map_smul, map_sub, lift_freeCPow, lift_freeCPow, sub_self, smul_zero]
    · rw [map_zero]
  · simp only [map_sub, map_mul, map_smul, lift_freeCPow, freeH, freeX,
      FreeAlgebra.lift_ι_apply, value, one_mul]
    rw [R.h_x s i j r l r.2, hCoeff, ← mul_assoc]
  · simp only [map_sub, map_mul, map_smul, freeX, FreeAlgebra.lift_ι_apply, value]
    exact R.exchange s i j r l
  · simp only [map_sub, map_mul, map_smul, lift_freeCPow, lift_freePhi, freeX,
      FreeAlgebra.lift_ι_apply, value, one_mul]
    exact R.commutator i r l
  · simp only [map_sub, map_mul, map_zero, freeX, FreeAlgebra.lift_ι_apply, value]
    exact sub_eq_zero.2 (R.commute_of_ne i j r l hij).eq
  · rw [map_zero, show freeSerre C q s i j r l = serreExpr C q (fun a b => freeX s a b) i j r l
      from rfl, map_serreExpr]
    simpa [freeX, value] using R.serre s i j r l hij

/-- The algebra map of a realisation. -/
noncomputable def hom : QuantumLoop C q →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ ⟨QuantumAffine.lift R.value R.lift_value_rel, by
    rintro _ _ ⟨rfl, rfl⟩
    rw [map_one, QuantumAffine.cHalf, lift_mk]
    simp [freeC, value]⟩

/-- The algebra map on images of the quantum affine algebra. -/
theorem hom_toLoop (u : QuantumAffine C q) :
    R.hom (toLoop C q u) = QuantumAffine.lift R.value R.lift_value_rel u :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The value on the currents. -/
@[simp]
theorem hom_xgen (s : ℤˣ) (i : I) (r : ℤ) : R.hom (xgen C q s i r) = R.x s i r := by
  rw [xgen, hom_toLoop, QuantumAffine.x, lift_mk]
  simp [freeX, value]

/-- The value on the Cartan modes. -/
theorem hom_hgen (i : I) {r : ℤ} (hr : r ≠ 0) : R.hom (hgen C q i r) = R.h i r := by
  rw [hgen_of_ne i hr, hom_toLoop, QuantumAffine.h, lift_mk]
  simp [freeH, value]

/-- The value on the `k_i`. -/
@[simp]
theorem hom_kgen (i : I) : R.hom (kgen C q i : QuantumLoop C q) = R.k i := by
  rw [kgen, kImage_val, hom_toLoop, QuantumAffine.k, lift_mk]
  simp [freeK, value]

/-- The value on the Cartan series. -/
theorem hom_phiGen (s : ℤˣ) (i : I) (n : ℤ) :
    R.hom (phiGen C q s i n) = realPhi C q R.k R.h s i n := by
  rw [phiGen, hom_toLoop, phi, lift_mk, lift_freePhi]

end Realisation

/-- An algebra map out of the quantum loop algebra is determined by the generators. -/
theorem algHom_ext {B : Type*} [Ring B] [Algebra ℂ B] {f g : QuantumLoop C q →ₐ[ℂ] B}
    (hx : ∀ s i r, f (xgen C q s i r) = g (xgen C q s i r))
    (hh : ∀ i r, f (hgen C q i r) = g (hgen C q i r))
    (hk : ∀ i, f (kgen C q i : QuantumLoop C q) = g (kgen C q i : QuantumLoop C q)) : f = g := by
  have key : f.comp (toLoop C q) = g.comp (toLoop C q) := by
    refine QuantumAffine.algHom_ext fun a => ?_
    rcases a with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
    · exact hx s i r
    · have h0 := hh i r
      rwa [hgen_of_ne (C := C) (q := q) i r.2] at h0
    · have hu : Units.map (f : QuantumLoop C q →* B) (kgen C q i ^ (s : ℤ)) =
          Units.map (g : QuantumLoop C q →* B) (kgen C q i ^ (s : ℤ)) := by
        rw [map_zpow, map_zpow]
        exact congrArg (· ^ (s : ℤ)) (Units.ext (hk i))
      have h0 := congrArg Units.val hu
      simp only [Units.coe_map, MonoidHom.coe_coe, ← toLoop_k] at h0
      exact h0
    · have h1 : ∀ t : ℤˣ, toLoop C q (cHalf C q t) = 1 := fun t => by
        rcases Int.units_eq_one_or t with rfl | rfl
        · exact toLoop_cHalf
        · have := map_cHalfPow (π := toLoop C q) toLoop_cHalf (-1)
          simpa [cHalfPow, freeCPow, cHalf] using this
      have h0 := h1 s
      simp only [cHalf, freeC] at h0
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h0, map_one, map_one]
  exact AlgHom.ext fun u => by
    obtain ⟨w, rfl⟩ := toLoop_surjective u
    exact AlgHom.congr_fun key w

/-- The generators generate the quantum loop algebra. -/
theorem adjoin_generators : Algebra.adjoin ℂ
    ({a | ∃ s i r, a = xgen C q s i r} ∪ {a | ∃ i r, a = hgen C q i r} ∪
      {a | ∃ i, a = (kgen C q i : QuantumLoop C q) ∨ a = ((kgen C q i)⁻¹ : (QuantumLoop C q)ˣ)}) =
      ⊤ := by
  rw [eq_top_iff]
  rintro u -
  obtain ⟨w, rfl⟩ := toLoop_surjective u
  obtain ⟨w, rfl⟩ := mk_surjective w
  induction w using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
  | grade1 a =>
    rcases a with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
    · exact Algebra.subset_adjoin (.inl (.inl ⟨s, i, r, rfl⟩))
    · exact Algebra.subset_adjoin (.inl (.inr ⟨i, r, (hgen_of_ne i r.2).symm⟩))
    · rcases Int.units_eq_one_or s with rfl | rfl
      · exact Algebra.subset_adjoin (.inr ⟨i, .inl rfl⟩)
      · exact Algebra.subset_adjoin (.inr ⟨i, .inr rfl⟩)
    · rcases Int.units_eq_one_or s with rfl | rfl
      · rw [show toLoop C q (mk C q (ι ℂ (Sum.inr (Sum.inr (Sum.inr (1 : ℤˣ)))))) = 1 from
          toLoop_cHalf]
        exact one_mem _
      · have h0 := map_cHalfPow (π := toLoop C q) (toLoop_cHalf (C := C) (q := q)) (-1)
        simp [cHalfPow, freeCPow, freeC] at h0
        rw [h0]
        exact one_mem _
  | mul a b ha hb => rw [map_mul, map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb

end QuantumGroup.QuantumAffine.Loop
