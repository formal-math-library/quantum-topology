import Canon.Lemmas.QuantumAffine.Borel.NodeZero
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.QuantumGroup.RootLattice

/-!
# The Drinfeld–Jimbo generators of the quantum loop algebra

The affine Cartan datum on `Option I` of an indecomposable datum of finite type, its node `none`
carrying `-θ`, and the algebra map from the quantum group of this datum to the quantum loop
algebra that sends the generators of the node `none` to `e₀`, a multiple of `f₀` and `k_θ⁻¹`.

## Main definitions

* `QuantumGroup.CartanDatum.affineExtension`: the affine datum.
* `QuantumGroup.CartanDatum.finiteWeight`: the weight of an affine weight on the nodes `I`.
* `QuantumGroup.QuantumAffine.IsAffineHom`: the algebra maps with the prescribed values.

## Main statements

* `QuantumGroup.QuantumAffine.exists_isAffineHom`: such a map exists along every path.
-/

open Module

noncomputable section

namespace QuantumGroup

namespace CartanDatum

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The entries of the affine Cartan matrix. -/
def affineEntry : Option I → Option I → ℤ
  | none, none => 2
  | none, some i => -C.corootPairing C.highestRoot (C.simpleRoot i)
  | some i, none => -C.toWeight C.highestRoot i
  | some i, some j => C.cartan i j

/-- The symmetrizers of the affine Cartan matrix, `(θ, θ) / 2` at the node `none`. -/
def affineScale : Option I → ℕ
  | none => (C.rootNorm C.highestRoot / 2).toNat
  | some i => C.d i

variable {C} (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
include hC hind

omit [DecidableEq I] in
/-- `(θ, θ) = 2 d₀`. -/
theorem rootNorm_highestRoot_eq :
    C.rootNorm C.highestRoot = 2 * (C.affineScale none : ℤ) ∧ 0 < C.affineScale none := by
  obtain ⟨a, ha⟩ := C.exists_rootNorm_eq_of_mem_roots (hC.isGreatest_highestRoot hind).1
  have := C.d_pos a
  simp only [affineScale, ha]
  omega

/-- `θ` is dominant. -/
theorem toWeight_highestRoot_nonneg' (i : I) : 0 ≤ C.toWeight C.highestRoot i := by
  have hθ := hC.isGreatest_highestRoot hind
  have := hθ.2 (C.rootReflection_mem_roots i hθ.1) i
  simpa [rootReflection] using this

/-- `d₀ ⟨α_i, θ^∨⟩ = d_i ⟨θ, α_i^∨⟩`. -/
theorem affineScale_mul_corootPairing (i : I) :
    (C.affineScale none : ℤ) * C.corootPairing C.highestRoot (C.simpleRoot i) =
      C.d i * C.toWeight C.highestRoot i := by
  have h := C.corootPairing_mul_rootNorm (hC.isGreatest_highestRoot hind).1 (C.simpleRoot i)
  rw [(rootNorm_highestRoot_eq hC hind).1, ← C.toWeight_single, C.form_toWeight_comm,
    C.form_single_left, C.toWeight_single] at h
  linarith

/-- **The affine Cartan datum** of an indecomposable datum of finite type. -/
def affineExtension : CartanDatum (Option I) where
  cartan := Matrix.of C.affineEntry
  d := C.affineScale
  cartan_diag := by rintro (_ | i) <;> simp [affineEntry, C.cartan_diag]
  cartan_nonpos := by
    rintro (_ | i) (_ | j) hne
    · exact absurd rfl hne
    · simp only [Matrix.of_apply, affineEntry, neg_nonpos]
      refine nonneg_of_mul_nonneg_right
        ((affineScale_mul_corootPairing hC hind j).symm ▸ mul_nonneg (Int.natCast_nonneg _)
          (toWeight_highestRoot_nonneg' hC hind j)) ?_
      exact_mod_cast (rootNorm_highestRoot_eq hC hind).2
    · simp only [Matrix.of_apply, affineEntry, neg_nonpos]
      exact toWeight_highestRoot_nonneg' hC hind i
    · exact C.cartan_nonpos i j fun h => hne (by rw [h])
  d_pos := by
    rintro (_ | i)
    exacts [(rootNorm_highestRoot_eq hC hind).2, C.d_pos i]
  symm := by
    rintro (_ | i) (_ | j)
    · rfl
    · simp only [Matrix.of_apply, affineEntry, mul_neg, neg_inj,
        affineScale_mul_corootPairing hC hind]
      rfl
    · simp only [Matrix.of_apply, affineEntry, mul_neg, neg_inj,
        affineScale_mul_corootPairing hC hind]
      rfl
    · exact C.symm i j

end CartanDatum

namespace CartanDatum

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The weight on `I` of an affine weight: the node `none` counts as `-θ`. -/
def finiteWeight : (Option I →₀ ℤ) →+ (I → ℤ) where
  toFun μ i := μ (some i) - μ none * C.highestRoot i
  map_zero' := funext fun i => by simp
  map_add' μ ν := funext fun i => by simp [add_mul]; ring

variable {C}

omit [DecidableEq I] in
/-- The value of `finiteWeight`. -/
theorem finiteWeight_apply (μ : Option I →₀ ℤ) (i : I) :
    C.finiteWeight μ i = μ (some i) - μ none * C.highestRoot i := rfl

/-- The simple roots go to `α_i` and `-θ`. -/
theorem finiteWeight_single_some (i : I) :
    C.finiteWeight (Finsupp.single (some i) 1) = Pi.single i 1 :=
  funext fun a => by simp [finiteWeight_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

omit [DecidableEq I] in
/-- The node `none` goes to `-θ`. -/
theorem finiteWeight_single_none :
    C.finiteWeight (Finsupp.single none 1) = -C.highestRoot :=
  funext fun a => by simp [finiteWeight_apply]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable)

/-- The pairings of the affine root lattice through the finite weight. -/
theorem rootLattice_affineExtension_pairing (μ : Option I →₀ ℤ) :
    (∀ i, (RootDatum.rootLattice (affineExtension hC hind)).pairing (some i) μ =
        (C.d i : ℤ) * C.toWeight (C.finiteWeight μ) i) ∧
      (RootDatum.rootLattice (affineExtension hC hind)).pairing none μ =
        -∑ i, C.finiteWeight μ i * ((C.d i : ℤ) * C.toWeight C.highestRoot i) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp [C.toWeight_zero]
  | add a b ha hb =>
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_add, map_add, C.toWeight_add, Pi.add_apply, ha.1, hb.1, mul_add]
    · rw [map_add, map_add, ha.2, hb.2]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add]
  | single p t =>
    have hfw : C.finiteWeight (Finsupp.single p t) = t • C.finiteWeight (Finsupp.single p 1) := by
      rw [← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsum : ∑ i, C.highestRoot i * ((C.d i : ℤ) * C.toWeight C.highestRoot i) =
        2 * (C.affineScale none : ℤ) := (rootNorm_highestRoot_eq hC hind).1
    cases p with
    | none =>
      rw [hfw, finiteWeight_single_none]
      refine ⟨fun i => ?_, ?_⟩
      · simp only [C.toWeight_smul, C.toWeight_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        have h := affineScale_mul_corootPairing hC hind i
        simp [RootDatum.rootLattice, affineExtension, affineEntry] at h ⊢
        linear_combination t * h
      · simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg, neg_mul, mul_assoc,
          Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum, hsum]
        simp [RootDatum.rootLattice, affineExtension, affineEntry, mul_comm]
    | some a =>
      rw [hfw, finiteWeight_single_some]
      refine ⟨fun i => ?_, ?_⟩
      · simp only [C.toWeight_smul, C.toWeight_single, Pi.smul_apply, smul_eq_mul, simpleRoot]
        have h := C.symm i a
        simp [RootDatum.rootLattice, affineExtension, affineEntry, affineScale] at h ⊢
        linear_combination -t * h
      · simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp [RootDatum.rootLattice, affineExtension, affineEntry, affineScale]

end CartanDatum

namespace QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The algebra maps from the quantum group of the affine datum to the quantum loop algebra with
the Drinfeld–Jimbo generators along the path `(l, j)` as values. -/
structure IsAffineHom (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (l : List I) (j : I)
    (Ψ : Uq ℂ q (RootDatum.rootLattice (CartanDatum.affineExtension hC hind)) →ₐ[ℂ]
      QuantumLoop C q) : Prop where
  /-- The path leads to the highest root. -/
  path : IsHighestRootPath C l j
  /-- The monomials. -/
  map_K : ∀ μ, Ψ (Uq.K ℂ q _ μ) =
    toLoop C q (kWeight C q (C.finiteWeight μ) : QuantumAffine C q)
  /-- The raising generators of `I`. -/
  map_E : ∀ i, Ψ (Uq.E ℂ q _ (some i)) = toLoop C q (x C q 1 i 0)
  /-- The lowering generators of `I`. -/
  map_F : ∀ i, Ψ (Uq.F ℂ q _ (some i)) = toLoop C q (x C q (-1) i 0)
  /-- The raising generator of the node `none`. -/
  map_E_none : Ψ (Uq.E ℂ q _ none) = toLoop C q (eZero C q l j)
  /-- The lowering generator of the node `none`. -/
  map_F_none : ∃ c : ℂ, c ≠ 0 ∧ Ψ (Uq.F ℂ q _ none) = c • toLoop C q (fZero C q l j)

variable {C q} (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
include hC hind hq hpath

/-- The monomials past `e₀` and `f₀`. -/
theorem toLoop_kWeight_mul_zero (ν : I → ℤ) :
    toLoop C q (kWeight C q ν : QuantumAffine C q) * toLoop C q (eZero C q l j) =
        ((q ^ (-∑ i, ν i * ((C.d i : ℤ) * C.toWeight C.highestRoot i)) : ℂˣ) : ℂ) •
          (toLoop C q (eZero C q l j) * toLoop C q (kWeight C q ν : QuantumAffine C q)) ∧
      toLoop C q (kWeight C q ν : QuantumAffine C q) * toLoop C q (fZero C q l j) =
        ((q ^ (∑ i, ν i * ((C.d i : ℤ) * C.toWeight C.highestRoot i)) : ℂˣ) : ℂ) •
          (toLoop C q (fZero C q l j) * toLoop C q (kWeight C q ν : QuantumAffine C q)) := by
  have hπ := CategoryO.toLoop_cHalf_one C q
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  set π := toLoop C q
  set K := π (kWeight C q ν : QuantumAffine C q)
  obtain ⟨-, hZ, -⟩ := top_lowering hπ hC hind hqi hpath
  obtain ⟨-, hB, -⟩ := top_raising hπ hC hind hqi hpath
  have hprod : ∀ μ : I → ℤ, (∏ i, (qPow C q i ^ C.toWeight μ i) ^ ν i : ℂˣ) =
      q ^ ∑ i, ν i * ((C.d i : ℤ) * C.toWeight μ i) := fun μ => by
    rw [show q ^ ∑ i, ν i * ((C.d i : ℤ) * C.toWeight μ i) =
      ∏ i, q ^ (ν i * ((C.d i : ℤ) * C.toWeight μ i)) from
      map_sum (zpowersHom ℂˣ q).toAdditiveRight _ Finset.univ]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [qPow, ← zpow_natCast q, ← zpow_mul, ← zpow_mul]
    congr 1
    ring
  have hcomm : ∀ μ : I → ℤ, Commute K (π (kWeight C q μ : QuantumAffine C q)) := fun μ => by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul, ← kWeight_add,
      ← kWeight_add, add_comm]
  have hZ' := map_kWeight_mul_of_mem π hZ ν
  have hB' := map_kWeight_mul_of_mem π hB ν
  rw [hprod] at hZ' hB'
  simp only [C.toWeight_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hpath.2] at hZ' hB'
  refine ⟨?_, ?_⟩
  · rw [(map_eZero_kTheta (π := π) l j).2, ← mul_assoc, hZ', smul_mul_assoc, mul_assoc, mul_assoc,
      (hcomm _).eq]
  · have hf : π (fZero C q l j) = π (kWeight C q (pathSum l j) : QuantumAffine C q) *
        π (kTheta C q l j (-1) * fZero C q l j) := by
      rw [← map_mul, kTheta_neg_one, ← mul_assoc, kWeight_mul_neg, one_mul]
    rw [hf, ← mul_assoc, (hcomm _).eq, mul_assoc, hB', mul_smul_comm, mul_assoc]

/-- **The Drinfeld–Jimbo relations give a map from the affine quantum group.** -/
theorem exists_isAffineHom : ∃ Ψ, IsAffineHom C q hC hind l j Ψ := by
  classical
  have hπ := CategoryO.toLoop_cHalf_one C q
  obtain ⟨lam, hlam, hcom⟩ := exists_toLoop_commutator_zero hC hind hq hpath
  obtain ⟨hd, -⟩ := CartanDatum.rootNorm_highestRoot_eq hC hind
  set w : ℂ := (((q ^ C.affineScale none : ℂˣ) : ℂ) - ((q ^ C.affineScale none)⁻¹ : ℂˣ))⁻¹
  have hw : w ≠ 0 := by
    refine inv_ne_zero ?_
    rw [Units.val_inv_eq_inv_val]
    exact sub_inv_ne_zero_of_not_isOfFinOrder
      (fun h => hq (h.of_pow (CartanDatum.rootNorm_highestRoot_eq hC hind).2.ne'))
  let fE : Option I → QuantumLoop C q
    | none => toLoop C q (eZero C q l j)
    | some i => toLoop C q (x C q 1 i 0)
  let fF : Option I → QuantumLoop C q
    | none => (w / lam) • toLoop C q (fZero C q l j)
    | some i => toLoop C q (x C q (-1) i 0)
  let fK : (Option I →₀ ℤ) → QuantumLoop C q :=
    fun μ => toLoop C q (kWeight C q (C.finiteWeight μ) : QuantumAffine C q)
  have hK : ∀ μ (s : ℤˣ) i, fK μ * toLoop C q (x C q s i 0) =
      ((q ^ ((s : ℤ) *
        (RootDatum.rootLattice (CartanDatum.affineExtension hC hind)).pairing (some i) μ) : ℂˣ) :
          ℂ) • (toLoop C q (x C q s i 0) * fK μ) := by
    intro μ s i
    rw [map_kWeight_mul_x, (CartanDatum.rootLattice_affineExtension_pairing hC hind μ).1, qPow,
      ← zpow_natCast q, ← zpow_mul]
    congr 1
    rw [mul_left_comm]
  have hser : ∀ i : I, ∀ n : ℕ, C.toWeight C.highestRoot i = n →
      (CartanDatum.affineExtension hC hind).serreExp (some i) none = n + 1 := fun i n h => by
    simp [CartanDatum.serreExp, CartanDatum.affineExtension, CartanDatum.affineEntry, h]
    omega
  have hser' : ∀ i : I, ∃ m : ℕ, (CartanDatum.affineExtension hC hind).serreExp none (some i) =
      m + 1 ∧ (C.d i : ℤ) * C.toWeight C.highestRoot i = m * C.affineScale none := fun i => by
    have hn := (CartanDatum.affineExtension hC hind).cartan_nonpos none (some i) (by simp)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hn)
    refine ⟨m, ?_, ?_⟩
    · simp only [CartanDatum.serreExp]
      omega
    · simp only [CartanDatum.affineExtension, Matrix.of_apply, CartanDatum.affineEntry, neg_neg]
        at hm
      rw [← CartanDatum.affineScale_mul_corootPairing hC hind, hm, mul_comm]
  refine ⟨Uq.lift fE fF fK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ⟨hpath, fun μ => Uq.lift_K .., fun i =>
    Uq.lift_E .., fun i => Uq.lift_F .., Uq.lift_E ..,
    ⟨w / lam, div_ne_zero hw hlam, Uq.lift_F ..⟩⟩⟩
  · simp [fK, kWeight_zero]
  · intro μ ν
    simp only [fK, map_add, kWeight_add, Units.val_mul, map_mul]
  · rintro μ (_ | i)
    · rw [(CartanDatum.rootLattice_affineExtension_pairing hC hind μ).2]
      exact (toLoop_kWeight_mul_zero hC hind hq hpath _).1
    · simpa using hK μ 1 i
  · rintro μ (_ | i)
    · rw [(CartanDatum.rootLattice_affineExtension_pairing hC hind μ).2, neg_neg, mul_smul_comm,
        (toLoop_kWeight_mul_zero hC hind hq hpath _).2, smul_mul_assoc, smul_comm]
    · simpa using hK μ (-1) i
  · rintro (_ | i)
    · have hfw : C.finiteWeight ((RootDatum.rootLattice
          (CartanDatum.affineExtension hC hind)).root none) = -C.highestRoot := by
        simpa [RootDatum.rootLattice] using CartanDatum.finiteWeight_single_none (C := C)
      simp only [fE, fF, fK, map_neg, hfw, neg_neg, mul_smul_comm, smul_mul_assoc, ← smul_sub, hcom,
        kTheta_one, kTheta_neg_one, hpath.2, smul_smul]
      congr 1
      rw [div_mul_cancel₀ _ hlam]
      rfl
    · have hfw : C.finiteWeight ((RootDatum.rootLattice
          (CartanDatum.affineExtension hC hind)).root (some i)) = Pi.single i 1 := by
        simpa [RootDatum.rootLattice] using CartanDatum.finiteWeight_single_some (C := C) i
      simp only [fE, fF, fK, map_neg, hfw, ← Pi.single_neg, kWeight_single, zpow_one, zpow_neg_one,
        ← map_mul, ← map_sub, x_zero_commutator, map_smul]
      rfl
  · rintro (_ | i) (_ | a) h
    · exact absurd rfl h
    · exact (toLoop_x_neg_mul_eZero hC hind hq hpath a).symm
    · simp only [fE, fF, mul_smul_comm, smul_mul_assoc, toLoop_x_pos_mul_fZero hC hind hq hpath i]
    · simp only [fE, fF, ← map_mul]
      rw [x_mul_x_of_ne (fun h' => h (by rw [h']))]
  · rintro (_ | i) (_ | a) h
    · exact absurd rfl h
    · obtain ⟨m, hm, hm'⟩ := hser' a
      rw [hm]
      exact toLoop_qSerre_eZero_x hC hind hq hpath a hd hm'
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (CartanDatum.toWeight_highestRoot_nonneg' hC hind i)
      rw [hser i n hn]
      exact toLoop_qSerre_x_eZero hC hind hq hpath i hn
    · exact qSerre_map (π := toLoop C q) 1 (fun h' => h (by rw [h'])) 0 0
  · rintro (_ | i) (_ | a) h
    · exact absurd rfl h
    · obtain ⟨m, hm, hm'⟩ := hser' a
      rw [hm]
      show qSerre ℂ _ _ ((w / lam) • _) _ = 0
      rw [← one_smul ℂ (fF (some a)), qSerre_smul_smul_eq]
      exact smul_eq_zero_of_right _ (toLoop_qSerre_fZero_x hC hind hq hpath a hd hm')
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (CartanDatum.toWeight_highestRoot_nonneg' hC hind i)
      rw [hser i n hn]
      show qSerre ℂ _ _ _ ((w / lam) • _) = 0
      rw [← one_smul ℂ (fF (some i)), qSerre_smul_smul_eq]
      exact smul_eq_zero_of_right _ (toLoop_qSerre_x_fZero hC hind hq hpath i hn)
    · exact qSerre_map (π := toLoop C q) (-1) (fun h' => h (by rw [h'])) 0 0

end QuantumAffine

end QuantumGroup
