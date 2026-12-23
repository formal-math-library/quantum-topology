import Canon.Algebra.SmallQuantumGroup
import Canon.Lemmas.PDG.Derived.GroundFieldK0
import Canon.Lemmas.PDG.Morita.DualPair

/-!
# The Grothendieck group of a ground field as the ring `O_p`

For a differential of degree two the Euler characteristic identifies the Grothendieck group of
a ground field with `O_p = ℤ[q]/(1 + q² + ⋯ + q^(2(p-1)))` (`PDG.Ground.exists_cyclotomicHom`):
the shift by `1` becomes multiplication by `q`, tensor products become products
(`PDG.Ground.cyclotomicClass_tensorMod`) and duals the bar involution `q ↦ q⁻¹`
(`PDG.Ground.cyclotomicClass_dualPair`).
-/

noncomputable section

open CategoryTheory Module LaurentPolynomial

namespace PDG

universe u

namespace Ground

variable (p : ℕ) [NeZero p]

/-- The evaluation at `q`. -/
def cyclotomicEval : ℤ[T;T⁻¹] →+* SmallQuantumRing p :=
  eval₂ (Int.castRingHom _) (SmallQuantumRing.q p)

/-- The value at a power of `T`. -/
theorem cyclotomicEval_T (n : ℤ) :
    cyclotomicEval p (T n) =
      ((SmallQuantumRing.q p ^ n : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) :=
  eval₂_T _ _ n

/-- The value at `T` is the root. -/
theorem cyclotomicEval_T_one : cyclotomicEval p (T 1) = SmallQuantumRing.root p := by
  rw [cyclotomicEval_T, zpow_one]
  rfl

/-- The value at a natural power of `T` is that power of the root. -/
theorem cyclotomicEval_T_natCast (n : ℕ) :
    cyclotomicEval p (T n) = SmallQuantumRing.root p ^ n := by
  rw [← cyclotomicEval_T_one, ← map_pow, T_pow, mul_one]

/-- The kernel of the evaluation contains the multiples of `1 + T² + ⋯ + T^(2(p-1))`. -/
theorem eulerIdeal_le_ker : eulerIdeal p 2 ≤ RingHom.ker (cyclotomicEval p) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sum]
  let mk : Polynomial ℤ →+* SmallQuantumRing p := AdjoinRoot.mk _
  have h : mk (∑ i ∈ Finset.range p, Polynomial.X ^ (2 * i)) = 0 := AdjoinRoot.mk_self
  rw [map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [show (i : ℤ) * 2 = ((2 * i : ℕ) : ℤ) by push_cast; ring, cyclotomicEval_T_natCast, map_pow]
  rfl

/-- The evaluation on the quotient. -/
def cyclotomicQuot : ℤ[T;T⁻¹] ⧸ eulerIdeal p 2 →+* SmallQuantumRing p :=
  Ideal.Quotient.lift _ (cyclotomicEval p) fun _ hx => RingHom.mem_ker.1 (eulerIdeal_le_ker p hx)

/-- The evaluation on a class of the quotient. -/
theorem cyclotomicQuot_mk (x : ℤ[T;T⁻¹]) :
    cyclotomicQuot p (Ideal.Quotient.mk _ x) = cyclotomicEval p x := rfl

/-- The evaluation identifies the quotient with `O_p`. -/
theorem cyclotomicQuot_bijective : Function.Bijective (cyclotomicQuot p) := by
  let π := Ideal.Quotient.mk (eulerIdeal p 2)
  let σ : SmallQuantumRing p →+* ℤ[T;T⁻¹] ⧸ eulerIdeal p 2 :=
    AdjoinRoot.lift (Int.castRingHom _) (π (T 1)) (by
      rw [Polynomial.eval₂_finsetSum]
      simp only [Polynomial.eval₂_X_pow, ← map_pow, T_pow, mul_one]
      rw [← map_sum]
      refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_of_eq ?_))
      exact Finset.sum_congr rfl fun i _ => by push_cast; rw [mul_comm])
  have hσr : σ (SmallQuantumRing.root p) = π (T 1) := AdjoinRoot.lift_root _
  have hnat : ∀ n : ℕ, σ (cyclotomicEval p (T n)) = π (T n) := fun n => by
    rw [cyclotomicEval_T_natCast, map_pow, hσr, ← map_pow, T_pow, mul_one]
  have hT : ∀ n : ℤ, σ (cyclotomicEval p (T n)) = π (T n) := by
    intro n
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact hnat m
    · calc σ (cyclotomicEval p (T (-(m : ℤ))))
          = σ (cyclotomicEval p (T (-(m : ℤ)))) * (π (T m) * π (T (-(m : ℤ)))) := by
            rw [← map_mul π, ← T_add, add_neg_cancel, T_zero, map_one, mul_one]
        _ = σ (cyclotomicEval p (T (-(m : ℤ)) * T m)) * π (T (-(m : ℤ))) := by
            rw [map_mul, map_mul, hnat, mul_assoc]
        _ = π (T (-(m : ℤ))) := by rw [← T_add, neg_add_cancel, T_zero, map_one, map_one, one_mul]
  have hσ : ∀ z, σ (cyclotomicQuot p z) = z := fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction x using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | C_mul_T n a =>
      simp only [cyclotomicQuot_mk, map_mul, eq_intCast C a, map_intCast]
      rw [hT]
  refine ⟨Function.LeftInverse.injective hσ, fun y => ⟨σ y, ?_⟩⟩
  have h : (cyclotomicQuot p).comp σ = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext_int _ _) ?_
    change cyclotomicQuot p (σ (SmallQuantumRing.root p)) = SmallQuantumRing.root p
    rw [hσr]
    exact (cyclotomicQuot_mk p _).trans (cyclotomicEval_T_one p)
  exact RingHom.congr_fun h y

/-- The bar involution `q ↦ q⁻¹` of `O_p`. -/
def cyclotomicBar : SmallQuantumRing p →+* SmallQuantumRing p :=
  AdjoinRoot.lift (Int.castRingHom _) (((SmallQuantumRing.q p)⁻¹ : (SmallQuantumRing p)ˣ) :) (by
    have h : cyclotomicEval p (T (-((2 * (p - 1) : ℕ) : ℤ)) *
        ∑ i ∈ Finset.range p, T ((i : ℤ) * 2)) = 0 :=
      eulerIdeal_le_ker p (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    rw [Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_X_pow]
    refine Eq.trans ?_ h
    rw [Finset.mul_sum, map_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [← T_add, cyclotomicEval_T, ← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 3
    omega)

/-- The bar involution inverts the powers of `q`. -/
theorem cyclotomicBar_q_zpow (n : ℤ) :
    cyclotomicBar p ((SmallQuantumRing.q p ^ n : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) =
      ((SmallQuantumRing.q p ^ (-n) : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) := by
  have h : Units.map (cyclotomicBar p).toMonoidHom (SmallQuantumRing.q p) =
      (SmallQuantumRing.q p)⁻¹ :=
    Units.ext (AdjoinRoot.lift_root _)
  refine Eq.trans (b := ((Units.map (cyclotomicBar p).toMonoidHom (SmallQuantumRing.q p ^ n) :
    (SmallQuantumRing p)ˣ) : SmallQuantumRing p)) rfl ?_
  rw [map_zpow, h, inv_zpow, zpow_neg]

/-- The bar involution corresponds to inverting `T`. -/
theorem cyclotomicBar_eval (x : ℤ[T;T⁻¹]) :
    cyclotomicBar p (cyclotomicEval p x) = cyclotomicEval p (invert x) := by
  induction x using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n a =>
    simp only [map_mul, eq_intCast C a, map_intCast, invert_T, cyclotomicEval_T,
      cyclotomicBar_q_zpow]

variable {k : Type u} [Field k] {p} {B : Alg k p 2}

/-- The graded dimension of a module in `O_p`. -/
def cyclotomicClass (M : Mod B) : SmallQuantumRing p :=
  cyclotomicEval p (PComplex.gradedDim M.grading)

/-- The shift by `1` multiplies the class by `q`. -/
theorem cyclotomicClass_shift (M : Mod B) [FiniteDimensional k M.carrier] (t : ℤ) :
    cyclotomicClass (M.shift t) =
      ((SmallQuantumRing.q p ^ t : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) *
        cyclotomicClass M := by
  rw [cyclotomicClass, Mod.gradedDim_shift, map_mul, cyclotomicEval_T]
  rfl

/-- Dual p-complexes have classes exchanged by the bar involution. -/
theorem cyclotomicClass_dualPair {P Q : Mod B} (D : Mod.DualPair P Q)
    [FiniteDimensional k P.carrier] [FiniteDimensional k Q.carrier] :
    cyclotomicClass Q = cyclotomicBar p (cyclotomicClass P) := by
  classical
  have key : ∀ {P Q : Mod B} (D : Mod.DualPair P Q) [FiniteDimensional k P.carrier]
      [FiniteDimensional k Q.carrier] (j : ℤ),
      finrank k (Q.grading j) ≤ finrank k (P.grading (-j)) := by
    intro P Q D _ _ j
    let φ : Q.grading j →ₗ[k] Dual k (P.grading (-j)) :=
      (LinearMap.lcomp k k (P.grading (-j)).subtype).comp
        (D.pairing.flip.comp (Q.grading j).subtype)
    rw [← Subspace.dual_finrank_eq (K := k) (V := P.grading (-j))]
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) (LinearMap.ker_eq_bot.1 ?_)
    refine LinearMap.ker_eq_bot'.2 fun y hy => Subtype.ext ?_
    rw [← D.sum_right y.1]
    refine (Finset.sum_eq_zero fun i _ => ?_).trans (rfl : (0 : Q.carrier) = _)
    rcases eq_or_ne (D.deg i + j) 0 with h | h
    · rw [show D.pairing (D.left i) y.1 = 0 from LinearMap.congr_fun hy
        ⟨D.left i, by rw [show -j = D.deg i by omega]; exact D.left_mem i⟩, zero_smul]
    · rw [D.pairing_degree _ _ h _ (D.left_mem i) _ y.2, zero_smul]
  have hfr : ∀ j, finrank k (Q.grading j) = finrank k (P.grading (-j)) := fun j =>
    le_antisymm (key D j) ((key D.symm (-j)).trans (le_of_eq (by rw [neg_neg])))
  let dP := P.isInternal.chooseDecomposition
  rw [cyclotomicClass, cyclotomicClass, cyclotomicBar_eval]
  refine congrArg _ ?_
  rw [PComplex.gradedDim, PComplex.gradedDim, map_finsum invert
    ((PComplex.finite_support_finrank P.grading).subset
      fun n hn h => hn (by simp [Int.natCast_eq_zero.1 h]))]
  refine (finsum_comp_equiv (Equiv.neg ℤ)).symm.trans (finsum_congr fun n => ?_)
  rw [show Equiv.neg ℤ n = -n from rfl, hfr, neg_neg, map_zsmul, invert_T]

variable [Fact p.Prime] [CharP k p]

/-- Tensor products go to products. -/
theorem cyclotomicClass_tensorMod (P V : Mod B) [FiniteDimensional k P.carrier]
    [FiniteDimensional k V.carrier] :
    cyclotomicClass (P.tensorMod V) = cyclotomicClass P * cyclotomicClass V := by
  classical
  let dP := P.isInternal.chooseDecomposition
  let dV := V.isInternal.chooseDecomposition
  let dC : DirectSum.Decomposition (Submodule.tensorGrading P.grading V.grading) :=
    (P.tensorMod V).isInternal.chooseDecomposition
  simp only [cyclotomicClass, ← map_mul]
  exact congrArg _ (PComplex.gradedDim_tensor P.grading V.grading
    (Submodule.tensorGrading P.grading V.grading)
    fun _ _ _ hm _ hn => Submodule.tmul_mem_tensorGrading hm hn)

/-- **The Grothendieck group of a ground field is `O_p`**, the class of a finite-dimensional
p-complex being its graded dimension. -/
theorem exists_cyclotomicHom (hB : Function.Bijective (algebraMap k B.carrier)) :
    ∃ ψ : GrothendieckGroup B →+ SmallQuantumRing p, Function.Bijective ψ ∧
      (∀ (M : Mod B) [FiniteDimensional k M.carrier] (h : IsCompact.{u} (toDerived M)),
        ψ (GrothendieckGroup.of (toDerived M) h) = cyclotomicClass M) ∧
      (∀ (M : Mod B) (h : IsCompact.{u} (toDerived M))
        (h' : IsCompact.{u} (toDerived (M.shift 1))),
        ψ (GrothendieckGroup.of (toDerived (M.shift 1)) h') =
          SmallQuantumRing.root p * ψ (GrothendieckGroup.of (toDerived M) h)) ∧
      ∀ (n : ℤ) (h : IsCompact.{u} (toDerived (line B n))),
        ψ (GrothendieckGroup.of (toDerived (line B n)) h) =
          ((SmallQuantumRing.q p ^ n : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) := by
  obtain ⟨φ, hφ, hval⟩ := exists_eulerHom hB
  let ψ : GrothendieckGroup B →+ SmallQuantumRing p := (cyclotomicQuot p).toAddMonoidHom.comp φ
  have hψ : ∀ (M : Mod B) [FiniteDimensional k M.carrier] (h : IsCompact.{u} (toDerived M)),
      ψ (GrothendieckGroup.of (toDerived M) h) = cyclotomicClass M := fun M _ h => by
    simp only [ψ, AddMonoidHom.comp_apply, hval M h]
    rfl
  refine ⟨ψ, (cyclotomicQuot_bijective p).comp hφ, hψ, fun M h h' => ?_, fun n h => ?_⟩
  · obtain ⟨N, hN, ⟨e⟩⟩ := (isCompact_iff hB _).1 h
    have := hasCoproducts_derivedCategory (A := B)
    have hNc := h.of_iso e
    have : FiniteDimensional k (N.shift 1).carrier := hN
    let e' : toDerived (M.shift 1) ≅ toDerived (N.shift 1) :=
      (derivedShiftIso M 1).symm ≪≫ (derivedShift B 1).mapIso e ≪≫ derivedShiftIso N 1
    rw [GrothendieckGroup.of_eq_of_iso h hNc e,
      GrothendieckGroup.of_eq_of_iso h' (h'.of_iso e') e', hψ,
      hψ N, cyclotomicClass_shift, zpow_one]
    rfl
  · have := finite_regular hB n
    rw [hψ, cyclotomicClass, gradedDim_line hB, cyclotomicEval_T]

end Ground

end PDG
