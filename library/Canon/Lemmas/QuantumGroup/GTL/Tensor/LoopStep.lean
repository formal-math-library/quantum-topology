/-
The operator `A(ζ)` of two modules of the quantum loop algebra is rational.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Descend
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalProduct
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalValue
import Canon.Lemmas.QuantumGroup.QuantumAffine.CommutativeRMatrixEquation
import Canon.Lemmas.QuantumGroup.QuantumAffine.FieldRational

/-!
# The operator `A(ζ)` of the q-difference equation

The series `exp (∑ m, N m ζ^m)`, `N` the coefficients of `log A(ζ)`, of two finite-dimensional
modules is the expansion at `0` of a rational function, and a meromorphic function with the
expansion of the commutative R-matrix solves `R(q^(2l) ζ) = A(ζ) R(ζ)` off a discrete set.

## Main statements

* `QuantumGroup.QuantumAffine.exists_isGeneratingPoly_expCoeff_step`
* `QuantumGroup.QuantumAffine.eventually_eq_step_of_expansion`
-/

noncomputable section

open Filter Topology Finset Polynomial LinearRecurrence
open scoped TensorProduct

namespace QuantumGroup.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- **The exponential of the modes of `h_i` on one side is rational**: it is `k_i^(∓1) φ^±_i`. -/
theorem exists_isGeneratingPoly_expCoeff_h [FiniteDimensional ℂ V]
    (hc : ∀ v : V, cHalf C q 1 • v = v) {i : I} (hv : (qPow C q i : ℂ) ^ 4 ≠ 1) (s : ℤˣ) :
    ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g fun n : ℕ => expCoeff (fun m : ℕ => if hm : m = 0 then 0
      else (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
        Algebra.lsmul ℂ ℂ V (h C q i ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩))
      (n + 1) := by
  obtain ⟨g, hg, hgen⟩ := exists_isGeneratingPoly_phi hc hv s
  refine ⟨g, hg, GTL.isGeneratingPoly_iff.2 fun p => ?_⟩
  have hK := GTL.map_evalSeq (LinearMap.mulLeft ℂ (Algebra.lsmul ℂ ℂ V (k C q (-s) i)))
    (fun n : ℕ => Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * (n + 1 : ℕ)))) (p * g)
  rw [GTL.isGeneratingPoly_iff.1 hgen p, map_zero] at hK
  refine Eq.trans ?_ hK.symm
  refine congrArg (fun c => GTL.evalSeq c (p * g)) (funext fun n => ?_)
  have hss : (s : ℤ) * ((s : ℤ) * (n + 1 : ℕ)) = (n + 1 : ℕ) := by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  rw [LinearMap.mulLeft_apply, ← map_mul]
  unfold phi freePhi
  rw [if_pos (by omega), map_mul (mk C q), ← mul_assoc,
    show k C q (-s) i * mk C q (freeK s i) =
        1 by simpa [k] using k_mul_k_neg (C := C) (q := q) (-s) i,
    one_mul, map_expCoeff, map_expCoeff, hss, Int.toNat_natCast]
  refine congrArg (expCoeff · (n + 1)) (funext fun m => ?_)
  split_ifs <;> simp [h]

section Pair

variable [Fintype I]

/-- **The series of `A(ζ)` is rational.** -/
theorem exists_isGeneratingPoly_expCoeff_step [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hV : ∀ v : V, cHalf C q 1 • v = v) (hW : ∀ w : W, cHalf C q 1 • w = w)
    (hq : ‖(q : ℂ)‖ ≠ 1) (l : ℕ) (c : I → I → LaurentPolynomial ℤ) :
    ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g fun n : ℕ =>
      expCoeff (logStepCoeff C q V W l c) (n + 1) := by
  classical
  set ρ₁ : Module.End ℂ V →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) := Module.End.rTensorAlgHom ℂ V W
  set ρ₂ : Module.End ℂ W →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) := Module.End.lTensorAlgHom ℂ W V
  set gen : Set (Module.End ℂ (V ⊗[ℂ] W)) :=
    Set.range (fun p : I × {r : ℤ // r ≠ 0} => ρ₁ (Algebra.lsmul ℂ ℂ V (h C q p.1 p.2))) ∪
      Set.range (fun p : I × {r : ℤ // r ≠ 0} => ρ₂ (Algebra.lsmul ℂ ℂ W (h C q p.1 p.2)))
  have hgen : ∀ x ∈ gen, ∀ y ∈ gen, x * y = y * x := by
    rintro _ (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) _ (⟨⟨j, t⟩, rfl⟩ | ⟨⟨j, t⟩, rfl⟩) <;>
      refine TensorProduct.ext' fun v w => ?_ <;>
      simp [ρ₁, ρ₂, TensorProduct.liftAux_tmul, h_smul_comm hV i j r t v, h_smul_comm hW i j r t w]
  set Z := Algebra.adjoin ℂ gen
  let : CommRing Z :=
    { (inferInstance : Ring Z) with
      mul_comm := fun x y => Subtype.ext (Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.2
        fun z hz => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
          fun w hw => hgen z hz w hw).symm) }
  set d : I → ℂ := fun i => (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  set a : I → ℕ → Z := fun i m => if hm : m = 0 then 0 else
    ((((1 : ℤˣ) : ℤ) : ℂ) * d i) • ⟨ρ₁ (Algebra.lsmul ℂ ℂ V (h C q i
      ⟨((1 : ℤˣ) : ℤ) * m, mul_ne_zero (Units.ne_zero _) (Nat.cast_ne_zero.2 hm)⟩)),
      Algebra.subset_adjoin (.inl ⟨(i, _), rfl⟩)⟩
  set b : I → ℕ → Z := fun i m => if hm : m = 0 then 0 else
    ((((-1 : ℤˣ) : ℤ) : ℂ) * d i) • ⟨ρ₂ (Algebra.lsmul ℂ ℂ W (h C q i
      ⟨((-1 : ℤˣ) : ℤ) * m, mul_ne_zero (Units.ne_zero _) (Nat.cast_ne_zero.2 hm)⟩)),
      Algebra.subset_adjoin (.inr ⟨(i, _), rfl⟩)⟩
  have ha : ∀ i, GTL.IsRationalExp (a i) :=
      fun i => GTL.isRationalExp_of_algHom Z.val Subtype.val_injective ρ₁ (fun m => by
      simp only [a]; split_ifs <;> simp [d])
    (exists_isGeneratingPoly_expCoeff_h hV (qPow_pow_four_ne_one hq i) 1)
  have hb : ∀ i, GTL.IsRationalExp (b i) :=
      fun i => GTL.isRationalExp_of_algHom Z.val Subtype.val_injective ρ₂ (fun m => by
      simp only [b]; split_ifs <;> simp [d])
    (exists_isGeneratingPoly_expCoeff_h hW (qPow_pow_four_ne_one hq i) (-1))
  set e : ℕ → Z := fun m => ∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support,
    (c i j).coeff r • (algebraMap ℂ Z ((q : ℂ) ^ (r + l : ℤ)) ^ m * ((m : ℂ) • (a i m * b j m)))
  have he : GTL.IsRationalExp e := GTL.IsRationalExp.sum fun i _ => GTL.IsRationalExp.sum fun j _ =>
    GTL.IsRationalExp.sum fun r _ =>
    (((ha i).natCast_smul_mul (hb j)).pow_mul _).zsmul _
  obtain ⟨g, hg, hgp⟩ := he
  refine ⟨g, hg, GTL.isGeneratingPoly_iff.2 fun p => ?_⟩
  have h1 := GTL.map_evalSeq Z.val.toLinearMap (fun n => expCoeff e (n + 1)) (p * g)
  rw [GTL.isGeneratingPoly_iff.1 hgp p, map_zero] at h1
  refine Eq.trans ?_ h1.symm
  refine congrArg (fun c => GTL.evalSeq c (p * g)) (funext fun n => ?_)
  rw [AlgHom.toLinearMap_apply, map_expCoeff]
  refine congrArg (expCoeff · (n + 1)) (funext fun m => ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [e, logStepCoeff]
  rw [logStepCoeff, dif_neg hm.ne']
  simp only [e, a, b, dif_neg hm.ne', map_sum, map_zsmul, map_mul, map_pow, map_smul,
    AlgHom.commutes, Subalgebra.coe_val, ← sum_neg_distrib, mul_sum, sum_mul, sum_smul, ← neg_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  have hpow : ((q : ℂ) ^ (r + l : ℤ)) ^ m = (q : ℂ) ^ ((m : ℤ) * r) * (q : ℂ) ^ (m * l) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (q : ℂ) (m * l),
      ← zpow_add₀ q.ne_zero]
    congr 1
    push_cast
    ring
  have hmap : ∀ (f : Module.End ℂ V) (f' : Module.End ℂ W),
      ρ₁ f * ρ₂ f' = TensorProduct.map f f' := fun f f' =>
    TensorProduct.ext' fun v w => by simp [ρ₁, ρ₂, TensorProduct.liftAux_tmul]
  simp only [← map_pow, ← Algebra.smul_def, hpow, ← Int.cast_smul_eq_zsmul ℂ, smul_mul_assoc,
    mul_smul_comm, smul_smul, hmap, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
    one_mul, neg_mul, d]
  congr 1
  ring

variable {ħ : ℂ} {l : ℕ} {c : I → I → LaurentPolynomial ℤ}
  {R : ℂ → Module.End ℂ (V ⊗[ℂ] W)}

/-- **The q-difference equation**: off a discrete set `R(q^(2l) ζ) = A(ζ) R(ζ)`, `A` the rational
function with expansion `exp (∑ N m ζ^m)` at `0`, for a meromorphic `R` with the expansion of the
commutative R-matrix at `0`. -/
theorem eventually_eq_step_of_expansion [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hV : IsTypeOne C q V) (hW : IsTypeOne C q W) (hq : ‖(q : ℂ)‖ ≠ 1) (hl : 0 < l)
    (hmero : ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) t, MeromorphicOn (fun ζ => φ (R ζ t)) Set.univ)
    (hexp : ∀ (μ ν : I → ℤ), ∀ v ∈ weightSpace C q V μ, ∀ w ∈ weightSpace C q W ν,
      ∀ φ : Module.Dual ℂ (V ⊗[ℂ] W), ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum
        (fun n : ℕ => Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) *
          φ (expCoeff (logRMatrixCoeff C q V W l c) n (v ⊗ₜ w)) * ζ ^ n)
        (φ (R ζ (v ⊗ₜ w)))) :
    ∀ᶠ ζ in codiscrete ℂ,
      R ((q : ℂ) ^ (2 * l) * ζ) = stepOperator C q V W l c ζ * R ζ := by
  classical
  simp only [stepOperator, logStepCoeff_eq hq hl]
  set N := fun m => (((q : ℂ) ^ (2 * l)) ^ m - 1) • logRMatrixCoeff C q V W l c m
  set κ : ℂ := (q : ℂ) ^ (2 * l)
  set S : ℕ → Module.End ℂ (V ⊗[ℂ] W) := fun n => expCoeff N (n + 1)
  obtain ⟨P, K, hP, -⟩ := GTL.exists_isAdapted (exists_isGeneratingPoly_expCoeff_step
    hV.1 hW.1 hq l c)
  rw [logStepCoeff_eq hq hl] at hP
  change GTL.IsAdapted S P K at hP
  set b := Module.finBasis ℂ (V ⊗[ℂ] W)
  have hval : ∀ z ∉ P, ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (u : V ⊗[ℂ] W),
      φ (RationalSeries.value S z u) = RationalSeries.value (fun n => φ (S n u)) z := by
    intro z hz φ u
    have h' : GTL.IsAdapted (fun n => φ (S n u)) P K := hP.map (φ ∘ₗ LinearMap.applyₗ u)
    rw [hP.value_eq hz, h'.value_eq hz]
    exact GTL.map_evalSeq (φ ∘ₗ LinearMap.applyₗ u) S _
  have hfin : ∀ x : ℂ, ∀ᶠ ζ in 𝓝[≠] x, ζ⁻¹ ∉ P := fun x => by
    filter_upwards [nhdsNE_le_cofinite x
      ((P.finite_toSet.image fun z => z⁻¹).compl_mem_cofinite)] with ζ hζ hP'
    exact hζ ⟨ζ⁻¹, hP', inv_inv ζ⟩
  refine GTL.eventuallyEq_codiscrete_of_forall_coeff (z₀ := 0) (fun φ t x _ => ?_)
    (fun φ t x _ => ?_) ?_
  · exact (hmero φ t (κ * x) trivial).comp_analyticAt (analyticAt_const.mul analyticAt_id)
  · have hmain : MeromorphicAt (fun ζ => ∑ k, (b.coord k (R ζ t)) *
        (φ (b k) + ∑ p ∈ P, ∑ r ∈ range K, ((ζ⁻¹ - p) ^ (r + 1))⁻¹ *
          GTL.part (fun n => φ (S n (b k))) P K p r)) x :=
      MeromorphicAt.fun_sum fun k _ => (hmero (b.coord k) t x trivial).fun_mul
        ((MeromorphicAt.const _ x).fun_add (MeromorphicAt.fun_sum fun p _ =>
          MeromorphicAt.fun_sum fun r _ => ((((MeromorphicAt.id x).inv.sub
            (MeromorphicAt.const p x)).pow _).inv).fun_mul (MeromorphicAt.const _ x)))
    refine hmain.congr ((hfin x).mono fun ζ hζ => ?_)
    dsimp only
    conv_rhs => rw [Module.End.mul_apply, ← b.sum_repr (R ζ t)]
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.add_apply, Module.End.one_apply,
      map_add, hval ζ⁻¹ hζ, Module.Basis.coord_apply]
    refine sum_congr rfl fun k _ => congrArg (_ * ·) (congrArg (_ + ·) ?_)
    exact (((hP.map (φ.comp (LinearMap.applyₗ (b k)))).value_eq hζ).trans
      (GTL.evalSeq_resolvent _ _)).symm
  · have hbig : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ∀ p ∈ P, ‖p‖ < ‖ζ⁻¹‖ :=
      (eventually_all_finset P).2 fun p _ =>
        (tendsto_norm_inv_nhdsNE_zero_atTop.eventually_gt_atTop ‖p‖).mono fun ζ h => h
    filter_upwards [hbig, eventually_all.2 fun i => eventually_all.2 fun j =>
      (eventually_hasSum_step_of_expansion hV hW hexp).2 (b.coord i) (b j)] with ζ hζ hs
    refine b.ext fun j => b.ext_elem fun i => ?_
    have hz : ζ⁻¹ ∉ P := fun h => lt_irrefl _ (hζ _ h)
    have h1 := hs i j
    rw [← hasSum_nat_add_iff' 1, sum_range_one, expCoeff_zero, Module.End.one_apply, pow_zero,
      mul_one] at h1
    have h2 := GTL.hasSum_value
      (hP.map ((b.coord i).comp (LinearMap.applyₗ (R ζ (b j))))) hζ
    have h3 := h1.unique (h2.congr_fun fun n => by simp [S, N, mul_comm])
    simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, map_add,
      Finsupp.add_apply, ← Module.Basis.coord_apply, hval ζ⁻¹ hz]
    exact eq_add_of_sub_eq' h3

end Pair

end QuantumGroup.QuantumAffine

end
