/-
Modules over quantum sl₂: the one of dimension two, and tensors with a Verma module.
-/
import Canon.Lemmas.BraidRep.GenericVerma.Submodules
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# Homomorphisms between modules over quantum `𝔰𝔩₂`

The Verma modules of quantum `𝔰𝔩₂` for generic weights have the basis `v_0, v_1, …` of
`QuantumGroup.GenericVerma.rep`.

* `Published3.SlTwoModule.GenericWeight q`: the generic weights.
* `Published3.SlTwoModule.vectorRep`: the simple module of dimension two.
* `Published3.SlTwoModule.coeff V j`: the coefficient of `v_j` in a vector of `M ⊗ V`.
* `Published3.SlTwoModule.exists_isRepHom`: a vector that `E` kills and `K` multiplies by `s` is the
  image of the highest weight vector of the Verma module of highest weight `s`.
-/

namespace Published3.SlTwoModule

open QuantumGroup
open scoped TensorProduct

variable {k : Type*} [Field k] {q : kˣ}

/-- The quantum group of `𝔰𝔩₂`. -/
abbrev U (q : kˣ) := Uq k q (RootDatum.rootLattice CartanDatum.slTwo)

/-- The matrix of `K` on the module of dimension two. -/
def vectorK (q : kˣ) : (Matrix (Fin 2) (Fin 2) k)ˣ where
  val := !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)]
  inv := !![((q⁻¹ : kˣ) : k), 0; 0, (q : k)]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- The simple module of dimension two of quantum `𝔰𝔩₂`. -/
noncomputable def vectorRep (hq : (q : k) - (q : k)⁻¹ ≠ 0) :
    U q →ₐ[k] Module.End k (Fin 2 → k) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := Fin 2)).toAlgHom.comp <|
    Uq.liftRootLattice (fun _ => !![0, 1; 0, 0]) (fun _ => !![0, 0; 1, 0]) (fun _ => vectorK q)
      (fun _ _ => rfl)
      (fun i j => by
        rw [GenericVerma.slTwo_cartan i j, GenericVerma.slTwo_d, pow_one]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [vectorK, zpow_ofNat, pow_two])
      (fun i j => by
        rw [GenericVerma.slTwo_cartan i j, GenericVerma.slTwo_d, pow_one]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [vectorK, zpow_ofNat, pow_two])
      (fun i => by
        rw [GenericVerma.slTwo_d, pow_one]
        have h := inv_mul_cancel₀ hq
        ext a b
        fin_cases a <;> fin_cases b <;> simp [vectorK, h]
        rw [← neg_sub (q : k), mul_neg, h])
      (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun i j h => absurd (Subsingleton.elim i j) h)

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The coefficient of `v_j` in a vector of `M ⊗ V`. -/
noncomputable def coeff (V : Type*) [AddCommGroup V] [Module k V] (j : ℕ) :
    (ℕ →₀ k) ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ (Finsupp.lapply j).rTensor V

theorem coeff_single_tmul (j i : ℕ) (c : k) (v : V) :
    coeff V j (Finsupp.single i c ⊗ₜ v) = if i = j then c • v else 0 := by
  by_cases h : i = j
  · simp [coeff, h]
  · simp [coeff, h]

/-- Two linear maps on `M ⊗ V` agree when they agree on the vectors `v_i ⊗ v`. -/
theorem hom_ext {f g : (ℕ →₀ k) ⊗[k] V →ₗ[k] W}
    (h : ∀ i v, f (Finsupp.single i 1 ⊗ₜ v) = g (Finsupp.single i 1 ⊗ₜ v)) : f = g := by
  refine TensorProduct.ext
    (Finsupp.lhom_ext' fun i => LinearMap.ext_ring (LinearMap.ext fun v => ?_))
  exact h i v

/-- The coefficients of `E z`. -/
theorem coeff_E (t : kˣ) (σ : U q →ₐ[k] Module.End k V) (j : ℕ) (z : (ℕ →₀ k) ⊗[k] V) :
    coeff V j (Hopf.tensorRep (GenericVerma.rep q t) σ (Uq.E k q _ 0) z) =
      σ (Uq.K k q _ (Finsupp.single 0 1)) (coeff V (j + 1) z) + σ (Uq.E k q _ 0) (coeff V j z) := by
  refine LinearMap.congr_fun
    (f := coeff V j ∘ₗ Hopf.tensorRep (GenericVerma.rep q t) σ (Uq.E k q _ 0))
    (g := σ (Uq.K k q _ (Finsupp.single 0 1)) ∘ₗ coeff V (j + 1) + σ (Uq.E k q _ 0) ∘ₗ coeff V j)
    (hom_ext fun i v => ?_) z
  rw [LinearMap.comp_apply, GenericVerma.tensorRep_eq, Uq.comul_E]
  simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.add_apply, Module.End.one_apply,
    LinearMap.comp_apply]
  rcases i with _ | i
  · rw [GenericVerma.rep_E_single_zero, TensorProduct.zero_tmul, map_zero, coeff_single_tmul,
      coeff_single_tmul, coeff_single_tmul, if_neg (Nat.succ_ne_zero j).symm, map_zero]
    split_ifs <;> simp
  · rw [GenericVerma.rep_E_single_succ, coeff_single_tmul, coeff_single_tmul, coeff_single_tmul,
      coeff_single_tmul]
    simp only [Nat.add_right_cancel_iff]
    split_ifs <;> simp

/-- The coefficients of `K z`. -/
theorem coeff_K (t : kˣ) (σ : U q →ₐ[k] Module.End k V) (j : ℕ) (z : (ℕ →₀ k) ⊗[k] V) :
    coeff V j (Hopf.tensorRep (GenericVerma.rep q t) σ (Uq.K k q _ (Finsupp.single 0 1)) z) =
      ((t : k) * ((q⁻¹ : kˣ) : k) ^ (2 * j)) •
        σ (Uq.K k q _ (Finsupp.single 0 1)) (coeff V j z) := by
  refine LinearMap.congr_fun
    (f := coeff V j ∘ₗ Hopf.tensorRep (GenericVerma.rep q t) σ (Uq.K k q _ (Finsupp.single 0 1)))
    (g := ((t : k) * ((q⁻¹ : kˣ) : k) ^ (2 * j)) •
      σ (Uq.K k q _ (Finsupp.single 0 1)) ∘ₗ coeff V j)
    (hom_ext fun i v => ?_) z
  rw [LinearMap.comp_apply, GenericVerma.tensorRep_eq, Uq.comul_K]
  simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [GenericVerma.rep_K_single, ← TensorProduct.smul_tmul', map_smul, coeff_single_tmul,
    coeff_single_tmul]
  split_ifs with h
  · rw [h, one_smul, one_smul]
  · rw [map_zero, smul_zero, smul_zero]

/-- The first coefficient of `F z`. -/
theorem coeff_F (t : kˣ) (σ : U q →ₐ[k] Module.End k V) (z : (ℕ →₀ k) ⊗[k] V) :
    coeff V 0 (Hopf.tensorRep (GenericVerma.rep q t) σ (Uq.F k q _ 0) z) =
      ((t⁻¹ : kˣ) : k) • σ (Uq.F k q _ 0) (coeff V 0 z) := by
  refine LinearMap.congr_fun
    (f := coeff V 0 ∘ₗ Hopf.tensorRep (GenericVerma.rep q t) σ (Uq.F k q _ 0))
    (g := ((t⁻¹ : kˣ) : k) • σ (Uq.F k q _ 0) ∘ₗ coeff V 0)
    (hom_ext fun i v => ?_) z
  rw [LinearMap.comp_apply, GenericVerma.tensorRep_eq, Uq.comul_F]
  simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.add_apply, Module.End.one_apply,
    LinearMap.comp_apply, LinearMap.smul_apply]
  have h : GenericVerma.rep q t (Uq.K k q _ (-(RootDatum.rootLattice CartanDatum.slTwo).root 0))
      (Finsupp.single i 1) = (((t⁻¹ : kˣ) : k) * (q : k) ^ (2 * i)) • Finsupp.single i 1 :=
    GenericVerma.rep_K_neg_single q t i
  rw [GenericVerma.rep_F_single, h, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
    map_smul, map_smul, coeff_single_tmul, coeff_single_tmul, coeff_single_tmul,
    if_neg (Nat.succ_ne_zero i), smul_zero, zero_add]
  split_ifs with h1
  · rw [h1, mul_zero, pow_zero, mul_one, one_smul, one_smul]
  · rw [map_zero, smul_zero, smul_zero]

/-- A vector of `M ⊗ V` is determined by its coefficients. -/
theorem ext_coeff {z z' : (ℕ →₀ k) ⊗[k] V} (h : ∀ j, coeff V j z = coeff V j z') : z = z' := by
  have key : ∀ (z : (ℕ →₀ k) ⊗[k] V) j,
      TensorProduct.finsuppScalarLeft k V ℕ z j = coeff V j z := by
    intro z j
    refine LinearMap.congr_fun (f := Finsupp.lapply j ∘ₗ
      (TensorProduct.finsuppScalarLeft k V ℕ).toLinearMap) (g := coeff V j)
        (hom_ext fun i v => ?_) z
    simp [coeff_single_tmul, Finsupp.single_apply]
  refine (TensorProduct.finsuppScalarLeft k V ℕ).injective (Finsupp.ext fun j => ?_)
  rw [key, key, h]

/-- The values of the generators on the module of dimension two. -/
theorem vectorRep_E (hq : (q : k) - (q : k)⁻¹ ≠ 0) (w : Fin 2 → k) :
    vectorRep hq (Uq.E k q _ 0) w = ![w 1, 0] := by
  rw [vectorRep, AlgHom.comp_apply, Uq.liftRootLattice_E]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

theorem vectorRep_K (hq : (q : k) - (q : k)⁻¹ ≠ 0) (w : Fin 2 → k) :
    vectorRep hq (Uq.K k q _ (Finsupp.single 0 1)) w = ![(q : k) * w 0, (q : k)⁻¹ * w 1] := by
  rw [vectorRep, AlgHom.comp_apply, Uq.liftRootLattice_K_single]
  ext i
  fin_cases i <;> simp [vectorK, Matrix.mulVec, dotProduct]

/-- The coefficients with values in a tensor product. -/
theorem coeff_assoc (z : (ℕ →₀ k) ⊗[k] V) (w : W) (j : ℕ) :
    coeff (V ⊗[k] W) j (TensorProduct.assoc k (ℕ →₀ k) V W (z ⊗ₜ w)) = coeff V j z ⊗ₜ w := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f v => simp [coeff, TensorProduct.smul_tmul']
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, map_add,
      TensorProduct.add_tmul]

/-- A linear map that commutes with `E`, `F` and `K` commutes with quantum `𝔰𝔩₂`. -/
theorem isRepHom_of_generators {ρ : U q →ₐ[k] Module.End k V} {σ : U q →ₐ[k] Module.End k W}
    {f : V →ₗ[k] W}
    (hE : f ∘ₗ ρ (Uq.E k q _ 0) = σ (Uq.E k q _ 0) ∘ₗ f)
    (hF : f ∘ₗ ρ (Uq.F k q _ 0) = σ (Uq.F k q _ 0) ∘ₗ f)
    (hK : f ∘ₗ ρ (Uq.K k q _ (Finsupp.single 0 1)) = σ (Uq.K k q _ (Finsupp.single 0 1)) ∘ₗ f) :
    Hopf.IsRepHom ρ σ f := by
  refine Hopf.isRepHom_of_adjoin_eq_top Uq.adjoin_generators ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · rw [Subsingleton.elim i 0]
    exact hE
  · rw [Subsingleton.elim i 0]
    exact hF
  · have h (n : ℕ) : f ∘ₗ ρ (Uq.K k q _ (n • Finsupp.single 0 1)) =
        σ (Uq.K k q _ (n • Finsupp.single 0 1)) ∘ₗ f := by
      induction n with
      | zero =>
        rw [zero_nsmul, Uq.K_zero, map_one, map_one]
        rfl
      | succ n ih =>
        rw [succ_nsmul, ← Uq.K_mul_K, map_mul, map_mul, Module.End.mul_eq_comp,
          Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hK,
          LinearMap.comp_assoc]
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (μ 0)
    · have hμ : μ = n • Finsupp.single 0 1 := Finsupp.ext fun i => by
        rw [Subsingleton.elim i 0]
        simp [hn]
      rw [hμ]
      exact h n
    · have hμ : μ = -(n • Finsupp.single 0 1) := Finsupp.ext fun i => by
        rw [Subsingleton.elim i 0]
        simp [hn]
      rw [hμ]
      refine LinearMap.ext fun v => ?_
      have h1 := LinearMap.congr_fun (h n) (ρ (Uq.K k q _ (-(n • Finsupp.single 0 1))) v)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul,
        Uq.K_mul_K_neg, map_one, Module.End.one_apply] at h1
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, ← Module.End.mul_apply, ← map_mul,
        Uq.K_neg_mul_K, map_one, Module.End.one_apply]

/-- **The universal property of the Verma module**: let no coefficient of `F` vanish, as for generic
`s`. Every vector of a module that `E` kills and `K` multiplies by `s` is the image of the highest
weight vector under a homomorphism. -/
theorem exists_isRepHom {s : kˣ} (hs : ∀ j : ℕ, GenericVerma.lowerCoeff q s j ≠ 0)
    (σ : U q →ₐ[k] Module.End k V) {z : V} (hE : σ (Uq.E k q _ 0) z = 0)
    (hK : σ (Uq.K k q _ (Finsupp.single 0 1)) z = (s : k) • z) :
    ∃ f : (ℕ →₀ k) →ₗ[k] V, Hopf.IsRepHom (GenericVerma.rep q s) σ f ∧
      f (Finsupp.single 0 1) = z := by
  let b := GenericVerma.vermaBasis hs
  let f : (ℕ →₀ k) →ₗ[k] V := b.constr k fun j => (σ (Uq.F k q _ 0) ^ j) z
  have hf (j : ℕ) : f (b j) = (σ (Uq.F k q _ 0) ^ j) z := b.constr_basis k _ j
  have hF (j : ℕ) : f (b (j + 1)) = σ (Uq.F k q _ 0) (f (b j)) := by
    rw [hf, hf, pow_succ', Module.End.mul_apply]
  have hp : (RootDatum.rootLattice CartanDatum.slTwo).pairing 0 (Finsupp.single 0 1) = 2 :=
    (RootDatum.rootLattice CartanDatum.slTwo).pairing_root 0 0
  have hKF (j : ℕ) : σ (Uq.K k q _ (Finsupp.single 0 1)) (f (b j)) =
      ((s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * j)) • f (b j) := by
    induction j with
    | zero => simpa [hf] using hK
    | succ j ih =>
      rw [hF, ← Module.End.mul_apply, ← map_mul, Uq.K_mul_F, hp, map_smul, map_mul,
        LinearMap.smul_apply, Module.End.mul_apply, ih, map_smul, smul_smul]
      congr 1
      simp
      ring
  have hKF' (j : ℕ) : σ (Uq.K k q _ (-Finsupp.single 0 1)) (f (b j)) =
      (((s⁻¹ : kˣ) : k) * (q : k) ^ (2 * j)) • f (b j) := by
    have h := congrArg (σ (Uq.K k q _ (-Finsupp.single 0 1))) (hKF j)
    rw [← Module.End.mul_apply, ← map_mul, Uq.K_neg_mul_K, map_one, Module.End.one_apply,
      map_smul] at h
    conv_rhs => rw [h]
    rw [smul_smul, mul_mul_mul_comm, ← mul_pow]
    simp
  have hEF (j : ℕ) : σ (Uq.E k q _ 0) (f (b j)) =
      GenericVerma.raiseCoeff q s j • f (b (j - 1)) := by
    induction j with
    | zero => 
      rw [GenericVerma.raiseCoeff_zero, zero_smul, hf, pow_zero, Module.End.one_apply, hE]
    | succ j ih =>
      have h := Uq.E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice CartanDatum.slTwo) 0
      rw [sub_eq_iff_eq_add] at h
      rw [hF, ← Module.End.mul_apply, ← map_mul, h, map_add, map_smul, map_sub, map_mul,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, ih,
        map_smul, Nat.add_sub_cancel]
      have h1 : σ (Uq.K k q _ ((RootDatum.rootLattice CartanDatum.slTwo).root 0)) (f (b j)) = _ :=
        hKF j
      have h2 : σ (Uq.K k q _ (-(RootDatum.rootLattice CartanDatum.slTwo).root 0)) (f (b j)) = _ :=
        hKF' j
      rw [h1, h2, ← sub_smul, smul_smul, GenericVerma.slTwo_d, pow_one]
      rcases j with _ | j
      · rw [GenericVerma.raiseCoeff_zero, zero_smul, add_zero]
        congr 1
        simp [GenericVerma.raiseCoeff_succ, GenericVerma.lowerCoeff, QuantumGroup.qInt,
          div_eq_inv_mul]
      · rw [Nat.add_sub_cancel, ← hF, ← add_smul]
        congr 1
        have h3 : s * q ^ (-2 * ((j : ℤ) + 1)) = s * q⁻¹ ^ (2 * (j + 1)) := by
          rw [neg_mul, zpow_neg, ← inv_zpow]
          norm_cast
        rw [GenericVerma.raiseCoeff_succ, GenericVerma.raiseCoeff_succ,
          sub_eq_iff_eq_add.1 (GenericVerma.lowerCoeff_succ_sub q s j), h3]
        simp [mul_comm]
  refine ⟨f, isRepHom_of_generators (b.ext fun j => ?_) (b.ext fun j => ?_) (b.ext fun j => ?_), ?_⟩
  · exact (congrArg f (GenericVerma.rep_E_vermaBasis hs j)).trans ((map_smul f _ _).trans
      (hEF j).symm)
  · exact (congrArg f (GenericVerma.rep_F_vermaBasis hs j)).trans (hF j)
  · exact (congrArg f (GenericVerma.rep_K_vermaBasis hs j)).trans ((map_smul f _ _).trans
      (hKF j).symm)
  · rw [← GenericVerma.vermaBasis_zero hs]
    exact hf 0

/-- The generic weights of quantum `𝔰𝔩₂`: the scalars `s` by which `K` can act on a highest weight
vector, with the exception of the square roots of the powers of `q`. -/
abbrev GenericWeight (q : kˣ) : Type _ := {s : kˣ // ∀ n : ℤ, s ^ 2 ≠ q ^ n}

/-- For a generic weight no coefficient of `F` vanishes. -/
theorem GenericWeight.lowerCoeff_ne_zero (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (s : GenericWeight q)
    (j : ℕ) : GenericVerma.lowerCoeff q s.1 j ≠ 0 := fun h =>
  s.2 (2 * j : ℕ) (by rw [zpow_natCast, (GenericVerma.lowerCoeff_eq_zero_iff hq j).1 h])

/-- The weights of the two basis vectors of the module of dimension two. -/
def vectorWeight (q : kˣ) : Fin 2 → kˣ := ![q, q⁻¹]

/-- A generic weight times a weight of the module of dimension two is generic. -/
theorem GenericWeight.mul_vectorWeight (s : GenericWeight q) (a : Fin 2) (n : ℤ) :
    (s.1 * vectorWeight q a) ^ 2 ≠ q ^ n := fun h => by
  fin_cases a
  · refine s.2 (n - 2) ?_
    rw [zpow_sub, ← h]
    simp [vectorWeight, mul_pow]
  · refine s.2 (n + 2) ?_
    rw [zpow_add, ← h]
    simp [vectorWeight, mul_pow]

/-- Every basis vector `w` of the module `W` of dimension two is the leading coefficient of a
homomorphism of Verma modules `M s → M t ⊗ W`, where `s` is `t` times the weight of `w`. -/
theorem exists_isRepHom_vectorRep (hq : (q : k) - (q : k)⁻¹ ≠ 0) (t : kˣ) (a : Fin 2)
    (hs : ∀ j : ℕ, GenericVerma.lowerCoeff q (t * vectorWeight q a) j ≠ 0) :
    ∃ Φ : (ℕ →₀ k) →ₗ[k] (ℕ →₀ k) ⊗[k] (Fin 2 → k),
      Hopf.IsRepHom (GenericVerma.rep q (t * vectorWeight q a))
        (Hopf.tensorRep (GenericVerma.rep q t) (vectorRep hq)) Φ ∧
      coeff (Fin 2 → k) 0 (Φ (Finsupp.single 0 1)) = Pi.single a 1 := by
  have hq0 : (q : k) ≠ 0 := q.ne_zero
  let z : (ℕ →₀ k) ⊗[k] (Fin 2 → k) := Finsupp.single 0 1 ⊗ₜ Pi.single a 1 +
    Finsupp.single 1 1 ⊗ₜ (-(q : k)⁻¹ • vectorRep hq (Uq.E k q _ 0) (Pi.single a 1))
  have hz (j : ℕ) : coeff (Fin 2 → k) j z = if j = 0 then Pi.single a 1 else if j = 1 then
      -(q : k)⁻¹ • vectorRep hq (Uq.E k q _ 0) (Pi.single a 1) else 0 := by
    rw [map_add, coeff_single_tmul, coeff_single_tmul]
    rcases j with _ | _ | j <;> simp
  obtain ⟨Φ, h1, h2⟩ := exists_isRepHom hs
    (Hopf.tensorRep (GenericVerma.rep q t) (vectorRep hq)) (z := z) (ext_coeff fun j => by
      rw [coeff_E, hz, hz, map_zero]
      rcases j with _ | _ | j <;> ext i <;> fin_cases a <;> fin_cases i <;>
        simp [vectorRep_E, vectorRep_K, hq0]) (ext_coeff fun j => by
      rw [coeff_K, hz, map_smul, hz]
      rcases j with _ | _ | j <;> ext i <;> fin_cases a <;> fin_cases i <;>
        simp [vectorRep_E, vectorRep_K, vectorWeight, hq0, pow_two, mul_assoc])
  exact ⟨Φ, h1, by rw [h2, hz, if_pos rfl]⟩

end Published3.SlTwoModule
