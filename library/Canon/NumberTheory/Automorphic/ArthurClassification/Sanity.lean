import Canon.Lemmas.ComplementaryLemmas.GLTwo.Endomorphism
import Canon.NumberTheory.Automorphic.ArthurClassification.TwistedEndoscopy
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.PID

namespace ArthurGLData.Sanity

noncomputable section

open scoped Kronecker Matrix MatrixGroups

open ArthurParameter ComplementaryLemmas Matrix.GeneralLinearGroup MeasureTheory

universe u

/-- Blocks `ZMod 3` of rank `1`, contragredient `μ ↦ -μ`. -/
abbrev toy : ArthurGLData.{0} where
  Block := ZMod 3
  rank _ := 1
  rank_pos _ := Nat.one_pos
  dual μ := -μ
  dual_dual := neg_neg
  rank_dual _ := rfl

/-- `μ_1 ⊠ ν_1` as a multiset of pairs `(μ, n)`. -/
def sA : Multiset (ZMod 3 × ℕ+) := {(1, 1)}

/-- `μ_1 ⊠ ν_1 ⊞ μ_1^∨ ⊠ ν_1` as a multiset. -/
def sPair : Multiset (ZMod 3 × ℕ+) := {(1, 1), (2, 1)}

/-- `2 (μ_0 ⊠ ν_1)` as a multiset. -/
def sTwice : Multiset (ZMod 3 × ℕ+) := {(0, 1), (0, 1)}

/-- `μ_0 ⊠ ν_1 ⊞ μ_0 ⊠ ν_2` as a multiset. -/
def sSq : Multiset (ZMod 3 × ℕ+) := {(0, 1), (0, 2)}

/-- `μ_1 ⊠ ν_1`, `μ_1` not self-dual. -/
def psiA : toy.Param 1 := ⟨sA, rfl⟩

/-- `μ_1 ⊠ ν_1 ⊞ μ_1^∨ ⊠ ν_1`. -/
def psiPair : toy.Param 2 := ⟨sPair, rfl⟩

/-- `2 (μ_0 ⊠ ν_1)`. -/
def psiTwice : toy.Param 2 := ⟨sTwice, rfl⟩

/-- `μ_0 ⊠ ν_1 ⊞ μ_0 ⊠ ν_2`. -/
def psiSq : toy.Param 3 := ⟨sSq, rfl⟩

/-- The trivial extension, `G = 1`, `V = ℂ`, `Θ = 1`, Whittaker functional `id`. -/
def trivialExtension :
    TwistedExtension (MulEquiv.refl Unit) (Representation.trivial ℂ Unit ℂ) ⊤ 1 where
  map_whittakerSubgroup := Subgroup.map_top_of_surjective _ fun x => ⟨x, rfl⟩
  whittakerCharacter_θ _ _ := rfl
  Θ := LinearEquiv.refl ℂ ℂ
  map_rep _ _ := rfl
  sq _ := rfl
  whittaker := LinearMap.id
  whittaker_ne_zero h := one_ne_zero (LinearMap.congr_fun h 1)
  whittaker_map _ _ := by simp
  whittaker_Θ _ := rfl

/-- The diagonal embedding `(ℂˣ)² → GL(2, ℂ)`. -/
def diagHom : (Fin 2 → ℂ)ˣ →* GL (Fin 2) ℂ :=
  Units.map (Matrix.diagonalRingHom (Fin 2) ℂ).toMonoidHom

theorem diagHom_val (u : (Fin 2 → ℂ)ˣ) :
    ((diagHom u : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (u : Fin 2 → ℂ) :=
  rfl

theorem mem_range_diagHom (g : GL (Fin 2) ℂ) :
    g ∈ diagHom.range ↔ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp [diagHom_val]
  · rintro ⟨h01, h10⟩
    have e1 := congrFun (congrFun (Units.mul_inv g) 0) 0
    have e2 := congrFun (congrFun (Units.mul_inv g) 1) 1
    have e3 := congrFun (congrFun (Units.inv_mul g) 0) 0
    have e4 := congrFun (congrFun (Units.inv_mul g) 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, zero_mul, mul_zero, add_zero,
      zero_add, Matrix.one_apply_eq] at e1 e2 e3 e4
    refine ⟨⟨fun i => (g : Matrix (Fin 2) (Fin 2) ℂ) i i,
      fun i => ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i i, ?_, ?_⟩, ?_⟩
    · funext i; fin_cases i; exacts [e1, e2]
    · funext i; fin_cases i; exacts [e3, e4]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [diagHom_val, h01, h10]

theorem diagHom_comm {a b : GL (Fin 2) ℂ} (ha : a ∈ diagHom.range) (hb : b ∈ diagHom.range) :
    a * b = b * a := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [← map_mul, ← map_mul, mul_comm]

/-- The Weyl element `w = [0, 1; 1, 0]`. -/
def weyl : GL (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

theorem weyl_mul_self : weyl * weyl = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weyl, Matrix.mul_apply, Fin.sum_univ_two]

theorem weyl_inv : weyl⁻¹ = weyl := inv_eq_of_mul_eq_one_right weyl_mul_self

theorem weyl_conj_mem {t : GL (Fin 2) ℂ} (ht : t ∈ diagHom.range) :
    weyl * t * weyl⁻¹ ∈ diagHom.range := by
  rw [mem_range_diagHom] at ht ⊢
  rw [weyl_inv]
  simp [weyl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ht.1, ht.2]

/-- `diag(2, 1)`. -/
def unitTwoOne : (Fin 2 → ℂ)ˣ :=
  ⟨![2, 1], ![2⁻¹, 1], by funext i; fin_cases i <;> norm_num,
    by funext i; fin_cases i <;> norm_num⟩

/-- The form `B = [0, 1; 1, 0]` of `O(2, ℂ)`. -/
def formB : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- `O(2, ℂ) = {g | gᵀ B g = B}`, the full (disconnected) orthogonal group of `B`. -/
def oTwo : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * formB * g = formB}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    have hg' : (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * formB * g = formB := hg
    have hh' : (h : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * formB * h = formB := hh
    have e : ((g * h : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * formB *
        ((g * h : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = (h : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *
          ((g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * formB * g) * (h : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    show _ = _
    rw [e, hg', hh']
  inv_mem' {g} hg := by
    have hg' : (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * formB * g = formB := hg
    set a : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
    set b : Matrix (Fin 2) (Fin 2) ℂ := ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
    have hab : a * b = 1 := Units.mul_inv g
    have e : bᵀ * (aᵀ * formB * a) * b = (a * b)ᵀ * formB * (a * b) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    change bᵀ * formB * b = formB
    conv_lhs => rw [← hg']
    rw [e, hab, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- The equations of `O(2, ℂ)` on the entries `[a, b; c, d]`. -/
theorem oTwo_entries {g : GL (Fin 2) ℂ} (hg : g ∈ oTwo) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
  have h : (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * formB * g = formB := hg
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp [formB, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1 / 2 : ℂ) * h00
  · linear_combination (1 / 2 : ℂ) * h11
  · linear_combination h01

theorem oTwo_det {g : GL (Fin 2) ℂ} (hg : g ∈ oTwo) :
    (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
  obtain ⟨h1, h2, h3⟩ := oTwo_entries hg
  have hsq : (g : Matrix (Fin 2) (Fin 2) ℂ).det ^ 2 = 1 := by
    rw [Matrix.det_fin_two]
    linear_combination (((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 +
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) + 1) * h3 -
      4 * ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * h1
  exact mul_self_eq_one_iff.1 (by rw [← pow_two]; exact hsq)

theorem diagHom_mem_oTwo (u : (Fin 2 → ℂ)ˣ) (h : (u : Fin 2 → ℂ) 0 * (u : Fin 2 → ℂ) 1 = 1) :
    diagHom u ∈ oTwo := by
  show (Matrix.diagonal (u : Fin 2 → ℂ))ᵀ * formB * Matrix.diagonal (u : Fin 2 → ℂ) = formB
  ext i j
  fin_cases i <;> fin_cases j <;> simp [formB, Matrix.mul_apply, Fin.sum_univ_two, h, mul_comm]

theorem weyl_mem_oTwo : weyl ∈ oTwo := by
  show (weyl : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * formB * weyl = formB
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weyl, formB, Matrix.mul_apply, Fin.sum_univ_two]

/-- `diag(2, 1/2) ∈ SO(2, ℂ)`. -/
def unitTwoHalf : (Fin 2 → ℂ)ˣ :=
  ⟨![2, 2⁻¹], ![2⁻¹, 2], by funext i; fin_cases i <;> norm_num,
    by funext i; fin_cases i <;> norm_num⟩

/-- The Haar measure `δ_1` on the trivial group. -/
instance isHaarMeasure_dirac_unit : (Measure.dirac () : Measure Unit).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  map_mul_left_eq_self g := by
    ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs]
    rfl
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    rw [Measure.dirac_apply_of_mem hx]
    exact one_ne_zero

/-- `π(f) = f(1)` on `V`, the Hecke action of `C_c^∞(1)` for `μ = δ_1`. -/
def heckeTrivial (V : Type*) [AddCommGroup V] [Module ℂ V] :
    HeckeRepresentation (Measure.dirac () : Measure Unit) V where
  act := LinearMap.smulRight ((LinearMap.proj ()).comp (smoothCompactSupport Unit).subtype) 1
  map_conv f h hfh := by
    ext v
    simp [smul_smul]
    exact congrArg (· • v) (mul_comm (f.1 ()) (h.1 ()))

/-- `Ψ(GL(0)) = {0}`: a parameter of rank `0` is the empty sum. -/
theorem param_zero_eq (D : ArthurGLData.{u}) (ψ : D.Param 0) : ψ.1 = 0 := by
  obtain ⟨s, hs⟩ := ψ
  rw [Multiset.sum_eq_zero_iff] at hs
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  exact (Nat.mul_pos (D.rank_pos x.1) x.2.pos).ne' (hs _ (Multiset.mem_map_of_mem _ hx))

/-- `μ ⊠ ν_1 ⊞ μ ⊠ ν_2` (rank-`1` `μ`) is a parameter for `GL(3)`: `N = Σ ℓ_i m_i n_i`. -/
theorem param_three : Nonempty {ψ : toy.Param 3 // ψ.1 = sSq} :=
  ⟨⟨⟨sSq, rfl⟩, rfl⟩⟩

/-- `μ_1 ⊠ ν_1` is not self-dual (`μ_1^∨ = μ_2`). -/
theorem psiA_not_mem_selfDualParams : psiA ∉ toy.selfDualParams 1 := by
  show ¬ sA.map (Prod.map (fun μ : ZMod 3 => -μ) id) = sA
  decide

/-- `μ ⊞ μ^∨` is self-dual. -/
theorem psiPair_mem_selfDualParams : psiPair ∈ toy.selfDualParams 2 := by
  show sPair.map (Prod.map (fun μ : ZMod 3 => -μ) id) = sPair
  decide

/-- `μ ⊞ μ^∨` (`μ` not self-dual, `J ≠ ∅`) is not in `Ψ̃_2`. -/
theorem psiPair_not_mem_squareIntegrableParams : psiPair ∉ toy.squareIntegrableParams 2 := by
  show ¬ (sPair.Nodup ∧ ∀ x ∈ sPair, -x.1 = x.1)
  decide

/-- `2 (μ_0 ⊠ ν_1)` (`ℓ = 2`) is self-dual but not in `Ψ̃_2`. -/
theorem psiTwice_not_mem_squareIntegrableParams :
    psiTwice ∈ toy.selfDualParams 2 ∧ psiTwice ∉ toy.squareIntegrableParams 2 := by
  show sTwice.map (Prod.map (fun μ : ZMod 3 => -μ) id) = sTwice ∧
    ¬ (sTwice.Nodup ∧ ∀ x ∈ sTwice, -x.1 = x.1)
  decide

/-- `μ_0 ⊠ ν_1 ⊞ μ_0 ⊠ ν_2` is in `Ψ̃_2`. -/
theorem psiSq_mem_squareIntegrableParams : psiSq ∈ toy.squareIntegrableParams 3 := by
  show sSq.Nodup ∧ ∀ x ∈ sSq, -x.1 = x.1
  decide

/-- `μ_0 ⊠ ν_1` is primitive. -/
theorem simple_mem_primitiveParams :
    (⟨{((0 : ZMod 3), 1)}, rfl⟩ : toy.Param 1) ∈ toy.primitiveParams 1 := by
  exact ⟨(0 : ZMod 3), rfl, by decide⟩

/-- `μ_1 ⊠ ν_1` is not primitive: `μ_1` is not self-dual. -/
theorem psiA_not_mem_primitiveParams : psiA ∉ toy.primitiveParams 1 := by
  intro h
  simp only [primitiveParams, Set.mem_ofPred_eq] at h
  obtain ⟨μ, hx, hd⟩ := h
  rw [show psiA.1 = {((1 : ZMod 3), 1)} from rfl, Multiset.singleton_inj, Prod.mk.injEq] at hx
  obtain ⟨rfl, -⟩ := hx
  revert hd
  decide

/-- A sum of two components is not primitive. -/
theorem psiSq_not_mem_primitiveParams : psiSq ∉ toy.primitiveParams 3 := by
  intro h
  simp only [primitiveParams, Set.mem_ofPred_eq] at h
  obtain ⟨μ, hx, -⟩ := h
  have := congrArg Multiset.card hx
  simp [psiSq, sSq] at this

/-- `μ_0 ⊠ ν_2` (`n_1 = 2`) is not primitive: a primitive parameter has `r = ℓ_1 = n_1 = 1`. -/
theorem nu2_not_mem_primitiveParams :
    (⟨{((0 : ZMod 3), 2)}, rfl⟩ : toy.Param 2) ∉ toy.primitiveParams 2 := by
  rintro ⟨μ, hx, -⟩
  rw [Multiset.singleton_inj, Prod.mk.injEq] at hx
  exact absurd hx.2 (by decide)

/-- `c_v(μ) = {a}` for the rank-one blocks of `toy`. -/
def satakeOne (a : ℂˣ) (μ : toy.Block) : {s : Multiset ℂˣ // Multiset.card s = toy.rank μ} :=
  ⟨{a}, rfl⟩

theorem sqrt_four : (Real.sqrt 4 : ℂ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- `c_v(μ ⊠ ν_2) = {q^{1/2}, q^{-1/2}}` for `c_v(μ) = {1}`, `q_v = 4`. -/
theorem satakeEigenvalues_two :
    (toy.satakeEigenvalues (satakeOne 1) 4 ((0 : ZMod 3), 2)).map (fun a : ℂˣ => (a : ℂ)) =
      {2⁻¹, 2} := by
  simp [satakeEigenvalues, satakeOne, sqrt_four]

/-- The case `n = 3`: `c_v(1 ⊠ ν_3) = diag(q, 1, q⁻¹)` for `q_v = 4`. -/
theorem satakeEigenvalues_three :
    (toy.satakeEigenvalues (satakeOne 1) 4 ((0 : ZMod 3), 3)).map (fun a : ℂˣ => (a : ℂ)) =
      {4, 1, 4⁻¹} := by
  simp [satakeEigenvalues, satakeOne, sqrt_four, Multiset.range_succ]
  norm_num
  simp only [← Multiset.cons_zero, Multiset.cons_swap]

/-- `ν_1` does not shift: `c_v(μ ⊠ ν_1) = c_v(μ)`. -/
theorem satakeEigenvalues_one (D : ArthurGLData.{u})
    (c : ∀ μ : D.Block, {s : Multiset ℂˣ // Multiset.card s = D.rank μ}) (q : ℕ+)
    (μ : D.Block) : D.satakeEigenvalues c q (μ, 1) = (c μ).1 := by
  simp [satakeEigenvalues]
  exact (Multiset.bind_singleton (c μ).1 id).trans (Multiset.map_id _)

/-- `1 ∈ GL(1, ℂ)` lies in the semisimple class with eigenvalue `1`. -/
theorem one_mem_semisimpleClass : (1 : GL (Fin 1) ℂ) ∈ semisimpleClass 1 {1} := by
  simp only [semisimpleClass, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rw [Units.val_one, Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  · simp [Matrix.charpoly_one]

/-- No element of `GL(1, ℂ)` has no eigenvalue: the class of `0` in `GL(1)` is empty. -/
theorem not_mem_semisimpleClass_zero (g : GL (Fin 1) ℂ) : g ∉ semisimpleClass 1 0 := by
  intro h
  have := congrArg Polynomial.natDegree h.2
  simp at this

/-- The class of a list of eigenvalues is nonempty: it holds the diagonal matrix. -/
theorem semisimpleClass_nonempty_list (l : List ℂˣ) :
    (semisimpleClass l.length (l : Multiset ℂˣ)).Nonempty := by
  classical
  let d : Fin l.length → ℂ := fun i => (l[i.1] : ℂ)
  refine ⟨Units.map (Matrix.diagonalRingHom (Fin l.length) ℂ).toMonoidHom
    (MulEquiv.piUnits.symm fun i => l[i.1]), ?_, ?_⟩
  · show Module.End.IsSemisimple (Matrix.toLin' (Matrix.diagonal d))
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := ∏ a ∈ l.toFinset, (Polynomial.X - Polynomial.C (a : ℂ))) ?_ ?_
    · refine Finset.squarefree_prod_of_pairwise_isCoprime ?_
        fun a _ => (Polynomial.irreducible_X_sub_C _).squarefree
      intro a _ b _ hab
      exact (Polynomial.pairwise_coprime_X_sub_C (s := fun a : ℂˣ => (a : ℂ))
        Units.val_injective hab).isRelPrime
    · have hp : Polynomial.aeval d (∏ a ∈ l.toFinset, (Polynomial.X - Polynomial.C (a : ℂ))) =
          0 := by
        funext i
        have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ => ℂ) i) d
          (∏ a ∈ l.toFinset, (Polynomial.X - Polynomial.C (a : ℂ)))
        simp only [Pi.evalAlgHom_apply] at this
        rw [Pi.zero_apply, ← this, map_prod]
        exact Finset.prod_eq_zero (i := l[i.1]) (List.mem_toFinset.2 (List.getElem_mem _))
          (by simp [d])
      have key := Polynomial.aeval_algHom_apply
        ((Matrix.toLinAlgEquiv' : Matrix (Fin l.length) (Fin l.length) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
          (Matrix.diagonalAlgHom ℂ)) d
        (∏ a ∈ l.toFinset, (Polynomial.X - Polynomial.C (a : ℂ)))
      rw [hp, map_zero] at key
      exact key
  · show (Matrix.diagonal d).charpoly = _
    rw [Matrix.charpoly_diagonal, Multiset.map_coe, Multiset.prod_coe,
      ← Fin.prod_univ_fun_getElem]

/-- The class of `s` in `GL(card s, ℂ)` is nonempty. -/
theorem semisimpleClass_nonempty (s : Multiset ℂˣ) :
    (semisimpleClass (Multiset.card s) s).Nonempty := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  exact semisimpleClass_nonempty_list l

/-- `c_v(ψ)` is never empty for `ψ ∈ Ψ(GL(N))`: `c_v(μ)` has `rank μ` eigenvalues. -/
theorem satakeFamily_nonempty (D : ArthurGLData.{u}) {V : Type*}
    (c : ∀ μ : D.Block, V → {s : Multiset ℂˣ // Multiset.card s = D.rank μ}) (q : V → ℕ+)
    (S : Set V) {N : ℕ} (ψ : D.Param N) (v : {v // v ∉ S}) :
    (D.satakeFamily c q S ψ v).Nonempty := by
  have hcard : Multiset.card (ψ.1.bind (D.satakeEigenvalues (c · v) (q v.1))) = N := by
    rw [Multiset.card_bind]
    refine Eq.trans ?_ ψ.2
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp [satakeEigenvalues, Multiset.card_bind, (c x.1 v).2, mul_comm]
  have h := semisimpleClass_nonempty (ψ.1.bind (D.satakeEigenvalues (c · v) (q v.1)))
  rw [hcard] at h
  exact h

/-- `c_v(2 (μ ⊠ ν_1))` is the class with eigenvalue `c_v(μ)` twice: `ℓ_i` repeats. -/
theorem satakeFamily_twice (a : ℂˣ) :
    toy.satakeFamily (V := Unit) (fun μ _ => satakeOne a μ) (fun _ => 4) ∅ psiTwice
      ⟨(), fun h => h⟩ = semisimpleClass 2 {a, a} := by
  have h1 : toy.satakeEigenvalues (satakeOne a) 4 ((0 : ZMod 3), 1) = {a} :=
    satakeEigenvalues_one toy _ 4 _
  unfold satakeFamily
  congr 1
  show Multiset.bind {((0 : ZMod 3), 1), ((0 : ZMod 3), 1)} _ = _
  simp [Multiset.insert_eq_cons, h1]

/-- For `ψ ∈ Ψ_2`, `c(ψ)` is the class of `c_v(μ) ⊗ c_v(φ_ν)`. -/
theorem satakeFamily_singleton (D : ArthurGLData.{u}) {V : Type*}
    (c : ∀ μ : D.Block, V → {s : Multiset ℂˣ // Multiset.card s = D.rank μ})
    (q : V → ℕ+) (S : Set V) {N : ℕ} (x : D.Block × ℕ+) (h) (v : {v // v ∉ S}) :
    D.satakeFamily c q S (⟨{x}, h⟩ : D.Param N) v =
      semisimpleClass N (D.satakeEigenvalues (c · v) (q v.1) x) := by
  simp [satakeFamily]

/-- `Out_{G̃}(G) = 1` when `ᴸG = ᴸGL(N)`: every `GL(N, ℂ)`-automorphism is inner. -/
theorem lGroupOut_top_subsingleton (N : ℕ) (Γ : Type*) [Group Γ] :
    Subsingleton (LGroupOut (⊤ : Subgroup (GL (Fin N) ℂ × Γ))) := by
  have hle : lGroupAut (⊤ : Subgroup (GL (Fin N) ℂ × Γ)) ≤
      ((⊤ : Subgroup (GL (Fin N) ℂ × Γ)).normalizerMonoidHom.comp
        ((⊤ ⊓ (MonoidHom.inl (GL (Fin N) ℂ) Γ).range).subgroupOf _).subtype).range := by
    intro x hx
    obtain ⟨⟨n, hn⟩, rfl⟩ := MonoidHom.mem_range.1 hx
    exact MonoidHom.mem_range.2 ⟨⟨n, Subgroup.mem_subgroupOf.2 (Subgroup.mem_inf.2
      ⟨Subgroup.mem_top _, Subgroup.mem_subgroupOf.1 hn⟩)⟩, rfl⟩
  unfold LGroupOut
  rw [Subgroup.subgroupOf_eq_top.2 hle, Subgroup.coe_top]
  have htop : Subgroup.normalClosure
      (Set.univ : Set ↥(lGroupAut (⊤ : Subgroup (GL (Fin N) ℂ × Γ)))) = ⊤ :=
    eq_top_iff.2 fun x _ => Subgroup.subset_normalClosure (Set.mem_univ x)
  rw [htop]
  exact QuotientGroup.subsingleton_quotient_top

/-- Conjugation by `g ∈ GL(N, ℂ)` is in `Aut_{G̃}(G)` for `ᴸG = ᴸGL(N)`. -/
theorem conj_mem_lGroupAut (N : ℕ) (Γ : Type*) [Group Γ] (g : GL (Fin N) ℂ) :
    (⊤ : Subgroup (GL (Fin N) ℂ × Γ)).normalizerMonoidHom
      ⟨(g, 1), Subgroup.mem_normalizer_iff.2 fun _ => by simp⟩ ∈ lGroupAut ⊤ :=
  MonoidHom.mem_range.2 ⟨⟨⟨(g, 1), Subgroup.mem_normalizer_iff.2 fun _ => by simp⟩,
    Subgroup.mem_subgroupOf.2 (MonoidHom.mem_range.2 ⟨g, rfl⟩)⟩, rfl⟩

/-- `L = T × 1`, `T` the diagonal torus of `GL(2, ℂ)`. -/
def torusL : Subgroup (GL (Fin 2) ℂ × Unit) := diagHom.range.prod ⊤

theorem torusL_comm {x y : GL (Fin 2) ℂ × Unit} (hx : x ∈ torusL) (hy : y ∈ torusL) :
    x * y = y * x :=
  Prod.ext (diagHom_comm (Subgroup.mem_prod.1 hx).1 (Subgroup.mem_prod.1 hy).1) rfl

theorem weyl_mem_normalizer :
    ((weyl, ()) : GL (Fin 2) ℂ × Unit) ∈
      Subgroup.normalizer (torusL : Set (GL (Fin 2) ℂ × Unit)) := by
  refine Subgroup.mem_normalizer_iff.2 fun h => ?_
  simp only [torusL, Subgroup.mem_prod, Subgroup.mem_top, and_true, Prod.fst_mul, Prod.fst_inv]
  refine ⟨weyl_conj_mem, fun hh => ?_⟩
  have := weyl_conj_mem hh
  rwa [weyl_inv, ← mul_assoc, ← mul_assoc, weyl_mul_self, one_mul, mul_assoc, weyl_mul_self,
    mul_one] at this

/-- The Weyl swap `Int(w)` of `L = T × 1`. -/
def swapAut : MulAut torusL := torusL.normalizerMonoidHom ⟨(weyl, ()), weyl_mem_normalizer⟩

/-- The Weyl swap lies in `Aut_{G̃}(G)` for `L = T × 1`. -/
theorem swapAut_mem : swapAut ∈ lGroupAut torusL :=
  MonoidHom.mem_range.2 ⟨⟨⟨(weyl, ()), weyl_mem_normalizer⟩,
    Subgroup.mem_subgroupOf.2 (MonoidHom.mem_range.2 ⟨weyl, rfl⟩)⟩, rfl⟩

/-- The Weyl swap is not the identity: it sends `diag(2, 1)` to `diag(1, 2)`. -/
theorem swapAut_ne_one : swapAut ≠ 1 := by
  intro h
  have e := congrArg (fun f : MulAut torusL =>
    (((f ⟨(diagHom unitTwoOne, ()), ⟨unitTwoOne, rfl⟩, trivial⟩ : torusL) :
      GL (Fin 2) ℂ × Unit).1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  change ((weyl * diagHom unitTwoOne * weyl⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
    ((diagHom unitTwoOne : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at e
  rw [weyl_inv] at e
  simp [weyl, diagHom_val, unitTwoOne, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] at e

/-- `Out_{G̃}(G) ≠ 1` for `L = T × 1`: `Int(Ĝ)` is trivial (`T` is abelian) and the Weyl swap
survives in the quotient. -/
theorem lGroupOut_torusL_nontrivial : Nontrivial (LGroupOut torusL) := by
  refine ⟨⟨1, (⟨swapAut, swapAut_mem⟩ : lGroupAut torusL), fun h => swapAut_ne_one ?_⟩⟩
  have hN : Subgroup.normalClosure ((torusL.normalizerMonoidHom.comp
      ((torusL ⊓ (MonoidHom.inl (GL (Fin 2) ℂ) Unit).range).subgroupOf _).subtype).range.subgroupOf
        (lGroupAut torusL) : Set ↥(lGroupAut torusL)) = ⊥ := by
    refine eq_bot_iff.2 (Subgroup.normalClosure_le_normal ?_)
    rintro ⟨f, hf⟩ hf'
    obtain ⟨⟨⟨n, hn⟩, hn'⟩, rfl⟩ := Subgroup.mem_subgroupOf.1 hf'
    have hnL := (Subgroup.mem_inf.1 (Subgroup.mem_subgroupOf.1 hn')).1
    refine Subgroup.mem_bot.2 (Subtype.ext (MulEquiv.ext fun x => Subtype.ext ?_))
    show n * x * n⁻¹ = x
    rw [torusL_comm hnL x.2, mul_inv_cancel_right]
  have h1 := (QuotientGroup.eq_one_iff (N := Subgroup.normalClosure _)
    (⟨swapAut, swapAut_mem⟩ : lGroupAut torusL)).1 h.symm
  rw [hN, Subgroup.mem_bot] at h1
  exact congrArg Subtype.val h1

/-- `S_ψ = Ĝ` for the trivial `ψ`. -/
theorem centralizerGroup_one {L W : Type*} [Group L] [Group W] {n : ℕ}
    {Ghat : Subgroup (GL (Fin n) ℂ)} {ρG : W →* MulAut Ghat} :
    centralizerGroup (1 : L × SL(2, ℂ) →* Ghat ⋊[ρG] W) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  show g ∈ (Subgroup.centralizer _).comap _
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
  rintro _ ⟨x, rfl⟩
  simp

/-- `ψ : 1 × SL(2, ℂ) ⊂ GL(2, ℂ) = Ĝ`, `ᴸG = Ĝ × 1`. -/
abbrev psiSL : Unit × SL(2, ℂ) →*
    (⊤ : Subgroup (GL (Fin 2) ℂ)) ⋊[(1 : Unit →* MulAut (⊤ : Subgroup (GL (Fin 2) ℂ)))] Unit :=
  SemidirectProduct.inl.comp (Subgroup.topEquiv.symm.toMonoidHom.comp
    (Matrix.SpecialLinearGroup.toGL.comp (MonoidHom.snd Unit SL(2, ℂ))))

/-- `S_ψ` is the scalars for `ψ` the inclusion `SL(2, ℂ) ⊂ GL(2, ℂ)`. -/
theorem mem_centralizerGroup_psiSL (g : (⊤ : Subgroup (GL (Fin 2) ℂ))) :
    g ∈ centralizerGroup psiSL ↔
      ∃ c : ℂ, ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.scalar (Fin 2) c := by
  show g ∈ (Subgroup.centralizer _).comap _ ↔ _
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
  have key : ∀ s : SL(2, ℂ), psiSL ((), s) * SemidirectProduct.inl g =
      SemidirectProduct.inl g * psiSL ((), s) ↔ (s : Matrix (Fin 2) (Fin 2) ℂ) *
        ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = (g : GL (Fin 2) ℂ) * s := by
    intro s
    simp only [psiSL, MonoidHom.comp_apply, ← map_mul]
    rw [SemidirectProduct.inl_injective.eq_iff, Subtype.ext_iff, Units.ext_iff]
    rfl
  constructor
  · intro h
    have e1 := (key ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩).1 (h _ ⟨((), _), rfl⟩)
    have e2 := (key ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩).1 (h _ ⟨((), _), rfl⟩)
    have a1 := congrFun (congrFun e1 0) 0
    have a2 := congrFun (congrFun e1 0) 1
    have a3 := congrFun (congrFun e2 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
    refine ⟨((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a1, a3] <;> linear_combination a2
  · rintro ⟨c, hc⟩ _ ⟨⟨⟨⟩, s⟩, rfl⟩
    refine (key s).2 ?_
    rw [hc]
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply,
      mul_comm]

/-- `S̄_ψ = 1` when `Ĝ` is abelian and `W` acts trivially: `S_ψ ⊆ Z(Ĝ)^Γ`. -/
theorem componentGroup_subsingleton_of_comm {L W : Type*} [Group L] [Group W] {n : ℕ}
    {Ghat : Subgroup (GL (Fin n) ℂ)} (hc : ∀ a b : Ghat, a * b = b * a)
    (ψ : L × SL(2, ℂ) →* Ghat ⋊[(1 : W →* MulAut Ghat)] W) :
    Subsingleton (ComponentGroup ψ) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientGroup.induction_on
  induction b using QuotientGroup.induction_on
  rename_i a b
  rw [QuotientGroup.eq]
  refine Subgroup.subset_normalClosure (Or.inr ?_)
  refine Subgroup.mem_subgroupOf.2
    (Subgroup.mem_inf.2 ⟨Subgroup.mem_center_iff.2 fun k => hc _ _, ?_⟩)
  exact Subgroup.mem_iInf.2 fun _ => rfl

/-- The trivial `ψ_G : 1 × SL(2, ℂ) → O(2, ℂ) × 1`. -/
abbrev psiO : Unit × SL(2, ℂ) →* oTwo ⋊[(1 : Unit →* MulAut oTwo)] Unit := 1

/-- `S_ψ → ℂˣ`, the determinant on `S_ψ = O(2, ℂ)`. -/
def detO : Endoscopy.parameterCentralizer psiO →* ℂˣ :=
  Matrix.GeneralLinearGroup.det.comp
    (oTwo.subtype.comp (Endoscopy.parameterCentralizer psiO).subtype)

theorem detO_eq (x : Endoscopy.parameterCentralizer psiO) :
    detO x = 1 ∨ detO x = -1 := by
  rcases oTwo_det (x : oTwo).2 with h | h
  · exact Or.inl (Units.ext (by simpa [detO, Matrix.GeneralLinearGroup.val_det_apply] using h))
  · exact Or.inr (Units.ext (by simpa [detO, Matrix.GeneralLinearGroup.val_det_apply] using h))

/-- `S̄_ψ ≠ 1` for `Ĝ = O(2, ℂ)` and trivial `ψ`: `S_ψ° Z(Ĝ) ⊆ SO(2, ℂ)`, so the reflection `w`
(`det w = -1`) is a nontrivial class (`S̄_ψ = O(2)/SO(2) = ℤ/2`). -/
theorem componentGroup_psiO_nontrivial : Nontrivial (ComponentGroup psiO) := by
  have hS : ∀ g : oTwo, g ∈ Endoscopy.parameterCentralizer psiO := fun g => by
    show g ∈ centralizerGroup psiO
    rw [centralizerGroup_one]; trivial
  have hle : Subgroup.normalClosure
      ((Subgroup.connectedComponentOfOne (Endoscopy.parameterCentralizer psiO) :
        Set (Endoscopy.parameterCentralizer psiO)) ∪
        (Endoscopy.invariantCenter (1 : Unit →* MulAut oTwo)).subgroupOf
          (Endoscopy.parameterCentralizer psiO)) ≤ detO.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro x (hx | hx)
    · have hcont : Continuous fun y : Endoscopy.parameterCentralizer psiO =>
          (((y : oTwo) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det :=
        (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)).matrix_det
      have hC : IsClopen {y : Endoscopy.parameterCentralizer psiO |
          (((y : oTwo) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1} := by
        refine ⟨isClosed_singleton.preimage hcont, ?_⟩
        have : {y : Endoscopy.parameterCentralizer psiO |
            (((y : oTwo) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1} =
            (fun y : Endoscopy.parameterCentralizer psiO =>
              (((y : oTwo) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det) ⁻¹' {-1}ᶜ := by
          ext y
          rcases oTwo_det (y : oTwo).2 with h | h <;> simp [h] <;> norm_num
        rw [this]
        exact isClosed_singleton.isOpen_compl.preimage hcont
      have := hC.connectedComponent_subset (x := 1) (by simp) hx
      exact Units.ext (by simpa [detO, Matrix.GeneralLinearGroup.val_det_apply] using this)
    · have hz := (Subgroup.mem_inf.1 (Subgroup.mem_subgroupOf.1 hx)).1
      have e := congrArg (fun k : oTwo => ((k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
        (Subgroup.mem_center_iff.1 hz ⟨diagHom unitTwoHalf, diagHom_mem_oTwo _ (by
          simp [unitTwoHalf])⟩)
      have e01 := congrFun (congrFun e 0) 1
      have e10 := congrFun (congrFun e 1) 0
      simp [diagHom_val, unitTwoHalf, Matrix.mul_apply, Fin.sum_univ_two] at e01 e10
      obtain ⟨-, -, h3⟩ := oTwo_entries ((x : oTwo).2)
      refine Units.ext ?_
      simp only [detO, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, Matrix.det_fin_two]
      have hb : (((x : oTwo) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
        first | linear_combination (2 / 3 : ℂ) * e01 | linear_combination (-2 / 3 : ℂ) * e01
      linear_combination h3 - 2 * (((x : oTwo) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * hb
  refine ⟨⟨1, QuotientGroup.mk
    (⟨⟨weyl, weyl_mem_oTwo⟩, hS _⟩ : Endoscopy.parameterCentralizer psiO),
    fun h => ?_⟩⟩
  have h1 := hle ((QuotientGroup.eq_one_iff _).1 h.symm)
  rw [MonoidHom.mem_ker] at h1
  have h2 := congrArg Units.val h1
  simp [detO, Matrix.GeneralLinearGroup.val_det_apply, weyl, Matrix.det_fin_two] at h2
  norm_num at h2

/-- `s_ψ = -1` for `ψ` the inclusion `SL(2, ℂ) ⊂ GL(2, ℂ)`. -/
theorem canonicalElement_sl2 :
    ((canonicalElement (Matrix.SpecialLinearGroup.toGL.comp (MonoidHom.snd Unit SL(2, ℂ))) :
      GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  show ((-1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = -1
  simp [Matrix.SpecialLinearGroup.coe_neg]

/-- `s_ψ = 1` when `ψ` is trivial on `SL(2, ℂ)`. -/
theorem canonicalElement_fst {LG L : Type*} [Group LG] [Group L] (f : L →* LG) :
    canonicalElement (f.comp (MonoidHom.fst L SL(2, ℂ))) = 1 := by
  simp [canonicalElement]

/-- `ψ̃` factors through `ξ = id` (`G = GL(N)`). -/
theorem factorsThrough_id {N : ℕ} {Γ L : Type*} [Group Γ] [Group L]
    (ψ : L →* GL (Fin N) ℂ × Γ) : FactorsThrough (MonoidHom.id _) ψ :=
  ⟨ψ, 1, fun _ => Prod.ext (by simp) (by simp)⟩

/-- `ψ̃` factors through a `GL(N, ℂ)`-conjugate `Int(h) ∘ ψ̃` (only up to conjugacy). -/
theorem factorsThrough_conj {N : ℕ} {Γ L : Type*} [Group Γ] [Group L]
    (ψ : L →* GL (Fin N) ℂ × Γ) (h : GL (Fin N) ℂ) :
    FactorsThrough ((MulAut.conj ((h, 1) : GL (Fin N) ℂ × Γ)).toMonoidHom.comp ψ) ψ :=
  ⟨MonoidHom.id L, h, fun _ => rfl⟩

/-- The identity of `ᴸGL(1)` does not factor through the trivial `ξ`. -/
theorem not_factorsThrough_one :
    ¬ FactorsThrough (1 : Unit →* GL (Fin 1) ℂ × Unit) (MonoidHom.id (GL (Fin 1) ℂ × Unit)) := by
  rintro ⟨ψG, g, h⟩
  have h1 := h ((-1 : GL (Fin 1) ℂ), ())
  rw [MonoidHom.one_apply, MonoidHom.id_apply, eq_comm, conj_eq_one_iff] at h1
  have h2 := congrArg (fun x : GL (Fin 1) ℂ × Unit => (x.1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h1
  norm_num at h2

/-- `ν_2` is symplectic: its form is alternating. -/
theorem sl2Form_two_transpose : (sl2Form 2)ᵀ = -sl2Form 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Form]

/-- `ν_3` is orthogonal: its form is symmetric. -/
theorem sl2Form_three_transpose : (sl2Form 3)ᵀ = sl2Form 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Form]

/-- Symplectic `⊗` symplectic is orthogonal: `ν_2 ⊗ ν_2` preserves a symmetric form. -/
theorem sl2Form_two_kronecker_symm : (sl2Form 2 ⊗ₖ sl2Form 2)ᵀ = sl2Form 2 ⊗ₖ sl2Form 2 := by
  rw [← Matrix.kroneckerMap_transpose, sl2Form_two_transpose]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply]

/-- `-1 ∉ SO(1)`: the classical group is the connected (`det = 1`) isometry group. -/
theorem neg_one_not_mem_classicalGroup :
    (-1 : GL (Fin 1) ℂ) ∉ classicalGroup (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro h
  have h2 : Matrix.GeneralLinearGroup.det (-1 : GL (Fin 1) ℂ) = 1 := h.2
  have h3 := congrArg Units.val h2
  simp [Matrix.GeneralLinearGroup.val_det_apply] at h3
  norm_num at h3

/-- `[1, 1; 0, 1] ∈ Sp(2) = SL(2)`: the classical group of `ν_2`'s form. -/
theorem unipotent_mem_classicalGroup :
    (⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
      by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩ : GL (Fin 2) ℂ) ∈
      classicalGroup (sl2Form 2) := by
  refine ⟨?_, Units.ext ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2Form, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.GeneralLinearGroup.val_det_apply]
    simp [Matrix.det_fin_two]

/-- The type of `μ ⊠ ν_n`: orthogonal `μ`, `n = 2` symplectic, `n = 3` orthogonal; symplectic
`μ`, `n = 2` orthogonal. -/
theorem componentSign_values :
    toy.componentSign (fun _ => 1) ((0 : ZMod 3), 2) = -1 ∧
      toy.componentSign (fun _ => 1) ((0 : ZMod 3), 3) = 1 ∧
        toy.componentSign (fun _ => -1) ((0 : ZMod 3), 2) = 1 := by
  decide

/-- `ψ = μ ⊠ ν_1 ⊞ μ ⊠ ν_2` (`μ` orthogonal): `ψ_s = μ ⊠ ν_2`, `ψ_o = μ ⊠ ν_1`. -/
theorem symplecticOrthogonalParts_values :
    toy.symplecticOrthogonalParts (fun _ => 1) {((0 : ZMod 3), 1), ((0 : ZMod 3), 2)} =
      ({((0 : ZMod 3), 2)}, {((0 : ZMod 3), 1)}) := by
  decide

/-- For finite-dimensional `π = ρ / R`, `f̃_{G̃}(ψ)` is Mathlib's trace of `π(f) ∘ π(θ)`. -/
theorem twistedCharacter_eq_trace {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [MeasurableSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [AddCommGroup V] [Module ℂ V] {θ : G ≃* G}
    {ρ : Representation ℂ G V} {U : Subgroup G} {χ : U →* ℂˣ} {R : Subrepresentation ρ}
    [FiniteDimensional ℂ (V ⧸ R.toSubmodule)] (E : TwistedExtension θ ρ U χ R)
    (H : HeckeRepresentation μ (V ⧸ R.toSubmodule)) (hH)
    (f : smoothCompactSupport G) (W : Submodule ℂ (V ⧸ R.toSubmodule)) [FiniteDimensional ℂ W]
    (hW : ∀ v, H.act f (extensionOperator E v) ∈ W) :
    twistedCharacter E H hH f W hW =
      LinearMap.trace ℂ (V ⧸ R.toSubmodule) (H.act f ∘ₗ extensionOperator E) :=
  LinearMap.trace_restrict_eq_of_forall_mem W _ hW

/-- The Whittaker normalisation forces `Θ = 1` on the trivial one-dimensional representation: its
twisted character at `f = 1_G`, for the Hecke action integrated against `δ_1`, is `1`, not `-1`. -/
theorem twistedCharacter_trivial
    (E : TwistedExtension (MulEquiv.refl Unit) (Representation.trivial ℂ Unit ℂ) ⊤ 1) :
    twistedCharacter E (heckeTrivial _)
      ⟨fun K _ _ v _ => by
        have h1 : ((): Unit) ∈ (K : Set Unit) := K.one_mem
        simp [heckeTrivial, Subgroup.heckeIndicator, Set.indicator_of_mem h1, Measure.real,
          Measure.dirac_apply_of_mem h1],
       fun g f => by
        have : (⟨fun x => f.1 (g⁻¹ * x), f.2.1.comp_continuous (continuous_const_mul g⁻¹),
            f.2.2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩ : smoothCompactSupport Unit) = f :=
          Subtype.ext rfl
        rw [this]
        exact LinearMap.ext fun v => Submodule.Quotient.induction_on _ v fun _ => rfl⟩
      ((⊤ : Subgroup Unit).heckeIndicator (Set.toFinite _).isCompact (isOpen_discrete _)) ⊤
      (fun _ => Submodule.mem_top) = 1 := by
  rw [twistedCharacter_eq_trace]
  have h1 : E.whittaker 1 ≠ 0 := fun h => E.whittaker_ne_zero (LinearMap.ext fun v => by
    simpa [h] using map_smul E.whittaker v (1 : ℂ))
  have e : E.whittaker (E.Θ 1) = E.Θ 1 * E.whittaker 1 := by
    simpa using map_smul E.whittaker (E.Θ 1) (1 : ℂ)
  have hΘ : E.Θ 1 = 1 :=
    mul_right_cancel₀ h1 ((e.symm.trans (E.whittaker_Θ 1)).trans (one_mul _).symm)
  have hid : (heckeTrivial _).act ((⊤ : Subgroup Unit).heckeIndicator (Set.toFinite _).isCompact
      (isOpen_discrete _)) ∘ₗ extensionOperator E = LinearMap.id := by
    have h2 : ((⊤ : Subgroup Unit).heckeIndicator (Set.toFinite _).isCompact
        (isOpen_discrete _)).1 () = (1 : ℂ) := by simp [Subgroup.heckeIndicator]
    refine Submodule.linearMap_qext _ (LinearMap.ext_ring ?_)
    let q := (⊥ : Subrepresentation (Representation.trivial ℂ Unit ℂ)).toSubmodule.mkQ
    change ((⊤ : Subgroup Unit).heckeIndicator (Set.toFinite _).isCompact
        (isOpen_discrete _)).1 () • q (E.Θ 1) = q 1
    rw [hΘ, h2, one_smul]
  rw [hid, LinearMap.trace_id, (Submodule.quotEquivOfEqBot
    (⊥ : Subrepresentation (Representation.trivial ℂ Unit ℂ)).toSubmodule rfl).finrank_eq,
    Module.finrank_self, Nat.cast_one]

section Extension

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {θ : G ≃* G}
  {ρ : Representation ℂ G V} {U : Subgroup G} {χ : U →* ℂˣ} {R : Subrepresentation ρ}

/-- `π(θ) π(g) = π(θ g) π(θ)` and `π(θ)² = 1` for the extension of `π = ρ / R`. -/
theorem extensionOperator_mul (E : TwistedExtension θ ρ U χ R) :
    (∀ g, extensionOperator E * subrepQuotient R g = subrepQuotient R (θ g) * extensionOperator E) ∧
      extensionOperator E * extensionOperator E = 1 := by
  constructor
  · intro g
    ext v
    exact congrArg (Submodule.Quotient.mk (p := R.toSubmodule)) (E.map_rep g v)
  · ext v
    exact congrArg (Submodule.Quotient.mk (p := R.toSubmodule)) (E.sq v)

/-- The extension to `G̃⁺ = G ⋊ ⟨θ⟩`: a representation of `G ⋊ ℤˣ`, where `-1` acts on `G` by `θ`,
that is `π = ρ / R` on `G` and `π(θ)` at `θ`. -/
theorem exists_representation_semidirectProduct (φ : ℤˣ →* MulAut G) (hφ : φ (-1) = θ)
    (E : TwistedExtension θ ρ U χ R) :
    ∃ π : Representation ℂ (G ⋊[φ] ℤˣ) (V ⧸ R.toSubmodule),
      (∀ g, π (SemidirectProduct.inl g) = subrepQuotient R g) ∧
        π (SemidirectProduct.inr (-1)) = extensionOperator E := by
  obtain ⟨h1, h2⟩ := extensionOperator_mul E
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨{
    toFun := fun x => subrepQuotient R x.left * if x.right = 1 then 1 else extensionOperator E
    map_one' := by simp
    map_mul' := fun x y => ?_ }, fun g => by simp, by simp [hn]⟩
  rcases Int.units_eq_one_or x.right with hx | hx <;>
    rcases Int.units_eq_one_or y.right with hy | hy
  · simp [hx, hy]
  · simp [hx, hy, hn, mul_assoc]
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hx, hy, hφ, hn, mul_one,
      if_false, if_true, map_mul, mul_assoc, h1]
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hx, hy, hφ, hn, neg_mul_neg,
      mul_one, if_false, if_true, map_mul, mul_assoc]
    rw [← mul_assoc (extensionOperator E), h1, mul_assoc, h2, mul_one]

/-- The extension of `π = ρ / R` is canonical: if `R` contains every proper subrepresentation of `ρ`
and the Whittaker functionals of `ρ` are the multiples of one of them, then `π(θ)` is unique. -/
theorem extensionOperator_unique (hR : ∀ W : Subrepresentation ρ, W ≠ ⊤ → W ≤ R)
    (hU : ∀ l l' : Module.Dual ℂ V, l ≠ 0 → (∀ (u : U) v, l (ρ u v) = (χ u : ℂ) * l v) →
      (∀ (u : U) v, l' (ρ u v) = (χ u : ℂ) * l' v) → ∃ c : ℂ, l' = c • l)
    (E E' : TwistedExtension θ ρ U χ R) : extensionOperator E = extensionOperator E' := by
  obtain ⟨c, hc⟩ := hU E'.whittaker E.whittaker E'.whittaker_ne_zero E'.whittaker_map
    E.whittaker_map
  have hl : ∀ v, E.whittaker (E'.Θ v) = E.whittaker v := fun v => by
    rw [hc, LinearMap.smul_apply, LinearMap.smul_apply, E'.whittaker_Θ]
  let W : Subrepresentation ρ :=
    { toSubmodule := LinearMap.range (E.Θ.toLinearMap ∘ₗ E'.Θ.toLinearMap - LinearMap.id)
      apply_mem_toSubmodule := by
        rintro g _ ⟨v, rfl⟩
        refine ⟨ρ g v, ?_⟩
        have h : E.Θ (ρ (θ g) (E'.Θ v)) = ρ g (E.Θ (E'.Θ v)) := by
          have h3 := E.map_rep g (E.Θ (E'.Θ v))
          rw [E.sq] at h3
          rw [← h3, E.sq]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.id_apply, map_sub, E'.map_rep, h] }
  have hW : W ≠ ⊤ := by
    intro h
    refine E.whittaker_ne_zero (LinearMap.ext fun v => ?_)
    have hv : v ∈ W := h ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V))
    obtain ⟨w, rfl⟩ := hv
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
      map_sub, E.whittaker_Θ, hl, sub_self, LinearMap.zero_apply]
  ext v
  refine (Submodule.Quotient.eq _).2 ?_
  have h := E.map_mem _ (hR W hW ⟨v, rfl⟩)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
    map_sub, E.sq] at h
  rw [← neg_sub]
  exact R.toSubmodule.neg_mem h

/-- The trivial representation has no Whittaker functional for `χ ≠ 1`, hence no extension that is
normalised on itself (`R = 0`). -/
theorem isEmpty_twistedExtension_one (hχ : χ ≠ 1) :
    IsEmpty (TwistedExtension θ (1 : Representation ℂ G ℂ) U χ) := by
  refine ⟨fun E => hχ (MonoidHom.ext fun u => Units.ext ?_)⟩
  have h1 : E.whittaker 1 ≠ 0 := fun h => E.whittaker_ne_zero (LinearMap.ext_ring h)
  exact mul_right_cancel₀ h1 ((E.whittaker_map u 1).symm.trans (one_mul _).symm)

/-- If `π = ρ / R` is the trivial representation on a line and `π(θ) = 1`, then `f̃_{G̃}(ψ)` is the
integral of `f`: its value at the indicator function of `K` is the volume of `K`. -/
theorem twistedCharacter_heckeIndicator [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    (h1 : Module.finrank ℂ (V ⧸ R.toSubmodule) = 1) (hR : ∀ g, subrepQuotient R g = 1)
    (E : TwistedExtension θ ρ U χ R) (hE : extensionOperator E = 1)
    (H : HeckeRepresentation μ (V ⧸ R.toSubmodule)) (hH) (K : Subgroup G)
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    haveI := Module.finite_of_finrank_eq_succ h1
    twistedCharacter E H hH (K.heckeIndicator hc ho) ⊤ (fun _ => Submodule.mem_top) = μ.real K := by
  have := Module.finite_of_finrank_eq_succ h1
  rw [twistedCharacter_eq_trace, hE]
  have h : H.act (K.heckeIndicator hc ho) ∘ₗ (1 : Module.End ℂ (V ⧸ R.toSubmodule)) =
      (μ.real K : ℂ) • LinearMap.id := LinearMap.ext fun v => hH.1 K hc ho v fun k _ => by
    rw [hR, Module.End.one_apply]
  rw [h, map_smul, LinearMap.trace_id, h1, Nat.cast_one, smul_eq_mul, mul_one]

end Extension

section TrivialQuotient

open IsNonarchimedeanLocalField.GLTwo ComplementaryLemmas.GLTwo
open scoped Topology

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- `π_ψ` for `ψ = 1 ⊠ ν_2` over a `p`-adic field `F` is the trivial representation of `GL(2, F)`,
the unique irreducible quotient `ρ / R` of the space `ρ` of smooth `f` with
`f((a₁ x; 0 a₂) g) = |a₁ / a₂| f(g)`. It has a canonical extension to `GL(2, F) ⋊ ⟨θ⟩`,
`θ(g) = g / det g`, in which `θ` acts trivially. -/
theorem exists_twistedExtension_trivialQuotient {μ₁ μ₂ : Fˣ →* ℂˣ} (hμ : IsModulusPair μ₁ μ₂)
    {R : Subrepresentation (principalSeriesRep F μ₁ μ₂)} (hR : IsGreatest {W | W ≠ ⊤} R)
    {ψ : AddChar F ℂ} (hψ : ∀ᶠ x in 𝓝 0, ψ x = 1) (hψ1 : ψ ≠ 1) {θ : GL (Fin 2) F ≃* GL (Fin 2) F}
    (hθ : ∀ g, (θ g : Matrix (Fin 2) (Fin 2) F) =
      (g : Matrix (Fin 2) (Fin 2) F).det⁻¹ • (g : Matrix (Fin 2) (Fin 2) F))
    {χ : (upperRightHom (R := F)).toMonoidHom.range →* ℂˣ}
    (hχ : ∀ u, (χ u : ℂ) = ψ (((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1)) :
    Module.finrank ℂ (principalSeries F μ₁ μ₂ ⧸ R.toSubmodule) = 1 ∧
      (∀ g, subrepQuotient R g = 1) ∧
      Nonempty (TwistedExtension θ (principalSeriesRep F μ₁ μ₂) _ χ R) ∧
      ∀ E : TwistedExtension θ (principalSeriesRep F μ₁ μ₂) _ χ R, extensionOperator E = 1 := by
  obtain ⟨J, hJ0, hJ, hJm⟩ := exists_trivialQuotient hμ
  obtain ⟨c, hc⟩ := exists_ball_subset hψ
  obtain ⟨l, hl0, hl⟩ := exists_whittakerFunctional_iff hμ hc hψ1
  have hRJ : R.toSubmodule = LinearMap.ker J := by
    refine le_antisymm (hJm R fun h => hR.1 (Subrepresentation.toSubmodule_injective h)) ?_
    let K : Subrepresentation (principalSeriesRep F μ₁ μ₂) :=
      { toSubmodule := LinearMap.ker J
        apply_mem_toSubmodule := fun g v hv => by
          rw [LinearMap.mem_ker, hJ]
          exact hv }
    exact hR.2 (show K ≠ ⊤ from fun h =>
      hJ0 (LinearMap.ker_eq_top.1 (congrArg Subrepresentation.toSubmodule h)))
  have hθ' : ∀ g, θ g = borelMk F (det g)⁻¹ (det g)⁻¹ 0 * g := fun g => by
    refine Units.ext ((hθ g).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [borelMk, Matrix.mul_apply, Fin.sum_univ_two]
  have hρ : ∀ g f, principalSeriesRep F μ₁ μ₂ (θ g) f = principalSeriesRep F μ₁ μ₂ g f :=
    fun g f => by
      refine Subtype.ext (funext fun x => ?_)
      change (f : GL (Fin 2) F → ℂ) (x * _) = (f : GL (Fin 2) F → ℂ) (x * g)
      have hz : borelMk F (det g)⁻¹ (det g)⁻¹ 0 * x = x * borelMk F (det g)⁻¹ (det g)⁻¹ 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [borelMk, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      rw [hθ', ← mul_assoc, ← hz, mul_assoc, apply_borel_mul f.2, hμ]
      simp
  have hu : ∀ u : (upperRightHom (R := F)).toMonoidHom.range, (u : GL (Fin 2) F) =
      mirabolicMk F 1 (((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) := by
    rintro ⟨_, a, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mirabolicMk]
  have hfix : ∀ u : (upperRightHom (R := F)).toMonoidHom.range, θ u = u := by
    rintro ⟨_, a, rfl⟩
    refine Units.ext ((hθ _).trans ?_)
    simp [Matrix.det_fin_two]
  have hwhit : ∀ l' : Module.Dual ℂ (principalSeries F μ₁ μ₂),
      (∀ (u : (upperRightHom (R := F)).toMonoidHom.range) v,
        l' (principalSeriesRep F μ₁ μ₂ u v) = (χ u : ℂ) * l' v) ↔ ∃ z : ℂ, l' = z • l := by
    intro l'
    rw [← hl l']
    constructor
    · intro h x f
      have hx := hu ⟨upperRightHom x, Multiplicative.ofAdd x, rfl⟩
      have h1 := h ⟨upperRightHom x, Multiplicative.ofAdd x, rfl⟩ f
      have h2 : ((upperRightHom x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = x := by simp
      rw [hχ, hx] at h1
      rwa [h2] at h1
    · intro h u f
      rw [hχ, hu u, h, ← hu u]
  let E : TwistedExtension θ (principalSeriesRep F μ₁ μ₂) _ χ R :=
    { map_whittakerSubgroup := by
        ext g
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact (hfix ⟨u, hu⟩).symm ▸ hu
        · exact fun hg => ⟨g, hg, hfix ⟨g, hg⟩⟩
      whittakerCharacter_θ := fun u hu => congrArg χ (Subtype.ext (hfix u))
      Θ := LinearEquiv.refl ℂ _
      map_rep := fun g f => (hρ g f).symm
      sq := fun _ => rfl
      map_mem := fun _ h => h
      whittaker := l
      whittaker_ne_zero := hl0
      whittaker_map := (hwhit l).2 ⟨1, (one_smul ℂ l).symm⟩
      whittaker_Θ := fun _ => rfl }
  have hE : extensionOperator E = 1 := by
    ext f
    rfl
  refine ⟨?_, fun g => ?_, ⟨E⟩, fun E' => ?_⟩
  · rw [((Submodule.quotEquivOfEq _ _ hRJ).trans
      (J.quotKerEquivOfSurjective (LinearMap.surjective hJ0))).finrank_eq, Module.finrank_self]
  · ext f
    refine (Submodule.Quotient.eq _).2 ?_
    rw [hRJ, LinearMap.mem_ker, map_sub, hJ, sub_self]
  · refine (extensionOperator_unique (fun W hW => hR.2 hW) (fun l₁ l₂ h0 h1 h2 => ?_) E' E).trans hE
    obtain ⟨z₁, rfl⟩ := (hwhit l₁).1 h1
    obtain ⟨z₂, rfl⟩ := (hwhit l₂).1 h2
    refine ⟨z₂ / z₁, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ fun h => h0 (by rw [h, zero_smul])]

/-- Arthur's `θ'` on `GL(2)`, which fixes the standard splitting, is `g ↦ g / det g`. -/
theorem standardOuterAutomorphism'_two {F : Type*} [Field F] (g : GL (Fin 2) F) :
    (standardOuterAutomorphism' 2 F g : Matrix (Fin 2) (Fin 2) F) =
      (g : Matrix (Fin 2) (Fin 2) F).det⁻¹ • (g : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [standardOuterAutomorphism', Matrix.inv_def, Matrix.adjugate_fin_two]

end TrivialQuotient

end

end ArthurGLData.Sanity
