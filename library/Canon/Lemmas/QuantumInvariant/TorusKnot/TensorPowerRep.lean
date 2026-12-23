/-
The tensor powers of a matrix module of a quantum group as matrix modules.
-/
import Canon.Lemmas.QuantumInvariant.LongKnotAction
import Canon.Lemmas.QuantumInvariant.WeightProj
import Canon.Lemmas.QuantumGroup.Hopf

/-!
# The tensor powers of a module as matrix modules

Let `ρ` be a matrix module of the quantum group of a Cartan datum.  Its `m`-th tensor power, on
the functions `(Fin m → ι) → K`, is a matrix module `tensorPowRep C s ρ m` on which `E_i`, `F_i`
and `K_γ` act by `slotE`, `slotF` and `powOp`.  The tensor power is the one for the coproduct
opposite to `Uq.comul`.

## Main definitions

* `QuantumInvariant.tensorPowRep C s ρ m`: the algebra map.
* `QuantumInvariant.snocVec x y`: the tensor product of a vector of the `m`-th tensor power and a
  vector of the module.

## Main results

* `QuantumInvariant.tensorPowRep_E`, `tensorPowRep_F`, `tensorPowRep_K`: the three generators.
* `QuantumInvariant.iSup_weightVectors_tensorPowRep`: the tensor power of a module that is the
  sum of its weight spaces is one.
* `QuantumInvariant.powOp_mulVec_of_isWeightVector`: if `G` multiplies the vectors of weight `ν`
  of the module by `y ν`, with `y` multiplicative, its tensor power multiplies the vectors of
  weight `ν` of the tensor power by `y ν`.
* `QuantumInvariant.IsIntertwiner.commute_tensorPowRep`: an intertwiner commutes with the whole
  quantum group.
-/

open scoped Kronecker TensorProduct

namespace QuantumInvariant

open IsLinkValue SiteMatrix QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The matrices on the first `m` factors, as matrices on `m + 1` factors, form an algebra
map. -/
def extendAlgHom (m : ℕ) :
    Matrix (Fin m → ι) (Fin m → ι) K →ₐ[K] Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K :=
  AlgHom.ofLinearMap
    { toFun := extend
      map_add' := fun X Y => by
        ext b a
        simp only [Matrix.add_apply, extend_apply]
        split_ifs <;> simp
      map_smul' := extend_smul }
    extend_one extend_mul

/-- `extendAlgHom` is `extend`. -/
theorem extendAlgHom_apply (m : ℕ) (X : Matrix (Fin m → ι) (Fin m → ι) K) :
    extendAlgHom m X = extend X :=
  rfl

variable {C s} in
/-- The images of two algebra maps on the last factor and on the first factors commute. -/
theorem commute_singleLast_extend {m : ℕ}
    (f : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (g : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin m → ι) (Fin m → ι) K)
    (a b : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    Commute (((singleHom (Fin.last m)).comp f) a) (((extendAlgHom m).comp g) b) :=
  (commute_extend_single_last _ _).symm

/-- The `m`-th tensor power of a matrix module for the opposite coproduct, as a matrix module: the
trivial module for `m = 0`; for `m + 1` the first leg of `Uq.comul` acts on the last factor and the
second leg on the first `m` factors.  So `E_i` acts on two factors by `E_i ⊗ 1 + K_i ⊗ E_i` and
`F_i` by `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, as in `slotE` and `slotF`. -/
noncomputable def tensorPowRep : (m : ℕ) →
    Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin m → ι) (Fin m → ι) K
  | 0 => (Algebra.ofId K _).comp (Uq.counit K (s ^ C.index) (RootDatum.rootLattice C))
  | m + 1 =>
    (Algebra.TensorProduct.lift ((singleHom (Fin.last m)).comp ρ)
        ((extendAlgHom m).comp (tensorPowRep m))
        (commute_singleLast_extend ρ (tensorPowRep m))).comp
      (Uq.comul K (s ^ C.index) (RootDatum.rootLattice C))

/-- `K_γ` acts on the tensor power by the tensor power of its matrix. -/
theorem tensorPowRep_K (m : ℕ) (γ : I →₀ ℤ) :
    tensorPowRep C s ρ m (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) =
      powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ)) := by
  induction m with
  | zero =>
    rw [powOp_fin_zero, tensorPowRep, AlgHom.comp_apply, Uq.counit_K, map_one]
  | succ m ih =>
    rw [tensorPowRep, AlgHom.comp_apply, Uq.comul_K, Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, AlgHom.comp_apply, singleHom_apply, extendAlgHom_apply, ih,
      powOp_eq_extend_mul_single]
    exact (commute_extend_single_last _ _).symm

/-- `E_i` acts on the tensor power by `slotE`. -/
theorem tensorPowRep_E (m : ℕ) (i : I) :
    tensorPowRep C s ρ m (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) =
      slotE C s ρ i m := by
  induction m with
  | zero => rw [tensorPowRep, AlgHom.comp_apply, Uq.counit_E, map_zero]; rfl
  | succ m ih =>
    rw [tensorPowRep, AlgHom.comp_apply, Uq.comul_E, map_add, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul, slotE_succ]
    simp only [AlgHom.comp_apply, singleHom_apply, extendAlgHom_apply, map_one, one_mul, ih,
      tensorPowRep_K]
    refine (add_comm _ _).trans (congrArg₂ _ ?_ ?_) <;> first | rfl | exact (commute_extend_single_last _ _).symm

/-- `F_i` acts on the tensor power by `slotF`. -/
theorem tensorPowRep_F (m : ℕ) (i : I) :
    tensorPowRep C s ρ m (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) =
      slotF C s ρ i m := by
  induction m with
  | zero => rw [tensorPowRep, AlgHom.comp_apply, Uq.counit_F, map_zero]; rfl
  | succ m ih =>
    rw [tensorPowRep, AlgHom.comp_apply, Uq.comul_F, map_add, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul, slotF_succ]
    simp only [AlgHom.comp_apply, singleHom_apply, extendAlgHom_apply, map_one, mul_one, ih]
    refine (add_comm _ _).trans (congrArg₂ _ ?_ ?_) <;> first | rfl | exact (commute_extend_single_last _ _).symm

variable {C s ρ}

/-- An operator that commutes with `slotE`, `slotF` and the `powOp (ρ K_γ)` commutes with the
whole quantum group in the tensor power. -/
theorem IsIntertwiner.commute_tensorPowRep {m : ℕ} {Z : Matrix (Fin m → ι) (Fin m → ι) K}
    (hZ : IsIntertwiner C s ρ m Z) (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    Commute Z (tensorPowRep C s ρ m u) := by
  refine Uq.induction_on (P := fun u => Commute Z (tensorPowRep C s ρ m u)) u ?_ ?_ ?_ ?_ ?_ ?_
  · intro r
    rw [AlgHom.commutes]
    exact (Algebra.commute_algebraMap_left r Z).symm
  · intro i
    rw [tensorPowRep_E]
    exact hZ.1 i
  · intro i
    rw [tensorPowRep_F]
    exact hZ.2.1 i
  · intro γ
    rw [tensorPowRep_K]
    exact hZ.2.2 γ
  · intro a b ha hb
    rw [map_add]
    exact ha.add_right hb
  · intro a b ha hb
    rw [map_mul]
    exact ha.mul_right hb

/-! ### Weight vectors -/

/-- The tensor product of a vector of the `m`-th tensor power and a vector of the module. -/
def snocVec (m : ℕ) (x : (Fin m → ι) → K) (y : ι → K) : (Fin (m + 1) → ι) → K :=
  fun f => x (Fin.init f) * y (f (Fin.last m))

omit [DecidableEq ι] in
/-- The tensor power of a matrix acts on `x ⊗ y` factor by factor. -/
theorem powOp_mulVec_snocVec (G : Matrix ι ι K) (m : ℕ) (x : (Fin m → ι) → K) (y : ι → K) :
    (powOp G : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K).mulVec (snocVec m x y) =
      snocVec m ((powOp G).mulVec x) (G.mulVec y) := by
  funext f
  simp only [Matrix.mulVec, dotProduct, snocVec, powOp, Matrix.of_apply]
  rw [sum_snoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]
  change _ = (∏ j, G (f j.castSucc) (c j)) * x c * (G (f (Fin.last m)) z * y z)
  ring

/-- The weights add up in a tensor product. -/
theorem isWeightVector_snocVec {m : ℕ} {μ ν : I → ℤ} {x : (Fin m → ι) → K} {y : ι → K}
    (hx : IsWeightVector C s (tensorPowRep C s ρ m) μ x) (hy : IsWeightVector C s ρ ν y) :
    IsWeightVector C s (tensorPowRep C s ρ (m + 1)) (μ + ν) (snocVec m x y) := by
  intro i
  have h := hx i
  rw [tensorPowRep_K] at h ⊢
  rw [powOp_mulVec_snocVec, h, hy i]
  funext f
  simp only [snocVec, Pi.smul_apply, smul_eq_mul, Pi.add_apply, mul_add, zpow_add, Units.val_mul]
  ring

/-- The subspace of the vectors of weight `ν` that `powOp G` multiplies by `y ν`. -/
def eigenWeightVectors (G : Matrix ι ι K) (y : (I → ℤ) → K) (m : ℕ) (ν : I → ℤ) :
    Submodule K ((Fin m → ι) → K) where
  carrier := {x | IsWeightVector C s (tensorPowRep C s ρ m) ν x ∧ (powOp G).mulVec x = y ν • x}
  zero_mem' := ⟨(weightVectors C s (tensorPowRep C s ρ m) ν).zero_mem, by simp⟩
  add_mem' := fun {a b} ha hb =>
    ⟨(weightVectors C s (tensorPowRep C s ρ m) ν).add_mem ha.1 hb.1, by
      rw [Matrix.mulVec_add, ha.2, hb.2, smul_add]⟩
  smul_mem' := fun r x hx =>
    ⟨(weightVectors C s (tensorPowRep C s ρ m) ν).smul_mem r hx.1, by
      rw [Matrix.mulVec_smul, hx.2, smul_comm]⟩

/-- The vectors of the tensor power are sums of weight vectors that are eigenvectors of
`powOp G`, when `G` multiplies the vectors of weight `ν` of the module by `y ν` and `y` is
multiplicative. -/
theorem iSup_eigenWeightVectors (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {G : Matrix ι ι K}
    {y : (I → ℤ) → K} (hy0 : y 0 = 1) (hy : ∀ a b, y (a + b) = y a * y b)
    (hG : ∀ ν, ∀ x ∈ weightVectors C s ρ ν, G.mulVec x = y ν • x) (m : ℕ) :
    ⨆ ν, eigenWeightVectors (C := C) (s := s) (ρ := ρ) G y m ν = ⊤ := by
  induction m with
  | zero =>
    rw [eq_top_iff]
    intro x _
    refine Submodule.mem_iSup_of_mem 0 ⟨fun i => ?_, ?_⟩
    · rw [tensorPowRep_K, powOp_fin_zero, Matrix.one_mulVec]
      simp
    · rw [powOp_fin_zero, Matrix.one_mulVec, hy0, one_smul]
  | succ m ih =>
    rw [eq_top_iff]
    intro x _
    -- the vector is a sum of `x_z ⊗ e_z`
    have hx : x = ∑ z : ι, snocVec m (fun c => x (Fin.snoc c z)) (Pi.single z 1) := by
      funext f
      rw [Finset.sum_apply, Finset.sum_eq_single (f (Fin.last m))]
      · simp [snocVec, Fin.snoc_init_self]
      · intro z _ hz
        simp [snocVec, hz.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hx]
    refine Submodule.sum_mem _ fun z _ => ?_
    have ha : (fun c : Fin m → ι => x (Fin.snoc c z)) ∈
        ⨆ ν, eigenWeightVectors (C := C) (s := s) (ρ := ρ) G y m ν := by
      rw [ih]; exact Submodule.mem_top
    have hb : (Pi.single z 1 : ι → K) ∈ ⨆ μ, weightVectors C s ρ μ := by
      rw [hW]; exact Submodule.mem_top
    revert ha hb
    generalize (fun c : Fin m → ι => x (Fin.snoc c z)) = a
    generalize (Pi.single z 1 : ι → K) = b
    intro ha hb
    induction ha using Submodule.iSup_induction' with
    | mem μ a ha =>
      induction hb using Submodule.iSup_induction' with
      | mem ν b hb =>
        refine Submodule.mem_iSup_of_mem (μ + ν) ⟨isWeightVector_snocVec ha.1 hb, ?_⟩
        rw [powOp_mulVec_snocVec, ha.2, hG ν b hb]
        funext f
        simp only [snocVec, Pi.smul_apply, smul_eq_mul, hy]
        ring
      | zero =>
        have h0 : snocVec m a (0 : ι → K) = 0 := by funext f; simp [snocVec]
        rw [h0]
        exact Submodule.zero_mem _
      | add b b' _ _ h h' =>
        have h0 : snocVec m a (b + b') = snocVec m a b + snocVec m a b' := by
          funext f; simp [snocVec, mul_add]
        rw [h0]
        exact Submodule.add_mem _ h h'
    | zero =>
      have h0 : snocVec m (0 : (Fin m → ι) → K) b = 0 := by funext f; simp [snocVec]
      rw [h0]
      exact Submodule.zero_mem _
    | add a a' _ _ h h' =>
      have h0 : snocVec m (a + a') b = snocVec m a b + snocVec m a' b := by
        funext f; simp [snocVec, add_mul]
      rw [h0]
      exact Submodule.add_mem _ h h'

/-- The tensor power of a module that is the sum of its weight spaces is one. -/
theorem iSup_weightVectors_tensorPowRep (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (m : ℕ) :
    ⨆ μ, weightVectors C s (tensorPowRep C s ρ m) μ = ⊤ := by
  rw [eq_top_iff, ← iSup_eigenWeightVectors hW (G := 1) (y := fun _ => 1) rfl
    (fun _ _ => (one_mul 1).symm) (fun _ x _ => by rw [Matrix.one_mulVec, one_smul]) m]
  exact iSup_mono fun ν x hx => hx.1

/-- If `G` multiplies the vectors of weight `ν` of the module by `y ν` and `y` is multiplicative,
then the tensor power of `G` multiplies the vectors of weight `ν` of the tensor power by
`y ν`. -/
theorem powOp_mulVec_of_isWeightVector (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {G : Matrix ι ι K} {y : (I → ℤ) → K} (hy0 : y 0 = 1)
    (hy : ∀ a b, y (a + b) = y a * y b)
    (hG : ∀ ν, ∀ x ∈ weightVectors C s ρ ν, G.mulVec x = y ν • x) {m : ℕ} {ν : I → ℤ}
    {x : (Fin m → ι) → K} (hx : IsWeightVector C s (tensorPowRep C s ρ m) ν x) :
    (powOp G).mulVec x = y ν • x := by
  set A := eigenWeightVectors (C := C) (s := s) (ρ := ρ) G y m with hA
  have hle : ∀ μ, A μ ≤ weightVectors C s (tensorPowRep C s ρ m) μ := fun μ z hz => hz.1
  have htop : ⨆ μ, A μ = ⊤ := iSup_eigenWeightVectors hW hy0 hy hG m
  have hind := iSupIndep_weightVectors (C := C) (s := s) (ρ := tensorPowRep C s ρ m) hq ν
  have hrest : (⨆ (μ : I → ℤ) (_ : μ ≠ ν), A μ) ⊓ weightVectors C s (tensorPowRep C s ρ m) ν
      = ⊥ := by
    rw [eq_bot_iff, ← hind.symm.eq_bot]
    exact inf_le_inf_right _ (iSup₂_mono fun μ _ => hle μ)
  have hmem : x ∈ (A ν ⊔ ⨆ (μ : I → ℤ) (_ : μ ≠ ν), A μ) ⊓
      weightVectors C s (tensorPowRep C s ρ m) ν := by
    refine Submodule.mem_inf.2 ⟨?_, hx⟩
    rw [← iSup_split_single A ν, htop]
    exact Submodule.mem_top
  rw [sup_inf_assoc_of_le _ (hle ν), hrest, sup_bot_eq] at hmem
  exact hmem.2

end QuantumInvariant
