/-
The functor of Gautam and Toledano Laredo carries shifts to rotations.
-/
import Canon.Lemmas.QuantumGroup.GTL.LoopModule
import Canon.Lemmas.StatementNotions.MeromorphicTensor.Braiding
import Canon.Lemmas.QuantumGroup.GTL.Tensor.GammaPsi

/-!
# The functor and the shift

When the currents of a representation are those of another one with `u` replaced by `u - a`, its
loop currents are those of the other one multiplied by the powers of `exp (2πia)`.  Hence a module
shifted by `a` goes to the image of the module rotated by `exp (2πia)`.

## Main results

* `StatementNotions.MeromorphicTensor.loopHom_shift`
* `StatementNotions.MeromorphicTensor.isGTLAction_shift_smul`
-/

noncomputable section

open Filter Topology Finset
open scoped Real Matrix.Norms.Operator

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian

universe u v w

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A]

/-- Translates of non-congruent sets are non-congruent. -/
theorem isNonCongruent_image_add {P : Finset ℂ} (hP : Complex.IsNonCongruent (P : Set ℂ)) (a : ℂ) :
    Complex.IsNonCongruent ((P.image (· + a) : Finset ℂ) : Set ℂ) := by
  intro x hx y hy n hn
  obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
  obtain ⟨y, hy', rfl⟩ := mem_image.1 hy
  rw [hP x hx' y hy' n (by linear_combination hn)]

section Algebra

variable {ρ ρ' : Yangian C ħ →ₐ[ℂ] A} {P : I → Finset ℂ} {K : ℕ} {a : ℂ}
  (h : IsPoleBound ρ P K) (hxi : ∀ i, xiSeq ρ' i = shiftedSeq (xiSeq ρ i) a)
  (hx : ∀ ε i, xSeq ρ' ε i = shiftedSeq (xSeq ρ ε i) a)

include h hx in
omit [FiniteDimensional ℂ A] in
/-- The poles of the shifted representation are the poles moved by the shift. -/
theorem isPoleBound_shift : IsPoleBound ρ' (fun i => (P i).image (· + a)) K := fun ε i => by
  rw [hx]
  exact (h ε i).shiftedSeq a

include hxi in
omit [FiniteDimensional ℂ A] in
/-- The Cartan subalgebra of the shifted representation lies in that of the representation. -/
theorem cartan_shift_le : GTL.cartan ρ' ≤ GTL.cartan ρ := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨i, r⟩, rfl⟩
  simp only [hxi, shiftedSeq, SetLike.mem_coe]
  have hmem : ∀ n, xiSeq ρ i n ∈ GTL.cartan ρ := fun n => Algebra.subset_adjoin ⟨(i, n), rfl⟩
  rw [show xiSeq ρ i = fun n => (GTL.cartan ρ).val (⟨_, hmem n⟩ : GTL.cartan ρ) from rfl]
  exact (map_evalSeq (GTL.cartan ρ).val.toLinearMap
    (fun n => (⟨_, hmem n⟩ : GTL.cartan ρ)) _) ▸ SetLike.coe_mem _

variable (hinc : GTL.cartan ρ' ≤ GTL.cartan ρ)

include h hxi in
omit [FiniteDimensional ℂ A] in
/-- `ξ_i(u)` of the shifted representation. -/
theorem inclusion_xiCartan_shift (i : I) {u : ℂ} (hu : u - a ∉ P i) :
    Subalgebra.inclusion hinc (xiCartan ρ' (fun i => (P i).image (· + a)) K i u) =
      xiCartan ρ P K i (u - a) := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_inclusion, coe_xiCartan, coe_xiCartan, xiVal_eq_xiJet, xiVal_eq_xiJet, hxi,
    ← xiJet_shiftedSeq (h.xiSeq_adapted i) a hu, sub_add_cancel]

include hxi in
omit [FiniteDimensional ℂ A] in
/-- The residue does not change. -/
theorem inclusion_xiResidue_shift (i : I) :
    Subalgebra.inclusion hinc (xiResidue ρ' i) = xiResidue ρ i := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_inclusion, xiResidue, xiResidue, Subalgebra.coe_smul, Subalgebra.coe_smul]
  congr 1
  change xiSeq ρ' i 0 = xiSeq ρ i 0
  simp [hxi, shiftedSeq, ← evalSeq_X_pow (xiSeq ρ i) 0]

include h hxi hx

/-- The regularised products of the shifted representation. -/
theorem inclusion_gCartan_shift {η : ℂ} (hη : η = 1 ∨ η = -1) (i : I) {u : ℂ}
    (hu : u ∈ regSet η ((P i).image (· + a))) :
    Subalgebra.inclusion hinc (gCartan ρ' (fun i => (P i).image (· + a)) K η i u) =
      gCartan ρ P K η i (u - a) := by
  rw [gCartan, ← ((isPoleBound_shift h hx).isRegular_xiCartan i).regProd_map _ hη hu,
    inclusion_xiResidue_shift hxi hinc, regProd_congr hu fun z hz =>
      inclusion_xiCartan_shift h hxi hinc i fun hp =>
        hz (mem_image.2 ⟨_, hp, sub_add_cancel z a⟩),
    regProd_comp_sub_const]
  rfl

/-- The monodromy of the shifted representation. -/
theorem inclusion_sCartan_shift (i : I) {u : ℂ} (hu : u ∈ perSet ((P i).image (· + a))) :
    Subalgebra.inclusion hinc (sCartan ρ' (fun i => (P i).image (· + a)) K i u) =
      sCartan ρ P K i (u - a) := by
  rw [sCartan, ← ((isPoleBound_shift h hx).isRegular_xiCartan i).monodromy_map _ hu,
    monodromy_congr hu fun z hz => inclusion_xiCartan_shift h hxi hinc i fun hp =>
      hz (mem_image.2 ⟨_, hp, sub_add_cancel z a⟩)]
  simp only [monodromy, window_comp_sub_const]
  rfl

variable (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ))

include hP

/-- **The loop currents of the shifted representation.** -/
theorem loopX_shift (c : Bool → I → ℂ) (ε : Bool) (i : I) (k : ℤ) :
    loopX ρ' (fun i => (P i).image (· + a)) K c ε i k =
      cycExp (k * a) • loopX ρ P K c ε i k := by
  have hle := cartan_shift_le hxi
  have hP' : Complex.IsNonCongruent (((P i).image (· + a) : Finset ℂ) : Set ℂ) :=
    isNonCongruent_image_add (hP i) a
  rw [loopX, loopX, smul_comm, applyFun, applyFun, sum_image fun x _ y _ e => add_right_cancel e]
  congr 1
  rw [smul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [smul_sum]
  refine sum_congr rfl fun l _ => ?_
  have hη := sgn_eq_one_or ε
  have hreg := mem_regSet_of_mem hP' hη (mem_image_of_mem (· + a) hp)
  have hcur := h.analyticAt_current (hP i) ε (k : ℂ) hp
  have hj : jet (fun u => (current ρ' (fun i => (P i).image (· + a)) K ε i k u : A)) (p + a) l =
      cycExp (k * a) • jet (fun u => (current ρ P K ε i k u : A)) p l := by
    rw [← jet_smul (analyticAt_incl hcur), ← jet_congr (f := fun u => cycExp (k * a) •
        (current ρ P K ε i k (u - a) : A)) ?_]
    · refine (jet_comp_add_const (f := fun u => cycExp (k * a) •
        (current ρ P K ε i k (u - a) : A)) ?_ l).symm.trans ?_
      · exact ((analyticAt_incl hcur).comp_of_eq (f := fun u => u - a) (by fun_prop)
          (add_sub_cancel_right p a)).fun_const_smul
      · simp
    · filter_upwards [(isOpen_regSet hη _).mem_nhds hreg] with u hu
      refine Eq.symm ?_
      rw [show (current ρ' (fun i => (P i).image (· + a)) K ε i k u : A) =
        ((Subalgebra.inclusion hle (current ρ' (fun i => (P i).image (· + a)) K ε i k u) :
          GTL.cartan ρ) : A) from (Subalgebra.coe_inclusion hle _).symm, current, map_smul,
        inclusion_gCartan_shift h hxi hx hle hη i hu, current, Subalgebra.coe_smul,
        Subalgebra.coe_smul, smul_smul, ← cycExp_add]
      congr 2
      ring
  rw [hj, smul_mul_assoc, xPart, xPart, hx]
  congr 2
  exact part_shiftedSeq (h ε i) a p l

/-- **The loop Cartan elements of the shifted representation.** -/
theorem loopPsi_shift (b : Bool) (i : I) (n : ℕ) :
    (loopPsi ρ' (fun i => (P i).image (· + a)) K b i n : A) =
      cycExp (sgn b * n * a) • (loopPsi ρ P K b i n : A) := by
  have hle := cartan_shift_le hxi
  have hP' := isNonCongruent_image_add (hP i) a
  obtain ⟨T₁, h₁⟩ := h.hasSum_loopPsi (hP i)
  obtain ⟨T₂, h₂⟩ := (isPoleBound_shift h hx).hasSum_loopPsi hP'
  obtain ⟨T₃, h₃⟩ := exists_forall_mem_perSet ((P i).image (· + a))
  refine sub_eq_zero.1 (coeff_eq_zero_of_hasSum (c := fun n : ℕ =>
    (loopPsi ρ' (fun i => (P i).image (· + a)) K b i n : A) -
      cycExp (sgn b * n * a) • (loopPsi ρ P K b i n : A)) ?_ n)
  filter_upwards [eventually_exists_cycExp_eq (max (max T₁ T₂) T₃ + |a.im|)]
    with w ⟨u, huw, hu⟩
  have := abs_nonneg a.im
  have := neg_abs_le a.im
  have := le_abs_self a.im
  have := le_max_left T₁ T₂
  have := le_max_right T₁ T₂
  have := le_max_left (max T₁ T₂) T₃
  have := le_max_right (max T₁ T₂) T₃
  set η : ℂ := -sgn b
  set v : ℂ := η * u
  have hv : T₃ < |v.im| := by
    cases b <;> simp [v, η, sgn] <;> exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have e₁ : ((sCartan ρ' (fun i => (P i).image (· + a)) K i v : GTL.cartan ρ') : A) =
      (sCartan ρ P K i (v - a) : A) := by
    rw [← inclusion_sCartan_shift h hxi hx hle i (h₃ v hv), Subalgebra.coe_inclusion]
  have s₂ : HasSum (fun n => w ^ n • (loopPsi ρ' (fun i => (P i).image (· + a)) K b i n : A))
      (sCartan ρ' (fun i => (P i).image (· + a)) K i v : A) := by
    cases b
    · have := (incl ρ').hasSum ((h₂ v).2 (by simp [v, η, sgn]; linarith))
      simpa [v, η, sgn, huw] using this
    · have := (incl ρ').hasSum ((h₂ v).1 (by simp [v, η, sgn]; linarith))
      simpa [v, η, sgn, huw, cycExp_neg] using this
  have s₁ : HasSum (fun n : ℕ => w ^ n • cycExp (sgn b * n * a) • (loopPsi ρ P K b i n : A))
      (sCartan ρ P K i (v - a) : A) := by
    cases b
    · have := (incl ρ).hasSum ((h₁ (v - a)).2 (by simp [v, η, sgn]; linarith))
      refine this.congr_fun fun n => ?_
      simp only [incl_apply, Subalgebra.coe_smul, smul_smul, v, η, sgn, Bool.false_eq_true,
        if_false, neg_neg, one_mul]
      rw [← huw, ← cycExp_natCast_mul, ← cycExp_natCast_mul, ← cycExp_add]
      ring_nf
    · have := (incl ρ).hasSum ((h₁ (v - a)).1 (by simp [v, η, sgn]; linarith))
      refine this.congr_fun fun n => ?_
      simp only [incl_apply, Subalgebra.coe_smul, smul_smul, v, η, sgn, if_true, neg_mul, one_mul]
      rw [← huw, ← cycExp_neg, ← cycExp_natCast_mul, ← cycExp_natCast_mul, ← cycExp_add]
      ring_nf
  have := s₂.sub s₁
  rw [e₁, sub_self] at this
  exact this.congr_fun fun n => smul_sub _ _ _

variable [CompleteSpace A] {q : ℂˣ} {c : Bool → I → ℂ}
  (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
  (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)

/-- **The loop generators of the shifted representation are those of the representation,
rotated.** -/
theorem loopHom_shift (s : ℤˣ) (i : I) (k : ℤ) (n : ℕ) :
    loopHom (isPoleBound_shift h hx) (fun i => isNonCongruent_image_add (hP i) a) hq hħ hc
        (QuantumAffine.x C q s i k) =
      cycExp (k * a) • loopHom h hP hq hħ hc (QuantumAffine.x C q s i k) ∧
    loopHom (isPoleBound_shift h hx) (fun i => isNonCongruent_image_add (hP i) a) hq hħ hc
        (QuantumAffine.phi C q s i ((s : ℤ) * n)) =
      cycExp ((((s : ℤ) * n : ℤ) : ℂ) * a) •
        loopHom h hP hq hħ hc (QuantumAffine.phi C q s i ((s : ℤ) * n)) := by
  refine ⟨?_, ?_⟩
  · rw [loopHom_x, loopHom_x, loopX_shift h hxi hx hP]
  · rw [loopHom_phi, loopHom_phi, loopPsi_shift h hxi hx hP, sgn_signBool]
    push_cast
    rfl

end Algebra

section Modules

variable [Fintype I] {q : ℂˣ} {c : Bool → I → ℂ} {a : ℂ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]
  {V' : Type v} [AddCommGroup V'] [Module ℂ V'] [Module (Yangian C ħ) V']
  [IsScalarTower ℂ (Yangian C ħ) V']
  {GV : Type w} [AddCommGroup GV] [Module ℂ GV] [Module (QuantumAffine C q) GV]
  [IsScalarTower ℂ (QuantumAffine C q) GV]
  {GV' : Type w} [AddCommGroup GV'] [Module ℂ GV'] [Module (QuantumAffine C q) GV']
  [IsScalarTower ℂ (QuantumAffine C q) GV']

/-- **`Γ(V(a)) = Γ(V)(exp (2πia))`**: if `V'` is `V` shifted by `a`, then on the image of `V'` the
generators of degree `n` are those on the image of `V` times `exp (2πina)`. -/
theorem isGTLAction_shift_smul (k : V ≃ₗ[ℂ] V')
    (hxi : ∀ i r v, xi C ħ i r • k v = k (shiftedOp (xiOp C ħ V i) a r v))
    (hx : ∀ ε i r v, x C ħ ε i r • k v = k (shiftedOp (xOp C ħ V ε i) a r v))
    {gV : V ≃ₗ[ℂ] GV} {gV' : V' ≃ₗ[ℂ] GV'} (hg : IsGTLAction (q := q) C ħ c gV)
    (hg' : IsGTLAction (q := q) C ħ c gV') (s : ℤˣ) (i : I) (v : V) :
    (∀ n : ℤ, QuantumAffine.x C q s i n • gV' (k v) =
        cycExp (n * a) • gV' (k (gV.symm (QuantumAffine.x C q s i n • gV v)))) ∧
      ∀ n : ℕ, QuantumAffine.phi C q s i ((s : ℤ) * n) • gV' (k v) =
        cycExp ((((s : ℤ) * n : ℤ) : ℂ) * a) •
          gV' (k (gV.symm (QuantumAffine.phi C q s i ((s : ℤ) * n) • gV v))) := by
  have := hg.nonCongruent.1
  have := Module.Finite.equiv k
  have hħ0 : ħ ≠ 0 := ne_zero_of_irrational hg.irrational
  obtain ⟨P, K, hb, hPV⟩ := exists_isPoleBound_xiPoles (C := C) hħ0 V
  have hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ) := fun i =>
    isNonCongruent_mono (isNonCongruent_xiPoles hħ0 hg.nonCongruent i) (hPV i)
  set b := Module.finBasis ℂ V
  set T := (LinearMap.toMatrixAlgEquiv b).toAlgHom
  set ρ : Yangian C ħ →ₐ[ℂ] _ := T.comp (Algebra.lsmul ℂ ℂ V)
  set ρ' : Yangian C ħ →ₐ[ℂ] _ :=
    T.comp ((k.symm.conjAlgEquiv ℂ).toAlgHom.comp (Algebra.lsmul ℂ ℂ V'))
  have hρxi : ∀ i, xiSeq ρ' i = shiftedSeq (xiSeq ρ i) a := fun i => funext fun r => by
    rw [show shiftedSeq (xiSeq ρ i) a r = T (shiftedSeq (xiOp C ħ V i) a r) from
      (map_shiftedSeq T _ a r).symm, ← shiftedOp_eq]
    refine congrArg T (LinearMap.ext fun w => ?_)
    simp [LinearEquiv.conjAlgEquiv_apply, hxi]
  have hρx : ∀ ε i, xSeq ρ' ε i = shiftedSeq (xSeq ρ ε i) a := fun ε i => funext fun r => by
    rw [show shiftedSeq (xSeq ρ ε i) a r = T (shiftedSeq (xOp C ħ V ε i) a r) from
      (map_shiftedSeq T _ a r).symm, ← shiftedOp_eq]
    refine congrArg T (LinearMap.ext fun w => ?_)
    simp [LinearEquiv.conjAlgEquiv_apply, hx]
  have hρ : IsPoleBound ρ P K := hb.comp T
  set f := (Matrix.toLinAlgEquiv b).toAlgHom
  have hπ : ∀ y, f (ρ y) = Algebra.lsmul ℂ ℂ V y := fun y => by simp [f, ρ, T]
  have hπ' : ∀ y, ((k.conjAlgEquiv ℂ).toAlgHom.comp f) (ρ' y) = Algebra.lsmul ℂ ℂ V' y :=
    fun y => LinearMap.ext fun w => by simp [f, ρ', T, LinearEquiv.conjAlgEquiv_apply]
  have e₁ := eq_loopHom_of_isGTLAction hρ hP hg.q_eq hg.irrational hg.const hπ hg
  have e₂ := eq_loopHom_of_isGTLAction (isPoleBound_shift hρ hρx) (fun i => isNonCongruent_image_add (hP i) a)
    hg.q_eq hg.irrational hg.const hπ' hg'
  refine ⟨fun n => ?_, fun n => ?_⟩
  · refine gV'.symm.injective ?_
    rw [e₂, (loopHom_shift hρ hρxi hρx hP hg.q_eq hg.irrational hg.const s i n 0).1, e₁]
    simp [LinearEquiv.conjAlgEquiv_apply]
  · refine gV'.symm.injective ?_
    rw [e₂, (loopHom_shift hρ hρxi hρx hP hg.q_eq hg.irrational hg.const s i 0 n).2, e₁]
    simp [LinearEquiv.conjAlgEquiv_apply]

end Modules

end StatementNotions.MeromorphicTensor
