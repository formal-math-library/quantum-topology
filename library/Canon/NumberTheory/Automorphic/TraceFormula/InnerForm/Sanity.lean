import Canon.Lemmas.ComplementaryLemmas.TraceFormula.DiscreteSeriesPacket
import Canon.Lemmas.ComplementaryLemmas.TraceFormula.JordanType
import Canon.NumberTheory.Automorphic.TraceFormula.InnerForm
import Mathlib.NumberTheory.Ostrowski

noncomputable section

open MeasureTheory Polynomial TraceFormula

namespace InnerFormSanity

open ComplementaryLemmas ComplementaryLemmas.TraceFormula Filter MatrixGroups Topology

/-- Every `ℝ`-algebra automorphism of `ℂ` is the identity or complex conjugation. -/
theorem real_algEquiv_complex (τ : ℂ ≃ₐ[ℝ] ℂ) : τ = AlgEquiv.refl ∨ τ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj τ.toAlgHom with h | h
  · left; ext z; exact DFunLike.congr_fun h z
  · right; ext z; exact DFunLike.congr_fun h z

theorem conjAe_ne_refl : Complex.conjAe ≠ (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) := fun h => by
  have := congrArg (fun τ : ℂ ≃ₐ[ℝ] ℂ => τ Complex.I) h
  simp [Complex.ext_iff] at this; norm_num at this

/-- `⌊n a⌋ mod n` depends only on `a mod ℤ`. -/
theorem floor_mod_wd (n : ℕ) (a b : ℚ) (h : -a + b ∈ AddSubgroup.zmultiples (1 : ℚ)) :
    ((⌊(n : ℚ) * a⌋ : ℤ) : ZMod n) = ((⌊(n : ℚ) * b⌋ : ℤ) : ZMod n) := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have e : (n : ℚ) * b = n * a + ((n * k : ℤ) : ℚ) := by
    rw [zsmul_one] at hk; rw [show b = a + k by linarith]; push_cast; ring
  rw [e, Int.floor_add_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero]

theorem trailingCoeff_X_add_C (c : ℝ) : (X + C c).trailingCoeff = if c = 0 then 1 else c := by
  split_ifs with hc
  · rw [hc, C_0, add_zero, ← pow_one X, trailingCoeff, natTrailingDegree_X_pow, coeff_X_pow_self]
  · rw [trailingCoeff_eq_coeff_zero (by simpa using hc)]; simp

theorem sub_C_comp (a : ℝ) : (X - C a).comp (X + 1) = X + C (1 - a) := by
  simp only [sub_comp, X_comp, C_comp, C_sub, C_1]; ring

theorem padic_two_isNonarchimedean : IsNonarchimedean (Rat.AbsoluteValue.padic 2) := fun a b => by
  simp only [Rat.AbsoluteValue.padic_eq_padicNorm]
  exact_mod_cast padicNorm.nonarchimedean

theorem real_not_isNonarchimedean : ¬ IsNonarchimedean Rat.AbsoluteValue.real := fun h => by
  have := h 1 1; norm_num [Rat.AbsoluteValue.real_eq_abs] at this

theorem top_map_not_le_bot :
    ¬ ∃ g : Multiplicative (ZMod 2), (⊤ : Subgroup _).map (MulAut.conj g).toMonoidHom ≤ ⊥ := by
  rintro ⟨g, hg⟩
  have := hg (Subgroup.mem_map_of_mem _ (Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 2))))
  rw [Subgroup.mem_bot] at this
  simp [MulAut.conj_apply] at this

/-- `J = [[0,1],[-1,0]] ∈ GL₂(ℂ)`. -/
def quatJ : GL (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

open scoped Classical in
/-- The cocycle `1 ↦ 1`, `conj ↦ J` of `Gal(ℂ/ℝ)` in `GL₂(ℂ)`. -/
def quatCocycle (τ : ℂ ≃ₐ[ℝ] ℂ) : GL (Fin 2) ℂ := if τ = AlgEquiv.refl then 1 else quatJ

/-- The partition `(2,1)` of `3`. -/
def p21 : Nat.Partition 3 := ⟨2 ::ₘ 1 ::ₘ 0, fun hi => by simp at hi; omega, rfl⟩

/-- The partition `(1,1)` of `2`. -/
def p11 : Nat.Partition 2 := ⟨1 ::ₘ 1 ::ₘ 0, fun hi => by simp at hi; omega, rfl⟩

/-- The diagonal action of `(ℝ^×)³` on `ℝ³`. -/
def diagRep : Representation ℝ (Fin 3 → ℝ)ˣ (Fin 3 → ℝ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) ℝ ≃ₐ[ℝ] _).toAlgHom.toRingHom.toMonoidHom.comp
    ((Matrix.diagonalRingHom (Fin 3) ℝ).toMonoidHom.comp (Units.coeHom _))

/-- `γ4 = (1, 4, 1/4)`. -/
def γ4 : (Fin 3 → ℝ)ˣ :=
  ⟨![1, 4, 1 / 4], ![1, 1 / 4, 4], by ext i; fin_cases i <;> norm_num,
    by ext i; fin_cases i <;> norm_num⟩

instance : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤

instance : MeasurableSingletonClass (Equiv.Perm (Fin 3)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The 3-cycle `(0 1)(1 2)` of `S₃`. -/
def cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The Weyl discriminant of a diagonal matrix: the product of the `1 − γ_i ≠ 0`. -/
theorem weylDiscriminant_diagRep (γ : (Fin 3 → ℝ)ˣ) : diagRep.weylDiscriminant γ =
    ∏ i, if 1 - (γ : Fin 3 → ℝ) i = 0 then 1 else 1 - (γ : Fin 3 → ℝ) i := by
  have hρ : diagRep γ = Matrix.toLin' (Matrix.diagonal (γ : Fin 3 → ℝ)) := rfl
  rw [Representation.weylDiscriminant, hρ, Matrix.charpoly_toLin', Matrix.charpoly_diagonal,
    Fin.prod_univ_three, mul_comp, mul_comp, sub_C_comp, sub_C_comp, sub_C_comp, trailingCoeff_mul,
    trailingCoeff_mul, trailingCoeff_X_add_C, trailingCoeff_X_add_C, trailingCoeff_X_add_C,
    Fin.prod_univ_three]

/-- `D^G(γ4) = (1 − 4)(1 − 1/4) = −9/4`. -/
theorem weylDiscriminant_γ4 : diagRep.weylDiscriminant γ4 = -9 / 4 := by
  rw [weylDiscriminant_diagRep, Fin.prod_univ_three]
  have e0 : (γ4 : Fin 3 → ℝ) 0 = 1 := rfl
  have e1 : (γ4 : Fin 3 → ℝ) 1 = 4 := rfl
  have e2 : (γ4 : Fin 3 → ℝ) 2 = 1 / 4 := rfl
  rw [e0, e1, e2]
  norm_num

/-- The adjoint action on the Lie algebra of `SL(2, ℝ)` of its diagonal torus `ℝ^×`, with the roots
`a²` and `a⁻²`. -/
def adTorus : Representation ℝ ℝˣ (Fin 3 → ℝ) :=
  diagRep.comp (MulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun i => zpowGroupHom (![2, 0, -2] i)))

/-- `D^M(γ) = 1` for `Ad` trivial on a line. -/
theorem weylDiscriminant_trivial {Γ : Type*} [Monoid Γ] (γ : Γ) :
    (Representation.trivial ℝ Γ ℝ).weylDiscriminant γ = 1 := by
  have h1 : (Representation.trivial ℝ Γ ℝ) γ = 1 := rfl
  rw [Representation.weylDiscriminant, h1, LinearMap.charpoly_one, pow_comp, sub_comp, X_comp,
    one_comp, add_sub_cancel_right, trailingCoeff, natTrailingDegree_X_pow, coeff_X_pow_self]

/-- `|D^G_M(a)|^{1/2} = |a − a⁻¹|` on the diagonal torus `M` of `SL(2, ℝ)`. -/
theorem sqrt_weylDiscriminant_adTorus {a : ℝˣ} (ha : (a : ℝ) ^ 2 ≠ 1) :
    √|adTorus.weylDiscriminant a / (Representation.trivial ℝ ℝˣ ℝ).weylDiscriminant a| =
      |(a : ℝ) - (a : ℝ)⁻¹| := by
  have h0 : (a : ℝ) ≠ 0 := a.ne_zero
  have h1 : adTorus.weylDiscriminant a = -((a : ℝ) - (a : ℝ)⁻¹) ^ 2 := by
    let γ : (Fin 3 → ℝ)ˣ := MulEquiv.piUnits.symm.toMonoidHom.comp
      (MonoidHom.pi fun i => zpowGroupHom (![2, 0, -2] i)) a
    have e0 : (γ : Fin 3 → ℝ) 0 = (a : ℝ) ^ 2 :=
      (Units.val_zpow_eq_zpow_val a 2).trans (zpow_ofNat _ 2)
    have e1 : (γ : Fin 3 → ℝ) 1 = 1 := (Units.val_zpow_eq_zpow_val a 0).trans (zpow_zero _)
    have e2 : (γ : Fin 3 → ℝ) 2 = ((a : ℝ) ^ 2)⁻¹ := by
      change ((a ^ (-2 : ℤ) : ℝˣ) : ℝ) = _
      rw [Units.val_zpow_eq_zpow_val, zpow_neg, zpow_ofNat]
    refine (weylDiscriminant_diagRep γ).trans ?_
    rw [Fin.prod_univ_three, e0, e1, e2, if_neg (sub_ne_zero.2 ha.symm), if_pos (sub_self 1),
      if_neg (sub_ne_zero.2 fun h => ha (inv_eq_one.1 h.symm))]
    field_simp
    ring
  rw [h1, weylDiscriminant_trivial, div_one, abs_neg, abs_pow, Real.sqrt_sq (abs_nonneg _)]

/-- A group is compact modulo itself. -/
theorem isEllipticIn_top {M : Type*} [Group M] [TopologicalSpace M] :
    (⊤ : Subgroup M).IsEllipticIn ⊤ ⊤ := by
  refine ⟨le_rfl, le_rfl, ?_⟩
  rw [Subgroup.subgroupOf_self]
  have : Subsingleton ((⊤ : Subgroup M) ⧸ (⊤ : Subgroup (⊤ : Subgroup M))) :=
    QuotientGroup.subsingleton_quotient_top
  infer_instance

/-- `diag(i, −i)` lies in the quaternion form `{[[a,b],[-b̄,ā]]}`. -/
theorem diagI_mem_twistedForm :
    !![Complex.I, 0; 0, -Complex.I] ∈ Matrix.twistedForm quatCocycle := by
  show ∀ τ, _ = _
  intro τ
  rcases real_algEquiv_complex τ with rfl | rfl
  · simp [quatCocycle]
  · rw [quatCocycle, if_neg conjAe_ne_refl]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [quatJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Matrix.map_apply]

/-- The scalar `i` is not a quaternion (the centre of `ℍ` is `ℝ`). -/
theorem scalarI_not_mem_twistedForm :
    !![Complex.I, 0; 0, Complex.I] ∉ Matrix.twistedForm quatCocycle := by
  intro h
  have h' := congrFun (congrFun ((show ∀ τ, _ = _ from h) Complex.conjAe) 0) 0
  rw [quatCocycle, if_neg conjAe_ne_refl] at h'
  simp [quatJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Matrix.map_apply,
    Complex.ext_iff] at h'
  norm_num at h'

/-- For the trivial cocycle the form is `M₂(ℝ)`: the scalar `i` is not in it. -/
theorem scalarI_not_mem_trivialForm :
    !![Complex.I, 0; 0, Complex.I] ∉
      Matrix.twistedForm (fun _ : ℂ ≃ₐ[ℝ] ℂ => (1 : GL (Fin 2) ℂ)) := by
  intro h
  have h' := congrFun (congrFun ((show ∀ τ, _ = _ from h) Complex.conjAe) 0) 0
  simp [Complex.ext_iff] at h'; norm_num at h'

/-- `inv(A_v) = 3/4` gives `inv_v = 3 ∈ ℤ/4ℤ`. -/
theorem innerFormInvariant_threeQuarters (x : BrauerGroup.{0, 0} ℚ) :
    BrauerGroup.innerFormInvariant 4 ℚ ℚ (fun _ => ((3 / 4 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples 1)) x
      = 3 := by
  show ((⌊(4 : ℚ) * (3 / 4)⌋ : ℤ) : ZMod 4) = 3
  rw [show (4 : ℚ) * (3 / 4) = ((3 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; rfl

/-- The representative `-1/4` of `3/4` gives the same `3 ∈ ℤ/4ℤ`. -/
theorem innerFormInvariant_negQuarter (x : BrauerGroup.{0, 0} ℚ) :
    BrauerGroup.innerFormInvariant 4 ℚ ℚ (fun _ => ((-1 / 4 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples 1)) x
      = 3 := by
  show ((⌊(4 : ℚ) * (-1 / 4)⌋ : ℤ) : ZMod 4) = 3
  rw [show (4 : ℚ) * (-1 / 4) = ((-1 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; rfl

/-- The quaternion invariant `1/2` gives `inv_v = 1 ∈ ℤ/2ℤ`. -/
theorem innerFormInvariant_half (x : BrauerGroup.{0, 0} ℚ) :
    BrauerGroup.innerFormInvariant 2 ℚ ℚ (fun _ => ((1 / 2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples 1)) x
      = 1 := by
  show ((⌊(2 : ℚ) * (1 / 2)⌋ : ℤ) : ZMod 2) = 1
  rw [show (2 : ℚ) * (1 / 2) = ((1 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; rfl

/-- Split class (`F_v ≅ ℂ`, `inv ≡ 0`): `inv_v = 0` for every `n`, `F`, `F_v`, `x`. -/
theorem innerFormInvariant_zero (n : ℕ) (F Fv : Type) [Field F] [Field Fv] [Algebra F Fv]
    (x : BrauerGroup.{0, 0} F) : BrauerGroup.innerFormInvariant n F Fv (fun _ => 0) x = 0 := by
  show ((⌊(n : ℚ) * 0⌋ : ℤ) : ZMod n) = 0
  rw [mul_zero, Int.floor_zero, Int.cast_zero]

/-- Agreement with `Quotient.lift` of `q ↦ ⌊n q⌋ mod n` on `inv(A ⊗ F_v)`. -/
theorem innerFormInvariant_eq_lift (n : ℕ) (F Fv : Type) [Field F] [Field Fv] [Algebra F Fv]
    (inv : BrauerGroup.{0, 0} Fv → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) (x : BrauerGroup.{0, 0} F) :
    BrauerGroup.innerFormInvariant n F Fv inv x =
      Quotient.lift (s := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℚ)))
        (fun q : ℚ => ((⌊(n : ℚ) * q⌋ : ℤ) : ZMod n))
        (fun a b h => floor_mod_wd n a b (QuotientAddGroup.leftRel_apply.mp h))
        (inv (BrauerGroup.baseChange F Fv x)) := rfl

/-- `(2,1) ⊢ 3` goes to `(2,2,1,1) ⊢ 6` for `d = 2`. -/
theorem scale_two_one :
    (p21.scale 2 rfl : Nat.Partition 6).parts = 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0 := by decide

/-- `(1,1) ⊢ 2` goes to `(1,1,1,1)`, not to `(2,2)`: the identity of `GL(2, D)` goes to that of
`GL(4)`. -/
theorem scale_one_one :
    (p11.scale 2 rfl : Nat.Partition 4).parts = 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0 := by decide

/-- Split case `d_σ = 1`: `u* = u`, the parts of every `λ ⊢ m` are unchanged. -/
theorem scale_one {m : ℕ} (p : Nat.Partition m) : (p.scale 1 (one_mul m)).parts = p.parts :=
  one_nsmul _

/-- The components of the dual partition, the numbers of parts `≥ j` of `λ`, are multiplied by `d`:
this is how the page describes the map. -/
theorem card_filter_scale {m N : ℕ} (d : ℕ) (h : d * m = N) (p : Nat.Partition m) (j : ℕ) :
    ((p.scale d h).parts.filter (j ≤ ·)).card = d * (p.parts.filter (j ≤ ·)).card := by
  rw [Nat.Partition.scale, Multiset.filter_nsmul, Multiset.card_nsmul]

/-- Real example: let a homomorphism `φ` go from a ring `D` to the `d × d` matrices over a field
`K`, as for a division algebra split by `K`. The unipotent Jordan matrix over `D` with the blocks of
`λ` goes to a conjugate of the one over `K` with the blocks of `λ'` exactly if `λ'` is the transfer
of `λ`. -/
theorem scale_iff_conj {D K κ ι η : Type} [Ring D] [Field K] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] (φ : D →+* Matrix κ κ K) {m n : ℕ}
    (h : Fintype.card κ * m = n) (p : Nat.Partition m) (q : Nat.Partition n) {b : ι → ℕ}
    {c : η → ℕ} (hb : (Finset.univ : Finset ι).val.map b = p.parts)
    (hc : (Finset.univ : Finset η).val.map c = q.parts) :
    (∃ (P : Matrix ((Σ i, Fin (b i)) × κ) (Σ i, Fin (c i)) K)
        (Q : Matrix (Σ i, Fin (c i)) ((Σ i, Fin (b i)) × κ) K), P * Q = 1 ∧ Q * P = 1 ∧
          Matrix.comp _ _ _ _ K ((jordanMatrix D b).map φ) * P = P * jordanMatrix K c) ↔
      q = p.scale (Fintype.card κ) h :=
  (exists_conj_comp_map_iff φ p q hb hc).trans
    (Nat.Partition.ext_iff (y := p.scale (Fintype.card κ) h)).symm

/-- The partitions `(2,1)` of `3` and `(1,1)` of `2`, for two factors of `k[σ]`. -/
def twoFactors : ∀ i : Fin 2, Nat.Partition (![3, 2] i)
  | 0 => p21
  | 1 => p11

/-- Two factors of `k[σ]`, with the blocks `(2,1)` and `(1,1)` and the degrees `d = 2` and `d = 1`:
the transfer has the blocks `(2,2,1,1)` and `(1,1)`. -/
theorem jordanClassTransfer_twoFactors (i : Fin 2) :
    ((jordanClassTransfer (fun _ : Unit => ![3, 2]) (fun _ : Unit => ![6, 2]) id
      (fun _ => Equiv.refl _) (fun _ => ![2, 1]) (by decide) ⟨(), twoFactors⟩).2 i).parts =
      (![2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0, 1 ::ₘ 1 ::ₘ 0] : Fin 2 → Multiset ℕ) i := by
  revert i
  decide

/-- The semisimple part goes to its transfer `σ* = ssT σ`. -/
theorem jordanClassTransfer_fst :
    (jordanClassTransfer (fun (_ : Bool) (_ : Unit) => 1) (fun (_ : Bool) (_ : Unit) => 2) not
      (fun _ => Equiv.refl _) (fun _ _ => 2) (fun _ _ => rfl)
      ⟨true, fun _ => Nat.Partition.indiscrete 1⟩).1 = false := rfl

/-- Semisimple classes go to semisimple classes: if all blocks of `γ` have size `1`, so have all
blocks of `γ*`. -/
theorem jordanClassTransfer_semisimple {S S' : Type} {B : S → Type} {B' : S' → Type}
    (m : ∀ σ, B σ → ℕ) (m' : ∀ σ, B' σ → ℕ) (ssT : S → S') (e : ∀ σ, B' (ssT σ) ≃ B σ)
    (d : ∀ σ, B σ → ℕ) (h : ∀ σ i, d σ (e σ i) * m σ (e σ i) = m' (ssT σ) i)
    (γ : Σ σ, ∀ i, Nat.Partition (m σ i))
    (hγ : ∀ i, (γ.2 i).parts = Multiset.replicate (m γ.1 i) 1) (i : B' (ssT γ.1)) :
    ((jordanClassTransfer m m' ssT e d h γ).2 i).parts =
      Multiset.replicate (m' (ssT γ.1) i) 1 := by
  rw [← h, ← Multiset.nsmul_replicate, ← hγ]
  rfl

/-- `Φ_M = |−9/4|^{1/2} · 2 = 3` for `D^G = −9/4`, `D^M = 1`, one character of value `2`, on a torus
`M = T_M = A_M`. -/
theorem archimedeanFactor_relative :
    archimedeanFactor diagRep (Representation.trivial ℝ (Fin 3 → ℝ)ˣ ℝ) {⊤} ⊤ Set.univ {0}
      (fun _ _ => (2 : ℂ)) γ4 = 3 := by
  rw [archimedeanFactor, if_pos ⟨⊤, rfl, isEllipticIn_top, trivial⟩, if_pos (Set.mem_univ _)]
  simp only [weylDiscriminant_γ4, weylDiscriminant_trivial, Finset.sum_singleton]
  rw [show |(-9 / 4 : ℝ) / 1| = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  push_cast; norm_num

/-- `M = G`: `D^G_G = 1`, so `Φ_G(γ) = Σ Θ(π, γ) = 2` (not `|D_G(γ)|^{1/2} Σ Θ = 3`). -/
theorem archimedeanFactor_self :
    archimedeanFactor diagRep diagRep {⊤} ⊤ Set.univ {0} (fun _ _ => (2 : ℂ)) γ4 = 2 := by
  rw [archimedeanFactor, if_pos ⟨⊤, rfl, isEllipticIn_top, trivial⟩, if_pos (Set.mem_univ _)]
  simp only [weylDiscriminant_γ4, Finset.sum_singleton]
  rw [div_self (by norm_num), abs_one, Real.sqrt_one]
  push_cast; ring

/-- Off the tori that are compact modulo `A_M(ℝ)`, `Φ_M = 0`. -/
theorem archimedeanFactor_not_elliptic {M P 𝔤 𝔪 : Type*} [Group M] [TopologicalSpace M]
    [AddCommGroup 𝔤] [Module ℝ 𝔤] [FiniteDimensional ℝ 𝔤] [AddCommGroup 𝔪] [Module ℝ 𝔪]
    [FiniteDimensional ℝ 𝔪] (adG : Representation ℝ M 𝔤) (adM : Representation ℝ M 𝔪)
    (𝒯 : Set (Subgroup M)) (A : Subgroup M) (reg : Set M) (pkt : Finset P) (Θ : P → M → ℂ) {γ : M}
    (h : ∀ T ∈ 𝒯, T.IsEllipticIn ⊤ A → γ ∉ T) :
    archimedeanFactor adG adM 𝒯 A reg pkt Θ γ = 0 :=
  if_neg fun ⟨T, hT, h1, h2⟩ => h T hT h1 h2

/-- The continuous extension: if `Σ_π Θ(π, γ)` agrees with a continuous function `χ` on the regular
elements of the elliptic tori of `G`, then `Φ_G = χ` on these tori. -/
theorem archimedeanFactor_eq_of_continuous {M P 𝔤 : Type*} [Group M] [TopologicalSpace M]
    [AddCommGroup 𝔤] [Module ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (ad : Representation ℝ M 𝔤)
    (𝒯 : Set (Subgroup M)) (A : Subgroup M) (reg : Set M) (pkt : Finset P) (Θ : P → M → ℂ)
    {χ : M → ℂ} (hχ : Continuous χ)
    (hΘ : ∀ T ∈ 𝒯, T.IsEllipticIn ⊤ A → ∀ γ ∈ T, γ ∈ reg → ∑ π ∈ pkt, Θ π γ = χ γ)
    {T : Subgroup M} (hT : T ∈ 𝒯) (hell : T.IsEllipticIn ⊤ A) {γ : M} (hγ : γ ∈ T)
    (hcl : γ ∈ closure ((T : Set M) ∩ reg)) :
    archimedeanFactor ad ad 𝒯 A reg pkt Θ γ = χ γ := by
  have hd (g : M) : ad.weylDiscriminant g ≠ 0 := by
    have h : ((ad g).charpoly.comp (X + C 1)).Monic :=
      (ad g).charpoly_monic.comp (monic_X_add_C 1) (by rw [natDegree_X_add_C]; exact one_ne_zero)
    exact mt trailingCoeff_eq_zero.1 h.ne_zero
  rw [archimedeanFactor, if_pos ⟨T, hT, hell, hγ⟩]
  simp only [div_self (hd _), abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
  split_ifs with hr
  · exact hΘ T hT hell γ hγ hr
  · have h1 : (𝓝[(T : Set M) ∩ reg] γ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have := h1.mono (le_iSup₂_of_le (f := fun (T : Subgroup M)
      (_ : T ∈ {T ∈ 𝒯 | T.IsEllipticIn ⊤ A ∧ γ ∈ T}) => 𝓝[(T : Set M) ∩ reg] γ) T
      ⟨hT, hell, hγ⟩ le_rfl)
    refine Tendsto.limUnder_eq ?_
    simp only [tendsto_iSup]
    intro T' hT'
    refine ((hχ.tendsto γ).mono_left nhdsWithin_le_nhds).congr' ?_
    exact eventually_nhdsWithin_of_forall fun x hx => (hΘ T' hT'.1 hT'.2.1 x hx.1 hx.2).symm

/-- Real example: `G = M = SL(2, ℝ)`, its compact tori, and the packet `{D_k⁺, D_k⁻}` of the
representation `µ` of dimension `k - 1`. On every element of the tori, regular or not,
`Φ_G(µ, γ) = -tr µ(γ)`, a Chebyshev polynomial in the trace of `γ`. -/
theorem archimedeanFactor_discreteSeries {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (ad : Representation ℝ SL(2, ℝ) 𝔤) (k : ℕ) {g γ : SL(2, ℝ)}
    (hγ : γ ∈ DiscreteSeries.torus g) :
    archimedeanFactor ad ad (Set.range DiscreteSeries.torus) ⊥
      {γ | DiscreteSeries.tr γ ^ 2 < 4} Finset.univ (DiscreteSeries.character k) γ =
      -(Polynomial.Chebyshev.S ℂ (k - 2)).eval (DiscreteSeries.tr γ : ℂ) := by
  refine archimedeanFactor_eq_of_continuous ad _ _ _ _ _
    (χ := fun γ => -(Polynomial.Chebyshev.S ℂ (k - 2)).eval (DiscreteSeries.tr γ : ℂ)) ?_
    (fun _ _ _ γ _ h => DiscreteSeries.sum_character k h) (Set.mem_range_self g)
    (DiscreteSeries.isEllipticIn_torus g) hγ (DiscreteSeries.mem_closure hγ)
  unfold DiscreteSeries.tr
  fun_prop

/-- At the identity of `SL(2, ℝ)` the value is `-dim µ = -(k - 1)`, not `0`. -/
theorem archimedeanFactor_discreteSeries_one {𝔤 : Type} [AddCommGroup 𝔤] [Module ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (ad : Representation ℝ SL(2, ℝ) 𝔤) (k : ℕ) :
    archimedeanFactor ad ad (Set.range DiscreteSeries.torus) ⊥
      {γ | DiscreteSeries.tr γ ^ 2 < 4} Finset.univ (DiscreteSeries.character k) 1 = -(k - 1) := by
  rw [archimedeanFactor_discreteSeries ad k (g := 1) (Subgroup.one_mem _)]
  have h : ((DiscreteSeries.tr 1 : ℝ) : ℂ) = 2 := by
    norm_num [DiscreteSeries.tr]
  rw [h, Chebyshev.S_eval_two]
  push_cast
  ring

/-- Real example: `M = ℝ^×`, the diagonal torus of `G = SL(2, ℝ)`, where each of `D_k⁺`, `D_k⁻` has
the character `sgn(a)^k min(|a|, |a|⁻¹)^{k−1} / |a − a⁻¹|` at `a ≠ ±1` (here `k = n + 1`). The
factor `Φ_M(µ, a)` is `2 sgn(a)^k min(|a|, |a|⁻¹)^{k−1}` for every `a`, also at `a = ±1`, where the
characters have poles. -/
theorem archimedeanFactor_splitTorus (n : ℕ) (a : ℝˣ) :
    archimedeanFactor adTorus (Representation.trivial ℝ ℝˣ ℝ) {⊤} ⊤ {a | (a : ℝ) ^ 2 ≠ 1}
      Finset.univ (fun (_ : Bool) a =>
        (((SignType.sign (a : ℝ) : ℝ) ^ (n + 1) * min |(a : ℝ)| |(a : ℝ)|⁻¹ ^ n /
          |(a : ℝ) - (a : ℝ)⁻¹| : ℝ) : ℂ)) a =
      ((2 * (SignType.sign (a : ℝ) : ℝ) ^ (n + 1) * min |(a : ℝ)| |(a : ℝ)|⁻¹ ^ n : ℝ) : ℂ) := by
  have hΦ (a : ℝˣ) (ha : (a : ℝ) ^ 2 ≠ 1) :
      (√|adTorus.weylDiscriminant a / (Representation.trivial ℝ ℝˣ ℝ).weylDiscriminant a| : ℂ) *
        ∑ _ : Bool, (((SignType.sign (a : ℝ) : ℝ) ^ (n + 1) * min |(a : ℝ)| |(a : ℝ)|⁻¹ ^ n /
          |(a : ℝ) - (a : ℝ)⁻¹| : ℝ) : ℂ) =
      ((2 * (SignType.sign (a : ℝ) : ℝ) ^ (n + 1) * min |(a : ℝ)| |(a : ℝ)|⁻¹ ^ n : ℝ) : ℂ) := by
    have h0 : |(a : ℝ) - (a : ℝ)⁻¹| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 fun h => ha (by
      rw [pow_two]
      nth_rw 1 [h]
      exact inv_mul_cancel₀ a.ne_zero))
    rw [sqrt_weylDiscriminant_adTorus ha, Fintype.sum_bool, ← Complex.ofReal_add,
      ← Complex.ofReal_mul]
    generalize |(a : ℝ) - (a : ℝ)⁻¹| = r at h0
    congr 1
    field_simp
    ring
  rw [archimedeanFactor, if_pos ⟨⊤, rfl, isEllipticIn_top, trivial⟩]
  split_ifs with ha
  · exact hΦ a ha
  · have h0 : (a : ℝ) ≠ 0 := a.ne_zero
    have hcl : a ∈ closure (((⊤ : Subgroup ℝˣ) : Set ℝˣ) ∩ {a | (a : ℝ) ^ 2 ≠ 1}) := by
      have hc : Continuous fun t : ℝ => a * Units.mk0 (Real.exp t) (Real.exp_ne_zero t) := by
        refine continuous_const.mul (Units.continuous_iff.2 ⟨Real.continuous_exp, ?_⟩)
        simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
        exact Real.continuous_exp.inv₀ Real.exp_ne_zero
      have h := image_closure_subset_closure_image hc ⟨0, dense_compl_singleton (0 : ℝ) 0, rfl⟩
      simp only [Real.exp_zero, Units.mk0_one, mul_one] at h
      refine closure_mono ?_ h
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨trivial, fun h => ht ?_⟩
      rw [Units.val_mul, Units.val_mk0, mul_pow, not_not.1 ha, one_mul, ← Real.exp_nat_mul,
        Real.exp_eq_one_iff] at h
      simpa using h
    have h1 : (𝓝[((⊤ : Subgroup ℝˣ) : Set ℝˣ) ∩ {a | (a : ℝ) ^ 2 ≠ 1}] a).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hset : {T ∈ ({⊤} : Set (Subgroup ℝˣ)) | T.IsEllipticIn ⊤ ⊤ ∧ a ∈ T} = {⊤} := by
      ext T
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, isEllipticIn_top, trivial⟩
    rw [hset, iSup_singleton]
    refine Tendsto.limUnder_eq ?_
    have hc : ContinuousAt (fun a : ℝˣ => ((2 * (SignType.sign (a : ℝ) : ℝ) ^ (n + 1) *
        min |(a : ℝ)| |(a : ℝ)|⁻¹ ^ n : ℝ) : ℂ)) a := by
      have h1 : ContinuousAt (fun a : ℝˣ => (SignType.sign (a : ℝ) : ℝ)) a :=
        (continuous_of_discreteTopology (f := ((↑) : SignType → ℝ))).continuousAt.comp
          ((continuousAt_sign_of_ne_zero h0).comp Units.continuous_val.continuousAt)
      have h2 : ContinuousAt (fun a : ℝˣ => |(a : ℝ)|⁻¹) a :=
        (Units.continuous_val.continuousAt.abs).inv₀ (abs_ne_zero.2 h0)
      have h3 : ContinuousAt (fun a : ℝˣ => |(a : ℝ)|) a := Units.continuous_val.continuousAt.abs
      exact Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.mul (h1.pow _)).mul ((h3.min h2).pow _))
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun x hx => (hΦ x hx.2).symm)

/-- Dirac measures at `k = cyc`, `n = m = 1`, `δ(γ) = 4`: `h̄_M(γ) = 2 h(k⁻¹γk) = 2`. -/
theorem unnormalizedLocalFactor_dirac :
    unnormalizedLocalFactor (Measure.dirac cyc) (Measure.dirac 1) (Measure.dirac 1) id
      (fun _ => 4) (fun g => if g = cyc⁻¹ * Equiv.swap 0 1 * cyc then (1 : ℂ) else 0)
      (Equiv.swap 0 1) = 2 := by
  simp only [unnormalizedLocalFactor, integral_dirac, id, inv_one, mul_one, if_pos]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; simp

/-- The order `k⁻¹ m⁻¹ γ m n k`: `h` supported at `kγk⁻¹ ≠ k⁻¹γk` gives `0`. -/
theorem unnormalizedLocalFactor_order :
    unnormalizedLocalFactor (Measure.dirac cyc) (Measure.dirac 1) (Measure.dirac 1) id
      (fun _ => 4) (fun g => if g = cyc * Equiv.swap 0 1 * cyc⁻¹ then (1 : ℂ) else 0)
      (Equiv.swap 0 1) = 0 := by
  simp only [unnormalizedLocalFactor, integral_dirac, id, inv_one, mul_one]
  rw [if_neg (by decide)]; simp

/-- The zero measure on `K_fin` gives `h̄_M(γ) = 0`. -/
theorem unnormalizedLocalFactor_zero_measure {G Q : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace Q] (dn : Measure G) (dm : Measure Q) (s : Q → G) (δ : G → ℝ) (h : G → ℂ)
    (γ : G) : unnormalizedLocalFactor 0 dn dm s δ h γ = 0 := by
  rw [unnormalizedLocalFactor, integral_zero_measure, mul_zero]

/-- `h_M(γ) = |9|^{1/2} h̄_M(γ) = 3 · 2 = 6`. -/
theorem normalizedLocalFactor_dirac :
    normalizedLocalFactor (Measure.dirac cyc) (Measure.dirac 1) (Measure.dirac 1) id
      (fun _ => 4) 9 (fun g => if g = cyc⁻¹ * Equiv.swap 0 1 * cyc then (1 : ℂ) else 0)
      (Equiv.swap 0 1) = 6 := by
  rw [normalizedLocalFactor, unnormalizedLocalFactor_dirac,
    show |(9 : ℝ)| = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- A negative discriminant `D = −4`: `|D|^{1/2} = 2`, `h_M(γ) = 4`. -/
theorem normalizedLocalFactor_neg :
    normalizedLocalFactor (Measure.dirac cyc) (Measure.dirac 1) (Measure.dirac 1) id
      (fun _ => 4) (-4) (fun g => if g = cyc⁻¹ * Equiv.swap 0 1 * cyc then (1 : ℂ) else 0)
      (Equiv.swap 0 1) = 4 := by
  rw [normalizedLocalFactor, unnormalizedLocalFactor_dirac,
    show |(-4 : ℝ)| = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- `r_{P|Q}(π) = r*(P*, Q*, π*)`, with `P* = P + 1`, `π* = 3π`: `r*(2, 1, 3, 0) = 30`. -/
theorem transferredNormalizingFactor_test :
    transferredNormalizingFactor (fun P Q π ν : ℕ => (P : ℂ) - 2 * Q + 10 * π + 100 * ν)
      (· + 1) (· * 3) 1 0 1 0 = 30 := by
  norm_num [transferredNormalizingFactor]

/-- For `G = G*` (identity correspondences) the factors are Langlands' own. -/
theorem transferredNormalizingFactor_id (rStar : ℕ → ℕ → ℕ → ℕ → ℂ) :
    transferredNormalizingFactor rStar id id = rStar := rfl

/-- `r_{Q|P}(τ, π) = 2⁻¹ · 6 = 3`. -/
theorem normalizingRatio_test :
    normalizingRatio {0} (fun _ _ _ : ℕ => (2 : ℂ)) (fun _ _ _ => 6) 0 0 = 3 := by
  norm_num [normalizingRatio]

/-- `S = ∅`: the ratio is `1`. -/
theorem normalizingRatio_empty (rStar r : ℕ → ℕ → ℕ → ℂ) (Q ν : ℕ) :
    normalizingRatio ∅ rStar r Q ν = 1 := by
  simp [normalizingRatio]

/-- `δ = 5`, `r_{Q|P}(ν) = ν + 1`: `r_Q(2) = 5 · 4 · 2⁻¹ = 10` at `ν = 1`. -/
theorem ratioFamily_test :
    ratioFamily 5 {0} (fun _ _ _ => (1 : ℂ)) (fun _ _ ν => ν + 1) (1 : ℂ) (0 : ℕ) 2 = 10 := by
  norm_num [ratioFamily, normalizingRatio]

/-- At `Λ = 0` the family is `δ_M(τ, π)`. -/
theorem ratioFamily_zero (δM : ℂ) (S : Finset ℕ) (rStar r : ℕ → ℕ → ℂ → ℂ) (ν : ℂ) (Q : ℕ)
    (h : normalizingRatio S rStar r Q ν ≠ 0) : ratioFamily δM S rStar r ν Q 0 = δM := by
  rw [ratioFamily, add_zero, mul_assoc, mul_inv_cancel₀ h, mul_one]

/-- `f_G = (1, 0, 7)` on `{0, 1, 2}`, tempered `{0, 1}`, packet `{0}`: a pseudocoefficient. -/
theorem isPseudocoefficient_test :
    IsPseudocoefficient (fun _ : Unit => ![(1 : ℂ), 0, 7]) {0, 1} {0} () := by
  intro π hπ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hπ
  rcases hπ with rfl | rfl <;> simp

/-- `f_G = (1, 1, 0)` is not: it does not vanish at the tempered `1 ∉ Π₂`. -/
theorem not_isPseudocoefficient :
    ¬ IsPseudocoefficient (fun _ : Unit => ![(1 : ℂ), 1, 0]) {0, 1} {0} () := fun h => by
  have := h 1 (by simp); simp at this

/-- No tempered representations: the condition is empty and every `f` is a pseudocoefficient. -/
theorem isPseudocoefficient_empty {H P : Type*} (fG : H → P → ℂ) (pkt : Set P) (f : H) :
    IsPseudocoefficient fG ∅ pkt f := fun _ h => h.elim

/-- `(f_R h)(2, 2) = 2 · 3 = 6`. -/
theorem normOneProduct_test :
    normOneProduct (Set.univ : Set (ℕ × ℕ)) (fun n => (n : ℂ)) (fun n => n + 1)
      ⟨(2, 2), trivial⟩ = 6 := by
  norm_num [normOneProduct]

/-- `f` vanishes where `f_R` does. -/
theorem normOneProduct_eq_zero (A₁ : Set (ℕ × ℕ)) (fR h : ℕ → ℂ) (x : A₁) (hx : fR x.1.1 = 0) :
    normOneProduct A₁ fR h x = 0 := by
  simp [normOneProduct, hx]

/-- `a_{M,E}(1) = a^{M*}(1*) = a^{M*}(3) = 3`. -/
theorem transferredCoefficient_test :
    transferredCoefficient (fun n : ℕ => (n : ℂ)) (· + 2) 1 = 3 := by
  norm_num [transferredCoefficient]

/-- Identity correspondence: `a_{M,E} = a^{M*}`. -/
theorem transferredCoefficient_id (a : ℕ → ℂ) : transferredCoefficient a id = a := rfl

/-- `I^E_M(1, 3) = I_{M*}(2, 6) = 12`. -/
theorem transferredOrbitalIntegral_test :
    transferredOrbitalIntegral (fun γ f : ℂ => γ * f) (· + 1) (· * 2) 1 3 = 12 := by
  norm_num [transferredOrbitalIntegral]

/-- Identity transfers: `I^E_M = I_{M*}`. -/
theorem transferredOrbitalIntegral_id (I : ℕ → ℕ → ℂ) :
    transferredOrbitalIntegral I id id = I := rfl

/-- `σ = 0` (`a^{M,E}_disc = 1`, fixed by `1 ∈ W_reg`) contributes its constituent `0`. -/
theorem modifiedDiscreteSet_mem :
    (0 : Fin 3) ∈ modifiedDiscreteSet (Pu := fun _ : Unit => Fin 2) (Y := fun _ => Unit)
      (W := fun _ => Equiv.Perm (Fin 2)) (T := fun _ => Fin 2) (fun _ => ![(1 : ℂ), 0])
      (fun _ => {1}) (fun _ σ _ => σ) (fun _ σ _ => {Fin.castSucc σ}) :=
  ⟨(), 0, (), by simp, ⟨1, rfl, one_smul _ _⟩, rfl⟩

/-- `σ = 1` has `a^{M,E}_disc = 0`: its constituent `1` is not in the set. -/
theorem modifiedDiscreteSet_coeff_zero :
    (1 : Fin 3) ∉ modifiedDiscreteSet (Pu := fun _ : Unit => Fin 2) (Y := fun _ => Unit)
      (W := fun _ => Equiv.Perm (Fin 2)) (T := fun _ => Fin 2) (fun _ => ![(1 : ℂ), 0])
      (fun _ => {1}) (fun _ σ _ => σ) (fun _ σ _ => {Fin.castSucc σ}) := by
  rintro ⟨_, σ, _, ha, -, hπ⟩
  have key : ∀ τ : Fin 2, (1 : Fin 3) = Fin.castSucc τ → τ = 1 := by decide
  obtain rfl := key σ hπ
  exact ha (by simp)

/-- With `W_reg = {(0 1)}` no `σ_ν` is fixed: the set is empty. -/
theorem modifiedDiscreteSet_not_fixed :
    modifiedDiscreteSet (Pu := fun _ : Unit => Fin 2) (Y := fun _ => Unit)
      (W := fun _ => Equiv.Perm (Fin 2)) (T := fun _ => Fin 2) (D := Fin 3)
      (fun _ => ![(1 : ℂ), 0]) (fun _ => {Equiv.swap 0 1}) (fun _ σ _ => σ)
      (fun _ σ _ => {Fin.castSucc σ}) = ∅ := by
  ext π
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, σ, _, -, ⟨s, hs, hfix⟩, -⟩
  rw [Set.mem_singleton_iff] at hs; subst hs
  have key : ∀ τ : Fin 2, Equiv.swap (0 : Fin 2) 1 τ ≠ τ := by decide
  exact key σ hfix

/-- `u = ofAdd 1 ∈ ℤ/3`, the nontrivial unipotent of the model. -/
abbrev u3 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1

/-- At `v = 2`: `δ_1` (supported at the central `z u = 1`) lies in `H^0`. -/
theorem single_one_mem_vanishingSubspace :
    Pi.single 1 1 ∈ vanishingSubspace (Rat.AbsoluteValue.padic 2)
      (LinearMap.id : (Multiplicative (ZMod 3) → ℂ) →ₗ[ℂ] _) {1} {1, u3} := by
  rw [vanishingSubspace, if_pos padic_two_isNonarchimedean]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.id_apply]
  intro z hz u hu hne
  rw [Set.mem_singleton_iff] at hz; subst hz
  rcases hu with rfl | hu
  · exact absurd rfl hne
  · rw [Set.mem_singleton_iff] at hu; subst hu
    exact Pi.single_eq_of_ne (by decide) _

/-- At `v = 2`: `δ_u` does not vanish at `1 · u`, so it is not in `H^0`. -/
theorem single_u_not_mem_vanishingSubspace :
    Pi.single u3 1 ∉ vanishingSubspace (Rat.AbsoluteValue.padic 2)
      (LinearMap.id : (Multiplicative (ZMod 3) → ℂ) →ₗ[ℂ] _) {1} {1, u3} := by
  rw [vanishingSubspace, if_pos padic_two_isNonarchimedean]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.id_apply]
  intro h
  have := h 1 rfl u3 (by simp) (by decide)
  simp at this

/-- At the real place `H^0` is everything, `δ_u` included. -/
theorem single_u_mem_vanishingSubspace_real :
    Pi.single u3 1 ∈ vanishingSubspace Rat.AbsoluteValue.real
      (LinearMap.id : (Multiplicative (ZMod 3) → ℂ) →ₗ[ℂ] _) {1} {1, u3} := by
  rw [vanishingSubspace, if_neg real_not_isNonarchimedean]; exact Submodule.mem_top

/-- With `𝓛 = {⊤}` and `M = ⊤` there is no condition: every `f` is `M`-cuspidal. -/
theorem mem_mCuspidalAt_top {Gv H : Type*} [Group Gv] [AddCommGroup H] [Module ℂ H]
    {W : Subgroup Gv → Type*} [∀ L, AddCommGroup (W L)] [∀ L, Module ℂ (W L)]
    (desc : ∀ L, H →ₗ[ℂ] W L) (f : H) : f ∈ mCuspidalAt {⊤} ⊤ desc := by
  simp only [mCuspidalAt, Submodule.mem_iInf, LinearMap.mem_ker]
  intro L hL hn
  rw [Set.mem_singleton_iff] at hL; subst hL
  exact absurd ⟨1, le_top⟩ hn

/-- `L = ⊥` contains no conjugate of `M = ⊤ = ℤ/2`: `f_{v,⊥} = f = 1 ≠ 0`, not cuspidal. -/
theorem one_not_mem_mCuspidalAt :
    (1 : ℂ) ∉ mCuspidalAt (W := fun _ => ℂ)
      ({⊥, ⊤} : Set (Subgroup (Multiplicative (ZMod 2)))) ⊤ (fun _ => LinearMap.id) := by
  intro h
  simp only [mCuspidalAt, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.id_apply] at h
  exact one_ne_zero (h ⊥ (by simp) top_map_not_le_bot)

/-- Two finite places at which everything is cuspidal: `H(G(𝔸), M)` is everything. -/
theorem one_mem_mCuspidalSubspace :
    (1 : ℂ) ∈ mCuspidalSubspace (Gv := fun _ : Fin 2 => Multiplicative (ZMod 2))
      (W := fun _ _ => ℂ) Set.univ (fun _ => {⊤}) (fun _ => ⊤) (fun _ _ => LinearMap.id) := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (Set.mem_univ _)
    (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (Set.mem_univ _)
      (Submodule.mem_iSup_of_mem (by decide) ?_))))
  exact Submodule.mem_inf.2 ⟨mem_mCuspidalAt_top _ _, mem_mCuspidalAt_top _ _⟩

/-- One finite place only: `H(G(𝔸), M) = 0` (cuspidality is asked at two places). -/
theorem mCuspidalSubspace_singleton {Gv : Fin 2 → Type*} [∀ v, Group (Gv v)]
    {W : ∀ v, Subgroup (Gv v) → Type*} [∀ v L, AddCommGroup (W v L)] [∀ v L, Module ℂ (W v L)]
    (𝓛 : ∀ v, Set (Subgroup (Gv v))) (M : ∀ v, Subgroup (Gv v)) (desc : ∀ v L, ℂ →ₗ[ℂ] W v L) :
    mCuspidalSubspace {0} 𝓛 M desc = ⊥ := by
  simp [mCuspidalSubspace]

/-- `δ_u` (`u ≠ 1`) lies in `H(G(𝔸), M)^0`: it vanishes at the central `g = 1`. -/
theorem single_u_mem_mCuspidalZeroSubspace :
    Pi.single (Multiplicative.ofAdd (1 : ZMod 2)) 1 ∈ mCuspidalZeroSubspace
      (Gv := fun _ : Fin 2 => Multiplicative (ZMod 2)) (W := fun _ _ => ℂ) Set.univ
      (fun _ => {⊤}) (fun _ => ⊤) (fun _ _ => 0) ⊤ LinearMap.id (fun _ => id) (fun _ => {1}) := by
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, Submodule.mem_top⟩, ?_⟩
  · refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (Set.mem_univ _)
      (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (Set.mem_univ _)
        (Submodule.mem_iSup_of_mem (by decide) ?_))))
    exact Submodule.mem_inf.2 ⟨mem_mCuspidalAt_top _ _, mem_mCuspidalAt_top _ _⟩
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.id_apply]
    intro g hg
    have : g = 1 := hg 0 (Set.mem_univ _)
    subst this
    exact Pi.single_eq_of_ne (by decide) _

/-- `δ_1` does not vanish at the central `g = 1`: it is not in `H(G(𝔸), M)^0`. -/
theorem single_one_not_mem_mCuspidalZeroSubspace :
    Pi.single 1 1 ∉ mCuspidalZeroSubspace
      (Gv := fun _ : Fin 2 => Multiplicative (ZMod 2)) (W := fun _ _ => ℂ) Set.univ
      (fun _ => {⊤}) (fun _ => ⊤) (fun _ _ => 0) ⊤ LinearMap.id (fun _ => id) (fun _ => {1}) := by
  intro h
  have h2 := (Submodule.mem_inf.1 h).2
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.id_apply] at h2
  have := h2 1 (fun _ _ => rfl)
  simp at this

end InnerFormSanity
