import Canon.Models.QuantumSl2H.Rel
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Tactic.Module

noncomputable section

open Polynomial

namespace UhSl2

namespace PBW

/-- The PBW module `ℚ[X]^{(ℕ × ℕ)}`: `single (i, k) p` stands for `fⁱ p(h) eᵏ`. -/
abbrev M : Type := (ℕ × ℕ) →₀ ℚ[X]

/-- Left multiplication by `f`: `f · fⁱ p(h) eᵏ = fⁱ⁺¹ p(h) eᵏ`. -/
def opF : Module.End ℚ M := Finsupp.lsum ℚ fun ik => Finsupp.lsingle (ik.1 + 1, ik.2)

/-- Left multiplication by `h`: `h · fⁱ p(h) eᵏ = fⁱ ((h - 2i) p(h)) eᵏ`. -/
def opH : Module.End ℚ M := Finsupp.lsum ℚ fun ik =>
  Finsupp.lsingle ik ∘ₗ LinearMap.mulLeft ℚ (X - 2 * (ik.1 : ℚ[X]))

/-- Left multiplication by `e`:
`e · fⁱ p(h) eᵏ = fⁱ p(h - 2) eᵏ⁺¹ + fⁱ⁻¹ (i (h + 1 - i) p(h)) eᵏ`. -/
def opE : Module.End ℚ M := Finsupp.lsum ℚ fun ik =>
  Finsupp.lsingle (ik.1, ik.2 + 1) ∘ₗ (aeval (X - 2 : ℚ[X])).toLinearMap +
    Finsupp.lsingle (ik.1 - 1, ik.2) ∘ₗ
      LinearMap.mulLeft ℚ ((ik.1 : ℚ[X]) * (X + 1 - (ik.1 : ℚ[X])))

@[simp] theorem opF_single (i k : ℕ) (p : ℚ[X]) :
    opF (Finsupp.single (i, k) p) = Finsupp.single (i + 1, k) p := by
  simp [opF]

@[simp] theorem opH_single (i k : ℕ) (p : ℚ[X]) :
    opH (Finsupp.single (i, k) p) = Finsupp.single (i, k) ((X - 2 * (i : ℚ[X])) * p) := by
  simp [opH]

@[simp] theorem opE_single (i k : ℕ) (p : ℚ[X]) :
    opE (Finsupp.single (i, k) p) = Finsupp.single (i, k + 1) (aeval (X - 2 : ℚ[X]) p) +
      Finsupp.single (i - 1, k) ((i : ℚ[X]) * (X + 1 - (i : ℚ[X])) * p) := by
  simp [opE, mul_assoc]

theorem opH_opF : opH * opF - opF * opH = -(2 • opF) := by
  refine Finsupp.lhom_ext fun ⟨i, k⟩ p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, opF_single, opH_single,
    LinearMap.neg_apply, two_smul, LinearMap.add_apply, ← Finsupp.single_sub,
    ← Finsupp.single_neg, ← Finsupp.single_add]
  congr 1
  push_cast; ring

theorem opE_opF : opE * opF - opF * opE = opH := by
  refine Finsupp.lhom_ext fun ⟨i, k⟩ p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, opF_single, opH_single, opE_single,
    map_add]
  rcases i with _ | n
  · simp only [Nat.cast_zero, zero_mul, Finsupp.single_zero, add_zero, zero_add]
    rw [add_sub_cancel_left]
    congr 1
    push_cast; ring
  · simp only [Nat.add_sub_cancel, add_sub_add_left_eq_sub, ← Finsupp.single_sub]
    congr 1
    push_cast; ring

theorem opH_opE : opH * opE - opE * opH = 2 • opE := by
  refine Finsupp.lhom_ext fun ⟨i, k⟩ p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, opH_single, opE_single,
    map_add, two_smul, LinearMap.add_apply, map_mul, map_sub, aeval_X,
    map_natCast, map_ofNat]
  rcases i with _ | n
  · simp only [Nat.cast_zero, zero_mul, mul_zero, Finsupp.single_zero, add_zero]
    rw [← Finsupp.single_sub, ← Finsupp.single_add]
    congr 1
    ring
  · simp only [Nat.add_sub_cancel]
    rw [add_sub_add_comm, ← Finsupp.single_sub, ← Finsupp.single_sub, add_add_add_comm,
      ← Finsupp.single_add, ← Finsupp.single_add]
    congr 2 <;> (push_cast; ring)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `x ↦ x₀₀ opH + x₀₁ opE + x₁₀ opF`, the PBW action of `sl₂` as a linear map. -/
def rhoLin : L →ₗ[ℚ] Module.End ℚ M where
  toFun x := x.1 0 0 • opH + x.1 0 1 • opE + x.1 1 0 • opF
  map_add' x y := by
    rw [show (x + y).1 = x.1 + y.1 from rfl]; simp only [Matrix.add_apply]; module
  map_smul' r x := by
    rw [show (r • x).1 = r • x.1 from rfl]; simp only [Matrix.smul_apply]; simp; module

theorem sl_11 (x : L) : x.1 1 1 = -x.1 0 0 := by
  have h := x.2
  simp only [LieAlgebra.SpecialLinear.sl, LieSubalgebra.mem_mk_iff', LinearMap.mem_ker,
    Matrix.traceLinearMap_apply, Matrix.trace_fin_two] at h
  linear_combination h

theorem rhoLin_lie (x y : L) :
    rhoLin ⁅x, y⁆ = rhoLin x * rhoLin y - rhoLin y * rhoLin x := by
  have hb : (⁅x, y⁆ : L).1 = x.1 * y.1 - y.1 * x.1 := by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  simp only [rhoLin, LinearMap.coe_mk, AddHom.coe_mk, hb, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_two, sl_11, add_mul, mul_add, smul_mul_smul_comm]
  have e1 : opH * opE = opE * opH + 2 • opE := by rw [← opH_opE]; abel
  have e2 : opH * opF = opF * opH + -(2 • opF) := by rw [← opH_opF]; abel
  have e3 : opE * opF = opF * opE + opH := by rw [← opE_opF]; abel
  rw [e1, e2, e3]
  module

/-- The PBW action of `sl₂` on `M` as a Lie algebra map. -/
def rho : L →ₗ⁅ℚ⁆ Module.End ℚ M :=
  { rhoLin with
    map_lie' := fun {x y} => rhoLin_lie x y }

/-- The PBW representation of `U(sl₂)` on `M`. -/
def rep : U →ₐ[ℚ] Module.End ℚ M := UniversalEnvelopingAlgebra.lift ℚ rho

theorem rep_ι (x : L) : rep (UniversalEnvelopingAlgebra.ι ℚ x) = rhoLin x := by
  rw [rep, UniversalEnvelopingAlgebra.lift_ι_apply]; rfl

theorem rep_eU : rep eU = opE := by
  rw [rep_ι]; simp [rhoLin, eL]

theorem rep_fU : rep fU = opF := by
  rw [rep_ι]; simp [rhoLin, fL]

theorem rep_hU : rep hU = opH := by
  rw [rep_ι]; simp [rhoLin, hL]

theorem rep_eU_pow (k : ℕ) :
    rep (eU ^ k) (Finsupp.single (0, 0) 1) = Finsupp.single (0, k) 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, rep_eU]; simp

theorem rep_hU_pow (j k : ℕ) :
    rep (hU ^ j) (Finsupp.single (0, k) 1) = Finsupp.single (0, k) (X ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, rep_hU]; simp [pow_succ']

theorem rep_fU_pow (i k : ℕ) (p : ℚ[X]) :
    rep (fU ^ i) (Finsupp.single (0, k) p) = Finsupp.single (i, k) p := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, rep_fU]; simp

/-- The PBW monomial `fⁱ hʲ eᵏ` of `U(sl₂)`. -/
def pbw (σ : ℕ × ℕ × ℕ) : U := fU ^ σ.1 * hU ^ σ.2.1 * eU ^ σ.2.2

/-- The reindexing `⟨(i, k), j⟩ ↦ (i, j, k)`. -/
def sigmaEquiv : (Σ _ : ℕ × ℕ, ℕ) ≃ ℕ × ℕ × ℕ where
  toFun s := (s.1.1, s.2, s.1.2)
  invFun σ := ⟨(σ.1, σ.2.2), σ.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The monomial basis `single (i, k) Xʲ` of `M`, indexed by `(i, j, k)`. -/
def basisM : Module.Basis (ℕ × ℕ × ℕ) ℚ M :=
  (Finsupp.basis fun _ => Polynomial.basisMonomials ℚ).reindex sigmaEquiv

theorem basisM_apply (σ : ℕ × ℕ × ℕ) :
    basisM σ = Finsupp.single (σ.1, σ.2.2) (X ^ σ.2.1) := by
  simp [basisM, sigmaEquiv, Polynomial.X_pow_eq_monomial]

/-- Evaluation of the PBW representation at the vector `single (0, 0) 1` of `1`. -/
def eval : U →ₗ[ℚ] M := LinearMap.applyₗ (Finsupp.single (0, 0) 1) ∘ₗ rep.toLinearMap

theorem eval_pbw (σ : ℕ × ℕ × ℕ) : eval (pbw σ) = basisM σ := by
  simp only [eval, pbw, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.applyₗ_apply_apply, map_mul, Module.End.mul_apply]
  rw [rep_eU_pow, rep_hU_pow, rep_fU_pow, basisM_apply]

theorem pbw_linearIndependent : LinearIndependent ℚ pbw :=
  LinearIndependent.of_comp eval (by
    have h : eval ∘ pbw = basisM := funext eval_pbw
    rw [h]; exact basisM.linearIndependent)

/-- The span of the PBW monomials. -/
abbrev S : Submodule ℚ U := Submodule.span ℚ (Set.range pbw)

theorem pbw_mem (σ : ℕ × ℕ × ℕ) : pbw σ ∈ S := Submodule.subset_span ⟨σ, rfl⟩

/-- The elements `y` with `y S ⊆ S`. -/
def T : Subalgebra ℚ U where
  carrier := {y | ∀ z ∈ S, y * z ∈ S}
  mul_mem' {a b} ha hb z hz := by rw [mul_assoc]; exact ha _ (hb z hz)
  add_mem' {a b} ha hb z hz := by rw [add_mul]; exact add_mem (ha z hz) (hb z hz)
  algebraMap_mem' r z hz := by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hz

theorem mem_T {y : U} (h : ∀ σ, y * pbw σ ∈ S) : y ∈ T := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨σ, rfl⟩ := hz; exact h σ
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

theorem fU_mem_T : fU ∈ T := mem_T fun σ => by
  convert pbw_mem (σ.1 + 1, σ.2.1, σ.2.2) using 1
  simp only [pbw, pow_succ', mul_assoc]

theorem hU_mul_fU' : hU * fU = fU * hU - (2 : ℚ) • fU := by
  have h := ι_lie hL fL
  rw [lie_h_f, map_neg, map_smul] at h
  calc hU * fU = fU * hU + (hU * fU - fU * hU) := by abel
    _ = fU * hU - (2 : ℚ) • fU := by rw [← h]; abel

theorem hU_mul_fU_pow (i : ℕ) : hU * fU ^ i = fU ^ i * hU - (2 * i : ℚ) • fU ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← mul_assoc, hU_mul_fU', sub_mul, mul_assoc, ih, mul_sub, ← mul_assoc,
      mul_smul_comm, smul_mul_assoc, ← pow_succ']
    push_cast
    module

theorem hU_mem_T : hU ∈ T := mem_T fun σ => by
  have : hU * pbw σ = pbw (σ.1, σ.2.1 + 1, σ.2.2) - (2 * σ.1 : ℚ) • pbw σ := by
    simp only [pbw, ← mul_assoc, hU_mul_fU_pow, sub_mul, smul_mul_assoc, pow_succ']
  rw [this]
  exact sub_mem (pbw_mem _) (Submodule.smul_mem _ _ (pbw_mem _))

theorem eU_mul_hU_pow (j : ℕ) : eU * hU ^ j = (hU - 2) ^ j * eU := by
  have h1 : eU * hU = (hU - 2) * eU := by
    rw [sub_mul, hU_mul_eU, mul_add, (Commute.ofNat_left 2 eU).eq]; abel
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h1, ← mul_assoc, ← pow_succ]

theorem eU_mem_T : eU ∈ T := mem_T fun ⟨i, j, k⟩ => by
  induction i generalizing j k with
  | zero =>
    have h2 : hU - 2 ∈ T := sub_mem hU_mem_T (by simp)
    have : eU * pbw (0, j, k) = (hU - 2) ^ j * pbw (0, 0, k + 1) := by
      simp only [pbw, pow_zero, one_mul, mul_one, ← mul_assoc, eU_mul_hU_pow, pow_succ']
    rw [this]
    exact Subalgebra.pow_mem T h2 j _ (pbw_mem _)
  | succ i ih =>
    have hp : pbw (i + 1, j, k) = fU * pbw (i, j, k) := by simp only [pbw, pow_succ', mul_assoc]
    have hef : eU * fU = fU * eU + hU := by rw [← eU_mul_fU]; abel
    rw [hp, ← mul_assoc, hef, add_mul, mul_assoc]
    exact add_mem (fU_mem_T _ (ih j k)) (hU_mem_T _ (pbw_mem _))

theorem sl_decomp (x : L) : x = x.1 0 0 • hL + x.1 0 1 • eL + x.1 1 0 • fL := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hL, eL, fL, sl_11]

theorem ι_mem_T (x : L) : UniversalEnvelopingAlgebra.ι ℚ x ∈ T := by
  rw [sl_decomp x]
  simp only [map_add, map_smul]
  exact add_mem (add_mem (Subalgebra.smul_mem T hU_mem_T _) (Subalgebra.smul_mem T eU_mem_T _))
    (Subalgebra.smul_mem T fU_mem_T _)

theorem mem_T_all (u : U) : u ∈ T := by
  obtain ⟨y, rfl⟩ :=
    RingCon.mkₐ_surjective (α := ℚ) (UniversalEnvelopingAlgebra.ringCon ℚ L) u
  induction y using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact T.algebraMap_mem r
  | ι x => exact ι_mem_T x
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

theorem pbw_span : ⊤ ≤ Submodule.span ℚ (Set.range pbw) := fun u _ => by
  simpa using mem_T_all u 1 (by simpa [pbw] using pbw_mem (0, 0, 0))

end PBW

/-- The PBW basis of `U(sl₂)` over `ℚ`: `(i, j, k) ↦ fⁱ hʲ eᵏ`. -/
def pbwBasis : Module.Basis (ℕ × ℕ × ℕ) ℚ U :=
  Module.Basis.mk PBW.pbw_linearIndependent PBW.pbw_span

theorem pbwBasis_apply (σ : ℕ × ℕ × ℕ) :
    pbwBasis σ = fU ^ σ.1 * hU ^ σ.2.1 * eU ^ σ.2.2 :=
  Module.Basis.mk_apply _ _ σ

/-- `U(sl₂)` has countably infinite dimension over `ℚ`. -/
theorem rank_U : Module.rank ℚ U = Cardinal.aleph0 := by
  rw [← pbwBasis.mk_eq_rank'', Cardinal.mk_eq_aleph0]

/-- The faithful PBW representation of `U(sl₂)` on `ℚ[X]^{(ℕ × ℕ)}`. -/
def pbwRep : U →ₐ[ℚ] Module.End ℚ PBW.M := PBW.rep

/-- `pbwRep` sends `fⁱ hʲ eᵏ` applied to `(0, 0, 0)` to the basis vector `(i, j, k)`. -/
theorem pbwRep_pbwBasis (σ : ℕ × ℕ × ℕ) :
    pbwRep (pbwBasis σ) (Finsupp.single (0, 0) 1) = Finsupp.single (σ.1, σ.2.2) (X ^ σ.2.1) := by
  rw [pbwBasis_apply, ← PBW.basisM_apply, ← PBW.eval_pbw]; rfl

/-- The PBW representation is faithful. -/
theorem pbwRep_injective : Function.Injective pbwRep := by
  have h : PBW.eval = (pbwBasis.equiv PBW.basisM (Equiv.refl _)).toLinearMap :=
    pbwBasis.ext fun σ => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, ← PBW.eval_pbw,
        pbwBasis_apply]; rfl
  intro u v huv
  have : PBW.eval u = PBW.eval v := congrArg (· (Finsupp.single (0, 0) 1)) huv
  rw [h] at this
  exact (pbwBasis.equiv PBW.basisM (Equiv.refl _)).injective this

/-- Separation: `U(sl₂)` is not commutative, since `e f - f e = h ≠ 0`. -/
theorem eU_mul_fU_ne : eU * fU ≠ fU * eU := by
  intro h
  have h0 : hU = pbwBasis (0, 1, 0) := by simp [pbwBasis_apply]
  exact pbwBasis.ne_zero (0, 1, 0) (by rw [← h0, ← eU_mul_fU, h, sub_self])

end UhSl2
