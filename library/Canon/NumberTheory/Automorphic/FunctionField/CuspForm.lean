import Canon.NumberTheory.Automorphic.FunctionField.GLn
import Canon.NumberTheory.Automorphic.FunctionField.Satake
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RepresentationTheory.Tannaka
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Topology.LocallyConstant.Algebra

open Matrix Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace Submodule

variable {G H E : Type*} [Mul G] [Field E]

/-- The `(ι, Ψ)`-equivariant functions: `f (ι h * g) = Ψ h * f g` for all `h` and `g`
(invariance when `Ψ = 1`).
See more: frenkel-lectures-langlands-cft, p. 29, prose.
See more: fgkv-geometric-whittaker, §2.3, prose.
Catalogue: rt-def-space-cuspidal-automorphic-functions-c-gln. -/
def leftEquivariant (ι : H → G) (Ψ : H → E) : Submodule E (G → E) where
  carrier := {f | ∀ h g, f (ι h * g) = Ψ h * f g}
  zero_mem' _ _ := (mul_zero _).symm
  add_mem' hf hf' h g := by simp only [Pi.add_apply, hf h g, hf' h g, mul_add]
  smul_mem' c f hf h g := by simp only [Pi.smul_apply, hf h g, smul_eq_mul, mul_left_comm]

/-- The `K`-finite functions: the right translates `g ↦ f (g * k)`, `k ∈ K`, span a
finite-dimensional space.
See more: frenkel-lectures-langlands-cft, p. 29, prose.
See more: frenkel-lectures-langlands-cft, §1.6, pp. 18-19, prose.
Catalogue: rt-def-space-cuspidal-automorphic-functions-c-gln. -/
def rightFinite (K : Set G) : Submodule E (G → E) where
  carrier := {f | FiniteDimensional E (span E ((fun k g => f (g * k)) '' K))}
  zero_mem' := finiteDimensional_of_le (S₂ := ⊥)
    (span_le.2 (by rintro _ ⟨k, -, rfl⟩; exact zero_mem _))
  add_mem' {f f'} hf hf' := by
    have : FiniteDimensional E (span E ((fun k g => f (g * k)) '' K)) := hf
    have : FiniteDimensional E (span E ((fun k g => f' (g * k)) '' K)) := hf'
    refine finiteDimensional_of_le (S₂ := span E ((fun k g => f (g * k)) '' K) ⊔
      span E ((fun k g => f' (g * k)) '' K)) (span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    show (fun g => f (g * k)) + (fun g => f' (g * k)) ∈ _
    exact add_mem_sup (subset_span ⟨k, hk, rfl⟩) (subset_span ⟨k, hk, rfl⟩)
  smul_mem' c f hf := by
    have : FiniteDimensional E (span E ((fun k g => f (g * k)) '' K)) := hf
    refine finiteDimensional_of_le (S₂ := span E ((fun k g => f (g * k)) '' K)) (span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    show c • (fun g => f (g * k)) ∈ _
    exact smul_mem _ c (subset_span ⟨k, hk, rfl⟩)

end Submodule

namespace Rat.AdelicGL2

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ
local notation "𝐆" => GL (Fin 2) ℝ × GL (Fin 2) 𝔸f

/-- The diagonal embedding `GL_2(ℚ) → GL_2(A) = GL_2(ℝ) × GL_2(A^f)`, `A^f = ∏'_p ℚ_p`.
See more: frenkel-lectures-langlands-cft, §1.6, p. 18, prose.
Catalogue: rt-def-smooth-functions-gl2-gl2. -/
def diag : GL (Fin 2) ℚ →* 𝐆 :=
  (GeneralLinearGroup.map (algebraMap ℚ ℝ)).prod (GeneralLinearGroup.map (algebraMap ℚ 𝔸f))

/-- Smooth functions on `GL_2(ℚ)\GL_2(A)`: left `GL_2(ℚ)`-invariant, locally constant in the
finite-adelic variable, and `C^∞` in the archimedean variable (the restriction to `GL_2(ℝ)` of a
`C^∞` function on the open set of invertible real matrices). `GL_2(A)` acts on functions by
right translation `(h · f)(g) = f (g h)`, Mathlib's `TannakaDuality.FiniteGroup.rightRegular`.
See more: frenkel-lectures-langlands-cft, §1.6, p. 18, prose.
Catalogue: rt-def-smooth-functions-gl2-gl2. -/
def smoothFunctions : Submodule ℂ (𝐆 → ℂ) :=
  Submodule.leftEquivariant diag 1 ⊓
  { carrier := {f | (∀ a, IsLocallyConstant fun b => f (a, b)) ∧
      ∀ b, ∃ φ : (Fin 2 → Fin 2 → ℝ) → ℂ,
        ContDiffOn ℝ ∞ φ {m | (of m).det ≠ 0} ∧
          ∀ a : GL (Fin 2) ℝ, f (a, b) = φ (of.symm a.1)}
    zero_mem' :=
      ⟨fun _ => IsLocallyConstant.const 0, fun _ => ⟨0, contDiffOn_const, fun _ => rfl⟩⟩
    add_mem' := fun ⟨h1, h2⟩ ⟨h1', h2'⟩ => ⟨fun a => (h1 a).add (h1' a), fun b => by
      obtain ⟨φ, hφ, e⟩ := h2 b; obtain ⟨φ', hφ', e'⟩ := h2' b
      exact ⟨φ + φ', hφ.add hφ', fun a => congrArg₂ (· + ·) (e a) (e' a)⟩⟩
    smul_mem' := fun c f ⟨h1, h2⟩ => ⟨fun a => (h1 a).comp (c • ·), fun b => by
      obtain ⟨φ, hφ, e⟩ := h2 b
      exact ⟨c • φ, hφ.const_smul c, fun a => congrArg (c • ·) (e a)⟩⟩ }

/-- Frenkel's Casimir `C = X_0²/4 + (X_+X_- + X_-X_+)/2 = (H² + V² - W²)/4`
(`H = diag(1, -1)`, `V = [[0, 1], [1, 0]]`, `W = [[0, 1], [-1, 0]]`) acting by left-invariant
derivatives on `φ`:
`X² φ (m) = d²/dt² φ(m e^{tX})|₀ = D²φ(m)(mX, mX) + Dφ(m)(mX²)`, derivatives within
`GL_2(ℝ)`.
See more: frenkel-lectures-langlands-cft, §1.6, pp. 18-19, prose.
Catalogue: rt-def-space-cusp-forms. -/
def casimirOperator (φ : (Fin 2 → Fin 2 → ℝ) → ℂ) (m : Fin 2 → Fin 2 → ℝ) : ℂ :=
  let U := {m : Fin 2 → Fin 2 → ℝ | (of m).det ≠ 0}
  let D : Matrix (Fin 2) (Fin 2) ℝ → ℂ := fun X => iteratedFDerivWithin ℝ 2 φ U m
    ![of.symm (of m * X), of.symm (of m * X)] + fderivWithin ℝ φ U m (of.symm (of m * X * X))
  (D !![1, 0; 0, -1] + D !![0, 1; 1, 0] - D !![0, 1; -1, 0]) / 4

/-- `K = O(2) × ∏_p GL_2(ℤ_p)`: orthogonal archimedean part, finite part with `g` and `g⁻¹`
integral at every prime.
See more: frenkel-lectures-langlands-cft, §1.6, pp. 18-19, prose.
Catalogue: rt-def-space-cusp-forms. -/
def maximalCompact : Set 𝐆 :=
  {k | (k.1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ ∧
    ∀ i j (v : IsDedekindDomain.HeightOneSpectrum ℤ),
      k.2 i j v ∈ v.adicCompletionIntegers ℚ ∧
      (k.2⁻¹ : GL (Fin 2) 𝔸f) i j v ∈ v.adicCompletionIntegers ℚ}

/-- `C_{χ,ρ}(GL_2(ℚ)\GL_2(A))`: smooth, `K`-finite, `f(zg) = χ(z) f(g)` for
`z ∈ Z(A) = A^×`, `C f = ρ f`, bounded, and cuspidal. Cuspidality `∫_{ℚ\A} f(n(u) g) du = 0`
is stated as the vanishing of the Cesàro mean `T⁻¹ ∫_0^T f(n(t) g) dt` along `ℝ ⊆ A`,
which equals that Haar integral for continuous functions on the solenoid `ℚ\A` (`ℝ` acts on
it uniquely ergodically).
See more: frenkel-lectures-langlands-cft, §1.6, pp. 18-19, prose.
Catalogue: rt-def-space-cusp-forms. -/
def cuspForms (χ : ℝˣ × 𝔸fˣ →* ℂˣ) (ρ : ℂ) : Submodule ℂ (𝐆 → ℂ) :=
  smoothFunctions ⊓ Submodule.rightFinite maximalCompact ⊓
  Submodule.leftEquivariant (fun z : ℝˣ × 𝔸fˣ => ((GeneralLinearGroup.scalar (Fin 2) z.1,
    GeneralLinearGroup.scalar (Fin 2) z.2) : 𝐆)) (fun z => (χ z : ℂ)) ⊓
  { carrier := {f | (∀ b, ∃ φ, ContDiffOn ℝ ∞ φ {m | (of m).det ≠ 0} ∧
        ∀ a : GL (Fin 2) ℝ, f (a, b) = φ (of.symm a.1) ∧
          casimirOperator φ (of.symm a.1) = ρ * f (a, b)) ∧
      (∃ C, ∀ g, ‖f g‖ ≤ C) ∧ ∀ a b, (∀ T, IntervalIntegrable
        (fun t => f (GeneralLinearGroup.upperRightHom t * a, b)) volume 0 T) ∧
        Tendsto
          (fun T : ℝ => T⁻¹ * ∫ t in (0)..T, f (GeneralLinearGroup.upperRightHom t * a, b))
          atTop (𝓝 0)}
    zero_mem' := ⟨fun _ => ⟨0, contDiffOn_const, fun _ => ⟨rfl, by
        simp only [casimirOperator, ne_eq, iteratedFDerivWithin_zero, Pi.zero_apply,
          Equiv.apply_symm_apply, _root_.zero_apply, fderivWithin_zero, add_zero, sub_self,
          zero_div, mul_zero]⟩⟩,
      ⟨0, fun _ => by simp only [Pi.zero_apply, norm_zero, Std.le_refl]⟩,
      fun _ _ => ⟨fun _ => intervalIntegrable_const, by
        simp only [Complex.ofReal_inv, Pi.zero_apply, intervalIntegral.integral_zero, mul_zero,
          tendsto_const_nhds_iff]⟩⟩
    add_mem' := by
      rintro f f' ⟨c, ⟨C, hC⟩, u⟩ ⟨c', ⟨C', hC'⟩, u'⟩
      refine ⟨fun b => ?_,
        ⟨C + C', fun g => (norm_add_le _ _).trans (add_le_add (hC g) (hC' g))⟩,
        fun a b => ⟨fun T => ((u a b).1 T).add ((u' a b).1 T), ?_⟩⟩
      · have hU : IsOpen {m : Fin 2 → Fin 2 → ℝ | (of m).det ≠ 0} := by
          simp only [det_fin_two, of_apply]; exact isOpen_ne_fun (by fun_prop) continuous_const
        obtain ⟨φ, hφ, e⟩ := c b; obtain ⟨φ', hφ', e'⟩ := c' b
        refine ⟨φ + φ', hφ.add hφ',
          fun a => ⟨congrArg₂ (· + ·) (e a).1 (e' a).1, ?_⟩⟩
        have hm : of.symm a.1 ∈ {m : Fin 2 → Fin 2 → ℝ | (of m).det ≠ 0} := by
          simpa only [ne_eq, Set.mem_ofPred_eq, Equiv.apply_symm_apply] using a.det_ne_zero
        have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by
          simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
        rw [Pi.add_apply, mul_add, ← (e a).2, ← (e' a).2]
        simp only [casimirOperator, iteratedFDerivWithin_add_apply (i := 2)
          ((hφ.contDiffWithinAt hm).of_le (WithTop.coe_le_coe.2 le_top))
          ((hφ'.contDiffWithinAt hm).of_le (WithTop.coe_le_coe.2 le_top)) hU.uniqueDiffOn hm,
          fderivWithin_add (hU.uniqueDiffWithinAt hm) (hφ.differentiableOn h0 _ hm)
          (hφ'.differentiableOn h0 _ hm), _root_.add_apply]
        ring
      · have h := (u a b).2.add (u' a b).2
        rw [add_zero] at h
        refine h.congr fun T => ?_
        rw [← mul_add, ← intervalIntegral.integral_add ((u a b).1 T) ((u' a b).1 T)]; rfl
    smul_mem' := by
      rintro s f ⟨c, ⟨C, hC⟩, u⟩
      refine ⟨fun b => ?_, ⟨‖s‖ * C, fun g => by
        simpa only [Pi.smul_apply, smul_eq_mul, Complex.norm_mul] using
          mul_le_mul_of_nonneg_left (hC g) (norm_nonneg s)⟩,
        fun a b => ⟨fun T => ((u a b).1 T).const_mul s, ?_⟩⟩
      · have hU : IsOpen {m : Fin 2 → Fin 2 → ℝ | (of m).det ≠ 0} := by
          simp only [det_fin_two, of_apply]; exact isOpen_ne_fun (by fun_prop) continuous_const
        obtain ⟨φ, hφ, e⟩ := c b
        refine ⟨s • φ, hφ.const_smul s, fun a => ⟨congrArg (s • ·) (e a).1, ?_⟩⟩
        have hm : of.symm a.1 ∈ {m : Fin 2 → Fin 2 → ℝ | (of m).det ≠ 0} := by
          simpa only [ne_eq, Set.mem_ofPred_eq, Equiv.apply_symm_apply] using a.det_ne_zero
        have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by
          simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
        rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← (e a).2]
        simp only [casimirOperator, iteratedFDerivWithin_const_smul_apply (i := 2)
          ((hφ.contDiffWithinAt hm).of_le (WithTop.coe_le_coe.2 le_top)) hU.uniqueDiffOn hm,
          fderivWithin_const_smul (hU.uniqueDiffWithinAt hm)
            (hφ.differentiableOn h0 _ hm),
          _root_.smul_apply, smul_eq_mul]
        ring
      · have h := (u a b).2.const_mul s
        rw [mul_zero] at h
        refine h.congr fun T => ?_
        rw [mul_left_comm, ← intervalIntegral.integral_const_mul]; rfl }

end Rat.AdelicGL2

/-- A cusp form of level `Γ_0(N)` is normalised when the coefficient `a_1` of its
`q`-expansion `Σ a_n q^n`, `q = e^{2πiτ}`, equals `1`.
See more: frenkel-lectures-langlands-cft, p. 21, prose.
Catalogue: rt-def-cusp-form. -/
def CuspForm.IsNormalized {N : ℕ} {k : ℤ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    Prop :=
  (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1

namespace FunctionField

open Matrix.GeneralLinearGroup

variable (k F : Type*) [Field k] [Field F] [Algebra k F] (E : Type*) [Field E] (n : ℕ)

/-- `GL_n(O)`, `O = ∏_x O_x` (the maximal compact subgroup `K = ∏_x GL_n(O_x)`): the image in
`GL_n(A)` of the invertible matrices over the integral adeles.
See more: frenkel-lectures-langlands-cft, p. 29, prose.
See more: fgkv-geometric-whittaker, §2.1, prose.
Catalogue: rt-def-space-cuspidal-automorphic-functions-c-gln, rt-def-cuspidal-automorphic-form. -/
def integralAdelicGL : Subgroup (GL (Fin n) (AdeleRing k F)) :=
  (GeneralLinearGroup.map (integralAdeles k F).subtype).range

/-- The rational points `GL_n(F) ⊆ GL_n(A)`: the invertible adelic matrices that are, at every
place, the image of one matrix over `F` (`IsRationalMatrix`).
See more: frenkel-lectures-langlands-cft, p. 29, prose.
See more: fgkv-geometric-whittaker, §2.1, prose.
Catalogue: rt-def-space-cuspidal-automorphic-functions-c-gln, rt-def-cuspidal-automorphic-form. -/
def rationalAdelicGL : Set (GL (Fin n) (AdeleRing k F)) :=
  {γ | IsRationalMatrix k F (γ : Matrix (Fin n) (Fin n) (AdeleRing k F))}

/-- The cuspidal functions on `GL_n(A)`: for every partition `n = r + (n - r)`, `0 < r < n`,
the constant term along the unipotent radical `N_{r,n-r}` vanishes (`IsCuspidal`, for the
diagonal embedding `F → A`; vanishing along maximal parabolics gives it along all proper ones).
If no diagonal embedding `F → A` exists, the condition is empty. Values lie in a field `E` of
characteristic `0` (the sources use `ℂ` and `Q̄_ℓ`): when `char E = char k > 0` this
coinvariant form of cuspidality admits the constants, even over `𝔽_q(t)`.
See more: frenkel-lectures-langlands-cft, p. 29, prose.
See more: fgkv-geometric-whittaker, §2.1, prose.
Catalogue: rt-def-space-cuspidal-automorphic-functions-c-gln. -/
def cuspidalFunctions [CharZero E] : Submodule E (GL (Fin n) (AdeleRing k F) → E) where
  carrier := {f | ∀ ι : F →+* AdeleRing k F, (∀ c (x : Place k F), ι c x = c) →
    IsCuspidal ι f}
  zero_mem' _ _ _ _ _ _ := ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun _ _ => by
    simp only [Pi.zero_apply, Finset.univ_eq_empty, Finset.sum_sub_distrib, Finset.sum_empty,
      sub_self]⟩
  add_mem' {f f'} hf hf' ι hι r h0 hr g := by
    obtain ⟨m, ψ, u, hψ, e⟩ := hf ι hι r h0 hr g
    obtain ⟨m', ψ', u', hψ', e'⟩ := hf' ι hι r h0 hr g
    refine ⟨m + m', Fin.append ψ ψ', Fin.append u u', fun j => ?_, fun y hy => ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [Fin.append_left] using hψ j
      · simpa only [Fin.append_right] using hψ' j
    · rw [Pi.add_apply, e y hy, e' y hy, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  smul_mem' c f hf ι hι r h0 hr g := by
    obtain ⟨m, ψ, u, hψ, e⟩ := hf ι hι r h0 hr g
    refine ⟨m, fun j => c • ψ j, u, fun j => ⟨(hψ j).1.comp (c • ·), (hψ j).2.1,
      fun γ y hγ hy => by simp only [Pi.smul_apply, (hψ j).2.2 γ y hγ hy, smul_eq_mul]⟩,
      fun y hy => ?_⟩
    simp only [Pi.smul_apply, e y hy, Finset.sum_sub_distrib, smul_eq_mul, mul_sub,
      Finset.mul_sum]

/-- `C_χ(GL_n(F)\GL_n(A))`: locally constant `f : GL_n(A) → ℂ`, left `GL_n(F)`-invariant,
`K`-finite for `K = GL_n(O)`, with `f(zg) = χ(z) f(g)` for `z ∈ Z(A) = A^×`, and cuspidal.
See more: frenkel-lectures-langlands-cft, p. 29, prose.
Catalogue: rt-def-space-cuspidal-automorphic-functions-c-gln. -/
def cuspidalAutomorphicFunctions (χ : (AdeleRing k F)ˣ →* ℂˣ) :
    Submodule ℂ (GL (Fin n) (AdeleRing k F) → ℂ) :=
  LinearMap.range (LocallyConstant.coeFnₗ ℂ) ⊓
  Submodule.leftEquivariant ((↑) : rationalAdelicGL k F n → GL (Fin n) (AdeleRing k F)) 1 ⊓
  Submodule.rightFinite (integralAdelicGL k F n : Set (GL (Fin n) (AdeleRing k F))) ⊓
  Submodule.leftEquivariant (scalar (Fin n)) (fun z => (χ z : ℂ)) ⊓ cuspidalFunctions k F ℂ n

/-- The support `GL_n(O) diag(π_x, …, π_x, 1, …, 1) GL_n(O)` of `T^i_x` (`i` entries `π_x`):
`h` integral and invertible away from `x`; at `x`, `h` and `π_x h⁻¹` integral with
`|det h| = |π_x|^i`.
See more: fgkv-geometric-whittaker, §2.1, prose.
Catalogue: rt-def-cuspidal-automorphic-form. -/
def heckeSupport (x : Place k F) (i : ℕ) : Set (GL (Fin n) (AdeleRing k F)) :=
  {h | (∀ y : Place k F, y ≠ x → ∀ a b,
      h a b y ∈ y.integers ∧ (h⁻¹ : GL _ _) a b y ∈ y.integers) ∧
    ∃ π : x.integers, x.IsUniformizer π ∧ (∀ a b, h a b x ∈ x.integers ∧
      (π : x.Completion) * (h⁻¹ : GL _ _) a b x ∈ x.integers) ∧
      Valued.v (of fun a b => h a b x).det = Valued.v (π : x.Completion) ^ i}

/-- The right `GL_n(O)`-cosets `h GL_n(O) ⊆ heckeSupport x i` summed over by `T^i_x`: the points
of `GL_n(A)/GL_n(O)` whose chosen representative lies in `heckeSupport x i`.
See more: fgkv-geometric-whittaker, §2.1, prose.
Catalogue: rt-def-cuspidal-automorphic-form. -/
def heckeCosets (x : Place k F) (i : ℕ) :
    Set (GL (Fin n) (AdeleRing k F) ⧸ integralAdelicGL k F n) :=
  {c | c.out ∈ heckeSupport k F n x i}

/-- The Hecke operator `(T^i_x f)(g) = Σ_{h GL_n(O) ⊆ heckeSupport x i} f(g h)`, a finsum over
`heckeCosets x i` (the junk value `0` when that set is infinite).
See more: fgkv-geometric-whittaker, §2.1, prose.
Catalogue: rt-def-cuspidal-automorphic-form. -/
def heckeOperator (x : Place k F) (i : ℕ) (f : GL (Fin n) (AdeleRing k F) → E)
    (g : GL (Fin n) (AdeleRing k F)) : E :=
  ∑ᶠ c ∈ heckeCosets k F n x i, f (g * c.out)

/-- `A_n`: the nonzero cuspidal functions on `GL_n(F)\GL_n(A)/GL_n(O)` that are eigenfunctions
of every Hecke operator `T^i_x`, `1 ≤ i ≤ n`. The eigen-condition at `(x, i)` includes that the
set `heckeCosets x i` is finite and nonempty, so `T^i_x` is a genuine finite sum (as it is in
the setting of the source) and its junk value `0` never counts. Values lie in a field `E` of
characteristic `0` (the source uses `Q̄_ℓ`).
See more: fgkv-geometric-whittaker, §2.1, prose.
Catalogue: rt-def-cuspidal-automorphic-form. -/
def cuspidalUnramifiedFunctions [CharZero E] : Set (GL (Fin n) (AdeleRing k F) → E) :=
  {f | f ≠ 0 ∧
    f ∈ Submodule.leftEquivariant
      ((↑) : rationalAdelicGL k F n → GL (Fin n) (AdeleRing k F)) 1 ∧
    (∀ κ ∈ integralAdelicGL k F n, ∀ g, f (g * κ) = f g) ∧
    f ∈ cuspidalFunctions k F E n ∧
    ∀ (x : Place k F) (i : ℕ), 1 ≤ i → i ≤ n →
      (heckeCosets k F n x i).Finite ∧ (heckeCosets k F n x i).Nonempty ∧
      ∃ c : E, heckeOperator k F E n x i f = c • f}

/-- Smooth functions on `GL_n(A)`: right invariant under some open subgroup.
See more: fgkv-geometric-whittaker, §2.3, prose.
Catalogue: rt-not-spaces-equivariant-p-1-j-cuspidal-functions-gl-j-n. -/
def smoothFunctions : Submodule E (GL (Fin n) (AdeleRing k F) → E) where
  carrier := {f | ∃ H : Subgroup (GL (Fin n) (AdeleRing k F)),
    IsOpen (H : Set (GL (Fin n) (AdeleRing k F))) ∧
    ∀ h ∈ H, ∀ g, f (g * h) = f g}
  zero_mem' := ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩
  add_mem' {f f'} hf hf' := by
    obtain ⟨H, hH, s⟩ := hf; obtain ⟨H', hH', s'⟩ := hf'
    exact ⟨H ⊓ H', by rw [Subgroup.coe_inf]; exact hH.inter hH', fun h hh g => by
      simp only [Pi.add_apply, s h hh.1 g, s' h hh.2 g]⟩
  smul_mem' c f hf := by
    obtain ⟨H, hH, s⟩ := hf
    exact ⟨H, hH, fun h hh g => by simp only [Pi.smul_apply, s h hh g]⟩

/-- `C^∞(GL^J_n(A))_Ψ^{N^J(A)}`, in the trivialisation of `GL^J_n` by a rational differential:
smooth `f` with `f(ug) = Ψ(u) f(g)` for `u ∈ N(A)` upper unitriangular (`Ψ` is read on `N(A)`
only).
See more: fgkv-geometric-whittaker, §2.3, prose.
Catalogue: rt-not-spaces-equivariant-p-1-j-cuspidal-functions-gl-j-n. -/
def whittakerFunctions (Ψ : GL (Fin n) (AdeleRing k F) → E) :
    Submodule E (GL (Fin n) (AdeleRing k F) → E) :=
  smoothFunctions k F E n ⊓ Submodule.leftEquivariant (fun u : {u : GL (Fin n) (AdeleRing k F) //
    (u : Matrix (Fin n) (Fin n) (AdeleRing k F)).BlockTriangular id ∧ ∀ i, u i i = 1} => u.1)
    (fun u => Ψ u.1)

/-- `C^∞(GL^J_n(A))_{cusp}^{P_1^J(F)}`: smooth cuspidal `f` with `f(pg) = f(g)` for
`p ∈ P_1(F)`, the rational matrices with last row `(0, …, 0, 1)`; values in a field `E` of
characteristic `0` (the source uses `Q̄_ℓ`).
See more: fgkv-geometric-whittaker, §2.3, prose.
Catalogue: rt-not-spaces-equivariant-p-1-j-cuspidal-functions-gl-j-n. -/
def mirabolicCuspidalFunctions [CharZero E] : Submodule E (GL (Fin n) (AdeleRing k F) → E) :=
  smoothFunctions k F E n ⊓ Submodule.leftEquivariant (fun p : {p : GL (Fin n) (AdeleRing k F) //
    p ∈ rationalAdelicGL k F n ∧ p ∈ lastRowParabolic (AdeleRing k F) n ∧
      ∀ i : Fin n, (i : ℕ) + 1 = n → p i i = 1} => p.1) 1 ⊓
  cuspidalFunctions k F E n

end FunctionField
