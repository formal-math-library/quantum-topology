import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.Real
import Canon.NumberTheory.GaloisRepresentation.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

noncomputable section

open Matrix UniversalEnvelopingAlgebra MeasureTheory
open scoped TensorProduct SchwartzMap Quaternion ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Quaternion

/-- `K ≅ {[[a, b], [-b̄, ā]]} ⊆ M₂(ℂ)`: `q ↦ [[a, b], [-b̄, ā]]`, `a = re q + i imI q`,
`b = imJ q + i imK q`.
See more: jacquet-langlands-gl2, §5, unnumbered (p.105, prose).
Catalogue: nt-con-hamilton-quaternions-as-2-2-complex-matrices. -/
def toComplexMatrix : ℍ[ℝ] →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp only [re_one, imI_one, imJ_one, imK_one, neg_zero, Fin.zero_eta, Fin.isValue, of_apply,
        cons_val', cons_val_zero, cons_val_fin_one, one_apply_eq, Complex.one_re, Complex.one_im,
        Fin.mk_one, cons_val_one, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
        Complex.zero_re, Complex.zero_im, one_ne_zero]
  map_mul' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp only [re_mul, imI_mul, imJ_mul, imK_mul, neg_add_rev, neg_sub, Fin.zero_eta, Fin.isValue,
        of_apply, cons_val', cons_val_zero, cons_val_fin_one, Matrix.mul_apply, Fin.sum_univ_two,
        cons_val_one, Complex.add_re, Complex.mul_re, mul_neg, Complex.add_im, Complex.mul_im,
        Fin.mk_one, sub_neg_eq_add, neg_mul, neg_neg] <;> ring
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp only [re_zero, imI_zero, imJ_zero, imK_zero, neg_zero, Fin.zero_eta, Fin.isValue,
        of_apply, cons_val', cons_val_zero, cons_val_fin_one, Matrix.zero_apply, Complex.zero_re,
        Complex.zero_im, Fin.mk_one, cons_val_one]
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp only [re_add, imI_add, imJ_add, imK_add, neg_add_rev, Fin.zero_eta, Fin.isValue,
        of_apply, cons_val', cons_val_zero, cons_val_fin_one, Matrix.add_apply, Complex.add_re,
        Complex.add_im, Fin.mk_one, cons_val_one] <;> ring
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp only [algebraMap_def, re_coe, imI_coe, imJ_coe, imK_coe, neg_zero, Fin.zero_eta,
        Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, algebraMap_matrix_apply,
        ↓reduceIte, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, Fin.mk_one,
        cons_val_one, zero_ne_one, Complex.zero_re, Complex.zero_im, one_ne_zero]

/-- `ρ₁`: `K^×` acting on `ℂ²` through `toComplexMatrix`.
See more: jacquet-langlands-gl2, §5, unnumbered (p.105, prose).
Catalogue: nt-def-symmetric-power-representations-attached-to-the-standard-rep. -/
def standardRep : Representation ℂ ℍ[ℝ]ˣ (Fin 2 → ℂ) where
  toFun q := Matrix.toLinAlgEquiv' (toComplexMatrix q)
  map_one' := by simp only [Units.val_one, map_one]
  map_mul' p q := by simp only [Units.val_mul, map_mul]

/-- `ρ_n = Sym^n ρ₁`, an `(n + 1)`-dimensional representation of `K^×` (`ρ₀` trivial on `ℂ`).
See more: jacquet-langlands-gl2, §5, unnumbered (p.105, prose).
Catalogue: nt-def-symmetric-power-representations-attached-to-the-standard-rep. -/
def symmetricPowerRep (n : ℕ) : Representation ℂ ℍ[ℝ]ˣ (Sym[ℂ]^n (Fin 2 → ℂ)) :=
  standardRep.symmetricPower n

end Quaternion

namespace Complex.GLTwo

/-- `X₊ = [[0, 1], [0, 0]] ∈ 𝔤𝔩(2, ℂ)`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-not-distinguished-elements-u-j-v-v-x-x-z-of-gl-2-c. -/
def xPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- `X₋ = [[0, 0], [1, 0]] ∈ 𝔤𝔩(2, ℂ)`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-not-distinguished-elements-u-j-v-v-x-x-z-of-gl-2-c. -/
def xMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- `Z = [[1, 0], [0, -1]] ∈ 𝔤𝔩(2, ℂ)`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-not-distinguished-elements-u-j-v-v-x-x-z-of-gl-2-c. -/
def zElt : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `U = [[0, 1], [-1, 0]] ∈ 𝔤𝔩(2, ℂ)`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-not-distinguished-elements-u-j-v-v-x-x-z-of-gl-2-c. -/
def uElt : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- `V₊ = [[1, i], [i, -1]] ∈ 𝔤𝔩(2, ℂ)`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-not-distinguished-elements-u-j-v-v-x-x-z-of-gl-2-c. -/
def vPlus : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; Complex.I, -1]

/-- `V₋ = [[1, -i], [-i, -1]] ∈ 𝔤𝔩(2, ℂ)`.
See more: jacquet-langlands-gl2, §5, unnumbered.
Catalogue: nt-not-distinguished-elements-u-j-v-v-x-x-z-of-gl-2-c. -/
def vMinus : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I; -Complex.I, -1]

/-- `X ∈ 𝔤 = 𝔤𝔩(2, ℂ)_ℝ` in `A = A₁ ⊗ A₁` via `𝔤_ℂ ≅ 𝔤𝔩(2, ℂ) ⊕ 𝔤𝔩(2, ℂ)`, `X ↦ X ⊕ X̄`, as an
`ℝ`-linear map; `D₁ = D ⊗ 1`, `D₂ = 1 ⊗ D`, `J₁ = J ⊗ 1`, `J₂ = 1 ⊗ J` are
`includeLeft`/`includeRight` of `Real.GLTwo.casimir` and `ι 1`.
See more: jacquet-langlands-gl2, §6, unnumbered (p.110).
Catalogue: nt-con-identification-gc-gl-2-c-gl-2-c-a-a1-a1-and-the-central-elem. -/
def toEnveloping : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ]
    Real.GLTwo.EnvelopingAlgebra ⊗[ℂ] Real.GLTwo.EnvelopingAlgebra where
  toFun X := ι ℂ X ⊗ₜ 1 + 1 ⊗ₜ ι ℂ (X.map (starRingEnd ℂ))
  map_add' X Y := by
    rw [Matrix.map_add _ (map_add _), map_add, map_add, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  map_smul' c X := by
    have h : (c • X).map (starRingEnd ℂ) = (c : ℂ) • X.map (starRingEnd ℂ) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Complex.real_smul, map_mul,
        Complex.conj_ofReal, smul_eq_mul]
    rw [h, show c • X = (c : ℂ) • X from (Complex.coe_smul c X).symm, map_smul, map_smul,
      RingHom.id_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_add,
      Complex.coe_smul]
    rfl

/-- The inclusion `SU(2) → GL(2, ℂ)`.
See more: jacquet-langlands-gl2, §6, unnumbered (p.111, between Lemma 6.1 and Theorem 6.2).
Catalogue: nt-def-irreducible-representations-of-su-2. -/
def specialUnitaryToGL : specialUnitaryGroup (Fin 2) ℂ →* GL (Fin 2) ℂ where
  toFun u := ⟨u.1, star u.1, mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 u.2).1,
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 u.2).1⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

/-- `ρ₁` of `SU(2)`: `u` acting on `ℂ²` by matrix multiplication.
See more: jacquet-langlands-gl2, §6, unnumbered (p.111, between Lemma 6.1 and Theorem 6.2).
Catalogue: nt-def-irreducible-representations-of-su-2. -/
def specialUnitaryStdRep : Representation ℂ (specialUnitaryGroup (Fin 2) ℂ) (Fin 2 → ℂ) where
  toFun u := Matrix.toLinAlgEquiv' u.1
  map_one' := by simp only [OneMemClass.coe_one, map_one]
  map_mul' _ _ := by simp only [Submonoid.coe_mul, map_mul]

/-- `ρ_n = Sym^n ρ₁`, the irreducible representation of `SU(2)` of degree `n + 1`.
See more: jacquet-langlands-gl2, §6, unnumbered (p.111, between Lemma 6.1 and Theorem 6.2).
Catalogue: nt-def-irreducible-representations-of-su-2. -/
def specialUnitaryRep (n : ℕ) :
    Representation ℂ (specialUnitaryGroup (Fin 2) ℂ) (Sym[ℂ]^n (Fin 2 → ℂ)) :=
  specialUnitaryStdRep.symmetricPower n

/-- `[[a₁, x], [0, a₂]] ∈ G_C = GL(2, ℂ)`.
See more: jacquet-langlands-gl2, §6, unnumbered (p.110).
Catalogue: nt-def-principal-series-representation-of-gl-2-c. -/
def borelElt (a₁ a₂ : ℂˣ) (x : ℂ) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![(a₁ : ℂ), x; 0, a₂] (by
    simp only [det_fin_two_of, mul_zero, sub_zero, ne_eq, mul_eq_zero, Units.ne_zero, or_self,
      not_false_eq_true])

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `π ≅ κ(ω₁, ω₂)`: `π` is continuous, finite-dimensional, irreducible, with `v₀ ≠ 0` such that
`π([[z₁, x], [0, z₂]])v₀ = ω₁(z₁)ω₂(z₂)v₀`.
See more: jacquet-langlands-gl2, §6, unnumbered (p.112-113).
Catalogue: nt-con-finite-dimensional-irreducible-representations-of-gl-2-c. -/
def IsKappaRep (ω₁ ω₂ : ℂˣ →* ℂˣ) (π : Representation ℂ (GL (Fin 2) ℂ) V) : Prop :=
  FiniteDimensional ℂ V ∧ π.IsIrreducible ∧
    (∀ v (φ : Module.Dual ℂ V), Continuous fun g => φ (π g v)) ∧
    ∃ v₀ ≠ 0, ∀ z₁ z₂ x, π (borelElt z₁ z₂ x) v₀ = ((ω₁ z₁ * ω₂ z₂ : ℂˣ) : ℂ) • v₀

/-- `H₁`: functions on `G_C` that are `C^∞` (in the entries, on `det ≠ 0`), compactly supported and,
as for `G_R` in §5, `U(2, ℂ)`-finite on both sides: the `g ↦ f(u₁gu₂)` lie in a finite-dimensional
space. (§6 does not repeat this last condition, which `ρ(μ₁, μ₂)` needs to act on `B(μ₁, μ₂)`.)
See more: jacquet-langlands-gl2, §6, unnumbered (opening, p.110).
Catalogue: nt-def-hecke-algebra-11. -/
def hOne : Submodule ℂ (GL (Fin 2) ℂ → ℂ) where
  carrier := {f | (∃ F : (Fin 2 → Fin 2 → ℂ) → ℂ, ContDiffOn ℝ ∞ F
      {A | Matrix.det (A : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0} ∧
      ∀ g : GL (Fin 2) ℂ, f g = F (g : Matrix (Fin 2) (Fin 2) ℂ)) ∧ HasCompactSupport f ∧
    ∃ W : Submodule ℂ (GL (Fin 2) ℂ → ℂ), FiniteDimensional ℂ W ∧
      ∀ u₁ u₂ : unitaryGroup (Fin 2) ℂ,
        (fun g => f (Unitary.toUnits u₁ * g * Unitary.toUnits u₂)) ∈ W}
  zero_mem' := ⟨⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩, HasCompactSupport.zero,
    ⊥, inferInstance, fun _ _ => zero_mem _⟩
  add_mem' := fun ⟨⟨F, hF, hf⟩, hc, W, _, hW⟩ ⟨⟨G, hG, hg⟩, hd, W', _, hW'⟩ =>
    ⟨⟨F + G, hF.add hG, fun g => congrArg₂ (· + ·) (hf g) (hg g)⟩, hc.add hd, W ⊔ W',
      inferInstance, fun u₁ u₂ => Submodule.add_mem_sup (hW u₁ u₂) (hW' u₁ u₂)⟩
  smul_mem' c _ := fun ⟨⟨F, hF, hf⟩, hc, W, hW₀, hW⟩ =>
    ⟨⟨c • F, hF.const_smul c, fun g => congrArg (c • ·) (hf g)⟩, hc.smul_left, W, hW₀,
      fun u₁ u₂ => W.smul_mem c (hW u₁ u₂)⟩

/-- `H₂`: finite sums of matrix elements `u ↦ φ(σ(u)w)` of continuous finite-dimensional
representations `σ` of `U(2, ℂ)`.
See more: jacquet-langlands-gl2, §6, unnumbered (opening, p.110).
Catalogue: nt-def-hecke-algebra-11. -/
def hTwo : Submodule ℂ (unitaryGroup (Fin 2) ℂ → ℂ) :=
  Submodule.span ℂ {ξ | ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (σ : Representation ℂ (unitaryGroup (Fin 2) ℂ) W) (w : W) (φ : Module.Dual ℂ W),
    FiniteDimensional ℂ W ∧ (∀ w' (φ' : Module.Dual ℂ W), Continuous fun u => φ' (σ u w')) ∧
    ξ = fun u => φ (σ u w)}

/-- `H_C = H₁ ⊕ H₂`, `(f, ξ)` standing for the measure `f(g) dg + ξ(u) du`.
See more: jacquet-langlands-gl2, §6, unnumbered (opening, p.110).
Catalogue: nt-def-hecke-algebra-11. -/
def heckeAlgebra : Submodule ℂ ((GL (Fin 2) ℂ → ℂ) × (unitaryGroup (Fin 2) ℂ → ℂ)) :=
  hOne.prod hTwo

section Convolution

variable [MeasurableSpace (unitaryGroup (Fin 2) ℂ)] [BorelSpace (unitaryGroup (Fin 2) ℂ)]

/-- The normalised Haar measure `du` on `U(2)` for the Borel σ-algebra: Mathlib's `haarMeasure`
with `K₀ = U(2)` (compact: its entries have norm `≤ 1`), so `du(U(2)) = 1`.
See more: jacquet-langlands-gl2, §6, unnumbered (opening, p.110).
Catalogue: nt-def-hecke-algebra-11. -/
def unitaryHaar : Measure (unitaryGroup (Fin 2) ℂ) :=
  Measure.haarMeasure ⟨⟨Set.univ, by
    have hc : IsClosed (unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
      (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
        (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
    have hb : IsCompact (Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1 :
        Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
    have hs : (unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆
        Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1 :=
      fun A hA i _ j _ => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary hA i j)
    exact (isCompact_iff_isCompact_univ (s := (unitaryGroup (Fin 2) ℂ : Set (Matrix _ _ ℂ)))).1
      (hb.of_isClosed_subset hc hs)⟩,
    by simp only [interior_univ, Set.univ_nonempty]⟩

/-- `ξ ∗ f (g) = ∫_{U(2)} ξ(u) f(u⁻¹g) du`.
See more: jacquet-langlands-gl2, §6, unnumbered (opening, p.110).
Catalogue: nt-def-hecke-algebra-11. -/
def unitaryConvLeft (ξ : unitaryGroup (Fin 2) ℂ → ℂ) (f : GL (Fin 2) ℂ → ℂ) : GL (Fin 2) ℂ → ℂ :=
  fun g => ∫ u, ξ u * f ((Unitary.toUnits u)⁻¹ * g) ∂unitaryHaar

/-- `f ∗ ξ (g) = ∫_{U(2)} f(gu⁻¹) ξ(u) du`.
See more: jacquet-langlands-gl2, §6, unnumbered (opening, p.110).
Catalogue: nt-def-hecke-algebra-11. -/
def unitaryConvRight (f : GL (Fin 2) ℂ → ℂ) (ξ : unitaryGroup (Fin 2) ℂ → ℂ) : GL (Fin 2) ℂ → ℂ :=
  fun g => ∫ u, f (g * (Unitary.toUnits u)⁻¹) * ξ u ∂unitaryHaar

variable [MeasurableSpace (GL (Fin 2) ℂ)]

/-- Convolution of the measures `f₁ dg + ξ₁ du` and `f₂ dg + ξ₂ du`, `dg = μ` (Haar where used),
`du = unitaryHaar`; as `Real.GLTwo.heckeMul`.
See more: jacquet-langlands-gl2, §6, unnumbered (opening, p.110).
Catalogue: nt-def-hecke-algebra-11. -/
def heckeMul (μ : Measure (GL (Fin 2) ℂ))
    (a b : (GL (Fin 2) ℂ → ℂ) × (unitaryGroup (Fin 2) ℂ → ℂ)) :
    (GL (Fin 2) ℂ → ℂ) × (unitaryGroup (Fin 2) ℂ → ℂ) :=
  (heckeConvolution μ a.1 b.1 + unitaryConvLeft a.2 b.1 + unitaryConvRight a.1 b.2,
    heckeConvolution unitaryHaar a.2 b.2)

end Convolution

/-- `SU(2)` acting on functions on `G_C` by right translation, `(k · f)(g) = f(gk)`.
See more: jacquet-langlands-gl2, §6, unnumbered (p.110).
Catalogue: nt-def-principal-series-representation-of-gl-2-c. -/
def rightRegular : Representation ℂ (specialUnitaryGroup (Fin 2) ℂ) (GL (Fin 2) ℂ → ℂ) where
  toFun k := LinearMap.funLeft ℂ ℂ (· * specialUnitaryToGL k)
  map_one' := by
    ext f g; simp only [map_one, mul_one, LinearMap.funLeft_apply, Module.End.one_apply]
  map_mul' k k' := by
    ext f g
    simp only [map_mul, LinearMap.funLeft_apply, Module.End.mul_apply, mul_assoc]

/-- `B(μ₁, μ₂)`: continuous right `SU(2)`-finite `f` on `G_C` with
`f([[a₁, x], [0, a₂]] g) = μ₁(a₁) μ₂(a₂) |a₁/a₂|_ℂ^{1/2} f(g)`, `|a|_ℂ^{1/2} = |a|`.
See more: jacquet-langlands-gl2, §6, unnumbered (p.110).
Catalogue: nt-def-principal-series-representation-of-gl-2-c. -/
def principalSeries (μ₁ μ₂ : ℂˣ →* ℂˣ) : Submodule ℂ (GL (Fin 2) ℂ → ℂ) where
  carrier := {f | Continuous f ∧ (∀ a₁ a₂ x g, f (borelElt a₁ a₂ x * g) =
      μ₁ a₁ * μ₂ a₂ * (‖((a₁ / a₂ : ℂˣ) : ℂ)‖ : ℂ) * f g) ∧
    ∃ W : Submodule ℂ (GL (Fin 2) ℂ → ℂ), FiniteDimensional ℂ W ∧ ∀ k, rightRegular k f ∈ W}
  zero_mem' := ⟨continuous_const, fun _ _ _ _ => (mul_zero _).symm, ⊥, inferInstance,
    fun _ => by simp only [map_zero, zero_mem]⟩
  add_mem' := fun ⟨hf, hf', W, hW₀, hW⟩ ⟨hh, hh', W', hW₀', hW'⟩ => ⟨hf.add hh,
    fun _ _ _ _ => by simp only [Pi.add_apply, hf', hh', mul_add], W ⊔ W', inferInstance,
    fun k => by rw [map_add]; exact Submodule.add_mem_sup (hW k) (hW' k)⟩
  smul_mem' c _ := fun ⟨hf, hf', W, hW₀, hW⟩ => ⟨hf.const_smul c,
    fun _ _ _ _ => by simp only [Pi.smul_apply, hf', smul_eq_mul, mul_left_comm], W,
    inferInstance, fun k => by rw [map_smul]; exact W.smul_mem c (hW k)⟩

/-- `X ∈ 𝔤 = 𝔤𝔩(2, ℂ)_ℝ` acting by `f ↦ d/dt f(g exp(tX))|_{t=0}`, `t` real (junk `0` where not
differentiable).
See more: jacquet-langlands-gl2, §6, unnumbered (p.110).
Catalogue: nt-def-principal-series-representation-of-gl-2-c. -/
def rightLie (X : Matrix (Fin 2) (Fin 2) ℂ) (f : GL (Fin 2) ℂ → ℂ) (g : GL (Fin 2) ℂ) : ℂ :=
  deriv (fun t : ℝ => f (g * (Matrix.isUnit_exp (t • X)).unit)) 0

/-- `σ` is `ρ(μ₁, μ₂)` of `A = A₁ ⊗ A₁`: `X ∈ 𝔤`, that is `toEnveloping X = X ⊕ X̄`, acts by
`rightLie X`.
See more: jacquet-langlands-gl2, §6, unnumbered (p.110).
Catalogue: nt-def-principal-series-representation-of-gl-2-c. -/
def IsPrincipalSeriesEnveloping {μ₁ μ₂ : ℂˣ →* ℂˣ}
    (σ : Real.GLTwo.EnvelopingAlgebra ⊗[ℂ] Real.GLTwo.EnvelopingAlgebra →ₐ[ℂ]
      Module.End ℂ (principalSeries μ₁ μ₂)) : Prop :=
  ∀ X f, (σ (toEnveloping X) f : GL (Fin 2) ℂ → ℂ) = rightLie X f

section Hecke

variable [MeasurableSpace (unitaryGroup (Fin 2) ℂ)] [BorelSpace (unitaryGroup (Fin 2) ℂ)]
  [MeasurableSpace (GL (Fin 2) ℂ)]

/-- `ρ` is `ρ(μ₁, μ₂)` of `H_C`: `ρ(f dg + ξ du)φ(g) = ∫ φ(gh) f(h) dh + ∫ φ(gu) ξ(u) du`, with the
measures `dg = μ`, a Haar measure on `G_C` for the Borel σ-algebra (as
`Real.GLTwo.HeckeRep.IsPrincipalSeries`), and `du = unitaryHaar` of `heckeMul μ`.
See more: jacquet-langlands-gl2, §6, unnumbered (p.110).
Catalogue: nt-def-principal-series-representation-of-gl-2-c. -/
def IsPrincipalSeriesHecke [BorelSpace (GL (Fin 2) ℂ)] {μ : Measure (GL (Fin 2) ℂ)}
    [μ.IsHaarMeasure] {μ₁ μ₂ : ℂˣ →* ℂˣ}
    (ρ : heckeAlgebra →ₗ[ℂ] Module.End ℂ (principalSeries μ₁ μ₂)) : Prop :=
  ∀ a f g, (ρ a f : GL (Fin 2) ℂ → ℂ) g = (∫ h, f.1 (g * h) * a.1.1 h ∂μ) +
    ∫ u, f.1 (g * Unitary.toUnits u) * a.1.2 u ∂unitaryHaar

end Hecke

/-- `B(μ₁, μ₂, ρ_n)`: the `ρ_n`-isotypic part of `B(μ₁, μ₂)` for `SU(2)`, `B(μ₁, μ₂)` met with
Mathlib's `isotypicComponent` of `ρ_n` in the `ℂ[SU(2)]`-module of functions on `G_C` under right
translation.
See more: jacquet-langlands-gl2, §6, unnumbered (p.111, immediately after Lemma 6.1).
Catalogue: nt-def-k-type-subspace-of-a-principal-series-representation. -/
def kTypeSubspace (μ₁ μ₂ : ℂˣ →* ℂˣ) (n : ℕ) : Submodule ℂ (GL (Fin 2) ℂ → ℂ) :=
  principalSeries μ₁ μ₂ ⊓
    ((isotypicComponent (MonoidAlgebra ℂ (specialUnitaryGroup (Fin 2) ℂ)) rightRegular.asModule
      (specialUnitaryRep n).asModule).restrictScalars ℂ).map
      rightRegular.asModuleEquiv.toLinearMap

/-- `θ(μ₁, μ₂, Φ) = ∫_{ℂ^×} Φ(t, t⁻¹) μ₁(t) μ₂⁻¹(t) d^×t` (Bochner; `0` if not integrable).
See more: jacquet-langlands-gl2, p. 115, unnumbered, preceding Theorem 6.3.
Catalogue: nt-con-the-pairing-1-2-on-s-c-complex-place. -/
def pairing (dt : Measure ℂˣ) (μ₁ μ₂ : ℂˣ →* ℂˣ) (Φ : 𝓢(ℂ × ℂ, ℂ)) : ℂ :=
  ∫ t, Φ ((t : ℂ), ((t⁻¹ : ℂˣ) : ℂ)) * μ₁ t * ((μ₂ t)⁻¹ : ℂˣ) ∂dt

/-- `W_Φ(g) = μ₁(det g) |det g|_ℂ^{1/2} θ(μ₁, μ₂, r(g)Φ)`, `|z|_ℂ^{1/2} = |z|`.
See more: jacquet-langlands-gl2, p. 115, unnumbered, preceding Theorem 6.3.
Catalogue: nt-con-the-whittaker-space-w-1-2-for-gl-2-c. -/
def whittakerFunction (dt : Measure ℂˣ) (r : Representation ℂ (GL (Fin 2) ℂ) 𝓢(ℂ × ℂ, ℂ))
    (μ₁ μ₂ : ℂˣ →* ℂˣ) (Φ : 𝓢(ℂ × ℂ, ℂ)) (g : GL (Fin 2) ℂ) : ℂ :=
  (μ₁ (GeneralLinearGroup.det g) : ℂ) * (‖(GeneralLinearGroup.det g : ℂ)‖ : ℂ) *
    pairing dt μ₁ μ₂ (r g Φ)

/-- `W(μ₁, μ₂, ψ)`: the span of the `W_Φ` for `Φ` right-`SU(2)`-finite under `r`.
See more: jacquet-langlands-gl2, p. 115, unnumbered, preceding Theorem 6.3.
Catalogue: nt-con-the-whittaker-space-w-1-2-for-gl-2-c. -/
def whittakerSpace (dt : Measure ℂˣ) (r : Representation ℂ (GL (Fin 2) ℂ) 𝓢(ℂ × ℂ, ℂ))
    (μ₁ μ₂ : ℂˣ →* ℂˣ) : Submodule ℂ (GL (Fin 2) ℂ → ℂ) :=
  Submodule.span ℂ {W | ∃ Φ, (∃ S : Submodule ℂ 𝓢(ℂ × ℂ, ℂ), FiniteDimensional ℂ S ∧
    ∀ k, r (specialUnitaryToGL k) Φ ∈ S) ∧ W = whittakerFunction dt r μ₁ μ₂ Φ}

end Complex.GLTwo
