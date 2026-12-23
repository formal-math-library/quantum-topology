import Canon.NumberTheory.GlobalField.Adele
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic

open Matrix
open scoped WithZero MatrixGroups

noncomputable section

variable {K E : Type*} [Field K] [Field E]

/-- A subspace of functions on `G` stable under right translation `(h · f)(g) = f(g h)`.
See more: laumon-1987-fourier-weil, (3.1.3.3).
Catalogue: rt-def-unramified-principal-series-representation-satake-parameters. -/
def Submodule.IsRightTranslationStable {G : Type*} [Mul G] (W : Submodule E (G → E)) : Prop :=
  ∀ h : G, ∀ f ∈ W, (fun g => f (g * h)) ∈ W

namespace Matrix.GeneralLinearGroup

variable {n : ℕ}

/-- The unramified character `δ^{1/2} χ_a` of the upper-triangular Borel of `GL_n(K)`:
`b ↦ ∏ᵢ (s^{2i+1-n} aᵢ)^{ord bᵢᵢ}` (`i` from `0`), `s` a square root of `q`, so that
`δ^{1/2}(b) = ∏ᵢ |bᵢᵢ|^{(n-1-2i)/2}` with `|x| = q^{-ord x}`.
See more: laumon-1987-fourier-weil, (3.1.3.3).
Catalogue: rt-def-unramified-principal-series-representation-satake-parameters. -/
def unramifiedTorusCharacter (v : Valuation K ℤᵐ⁰) (a : Fin n → Eˣ) (s : Eˣ)
    (b : GL (Fin n) K) : Eˣ :=
  ∏ i : Fin n, (s ^ (2 * ((i : ℕ) : ℤ) + 1 - n) * a i) ^ (-WithZero.log (v (b i i)))

/-- The unramified principal series `Ind_{B_n(K)}^{GL_n(K)}(χ_a)`: the smooth functions
`f : GL_n(K) → E` with `f(b g) = δ^{1/2}(b) χ_a(b) f(g)` for upper-triangular `b`. Smooth is taken
from `v`: `f` is right invariant under the principal congruence subgroup
`{κ | v(κᵢⱼ - δᵢⱼ) ≤ exp(-m)}` of `GL_n(O)` for some level `m`.
See more: laumon-1987-fourier-weil, (3.1.3.3).
Catalogue: rt-def-unramified-principal-series-representation-satake-parameters. -/
def unramifiedPrincipalSeries (v : Valuation K ℤᵐ⁰) (a : Fin n → Eˣ) (s : Eˣ) :
    Submodule E (GL (Fin n) K → E) where
  carrier := {f | (∃ m : ℕ, ∀ κ : GL (Fin n) K,
      (∀ i j, v (κ i j - (1 : Matrix (Fin n) (Fin n) K) i j) ≤ WithZero.exp (-(m : ℤ))) →
      ∀ g, f (g * κ) = f g) ∧
    ∀ b g : GL (Fin n) K, (b : Matrix (Fin n) (Fin n) K).BlockTriangular id →
      f (b * g) = (unramifiedTorusCharacter v a s b : E) * f g}
  zero_mem' := ⟨⟨0, fun _ _ _ => rfl⟩, fun _ _ _ => by simp only [Pi.zero_apply, mul_zero]⟩
  add_mem' := by
    rintro f f' ⟨⟨m, hm⟩, hf⟩ ⟨⟨m', hm'⟩, hf'⟩
    refine ⟨⟨max m m', fun κ hκ g => ?_⟩, fun b g hb => ?_⟩
    · have le : ∀ l ≤ max m m', WithZero.exp (-((max m m' : ℕ) : ℤ)) ≤ WithZero.exp (-(l : ℤ)) :=
        fun l hl => WithZero.exp_le_exp.2 (by omega)
      simp only [Pi.add_apply, hm κ (fun i j => (hκ i j).trans (le m (le_max_left _ _))) g,
        hm' κ (fun i j => (hκ i j).trans (le m' (le_max_right _ _))) g]
    · simp only [Pi.add_apply, hf b g hb, hf' b g hb, mul_add]
  smul_mem' c f hf := ⟨⟨hf.1.choose, fun κ hκ g => by
    simp only [Pi.smul_apply, hf.1.choose_spec κ hκ g]⟩, fun b g hb => by
    simp only [Pi.smul_apply, smul_eq_mul, hf.2 b g hb]; ring⟩

/-- `GL_n(O)` for the valuation ring `O` of `v`.
See more: laumon-1987-fourier-weil, (3.1.3.3).
Catalogue: rt-def-unramified-principal-series-representation-satake-parameters. -/
def integralPoints (v : Valuation K ℤᵐ⁰) : Subgroup (GL (Fin n) K) :=
  (GeneralLinearGroup.map v.integer.subtype).range

/-- `W / W'` is an unramified irreducible subquotient `π(a)` of the principal series: `W' < W ⊆ Ind`
are right-stable, no stable subspace lies strictly between them, and `W / W'` has a nonzero
`GL_n(O)`-fixed vector.
See more: laumon-1987-fourier-weil, (3.1.3.3).
Catalogue: rt-def-unramified-principal-series-representation-satake-parameters. -/
def IsUnramifiedConstituent (v : Valuation K ℤᵐ⁰) (a : Fin n → Eˣ) (s : Eˣ)
    (W' W : Submodule E (GL (Fin n) K → E)) : Prop :=
  W'.IsRightTranslationStable ∧ W.IsRightTranslationStable ∧ W' < W ∧
    W ≤ unramifiedPrincipalSeries v a s ∧
    (∀ U : Submodule E _, U.IsRightTranslationStable → W' ≤ U → U ≤ W → U = W' ∨ U = W) ∧
    ∃ f ∈ W, f ∉ W' ∧ ∀ κ ∈ integralPoints v, (fun g => f (g * κ)) - f ∈ W'

/-- The multiset `t` of `n` units is a Satake parameter of `ρ`: `t = {a₁, …, aₙ}` with `ρ ≅ π(a)`,
i.e. some unramified constituent `W / W'` maps onto `ρ` equivariantly with kernel `W'`.
See more: laumon-1987-fourier-weil, (3.1.3.3).
Catalogue: rt-def-unramified-principal-series-representation-satake-parameters. -/
def IsSatakeParameter (v : Valuation K ℤᵐ⁰) (s : Eˣ) {V : Type*} [AddCommGroup V] [Module E V]
    (ρ : Representation E (GL (Fin n) K) V) (t : Multiset Eˣ) : Prop :=
  ∃ a : Fin n → Eˣ, Finset.univ.val.map a = t ∧ ∃ W' W, IsUnramifiedConstituent v a s W' W ∧
    ∃ φ : W →ₗ[E] V, Function.Surjective φ ∧ (∀ f : W, φ f = 0 ↔ (f : GL (Fin n) K → E) ∈ W') ∧
      ∀ (h : GL (Fin n) K) (f f' : W), (∀ g, f'.1 g = f.1 (g * h)) → φ f' = ρ h (φ f)

end Matrix.GeneralLinearGroup

namespace FunctionField

open Matrix.GeneralLinearGroup

variable (k F : Type*) [Field k] [Field F] [Algebra k F] (E)

/-- Normalisations at every place `x`: a `ℤᵐ⁰`-valuation of `K_x` equivalent to the canonical one
with a uniformizer of value `exp (-1)`, and a square root `√q_x ∈ E` of the residue cardinality.
See more: fgv-whittaker-patterns, §10.2, unnumbered.
Catalogue: rt-def-satake-parameters. -/
structure PlaceNormalization where
  /-- The normalised valuation of `K_x`, `ord_x = -log ∘ val x`. -/
  val : ∀ x : Place k F, Valuation x.Completion ℤᵐ⁰
  isEquiv : ∀ x : Place k F, (val x).IsEquiv (Valued.v : Valuation x.Completion x.1.ValueGroup)
  exists_uniformizer : ∀ x : Place k F, ∃ π, val x π = WithZero.exp (-1)
  /-- The chosen square root `√q_x ∈ E` of the residue cardinality `q_x`. -/
  sqrtq : Place k F → Eˣ
  sqrtq_sq : ∀ x : Place k F, (sqrtq x : E) ^ 2 = x.residueCard

variable {k F E}

/-- `Γ` is the Satake collection `Γ_π = (s_x)_x` of `π = ⊗'_x π_x`: at each place `x`, `Γ x` is the
Satake parameter of the local component `ρ x` of `GL_n(K_x)`.
See more: fgv-whittaker-patterns, §10.2, unnumbered.
Catalogue: rt-def-satake-parameters. -/
def IsSatakeCollection {n : ℕ} (N : PlaceNormalization E k F) {V : Place k F → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module E (V x)]
    (ρ : ∀ x : Place k F, Representation E (GL (Fin n) x.Completion) (V x))
    (Γ : Place k F → Multiset Eˣ) : Prop :=
  ∀ x, IsSatakeParameter (N.val x) (N.sqrtq x) (ρ x) (Γ x)

end FunctionField

namespace Matrix.GeneralLinearGroup

variable {A : Type*} [CommRing A] {n : ℕ}

/-- `u` lies in the unipotent radical `N_r` of the standard parabolic of type `(r, n - r)`.
See more: fgv-whittaker-patterns, §10.5, unnumbered.
Catalogue: rt-con-automorphic-function-attached-cuspidal-unramified-representa. -/
def IsInUnipotentRadical (r : ℕ) (u : GL (Fin n) A) : Prop :=
  ∀ i j : Fin n, (u : Matrix (Fin n) (Fin n) A) i j =
    if i = j then 1 else if (i : ℕ) < r ∧ r ≤ j then u i j else 0

/-- `f` is cuspidal for the embedding `ι : F → A`: for `0 < r < n` and every `g`, `y ↦ f(y g)` on
`N_r(A)` vanishes in the coinvariants of the locally constant left-`N_r(F)`-invariant functions,
i.e. its constant term `∫_{N_r(F)\N_r(A)} f(y g) dy` is `0` (for `char E = 0`).
See more: fgv-whittaker-patterns, §10.5, unnumbered.
Catalogue: rt-con-automorphic-function-attached-cuspidal-unramified-representa. -/
def IsCuspidal [TopologicalSpace A] {F : Type*} [Field F] (ι : F →+* A) (f : GL (Fin n) A → E) :
    Prop :=
  ∀ r, 0 < r → r < n → ∀ g, ∃ (m : ℕ) (ψ : Fin m → GL (Fin n) A → E) (u : Fin m → GL (Fin n) A),
    (∀ j, IsLocallyConstant (ψ j) ∧ IsInUnipotentRadical r (u j) ∧ ∀ γ y, IsInUnipotentRadical r γ →
      IsInUnipotentRadical r y → ψ j (GeneralLinearGroup.map ι γ * y) = ψ j y) ∧
    ∀ y, IsInUnipotentRadical r y → f (y * g) = ∑ j, (ψ j y - ψ j (y * u j))

end Matrix.GeneralLinearGroup

namespace FunctionField

open Matrix.GeneralLinearGroup

variable (k F : Type*) [Field k] [Field F] [Algebra k F] (E) (n : ℕ)

/-- An unramified cuspidal automorphic representation `π` of `GL_n(A)`, as its space of functions
(through the diagonal `F → A`): left `GL_n(F)`-invariant, smooth, cuspidal, right-stable and
irreducible, with a nonzero `GL_n(O)`-fixed vector (a function on `Bun_n(F_q)`).
See more: fgv-whittaker-patterns, §10.5, unnumbered.
Catalogue: rt-con-automorphic-function-attached-cuspidal-unramified-representa. -/
structure UnramifiedCuspidalAutomorphicRep where
  /-- The diagonal embedding `F → A`, `c ↦ (c)_x`. -/
  diag : F →+* AdeleRing k F
  diag_apply : ∀ (c : F) (x : Place k F), diag c x = (c : x.Completion)
  /-- The space of functions on `GL_n(A)` realising `π`. -/
  carrier : Submodule E (GL (Fin n) (AdeleRing k F) → E)
  automorphic : ∀ f ∈ carrier, ∀ (γ : GL (Fin n) F) g, f (GeneralLinearGroup.map diag γ * g) = f g
  smooth : ∀ f ∈ carrier, IsLocallyConstant f
  cuspidal : ∀ f ∈ carrier, IsCuspidal diag f
  stable : carrier.IsRightTranslationStable
  irreducible : carrier ≠ ⊥ ∧ ∀ U ≤ carrier, U.IsRightTranslationStable → U = ⊥ ∨ U = carrier
  unramified : ∃ f ∈ carrier, f ≠ 0 ∧
    ∀ κ ∈ (GeneralLinearGroup.map (integralAdeles k F).subtype).range, ∀ g, f (g * κ) = f g

variable {k F E n}

/-- `f_π`: the fixed choice of nonzero `GL_n(O)`-invariant function in `π` (unique up to scalar).
See more: fgv-whittaker-patterns, §10.5, unnumbered.
Catalogue: rt-con-automorphic-function-attached-cuspidal-unramified-representa. -/
def UnramifiedCuspidalAutomorphicRep.attachedFunction
    (π : UnramifiedCuspidalAutomorphicRep E k F n) : GL (Fin n) (AdeleRing k F) → E :=
  Classical.choose π.unramified

end FunctionField

/-- `H_n ⊆ GL_2(K)` (`n ≥ 1`): the matrices `[[1 + tⁿ a, t⁻ⁿ b], [0, 1]]` with `a, b ∈ O`, i.e.
`I°_n ∩` the mirabolic subgroup.
See more: raskin-w-algebras-whittaker, Remark 2.7.6, footnote 20.
Catalogue: rt-def-subgroups-h-n-beraldo-gaitsgory. -/
def Matrix.GeneralLinearGroup.mirabolicLevelSubgroup (v : Valuation K ℤᵐ⁰) (n : ℕ) (hn : 1 ≤ n) :
    Subgroup (GL (Fin 2) K) where
  carrier := {g | g 1 0 = 0 ∧ g 1 1 = 1 ∧ v (g 0 0 - 1) ≤ WithZero.exp (-(n : ℤ)) ∧
    v (g 0 1) ≤ WithZero.exp (n : ℤ)}
  one_mem' := by
    simp only [Fin.isValue, WithZero.exp_neg, Set.mem_ofPred_eq, Units.val_one, ne_eq,
      one_ne_zero, not_false_eq_true, one_apply_ne, one_apply_eq, sub_self, map_zero, zero_le,
      zero_ne_one, and_self]
  mul_mem' := by
    rintro g h ⟨g10, g11, g00, g01⟩ ⟨h10, h11, h00, h01⟩
    have hv : ∀ x : K, v (x - 1) ≤ WithZero.exp (-(n : ℤ)) → v x ≤ 1 := fun x hx => by
      rw [show x = (x - 1) + 1 by ring]
      exact v.map_add_le (hx.trans (show WithZero.exp (-(n : ℤ)) ≤ WithZero.exp 0 from
        WithZero.exp_le_exp.2 (by omega))) (by simp only [map_one, Std.le_refl])
    have e : ∀ i j, (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := fun i j => by
      simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, Fin.isValue]
    refine ⟨by simp only [Fin.isValue, e, g10, zero_mul, h10, mul_zero, add_zero],
      by simp only [Fin.isValue, e, g10, zero_mul, g11, h11, mul_one, zero_add], ?_, ?_⟩
    · rw [e, h10, mul_zero, add_zero, show g 0 0 * h 0 0 - 1 = (g 0 0 - 1) * h 0 0 + (h 0 0 - 1)
        by ring]
      exact v.map_add_le ((map_mul v _ _).trans_le ((mul_le_mul' g00 (hv _ h00)).trans_eq
        (mul_one _))) h00
    · rw [e, h11, mul_one]
      exact v.map_add_le ((map_mul v _ _).trans_le ((mul_le_mul' (hv _ g00) h01).trans_eq
        (one_mul _))) g01
  inv_mem' := by
    rintro g ⟨g10, g11, g00, g01⟩
    have hg : v (g 0 0) = 1 := by
      rw [show g 0 0 = 1 + (g 0 0 - 1) by ring]
      exact v.map_one_add_of_lt (g00.trans_lt (show WithZero.exp (-(n : ℤ)) < WithZero.exp 0 from
        WithZero.exp_lt_exp.2 (by omega)))
    have hg0 : g 0 0 ≠ 0 := fun h => by
      simp only [Fin.isValue, h, map_zero, zero_ne_one] at hg
    have key : ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        (g 0 0)⁻¹ • !![1, -g 0 1; 0, g 0 0] := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
        Ring.inverse_eq_inv]
      simp only [Fin.isValue, g11, mul_one, g10, mul_zero, sub_zero, neg_zero, smul_of, smul_cons,
        smul_eq_mul, mul_neg, smul_empty]
    have h00 : g⁻¹ 0 0 = (g 0 0)⁻¹ := by
      rw [key]
      simp only [Fin.isValue, smul_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        smul_eq_mul, mul_one]
    have h01 : g⁻¹ 0 1 = -((g 0 0)⁻¹ * g 0 1) := by
      rw [key]
      simp only [Fin.isValue, smul_apply, of_apply, cons_val', cons_val_one, cons_val_fin_one,
        cons_val_zero, smul_eq_mul, mul_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
      rw [key]
      simp only [Fin.isValue, smul_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        cons_val_one, smul_eq_mul, mul_zero]
    · change ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 1 = 1
      rw [key]
      simp only [Fin.isValue, smul_apply, of_apply, cons_val', cons_val_one, cons_val_fin_one,
        smul_eq_mul, ne_eq, hg0, not_false_eq_true, inv_mul_cancel₀]
    · rw [h00, show (g 0 0)⁻¹ - 1 = (g 0 0)⁻¹ * -(g 0 0 - 1) by
        rw [mul_neg, mul_sub, inv_mul_cancel₀ hg0, mul_one, neg_sub], map_mul, Valuation.map_neg,
        map_inv₀, hg, inv_one, one_mul]
      exact g00
    · rw [h01, Valuation.map_neg, map_mul, map_inv₀, hg, inv_one, one_mul]
      exact g01

/-- `f_π(τ) = φ_π(g) (c i + d)^k` for `g = [[a, b], [c, d]] ∈ SL_2(ℝ)` with `g i = τ`
(`g` the Borel section `τ = x + iy ↦ [[√y, x/√y], [0, 1/√y]]`, Mathlib's
`UpperHalfPlane.toSL2R`, carrying `i` to `τ`), for a function `φ_π` on `SL_2(ℝ)` of
`SO_2`-weight `k`.
See more: frenkel-lectures-langlands-cft, p. 21, prose.
Catalogue: rt-con-function-f-upper-half-plane-attached. -/
def UpperHalfPlane.ofSLTwoFunction (k : ℤ) (φ : SL(2, ℝ) → ℂ) (τ : UpperHalfPlane) : ℂ :=
  φ τ.toSL2R * UpperHalfPlane.denom τ.toSL2R Complex.I ^ k
