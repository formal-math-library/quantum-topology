import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section

open MeasureTheory Matrix
open scoped ContDiff Distributions

namespace Real.GLTwo

/-- The entries of invertible `2 × 2` real matrices: the chart `det ≠ 0` of `G_R`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 82).
Catalogue: nt-def-left-and-right-translation-f-f-of-a-smooth-function-by-a-com. -/
def invertibleCoords : Set (Fin 2 → Fin 2 → ℝ) :=
  {A | Matrix.det (A : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0}

/-- `C^∞(G_R)`: `f = F ∘ (entries)` for some `F` that is `C^∞` on `det ≠ 0`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 82).
Catalogue: nt-def-left-and-right-translation-f-f-of-a-smooth-function-by-a-com. -/
def smoothFunctions : Submodule ℂ (GL (Fin 2) ℝ → ℂ) where
  carrier := {f | ∃ F : (Fin 2 → Fin 2 → ℝ) → ℂ, ContDiffOn ℝ ∞ F invertibleCoords ∧
    ∀ g : GL (Fin 2) ℝ, f g = F (g : Matrix (Fin 2) (Fin 2) ℝ)}
  zero_mem' := ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩
  add_mem' := fun ⟨F, hF, hf⟩ ⟨G, hG, hg⟩ =>
    ⟨F + G, hF.add hG, fun g => congrArg₂ (· + ·) (hf g) (hg g)⟩
  smul_mem' c _ := fun ⟨F, hF, hf⟩ => ⟨c • F, hF.const_smul c, fun g => congrArg (c • ·) (hf g)⟩

/-- `f ↦ f ∘ φ` on `C^∞(G_R)`, for `φ` given in entries by a map `Φ`, `C^∞` on `det ≠ 0`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 82).
Catalogue: nt-def-left-and-right-translation-f-f-of-a-smooth-function-by-a-com. -/
def smoothPullback (φ : GL (Fin 2) ℝ → GL (Fin 2) ℝ) (Φ : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ invertibleCoords) (hS : Set.MapsTo Φ invertibleCoords invertibleCoords)
    (hφ : ∀ g, ((φ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Φ g) :
    smoothFunctions →ₗ[ℂ] smoothFunctions where
  toFun f := ⟨f.1 ∘ φ, by
    obtain ⟨F, hF, hf⟩ := f.2
    exact ⟨F ∘ Φ, hF.comp hΦ hS, fun g => by rw [Function.comp_apply, hf, hφ]; rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ρ(g)f(h) = f(hg)` on `C^∞(G_R)`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 82).
Catalogue: nt-def-left-and-right-translation-f-f-of-a-smooth-function-by-a-com. -/
def rightMul (g : GL (Fin 2) ℝ) : smoothFunctions →ₗ[ℂ] smoothFunctions :=
  smoothPullback (· * g)
    (fun A => (Matrix.of A * (g : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
    (ContDiff.contDiffOn <| contDiff_pi.2 fun i => contDiff_pi.2 fun j => by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]; fun_prop)
    (fun A (hA : Matrix.det _ ≠ 0) => show Matrix.det (_ * _) ≠ 0 by
      rw [Matrix.det_mul]; exact mul_ne_zero hA (Matrix.GeneralLinearGroup.det g).ne_zero)
    fun _ => rfl

/-- `λ(g⁻¹)f(h) = f(gh)` on `C^∞(G_R)`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 82).
Catalogue: nt-def-left-and-right-translation-f-f-of-a-smooth-function-by-a-com. -/
def leftMul (g : GL (Fin 2) ℝ) : smoothFunctions →ₗ[ℂ] smoothFunctions :=
  smoothPullback (g * ·)
    (fun A => ((g : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.of A : Matrix (Fin 2) (Fin 2) ℝ))
    (ContDiff.contDiffOn <| contDiff_pi.2 fun i => contDiff_pi.2 fun j => by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]; fun_prop)
    (fun A (hA : Matrix.det _ ≠ 0) => show Matrix.det (_ * _) ≠ 0 by
      rw [Matrix.det_mul]; exact mul_ne_zero (Matrix.GeneralLinearGroup.det g).ne_zero hA)
    fun _ => rfl

/-- `φ̌(h) = φ(h⁻¹)` on `C^∞(G_R)`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 82).
Catalogue: nt-def-left-and-right-translation-f-f-of-a-smooth-function-by-a-com. -/
def inversion : smoothFunctions →ₗ[ℂ] smoothFunctions :=
  smoothPullback (·⁻¹) (fun A => ((Matrix.of A)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ))
    (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
      refine ContDiffOn.mul (ContDiffOn.inv (ContDiff.contDiffOn ?_) fun A hA => hA)
        (ContDiff.contDiffOn ?_)
      · simp only [Matrix.det_fin_two, Matrix.of_apply]; fun_prop
      · fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.adjugate_fin_two,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] <;> fun_prop)
    (fun A (hA : Matrix.det _ ≠ 0) => show Matrix.det (_⁻¹) ≠ 0 by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hA)
    fun g => Matrix.coe_units_inv g

/-- `f` has a `C^∞` expression in the entries whose derivatives of order `≤ N` have norm `≤ 1`
on `K`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 82).
Catalogue: nt-def-left-and-right-translation-f-f-of-a-smooth-function-by-a-com. -/
def DerivBoundedOn (f : GL (Fin 2) ℝ → ℂ) (K : Set (GL (Fin 2) ℝ)) (N : ℕ) : Prop :=
  ∃ F : (Fin 2 → Fin 2 → ℝ) → ℂ, ContDiffOn ℝ ∞ F invertibleCoords ∧
    (∀ g : GL (Fin 2) ℝ, f g = F (g : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ∀ k ≤ N, ∀ g ∈ K, ‖iteratedFDeriv ℝ k F (g : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1

/-- A compactly supported distribution on `G_R`: a linear form on `C^∞(G_R)` bounded by `C` on the
`f` whose derivatives of order `≤ N` are `≤ 1` on a compact `K` (continuity for the `C^∞` topology).
See more: jacquet-langlands-gl2, §5, unnumbered (p. 82).
Catalogue: nt-def-left-and-right-translation-f-f-of-a-smooth-function-by-a-com. -/
structure CompactlySupportedDistribution where
  /-- The linear form `f ↦ μ(f)`. -/
  toLinearMap : smoothFunctions →ₗ[ℂ] ℂ
  /-- The order-`N` bound on a compact `K`. -/
  exists_bound : ∃ (K : Set (GL (Fin 2) ℝ)) (N : ℕ) (C : ℝ), IsCompact K ∧
    ∀ f : smoothFunctions, DerivBoundedOn f K N → ‖toLinearMap f‖ ≤ C

namespace CompactlySupportedDistribution

/-- `λ(μ)f(g) = μ̌(ρ(g)f) = μ(h ↦ f(h⁻¹g))`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 82).
Catalogue: nt-def-left-and-right-translation-f-f-of-a-smooth-function-by-a-com. -/
def leftTranslate (μ : CompactlySupportedDistribution) (f : smoothFunctions) (g : GL (Fin 2) ℝ) :
    ℂ :=
  μ.toLinearMap (inversion (rightMul g f))

/-- `ρ(μ)f(g) = μ(λ(g⁻¹)f) = μ(h ↦ f(gh))`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 82).
Catalogue: nt-def-left-and-right-translation-f-f-of-a-smooth-function-by-a-com. -/
def rightTranslate (μ : CompactlySupportedDistribution) (f : smoothFunctions) (g : GL (Fin 2) ℝ) :
    ℂ :=
  μ.toLinearMap (leftMul g f)

end CompactlySupportedDistribution

/-- `O(2, ℝ) ⊆ G_R`: the image of the unitary (`Aᵀ A = 1`) real matrices.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-the-algebra-h1-of-smooth-compactly-supported-o-2-r-finite-fu. -/
def orthogonal : Subgroup (GL (Fin 2) ℝ) :=
  (Unitary.toUnits (R := Matrix (Fin 2) (Fin 2) ℝ)).range

/-- `SO(2, ℝ) = O(2, ℝ) ∩ SL(2, ℝ)`, the rotations.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 81).
Catalogue: nt-not-character-of-the-circle-group. -/
def specialOrthogonal : Subgroup (GL (Fin 2) ℝ) :=
  orthogonal ⊓ (Matrix.GeneralLinearGroup.det).ker

/-- `κ_n`: the rotation `[[cos θ, sin θ], [-sin θ, cos θ]]` goes to `e^{inθ} = (cos θ + i sin θ)^n`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 81).
Catalogue: nt-not-character-of-the-circle-group. -/
def circleCharacter (n : ℤ) : specialOrthogonal →* ℂ where
  toFun k := (((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
    ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * Complex.I) ^ n
  map_one' := by
    simp only [OneMemClass.coe_one, Fin.isValue, Units.val_one, Matrix.one_apply_eq,
      Complex.ofReal_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      Complex.ofReal_zero, zero_mul, add_zero, one_zpow]
  map_mul' k l := by
    obtain ⟨hu, hl⟩ := Subgroup.mem_inf.1 l.2
    obtain ⟨u, hu⟩ := MonoidHom.mem_range.1 hu
    set L : Matrix (Fin 2) (Fin 2) ℝ := ((l : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) with hL
    have hO : star L * L = 1 := by
      rw [show L = u from (congrArg Units.val hu).symm]; exact Unitary.star_mul_self_of_mem u.2
    have hd : L.det = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hl)
    have h1 := congrFun (congrFun hO 0) 0
    have h2 := congrFun (congrFun hO 1) 1
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq] at h1 h2
    rw [Matrix.det_fin_two] at hd
    have s1 : (L 0 0 - L 1 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (L 0 0 - L 1 1), sq_nonneg (L 0 1 + L 1 0)]
    have s2 : (L 0 1 + L 1 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (L 0 0 - L 1 1), sq_nonneg (L 0 1 + L 1 0)]
    have e1 : L 1 1 = L 0 0 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 s1]
    have e2 : L 1 0 = -L 0 1 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 s2]
    rw [← mul_zpow]; congr 1
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have e1' : ((l : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = L 0 0 := e1
    have e2' : ((l : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -L 0 1 := e2
    simp only [e1', e2', hL]
    apply Complex.ext <;>
      simp only [Fin.isValue, mul_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.neg_re, Complex.I_re, Complex.add_im, Complex.mul_im, zero_mul, add_zero,
        Complex.I_im, mul_one, sub_self, zero_add, Complex.neg_im, neg_zero]
    ring

/-- `κ_n` on `𝔰𝔬(2)`: `[[0, t], [-t, 0]] ↦ int`, the derivative of `θ ↦ e^{inθ}` at `0`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 81).
Catalogue: nt-not-character-of-the-circle-group. -/
def circleLieCharacter (n : ℤ) : LieAlgebra.Orthogonal.so (Fin 2) ℝ →ₗ[ℝ] ℂ where
  toFun Y := n * Complex.I * ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)
  map_add' Y Z := by
    simp only [Fin.isValue, AddMemClass.coe_add, Matrix.add_apply, Complex.ofReal_add]; ring
  map_smul' c Y := by
    simp only [Fin.isValue, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      RingHom.id_apply, Complex.real_smul]; ring

/-- Compactly supported `C^∞` functions on `G_R`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-the-algebra-h1-of-smooth-compactly-supported-o-2-r-finite-fu. -/
def testFunctions : Submodule ℂ (GL (Fin 2) ℝ → ℂ) :=
  smoothFunctions ⊓
    { carrier := {f | HasCompactSupport f}
      zero_mem' := HasCompactSupport.zero
      add_mem' := HasCompactSupport.add
      smul_mem' := fun _ _ hf => hf.smul_left }

/-- The span of the two-sided `O(2, ℝ)`-translates `g ↦ f(k₁ g k₂)` of `f`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-the-algebra-h1-of-smooth-compactly-supported-o-2-r-finite-fu. -/
def biTranslates (f : GL (Fin 2) ℝ → ℂ) : Submodule ℂ (GL (Fin 2) ℝ → ℂ) :=
  Submodule.span ℂ (Set.range fun k : orthogonal × orthogonal => fun g => f (k.1 * g * k.2))

/-- `f` is `O(2, ℝ)`-finite on both sides: `biTranslates f` is finite-dimensional.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-the-algebra-h1-of-smooth-compactly-supported-o-2-r-finite-fu. -/
def orthogonalFinite : Submodule ℂ (GL (Fin 2) ℝ → ℂ) where
  carrier := {f | FiniteDimensional ℂ (biTranslates f)}
  zero_mem' := Submodule.finiteDimensional_of_le (S₂ := ⊥)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => zero_mem _))
  add_mem' {f h} (_ : FiniteDimensional ℂ (biTranslates f))
      (_ : FiniteDimensional ℂ (biTranslates h)) :=
    Submodule.finiteDimensional_of_le (S₂ := biTranslates f ⊔ biTranslates h)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
        show (fun g => f (k.1 * g * k.2)) + (fun g => h (k.1 * g * k.2)) ∈ _ from
          Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)))
  smul_mem' c f (_ : FiniteDimensional ℂ (biTranslates f)) :=
    Submodule.finiteDimensional_of_le (S₂ := biTranslates f)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
        show c • (fun g => f (k.1 * g * k.2)) ∈ _ from
          Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)))

/-- `H₁`: `C^∞`, compactly supported, `O(2, ℝ)`-finite on both sides.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-the-algebra-h1-of-smooth-compactly-supported-o-2-r-finite-fu. -/
def hOne : Submodule ℂ (GL (Fin 2) ℝ → ℂ) := testFunctions ⊓ orthogonalFinite

/-- `H₂`: finite sums of matrix elements `u ↦ φ(σ(u)w)` of continuous finite-dimensional
irreducible representations `σ` of `O(2, ℝ)`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-the-algebra-h2-of-finite-sums-of-matrix-elements-of-o-2-r. -/
def hTwo : Submodule ℂ (orthogonal → ℂ) :=
  Submodule.span ℂ {ξ | ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (σ : Representation ℂ orthogonal W) (w : W) (φ : Module.Dual ℂ W), FiniteDimensional ℂ W ∧
    σ.IsIrreducible ∧ (∀ w' (φ' : Module.Dual ℂ W), Continuous fun u => φ' (σ u w')) ∧
    ξ = fun u => φ (σ u w)}

/-- `H_R = H₁ ⊕ H₂`, `(f, ξ)` standing for `f(g) dg + ξ(u) du`; product `heckeMul`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-hecke-algebra-12. -/
def heckeAlgebra : Submodule ℂ ((GL (Fin 2) ℝ → ℂ) × (orthogonal → ℂ)) := hOne.prod hTwo

/-- The image `ǎ` of the measure `a` under `g ↦ g⁻¹` (`G_R` is unimodular).
See more: jacquet-langlands-gl2, §5, unnumbered (p. 78).
Catalogue: nt-def-contragredient-representation-4. -/
def heckeCheck (a : (GL (Fin 2) ℝ → ℂ) × (orthogonal → ℂ)) :
    (GL (Fin 2) ℝ → ℂ) × (orthogonal → ℂ) :=
  (fun g => a.1 g⁻¹, fun u => a.2 u⁻¹)

/-- `ξ_σ(u) = dim(σ) · tr σ(u⁻¹)` on `O(2, ℝ)`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-elementary-idempotents-of-hr. -/
def characterIdempotent {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ orthogonal W) (u : orthogonal) : ℂ :=
  Module.finrank ℂ W * LinearMap.trace ℂ W (σ u⁻¹)

/-- `ξ = Σ_i ξ_{σ_i}`, `σ_i` pairwise inequivalent continuous finite-dimensional irreducible
representations of `O(2, ℝ)`: an elementary idempotent (of `H_R`, as `(0, ξ)`).
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-elementary-idempotents-of-hr. -/
def IsElementaryIdempotent (ξ : orthogonal → ℂ) : Prop :=
  ∃ (r : ℕ) (W : Fin r → Type) (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, Module ℂ (W i))
    (σ : ∀ i, Representation ℂ orthogonal (W i)),
    (∀ i, FiniteDimensional ℂ (W i) ∧ (σ i).IsIrreducible ∧
      ∀ w (φ : Module.Dual ℂ (W i)), Continuous fun u => φ (σ i u w)) ∧
    Pairwise (fun i j => IsEmpty ((σ i).Equiv (σ j))) ∧ ξ = ∑ i, characterIdempotent (σ i)

/-- The chart `det ≠ 0` of `G_R` as an open set, the domain of Mathlib's distributions `𝓓'(Ω, ℂ)`
used in (5.3).
See more: jacquet-langlands-gl2, conditions (5.1)-(5.3) (p. 77).
Catalogue: nt-def-admissible-representation-9. -/
def invertibleOpens : TopologicalSpace.Opens (Fin 2 → Fin 2 → ℝ) :=
  ⟨invertibleCoords,
    isOpen_ne_fun (continuous_id.matrix_det (n := Fin 2) (R := ℝ)) continuous_const⟩

variable [MeasurableSpace (GL (Fin 2) ℝ)]

open Classical in
/-- The normalised Haar measure `du` on `O(2, ℝ)` for the Borel σ-algebra (chosen; `0` if none).
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-the-algebra-h2-of-finite-sums-of-matrix-elements-of-o-2-r. -/
def orthogonalHaar [BorelSpace (GL (Fin 2) ℝ)] : Measure orthogonal :=
  if h : ∃ ν : Measure orthogonal, ν.IsHaarMeasure ∧ ν Set.univ = 1 then h.choose else 0

variable [BorelSpace (GL (Fin 2) ℝ)]

/-- `ξ ∗ f (g) = ∫_{O(2,ℝ)} ξ(u) f(u⁻¹g) du`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-the-algebra-h2-of-finite-sums-of-matrix-elements-of-o-2-r. -/
def orthogonalConvLeft (ξ : orthogonal → ℂ) (f : GL (Fin 2) ℝ → ℂ) : GL (Fin 2) ℝ → ℂ :=
  fun g => ∫ u, ξ u * f ((u : GL (Fin 2) ℝ)⁻¹ * g) ∂orthogonalHaar

/-- `f ∗ ξ (g) = ∫_{O(2,ℝ)} f(gu⁻¹) ξ(u) du`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-the-algebra-h2-of-finite-sums-of-matrix-elements-of-o-2-r. -/
def orthogonalConvRight (f : GL (Fin 2) ℝ → ℂ) (ξ : orthogonal → ℂ) : GL (Fin 2) ℝ → ℂ :=
  fun g => ∫ u, f (g * (u : GL (Fin 2) ℝ)⁻¹) * ξ u ∂orthogonalHaar

/-- Convolution of the measures `f₁ dg + ξ₁ du` and `f₂ dg + ξ₂ du` (`dg = μ`, Haar in `HeckeRep`).
See more: jacquet-langlands-gl2, §5, unnumbered (p. 77).
Catalogue: nt-def-hecke-algebra-12. -/
def heckeMul (μ : Measure (GL (Fin 2) ℝ)) (a b : (GL (Fin 2) ℝ → ℂ) × (orthogonal → ℂ)) :
    (GL (Fin 2) ℝ → ℂ) × (orthogonal → ℂ) :=
  (heckeConvolution μ a.1 b.1 + orthogonalConvLeft a.2 b.1 + orthogonalConvRight a.1 b.2,
    heckeConvolution orthogonalHaar a.2 b.2)

/-- A representation of `H_R` on `V`: linear, multiplicative wherever `heckeMul μ a b ∈ H_R`, for a
Haar measure `μ = dg` on the Borel σ-algebra of `G_R`.
See more: jacquet-langlands-gl2, conditions (5.1)-(5.3) (p. 77).
Catalogue: nt-def-admissible-representation-9. -/
structure HeckeRep (μ : Measure (GL (Fin 2) ℝ)) [μ.IsHaarMeasure] (V : Type*) [AddCommGroup V]
    [Module ℂ V] where
  /-- The action `a ↦ π(a)`. -/
  act : heckeAlgebra →ₗ[ℂ] Module.End ℂ V
  /-- `π(a ∗ b) = π(a) π(b)` whenever `a ∗ b ∈ H_R` (always: catalogued). -/
  map_mul (a b : heckeAlgebra) (hab : heckeMul μ a b ∈ heckeAlgebra) : act ⟨_, hab⟩ = act a * act b

namespace HeckeRep

variable {μ : Measure (GL (Fin 2) ℝ)} [μ.IsHaarMeasure] {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V']

/-- `π` admissible: (5.1) `V = Σ π(H₁)V`; (5.2) `π(ξ)V` finite-dimensional for elementary `ξ`;
(5.3) for `v ∈ π(ξ)V`, each coordinate of `f ↦ π(f)v` on `ξH₁ξ` extends to a distribution: there is
`T ∈ 𝓓'(Ω, ℂ)` (Mathlib's, `Ω = {det ≠ 0}`) with `ℓ(π(f)v) = T(φ) + i T(ψ)` whenever the real test
functions `φ, ψ` on `Ω` express `f = φ + iψ` in the entries.
See more: jacquet-langlands-gl2, conditions (5.1)-(5.3) (p. 77).
Catalogue: nt-def-admissible-representation-9. -/
def IsAdmissible (ρ : HeckeRep μ V) : Prop :=
  Module.IsNondegenerate (fun (f : hOne) (v : V) =>
    ρ.act ⟨(f.1, 0), Submodule.mem_prod.2 ⟨f.2, zero_mem _⟩⟩ v) ∧
  (∀ ξ : hTwo, IsElementaryIdempotent ξ → FiniteDimensional ℂ
    (LinearMap.range (ρ.act ⟨(0, ξ.1), Submodule.mem_prod.2 ⟨zero_mem _, ξ.2⟩⟩))) ∧
  ∀ ξ : hTwo, IsElementaryIdempotent ξ →
    ∀ v ∈ LinearMap.range (ρ.act ⟨(0, ξ.1), Submodule.mem_prod.2 ⟨zero_mem _, ξ.2⟩⟩),
    ∀ ℓ : Module.Dual ℂ V, ∃ T : 𝓓'(invertibleOpens, ℂ), ∀ h : GL (Fin 2) ℝ → ℂ, h ∈ hOne →
      ∀ hf : orthogonalConvRight (orthogonalConvLeft ξ h) ξ ∈ hOne,
      ∀ φ ψ : 𝓓(invertibleOpens, ℝ), (∀ g : GL (Fin 2) ℝ,
        orthogonalConvRight (orthogonalConvLeft ξ h) ξ g = φ (g : Matrix (Fin 2) (Fin 2) ℝ) +
          ψ (g : Matrix (Fin 2) (Fin 2) ℝ) * Complex.I) →
      ℓ (ρ.act ⟨(_, 0), Submodule.mem_prod.2 ⟨hf, zero_mem _⟩⟩ v) = T φ + T ψ * Complex.I

/-- `π'` on `V'` is contragredient to `π` via `B`: both admissible, `B` non-degenerate on both
sides, `⟨π(a)v, v'⟩ = ⟨v, π'(ǎ)v'⟩`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 78).
Catalogue: nt-def-contragredient-representation-4. -/
def IsContragredient (ρ : HeckeRep μ V) (ρ' : HeckeRep μ V') (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) : Prop :=
  ρ.IsAdmissible ∧ ρ'.IsAdmissible ∧ (∀ v, (∀ v', B v v' = 0) → v = 0) ∧
    (∀ v', (∀ v, B v v' = 0) → v' = 0) ∧ ∀ (a : heckeAlgebra) (ha : heckeCheck a ∈ heckeAlgebra)
      (v : V) (v' : V'), B (ρ.act a v) v' = B v (ρ'.act ⟨_, ha⟩ v')

/-- `c` is the matrix coefficient `g ↦ ⟨π(g)v, v'⟩`: continuous, `⟨π(f)v, v'⟩ = ∫ f(g) c(g) dg`
for `f ∈ H₁`, `dg = μ` a Haar measure on the Borel σ-algebra.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 78).
Catalogue: nt-con-matrix-coefficient. -/
def IsMatrixCoefficient (ρ : HeckeRep μ V) (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) (v : V) (v' : V')
    (c : GL (Fin 2) ℝ → ℂ) : Prop :=
  Continuous c ∧ ∀ f : hOne,
    B (ρ.act ⟨(f.1, 0), Submodule.mem_prod.2 ⟨f.2, zero_mem _⟩⟩ v) v' = ∫ g, f.1 g * c g ∂μ

open Classical in
/-- `g ↦ ⟨π(g)v, v'⟩`, the (unique) continuous matrix coefficient (chosen; `0` if none).
See more: jacquet-langlands-gl2, §5, unnumbered (p. 78).
Catalogue: nt-con-matrix-coefficient. -/
def matrixCoefficient (ρ : HeckeRep μ V) (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) (v : V) (v' : V') :
    GL (Fin 2) ℝ → ℂ :=
  if h : ∃ c, ρ.IsMatrixCoefficient B v v' c then h.choose else 0

end HeckeRep

end Real.GLTwo
