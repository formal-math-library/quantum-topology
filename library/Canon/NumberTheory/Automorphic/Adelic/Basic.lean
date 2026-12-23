import Canon.NumberTheory.GlobalField.Adele
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.UniformSpace.AbsoluteValue

open MeasureTheory Filter
open scoped ENNReal NNReal RestrictedProduct TensorProduct Topology

noncomputable section

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R]

/-- `n₀ = (1 1; 0 1)`, the standard generator of `N_F`: the value at `1` of Mathlib's
`upperRightHom : x ↦ (1 x; 0 1)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 275, prose.
Catalogue: nt-not-n0-standard-generator-of-the-unipotent-subgroup. -/
def unipotentGenerator : GL (Fin 2) R := upperRightHom 1

end Matrix.GeneralLinearGroup

namespace MeasureTheory

variable {G I : Type*} [Group G] [MeasurableSpace G] [Group I]

/-- The measurable `φ : G → ℂ` with `φ(γg) = φ(g)` for `γ ∈ Γ` and `φ(ι(a)g) = η(a)φ(g)`, whose
absolute value is bounded by the pull-back of a function in `Lᵖ(H\G, μ)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 261, prose.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 263, prose.
Catalogue: nt-def-the-hilbert-space-a-of-automorphic-forms-on-gf-ga-with-centr. -/
def equivariantLp (H Γ : Subgroup G) (ι : I →* G) (η : I →* Circle) (p : ℝ≥0∞)
    (μ : Measure (Quotient (QuotientGroup.rightRel H))) : Submodule ℂ (G → ℂ) where
  carrier := {φ | Measurable φ ∧ (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) ∧
    (∀ a g, φ (ι a * g) = η a * φ g) ∧
    ∃ Φ : Quotient (QuotientGroup.rightRel H) → ℝ, MemLp Φ p μ ∧
      ∀ g, ‖φ g‖ ≤ Φ (Quotient.mk _ g)}
  zero_mem' := ⟨measurable_const, fun _ _ _ => rfl,
    fun _ _ => by simp only [Pi.zero_apply, mul_zero], 0, MemLp.zero,
    fun _ => by simp only [Pi.zero_apply, norm_zero, le_refl]⟩
  add_mem' := by
    rintro φ ψ ⟨hφ, hφΓ, hφη, Φ, hΦ, hφΦ⟩ ⟨hψ, hψΓ, hψη, Ψ, hΨ, hψΨ⟩
    exact ⟨hφ.add hψ, fun γ hγ g => by simp only [Pi.add_apply, hφΓ γ hγ, hψΓ γ hγ],
      fun a g => by simp only [Pi.add_apply, hφη, hψη, mul_add], Φ + Ψ, hΦ.add hΨ,
      fun g => (norm_add_le _ _).trans (add_le_add (hφΦ g) (hψΨ g))⟩
  smul_mem' := by
    rintro c φ ⟨hφ, hφΓ, hφη, Φ, hΦ, hφΦ⟩
    refine ⟨hφ.const_smul c, fun γ hγ g => by simp only [Pi.smul_apply, hφΓ γ hγ],
      fun a g => by simp only [Pi.smul_apply, smul_eq_mul, hφη, mul_left_comm],
      fun q => ‖c‖ * Φ q, hΦ.const_mul _, fun g => ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, norm_mul] using
      mul_le_mul_of_nonneg_left (hφΦ g) (norm_nonneg c)

variable (Z : Subgroup G) (η : Z →* Circle) (μ : Measure (Quotient (QuotientGroup.rightRel Z)))

/-- `L¹(η)`: measurable `f` on `G` with `f(ag) = η⁻¹(a) f(g)` (`a ∈ Z`) and `|f|` integrable
on `Z\G` for `μ` (`G` locally compact unimodular, `Z` closed central, `μ` a Haar measure on
`Z\G`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 261, prose.
Catalogue: nt-def-the-convolution-algebra-l-1-of-a-locally-compact-unimodular. -/
abbrev centralCharL1 : Submodule ℂ (G → ℂ) := equivariantLp Z ⊥ Z.subtype η⁻¹ 1 μ

/-- The convolution `f₁ * f₂(g) = ∫_{Z\G} f₁(g h⁻¹) f₂(h) dh` of `L¹(η)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 261, prose.
Catalogue: nt-def-the-convolution-algebra-l-1-of-a-locally-compact-unimodular. -/
def centralCharConvolution (f₁ f₂ : G → ℂ) (g : G) : ℂ :=
  ∫ h, f₁ (g * (Quotient.out h)⁻¹) * f₂ (Quotient.out h) ∂μ

/-- The involution `f*(g) = conj f(g⁻¹)` of `L¹(η)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 261, prose.
Catalogue: nt-def-the-convolution-algebra-l-1-of-a-locally-compact-unimodular. -/
def centralCharInvolution (f : G → ℂ) (g : G) : ℂ := star (f g⁻¹)

/-- `μ` is the self-dual measure on `K` for the character `χ`: Fourier inversion holds at `0`,
`∫ (∫ χ(xy) f(y) dμ(y)) dμ(x) = f(0)` for every continuous `μ`-integrable `f` whose transform
`x ↦ ∫ χ(xy) f(y) dμ(y)` is `μ`-integrable. This fixes the normalisation of a Haar measure.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 265.
Catalogue: nt-def-tamagawa-measure. -/
def Measure.IsSelfDual {K : Type*} [Field K] [TopologicalSpace K] [MeasurableSpace K]
    (χ : K → Circle) (μ : Measure K) : Prop :=
  ∀ f : K → ℂ, Continuous f → Integrable f μ →
    Integrable (fun x => ∫ y, (χ (x * y) : ℂ) * f y ∂μ) μ →
    ∫ x, ∫ y, (χ (x * y) : ℂ) * f y ∂μ ∂μ = f 0

end MeasureTheory

namespace AutomorphicForm

open Matrix.GeneralLinearGroup

variable (F A : Type*) [Field F] [CommRing A] [Algebra F A]

/-- The subgroup `G_F Z_A` of `G_A = GL₂(A)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 263, prose.
Catalogue: nt-def-the-hilbert-space-a-of-automorphic-forms-on-gf-ga-with-centr. -/
abbrev gl2RationalCentre : Subgroup (GL (Fin 2) A) :=
  (map (n := Fin 2) (algebraMap F A)).range ⊔ (scalar (Fin 2)).range

/-- `A(η)`: measurable `φ` on `G_F\G_A` with `φ((a 0; 0 a)g) = η(a)φ(g)` (`a ∈ I = A^×`) and
`|φ|` square-integrable on `G_F Z_A\G_A` for `μ` (its invariant measure); `A(η) = 0` unless
`η|_{F^×} = 1`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 263, prose.
Catalogue: nt-def-the-hilbert-space-a-of-automorphic-forms-on-gf-ga-with-centr. -/
abbrev gl2L2 [MeasurableSpace (GL (Fin 2) A)] (η : Aˣ →* Circle)
    (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A)))) :
    Submodule ℂ (GL (Fin 2) A → ℂ) :=
  equivariantLp _ (map (n := Fin 2) (algebraMap F A)).range (scalar (Fin 2)) η 2 μ

/-- `A₀(η)`: the cusp forms in `A(η)`, those whose constant term `∫_{N_F\N_A} φ(ng) dn` is
defined and vanishes for almost all `g` (`ν` a Haar measure on `G_A`, `dx` one on `F\A`);
`n(x) = (1 x; 0 1)` is `upperRightHom x`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 263, prose.
Catalogue: nt-def-cuspidal-automorphic-form. -/
def gl2Cuspidal [MeasurableSpace (GL (Fin 2) A)] [MeasurableSpace A] (η : Aˣ →* Circle)
    (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))
    (ν : Measure (GL (Fin 2) A)) (dx : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup)) :
    Submodule ℂ (GL (Fin 2) A → ℂ) :=
  gl2L2 F A η μ ⊓
  { carrier := {φ | ∀ᵐ g ∂ν,
      Integrable (fun x : A ⧸ (algebraMap F A).range.toAddSubgroup =>
        φ (upperRightHom (Quotient.out x) * g)) dx ∧
      ∫ x, φ (upperRightHom (Quotient.out x) * g) ∂dx = 0}
    zero_mem' := by
      simp only [Set.mem_ofPred_eq]
      exact Eventually.of_forall fun _ =>
        ⟨integrable_zero _ _ _, by simp only [Pi.zero_apply, integral_zero]⟩
    add_mem' := fun {φ ψ} hφ hψ => by
      simp only [Set.mem_ofPred_eq] at *
      filter_upwards [hφ, hψ] with g h₁ h₂
      simp only [Pi.add_apply]
      exact ⟨h₁.1.add h₂.1, by rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2, add_zero]⟩
    smul_mem' := fun c φ hφ => by
      simp only [Set.mem_ofPred_eq] at *
      filter_upwards [hφ] with g h
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨h.1.const_mul c, by rw [integral_const_mul, h.2, mul_zero]⟩ }

variable (M : Type*) [Ring M] [Algebra F M]

/-- The subgroup `G'_F Z'_A` of `G'_A = (A ⊗_F M')^×`, `M'` a quaternion algebra over `F`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 264, prose.
Catalogue: nt-def-the-hilbert-space-a-of-automorphic-forms-on-g-f-g-a. -/
abbrev innerFormRationalCentre : Subgroup (A ⊗[F] M)ˣ :=
  (Units.map (Algebra.TensorProduct.includeRight : M →ₐ[F] A ⊗[F] M).toMonoidHom).range ⊔
    (Units.map
      (Algebra.TensorProduct.includeLeft (S := F) : A →ₐ[F] A ⊗[F] M).toMonoidHom).range

/-- `A'(η)`: measurable `φ` on `G'_F\G'_A` with `φ(ag) = η(a)φ(g)` (`a ∈ I`) and `|φ|`
square-integrable on `G'_F Z'_A\G'_A` for `μ`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 264, prose.
Catalogue: nt-def-the-hilbert-space-a-of-automorphic-forms-on-g-f-g-a. -/
abbrev innerFormL2 [MeasurableSpace (A ⊗[F] M)ˣ] (η : Aˣ →* Circle)
    (μ : Measure (Quotient (QuotientGroup.rightRel (innerFormRationalCentre F A M)))) :
    Submodule ℂ ((A ⊗[F] M)ˣ → ℂ) :=
  equivariantLp _
    (Units.map (Algebra.TensorProduct.includeRight : M →ₐ[F] A ⊗[F] M).toMonoidHom).range
    (Units.map
      (Algebra.TensorProduct.includeLeft (S := F) : A →ₐ[F] A ⊗[F] M).toMonoidHom) η 2 μ

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] (O : ∀ v, Subring (K v))

/-- The component `g ↦ g_v` of `GL₂(∏'_v K_v) → GL₂(K_v)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 265.
Catalogue: nt-def-tamagawa-measure. -/
abbrev gl2Component (v : V) : GL (Fin 2) (Πʳ v, [K v, O v]) →* GL (Fin 2) (K v) :=
  map (RestrictedProduct.evalRingHom K v)

open scoped Classical in
/-- The Tamagawa measure `ω₀` on `Z_A\G_A`, `G = GL₂`, for a global field `F` with adèle ring
`𝔸 = ∏'_v [K_v, O_v]`. The first five fields tie the data to `F`: each `K_v` is a local field
(a non-discrete locally compact Hausdorff topological field) in which `F` is dense through
`ι_v`, so `K_v` is the completion of `F` at the place `ι_v` induces; distinct `v` give
distinct places and every non-trivial absolute value of `F` is one of them; `O_v` is the
valuation ring (the power-bounded elements, `O_v = K_v` at archimedean `v`); and `F → 𝔸` is
the diagonal `x ↦ (ι_v x)_v`. Then: `ψ` a continuous non-trivial character of `F\A`; `dx_v`
the Haar measure on `K_v` self-dual for `ψ_v`, with module `|t|_v = distribHaarChar (K v) t`;
`ω₀(v)` on `Z_v\G_v` the measure of `|det g|_v⁻² ∏ dx_v(g_ij)` over `|t|_v⁻¹ dx_v(t)`;
`ω₀ = ∏_v ω₀(v)` on boxes. All σ-algebras are Borel.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 265.
Catalogue: nt-def-tamagawa-measure. -/
structure TamagawaMeasure [∀ v, TopologicalSpace (K v)] [∀ v, IsTopologicalDivisionRing (K v)]
    [∀ v, LocallyCompactSpace (K v)] [∀ v, T2Space (K v)] [∀ v, (𝓝[≠] (0 : K v)).NeBot]
    (ι : ∀ v, F →+* K v) [Algebra F (Πʳ v, [K v, O v])]
    [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)]
    [∀ v, MeasurableSpace (GL (Fin 2) (K v))] [∀ v, BorelSpace (GL (Fin 2) (K v))]
    [MeasurableSpace (GL (Fin 2) (Πʳ v, [K v, O v]))]
    [BorelSpace (GL (Fin 2) (Πʳ v, [K v, O v]))] where
  denseRange_ι : ∀ v, DenseRange (ι v)
  induced_ne : Pairwise fun v w =>
    TopologicalSpace.induced (ι v) inferInstance ≠ TopologicalSpace.induced (ι w) inferInstance
  exists_place : ∀ f : AbsoluteValue F ℝ, f.IsNontrivial →
    ∃ v, f.uniformSpace.toTopologicalSpace = TopologicalSpace.induced (ι v) inferInstance
  integers_eq : ∀ v, (O v : Set (K v)) =
    {x | ConnectedSpace (K v) ∨ IsCompact (closure (Set.range fun n : ℕ => x ^ n))}
  algebraMap_apply : ∀ (x : F) v, algebraMap F (Πʳ v, [K v, O v]) x v = ι v x
  ψ : AddChar (Πʳ v, [K v, O v]) Circle
  continuous_ψ : Continuous ψ
  ψ_ne_one : ψ ≠ 1
  ψ_algebraMap : ∀ x : F, ψ (algebraMap F _ x) = 1
  dx : ∀ v, Measure (K v)
  dx_isAddHaarMeasure : ∀ v, (dx v).IsAddHaarMeasure
  dx_selfDual : ∀ v, (dx v).IsSelfDual fun x => ψ (RestrictedProduct.single O v x)
  localMeasure : ∀ v,
    Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) (K v)))))
  localMeasure_eq : ∀ v (f : GL (Fin 2) (K v) → ℝ≥0∞), Measurable f →
    ∫⁻ m : Fin 2 → Fin 2 → K v, (if h : IsUnit (Matrix.of m).det then
      f (Matrix.nonsingInvUnit _ h) / (distribHaarChar (K v) h.unit : ℝ≥0∞) ^ 2 else 0)
      ∂(Measure.pi fun _ => Measure.pi fun _ => dx v) =
    ∫⁻ q, ∫⁻ t, (if h : t ≠ 0 then f (scalar (Fin 2) (Units.mk0 t h) * Quotient.out q) /
      (distribHaarChar (K v) (Units.mk0 t h) : ℝ≥0∞) else 0) ∂dx v ∂localMeasure v
  measure :
    Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) (Πʳ v, [K v, O v])))))
  measure_box : ∀ (S : Finset V) (U : ∀ v, Set (Quotient (QuotientGroup.rightRel
      (Subgroup.center (GL (Fin 2) (K v)))))), (∀ v, MeasurableSet (U v)) →
    measure {q | ∃ g, Quotient.mk _ g = q ∧
      ∀ v, (v ∈ S → Quotient.mk _ (gl2Component K O v g) ∈ U v) ∧
        (v ∉ S → gl2Component K O v g ∈ (map (n := Fin 2) (O v).subtype).range)} =
    (∏ v ∈ S, localMeasure v (U v)) *
      ∏' v : {v // v ∉ S},
        localMeasure v (Quotient.mk _ '' (map (n := Fin 2) (O v.1).subtype).range)

end AutomorphicForm
