/-
Tests for the differential of a representation of a linear Lie group.
-/
import Canon.Lie.CompactForm.Differential
import Canon.Lie.CompactForm.Sanity
import Canon.Lemmas.FurtherTheory.CompactFormDifferential
import Canon.Lemmas.FurtherTheory.DifferentialRepresentation
import Canon.Lemmas.FurtherTheory.DifferentialExamples
import Canon.Lemmas.Gauge.SpecialLinearTwo
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Lie.MatrixGroup.GeneratedByExp
import Canon.Lemmas.Lie.MatrixGroup.Integration
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tests for `Canon.Lie.CompactForm.Differential`

* Real Lie algebra: every continuous representation of a linear Lie group has exactly one
  differential on its Lie algebra, a representation of it, Theorem 4.3 (1); for entrywise
  conjugation on `GL(n, ℂ)`, which is not holomorphic, it is entrywise conjugation.
* Complexified Lie algebra: the differential there is the complex linear extension, Lemma 4.4, and
  for a simply connected compact group every representation of the Lie algebra is the differential
  of exactly one representation of the group, Theorem 4.3 (2).
* Values: the inclusions of `SL(2, ℂ)` and `SU(2)` have the inclusions of their Lie algebras as
  differentials, the complex conjugate of the latter has `x ↦ -xᵀ`, a trivial representation has
  zero, the adjoint one has `ad`, the `m`-th power on `U(1)` has multiplication by `m`, and `SO(3)`
  on `ℂ³` has the infinitesimal rotations.
* Properties: the differential is the derivative at the identity, takes brackets to commutators,
  follows the Leibniz rule on tensor products and is the negative transpose on a dual, Lemma 4.10,
  and morphisms of representations are morphisms of their differentials.
* Failures: the differential is none of its multiples, and the conditions on `G` and `φ` are needed:
  inverses, closedness, brackets, injectivity, the image, and a Lie algebra that meets `i` times
  itself in zero when the scalars are complex.
* Link: a highest weight representation of a simply connected compact form is an irreducible
  representation whose differential is a highest weight module of `g`, Definition 9.4.
-/

noncomputable section

open LieModule Module Matrix LieAlgebra.IsKilling LieAlgebra.IsKilling.CompactFormSanity
open scoped Matrix.Norms.L2Operator Kronecker

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherTheory.DifferentialSanity

open LieAlgebra.SpecialLinear

section Real

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {G : Submonoid (Matrix n n ℂ)}

/-- The Lie algebra of a linear Lie group is a real Lie algebra of matrices. -/
theorem exists_lieSubalgebra (hinv : ∀ g ∈ G, ∃ h ∈ G, h * g = 1 ∧ g * h = 1)
    (hcl : ∀ g ∈ closure (G : Set (Matrix n n ℂ)), IsUnit g → g ∈ G) :
    ∃ 𝔤 : LieSubalgebra ℝ (Matrix n n ℂ), ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra G := by
  obtain ⟨𝔤, -, h𝔤, hlie, -⟩ := exists_differential_of_units hcl hinv G.subtype
    continuous_subtype_val
  exact ⟨{ 𝔤 with lie_mem' := fun {X Y} hX hY => hlie X hX Y hY }, h𝔤⟩

/-- **Theorem 4.3 (1).**  Every continuous representation `π` of a linear Lie group `G` defines a
representation of its real Lie algebra, the only differential of `π`. -/
theorem exists_forall_differential_iff (hinv : ∀ g ∈ G, ∃ h ∈ G, h * g = 1 ∧ g * h = 1)
    (hcl : ∀ g ∈ closure (G : Set (Matrix n n ℂ)), IsUnit g → g ∈ G)
    (𝔤 : LieSubalgebra ℝ (Matrix n n ℂ)) (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra G)
    (π : G →* Matrix m m ℂ) (hπ : Continuous π) :
    ∃ ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix m m ℂ, ∀ ρ' : 𝔤 →ₗ[ℝ] Matrix m m ℂ,
      IsDifferentialRepresentation G (𝔤.incl : 𝔤 →ₗ[ℝ] Matrix n n ℂ) π ρ' ↔ ρ' = ρ := by
  obtain ⟨ρ, hρ, huniq⟩ := existsUnique_differentialRepresentation (𝕜 := ℝ) hinv hcl
    (φ := (𝔤.incl : 𝔤 →ₗ[ℝ] Matrix n n ℂ)) (fun x y => Ring.lie_def x.1 y.1)
    Subtype.val_injective (by
      rw [← Set.ext (fun X => (h𝔤 X)), ← LieSubalgebra.coe_toSubmodule, Submodule.span_eq]
      exact Submodule.range_subtype _)
    (fun _ _ _ => by simp) π hπ
  exact ⟨{ ρ with map_lie' := fun {x y} => hρ.map_lie_differential x y }, fun ρ' =>
    ⟨fun h => huniq ρ' h, fun h => h ▸ hρ⟩⟩

/-- The inclusion of a linear Lie group has the inclusion of its real Lie algebra as its
differential. -/
theorem differential_inclusion (hinv : ∀ g ∈ G, ∃ h ∈ G, h * g = 1 ∧ g * h = 1)
    (hcl : ∀ g ∈ closure (G : Set (Matrix n n ℂ)), IsUnit g → g ∈ G)
    (𝔤 : LieSubalgebra ℝ (Matrix n n ℂ)) (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra G) :
    IsDifferentialRepresentation G (𝔤.incl : 𝔤 →ₗ[ℝ] Matrix n n ℂ) G.subtype
      (𝔤.incl : 𝔤 →ₗ[ℝ] Matrix n n ℂ) :=
  ⟨hinv, hcl, fun x y => Ring.lie_def x.1 y.1, Subtype.val_injective, by
    rw [← Set.ext (fun X => (h𝔤 X)), ← LieSubalgebra.coe_toSubmodule, Submodule.span_eq]
    exact Submodule.range_subtype _, fun _ _ _ => by simp, continuous_subtype_val,
    fun _ _ _ => rfl⟩

/-- **Example 4.5.**  The standard representation of `SL(2, ℂ)` has that of the matrices of trace
zero as its differential. -/
theorem differential_specialLinear (𝔤 : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X.trace = 0) :
    IsDifferentialRepresentation (MonoidHom.mker detMonoidHom)
      (𝔤.incl : 𝔤 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (Submonoid.subtype _)
      (𝔤.incl : 𝔤 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) := by
  have hmem : ∀ g : Matrix (Fin 2) (Fin 2) ℂ,
      g ∈ MonoidHom.mker (detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ) ↔ g.det = 1 :=
    fun _ => MonoidHom.mem_mker
  refine differential_inclusion (fun g hg => ?_) (fun g hg _ => ?_) 𝔤
    fun X => (h𝔤 X).trans (Gauge.mem_lieAlgebra_mker_det_fin_two_iff X).symm
  · rw [hmem] at hg
    exact ⟨g.adjugate, by rw [hmem, det_adjugate, hg, one_pow],
      by rw [adjugate_mul, hg, one_smul], by rw [mul_adjugate, hg, one_smul]⟩
  · have hc : IsClosed {g : Matrix (Fin 2) (Fin 2) ℂ | g.det = 1} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    exact (hmem g).2 (hc.closure_subset_iff.2 (fun g hg => (hmem g).1 hg) hg)

/-- Every matrix lies in the Lie algebra of the general linear group. -/
theorem mem_lieAlgebra_generalLinear (X : Matrix n n ℂ) :
    X ∈ Gauge.lieAlgebra (IsUnit.submonoid (Matrix n n ℂ)) := fun _ =>
  Matrix.isUnit_exp _

/-- Entrywise complex conjugation as a representation of `GL(n, ℂ)`. -/
def conjugation (n : Type*) [Fintype n] [DecidableEq n] :
    IsUnit.submonoid (Matrix n n ℂ) →* Matrix n n ℂ :=
  ((starRingEnd ℂ).mapMatrix : Matrix n n ℂ →+* _).toMonoidHom.comp (IsUnit.submonoid _).subtype

/-- Entrywise conjugation on `GL(n, ℂ)`, which is not holomorphic, has entrywise conjugation as its
differential on the real Lie algebra. -/
theorem differential_conjugation :
    IsDifferentialRepresentation (IsUnit.submonoid (Matrix n n ℂ))
      (LinearMap.id : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) (conjugation n)
      Complex.conjAe.toLinearMap.mapMatrix := by
  have hc : Continuous ((starRingEnd ℂ).mapMatrix : Matrix n n ℂ →+* _) :=
    Continuous.matrix_map continuous_id Complex.continuous_conj
  refine ⟨fun g hg => ?_, fun g _ hg => hg, fun x y => Ring.lie_def x y, fun _ _ h => h, ?_,
    fun _ _ _ => by simp, hc.comp continuous_subtype_val, fun x hx t => ?_⟩
  · obtain ⟨u, rfl⟩ := hg
    exact ⟨↑u⁻¹, u⁻¹.isUnit, u.inv_mul, u.mul_inv⟩
  · rw [LinearMap.range_id, eq_comm, Submodule.eq_top_iff']
    exact fun X => Submodule.subset_span (mem_lieAlgebra_generalLinear X)
  · show (starRingEnd ℂ).mapMatrix (NormedSpace.exp (t • x)) = _
    rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) _ hc _
      ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix n n ℂ)).symm ▸ edist_lt_top _ _)]
    congr 1
    ext i j
    simp

end Real

section General

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {n m m' : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {π : G →* Matrix m m ℂ} {ρ : L →ₗ[ℂ] Matrix m m ℂ}

/-- **Lemma 4.4.**  The differential on the complexified Lie algebra is the complex linear extension
`ρ (x + i y) = ρ x + i ρ y` of the one on the real Lie algebra. -/
theorem differential_add_I_smul (h : IsDifferentialRepresentation G φ π ρ)
    (𝔤 : LieSubalgebra ℝ (Matrix n n ℂ)) (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra G)
    (ρ₀ : 𝔤 →ₗ[ℝ] Matrix m m ℂ)
    (h₀ : IsDifferentialRepresentation G (𝔤.incl : 𝔤 →ₗ[ℝ] Matrix n n ℂ) π ρ₀)
    (x y : L) (hx : φ x ∈ 𝔤) (hy : φ y ∈ 𝔤) :
    ρ (x + Complex.I • y) = ρ₀ ⟨φ x, hx⟩ + Complex.I • ρ₀ ⟨φ y, hy⟩ := by
  have key : ∀ x (hx : φ x ∈ 𝔤), ρ x = ρ₀ ⟨φ x, hx⟩ := fun x hx =>
    matrix_eq_of_exp_smul_eq fun t => (h.map_exp x ((h𝔤 _).1 hx) t).symm.trans
      (h₀.map_exp ⟨φ x, hx⟩ ((h𝔤 _).1 hx) t)
  rw [map_add, map_smul, key x hx, key y hy]

/-- The differential is the derivative at the identity. -/
theorem differential_deriv (h : IsDifferentialRepresentation G φ π ρ) (x : L)
    (hx : φ x ∈ Gauge.lieAlgebra G) :
    deriv (fun t : ℝ => π ⟨NormedSpace.exp (t • φ x), hx t⟩) 0 = ρ x :=
  (h.hasDerivAt x hx).deriv

/-- The differential is a representation of `g`. -/
theorem differential_lie (h : IsDifferentialRepresentation G φ π ρ) (x y : L) :
    ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x :=
  h.map_lie_differential x y

/-- A morphism of representations of `G` is a morphism of their differentials. -/
theorem differential_intertwines (h : IsDifferentialRepresentation G φ π ρ)
    {π' : G →* Matrix m' m' ℂ} {ρ' : L →ₗ[ℂ] Matrix m' m' ℂ}
    (h' : IsDifferentialRepresentation G φ π' ρ') (A : Matrix m' m ℂ)
    (hA : ∀ g, A * π g = π' g * A) (x : L) : A * ρ x = ρ' x * A := by
  have hx : x ∈ Submodule.span ℂ {x | φ x ∈ Gauge.lieAlgebra G} :=
    span_preimage_lieAlgebra h.injective h.range_eq ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, hx]
  | mem x hx =>
    have h1 := (LinearMap.toContinuousLinearMap
      (mulLeftLinearMap m ℝ A)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h.hasDerivAt x hx)
    have h2 := (LinearMap.toContinuousLinearMap
      (mulRightLinearMap m' ℝ A)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h'.hasDerivAt x hx)
    exact h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => hA _))

/-- Each entry of the differential is the derivative of the entry of the representation. -/
theorem hasDerivAt_entry (h : IsDifferentialRepresentation G φ π ρ) (x : L)
    (hx : φ x ∈ Gauge.lieAlgebra G) (i k : m) :
    HasDerivAt (fun t : ℝ => π ⟨NormedSpace.exp (t • φ x), hx t⟩ i k) (ρ x i k) 0 :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i k)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (h.hasDerivAt x hx)

/-- **Lemma 4.10.**  The differential of a tensor product of representations acts by the Leibniz
rule. -/
theorem differential_tensor (h : IsDifferentialRepresentation G φ π ρ)
    {π' : G →* Matrix m' m' ℂ} {ρ' : L →ₗ[ℂ] Matrix m' m' ℂ}
    (h' : IsDifferentialRepresentation G φ π' ρ') {σ : G →* Matrix (m × m') (m × m') ℂ}
    (hσ : ∀ g, σ g = π g ⊗ₖ π' g) {τ : L →ₗ[ℂ] Matrix (m × m') (m × m') ℂ}
    (hτ : IsDifferentialRepresentation G φ σ τ) (x : L) :
    τ x = ρ x ⊗ₖ 1 + 1 ⊗ₖ ρ' x := by
  have hx : x ∈ Submodule.span ℂ {x | φ x ∈ Gauge.lieAlgebra G} :=
    span_preimage_lieAlgebra h.injective h.range_eq ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy, map_add, map_add, Matrix.add_kronecker, Matrix.kronecker_add]
    abel
  | smul c x _ hx =>
    rw [map_smul, hx, map_smul, map_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_add]
  | mem x hx =>
    ext ⟨i, j⟩ ⟨k, l⟩
    have h0 : (⟨NormedSpace.exp ((0 : ℝ) • φ x), hx 0⟩ : G) = 1 := Subtype.ext (by simp)
    have h1 := (hasDerivAt_entry h x hx i k).fun_mul (hasDerivAt_entry h' x hx j l)
    rw [h0, map_one, map_one] at h1
    refine (hasDerivAt_entry hτ x hx (i, j) (k, l)).unique ?_
    simpa only [hσ, Matrix.add_apply, Matrix.kronecker_apply] using h1

/-- **Lemma 4.10.**  The differential of the dual representation is the negative transpose. -/
theorem differential_dual (h : IsDifferentialRepresentation G φ π ρ)
    {σ : G →* Matrix m m ℂ} (hσ : ∀ g, (σ g)ᵀ * π g = 1) {τ : L →ₗ[ℂ] Matrix m m ℂ}
    (hτ : IsDifferentialRepresentation G φ σ τ) (x : L) : τ x = -(ρ x)ᵀ := by
  have hx : x ∈ Submodule.span ℂ {x | φ x ∈ Gauge.lieAlgebra G} :=
    span_preimage_lieAlgebra h.injective h.range_eq ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add, Matrix.transpose_add, neg_add]
  | smul c x _ hx => rw [map_smul, hx, map_smul, Matrix.transpose_smul, smul_neg]
  | mem x hx =>
    ext i j
    have h0 : (⟨NormedSpace.exp ((0 : ℝ) • φ x), hx 0⟩ : G) = 1 := Subtype.ext (by simp)
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hasDerivAt_entry hτ x hx k j).mul (hasDerivAt_entry h x hx k i)
    have h2 := h1.unique ((hasDerivAt_const (0 : ℝ) ((1 : Matrix m m ℂ) j i)).congr_of_eventuallyEq
      (.of_forall fun t => by
        simpa [Matrix.mul_apply] using
          congrFun (congrFun (hσ ⟨NormedSpace.exp (t • φ x), hx t⟩) j) i))
    rw [h0, map_one, map_one] at h2
    simp [Finset.sum_add_distrib, Matrix.one_apply] at h2
    simp [eq_neg_iff_add_eq_zero]
    linear_combination h2

/-- On a compact group with complexified Lie algebra `g`, a continuous representation has the
differential that its values on one-parameter groups give. -/
theorem differential_of_isCompact (hu : ∀ g ∈ G, IsUnit g)
    (hG : IsCompact (G : Set (Matrix n n ℂ))) (hlie : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x)
    (hinj : Function.Injective φ)
    (hrange : LinearMap.range φ = Submodule.span ℂ (Gauge.lieAlgebra G)) (hπ : Continuous π)
    (hexp : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
      π ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ x)) :
    IsDifferentialRepresentation G φ π ρ :=
  ⟨fun _ hg => Gauge.exists_inv_mem_of_isCompact hu hG hg,
    fun _ hg _ => hG.isClosed.closure_subset hg, hlie, hinj, hrange,
    fun X hX hIX => by rw [eq_zero_of_I_smul_mem_lieAlgebra hG hX hIX, smul_zero], hπ, hexp⟩

/-- Every continuous representation of a simply connected compact form has exactly one differential
on `g`. -/
theorem existsUnique_differential (hG : IsSimplyConnectedCompactForm G φ) (hπ : Continuous π) :
    ∃! ρ, IsDifferentialRepresentation G φ π ρ :=
  existsUnique_differentialRepresentation (fun _ hg => exists_inv_mem hG hg)
    (fun _ hg _ => hG.isCompact.isClosed.closure_subset hg) hG.map_lie hG.injective hG.range_eq
    (fun _ hX hIX => by rw [eq_zero_of_mem_of_I_smul_mem hG hX hIX, smul_zero]) π hπ

/-- **Theorem 4.3 (2).**  For a simply connected compact group every representation of its
complexified Lie algebra is the differential of exactly one representation of the group. -/
theorem existsUnique_lift (hG : IsSimplyConnectedCompactForm G φ) {k : ℕ}
    (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) :
    ∃! π : G →* Matrix (Fin k) (Fin k) ℂ, IsDifferentialRepresentation G φ π ρ := by
  have := hG.simplyConnectedSpace
  obtain ⟨ψ, hψ⟩ := hG.exists_clm ρ
  have hrange : ∀ X ∈ Gauge.lieAlgebra G, ∃ x, φ x = X := fun X hX =>
    (hG.range_eq ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
  obtain ⟨π, hπ, hexp⟩ := Gauge.exists_monoidHom_forall_exp hG.isCompact.isClosed hG.exists_inv ψ
    fun X hX Y hY => by
      obtain ⟨x, rfl⟩ := hrange X hX
      obtain ⟨y, rfl⟩ := hrange Y hY
      rw [← hG.map_lie, hψ, hψ, hψ, hρ]
  have hd : IsDifferentialRepresentation G φ π ρ :=
    differential_of_isCompact hG.isUnit hG.isCompact hG.map_lie hG.injective hG.range_eq hπ
      fun x hx t => by rw [hexp _ hx t, hψ]
  refine ⟨π, hd, fun π' hπ' => MonoidHom.ext fun g => ?_⟩
  exact forall_of_generated (P := fun g => π' g = π g)
    (Gauge.closure_exp_lieAlgebra_eq hG.isCompact.isClosed hG.exists_inv) hG.range_eq
    (by rw [map_one, map_one]) (fun a b ha hb => by rw [map_mul, map_mul, ha, hb])
    (fun x hx => (hπ'.map_exp x hx 1).trans (hd.map_exp x hx 1).symm) g

/-- The adjoint representation has `ad` as its differential, in a basis `B` of `g`. -/
theorem differential_adjoint (hG : IsSimplyConnectedCompactForm G φ) (B : Basis m ℂ L)
    (hπ : Continuous π) (hAd : ∀ (g : G) x, φ (Matrix.toLin B B (π g) x) * g = g * φ x) :
    IsDifferentialRepresentation G φ π
      ((LinearMap.toMatrixAlgEquiv B).toLinearMap ∘ₗ (LieAlgebra.ad ℂ L : L →ₗ[ℂ] End ℂ L)) := by
  refine differential_of_isCompact hG.isUnit hG.isCompact hG.map_lie hG.injective hG.range_eq hπ
    fun x hx t => ?_
  have h1 : φ ((t : ℂ) • x) = t • φ x := by rw [map_smul, Complex.coe_smul]
  refine (Matrix.toLin B B).injective (LinearMap.ext fun y => hG.injective ?_)
  have h2 := (hAd ⟨NormedSpace.exp (t • φ x), hx t⟩ y).trans
    (h1 ▸ Gauge.exp_mul_eq_map_exp_ad B φ hG.map_lie ((t : ℂ) • x) y)
  rw [(hG.isUnit _ (hx t)).mul_right_cancel h2, map_smul, map_smul, Complex.coe_smul]
  rfl

end General

/-- The inclusion of `SU(2)` has the inclusion of `sl₂` as its differential. -/
theorem differential_standard :
    IsDifferentialRepresentation (specialUnitaryGroup (Fin 2) ℂ) slInclusion
      (specialUnitaryGroup (Fin 2) ℂ).subtype slInclusion :=
  have hG := isSimplyConnectedCompactForm_specialUnitaryGroup_two
  differential_of_isCompact hG.isUnit hG.isCompact hG.map_lie hG.injective hG.range_eq
    continuous_subtype_val fun _ _ _ => rfl

/-- The trivial representation of `SU(2)` has differential zero. -/
theorem differential_trivial (k : ℕ) :
    IsDifferentialRepresentation (specialUnitaryGroup (Fin 2) ℂ) slInclusion
      (1 : specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin k) (Fin k) ℂ) 0 :=
  have hG := isSimplyConnectedCompactForm_specialUnitaryGroup_two
  differential_of_isCompact hG.isUnit hG.isCompact hG.map_lie hG.injective hG.range_eq
    continuous_const fun _ _ _ => by simp [NormedSpace.exp_zero]

/-- The trivial representation does not have the differential of the standard one. -/
theorem not_differential_trivial_incl :
    ¬ IsDifferentialRepresentation (specialUnitaryGroup (Fin 2) ℂ) slInclusion
      (1 : specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ) slInclusion := fun h => by
  have h1 := congrArg (fun ρ : sl (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ =>
    ρ (LieAlgebra.Sl2Chevalley.e ℂ) 0 1)
    (h.unique (differential_trivial 2))
  exact one_ne_zero ((LieAlgebra.Sl2Chevalley.e_val ℂ).2.1.symm.trans h1)

/-- The differential is no other multiple of itself. -/
theorem not_differential_smul (c : ℂ) (hc : c ≠ 1) :
    ¬ IsDifferentialRepresentation (specialUnitaryGroup (Fin 2) ℂ) incl
      (specialUnitaryGroup (Fin 2) ℂ).subtype (c • incl) := fun h => by
  have h1 := congrArg (fun ρ : sl (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ =>
    ρ (LieAlgebra.Sl2Chevalley.e ℂ) 0 1)
    (h.unique differential_standard)
  simp [incl_apply, LieAlgebra.Sl2Chevalley.e_val] at h1
  exact hc h1

/-- The complex conjugate of the standard representation of `SU(2)`. -/
def conjugate : specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ :=
  ((starRingEnd ℂ).mapMatrix : Matrix (Fin 2) (Fin 2) ℂ →+* _).toMonoidHom.comp
    (specialUnitaryGroup (Fin 2) ℂ).subtype

/-- The complex linear map `x ↦ -xᵀ`, which is the entrywise conjugate on `su(2)` alone. -/
def negTranspose : sl (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  -((Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap ∘ₗ incl)

/-- The conjugate representation has the differential `x ↦ -xᵀ`. -/
theorem differential_conjugate :
    IsDifferentialRepresentation (specialUnitaryGroup (Fin 2) ℂ) incl conjugate negTranspose := by
  have hG := isSimplyConnectedCompactForm_specialUnitaryGroup_two
  have hc : Continuous ((starRingEnd ℂ).mapMatrix : Matrix (Fin 2) (Fin 2) ℂ →+* _) :=
    Continuous.matrix_map continuous_id Complex.continuous_conj
  refine differential_of_isCompact hG.isUnit hG.isCompact hG.map_lie hG.injective hG.range_eq
    (hc.comp continuous_subtype_val) fun x hx t => ?_
  have hskew : (incl x)ᴴ = -incl x := ((Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).1 hx).1
  show (starRingEnd ℂ).mapMatrix (NormedSpace.exp (t • incl x)) = _
  rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) _ hc _
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix (Fin 2) (Fin 2) ℂ)).symm ▸ edist_lt_top _ _)]
  congr 1
  ext i j
  have h := congrFun (congrFun hskew j) i
  simp [Matrix.conjTranspose_apply] at h
  simp [negTranspose, Complex.conj_ofReal, h]

/-- The power `z ↦ z ^ m` of `U(1)` has multiplication by `m` as differential. -/
theorem differential_circlePow (m : ℕ) :
    IsDifferentialRepresentation (unitaryGroup (Fin 1) ℂ)
      (LinearMap.id : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ) (circlePow m)
      ((m : ℂ) • LinearMap.id) := by
  refine differential_of_isCompact (fun _ hg => Gauge.isUnit_of_mem_unitaryGroup hg)
    Gauge.isCompact_unitaryGroup (fun x y => Ring.lie_def x y) (fun _ _ h => h) ?_
    (continuous_subtype_val.pow m) fun x hx t => ?_
  · rw [LinearMap.range_id, span_lieAlgebra_circle]
  · show NormedSpace.exp (t • x) ^ m = _
    rw [← Matrix.exp_nsmul]
    congr 1
    simp [← Nat.cast_smul_eq_nsmul ℂ, smul_comm t]

/-- On a circle the degree is read off: the powers have different differentials. -/
theorem circlePow_degree (m : ℕ) (c : ℂ)
    (h : IsDifferentialRepresentation (unitaryGroup (Fin 1) ℂ)
      (LinearMap.id : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ) (circlePow m)
      (c • LinearMap.id)) : c = m := by
  simpa using congrArg (fun ρ : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ => ρ 1 0 0)
    (h.unique (differential_circlePow m))

/-- The representation of `SO(3)` on `ℂ³` has the infinitesimal rotations as differential. -/
theorem differential_rotation :
    IsDifferentialRepresentation ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))
      rotation (Submonoid.subtype _) rotation :=
  differential_of_isCompact (fun _ hg => Gauge.isUnit_of_mem_map_specialOrthogonalGroup_three hg)
    Gauge.isCompact_map_specialOrthogonalGroup_three rotation_lie rotation_injective
    (lieAlgebra_rotationGroup ▸ range_rotation) continuous_subtype_val fun _ _ _ => rfl

/-- A highest weight representation of a simply connected compact form is an irreducible
representation whose differential is a highest weight representation of `g` as in Definition
9.4, with the same highest weight. -/
theorem isHighestWeightRepresentation_iff_differential {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L] {b : (rootSystem H).Base}
    {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
    {φ : L →ₗ[ℂ] Matrix n n ℂ} (hG : IsSimplyConnectedCompactForm G φ) {k : ℕ}
    (π : G →* Matrix (Fin k) (Fin k) ℂ) (μ : Dual ℂ H) :
    IsHighestWeightRepresentation H b φ π μ ↔
      ∃ ρ, IsDifferentialRepresentation G φ π ρ ∧
        Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp π) ∧
        IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ :=
  ⟨exists_differential_of_highest hG,
    fun ⟨_, hρ, hirr, hm⟩ => highest_of_differential hG hρ hirr hm⟩

/-- The group needs inverses: the cone over `SU(2)` has no differential for its inclusion. -/
theorem not_differential_cone :
    ¬ IsDifferentialRepresentation Gauge.specialUnitaryCone slInclusion
      Gauge.specialUnitaryCone.subtype slInclusion := fun h => by
  obtain ⟨a, -, ha, -⟩ := h.exists_inv 0 Gauge.zero_mem_specialUnitaryCone
  exact zero_ne_one ((mul_zero a).symm.trans ha)

/-- The group is to be closed: the positive rationals are no Lie group of dimension zero. -/
theorem not_differential_rational :
    ¬ IsDifferentialRepresentation positiveRational
      (0 : Matrix (Fin 0) (Fin 0) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ) positiveRational.subtype 0 :=
  fun h => by
  let f : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun r => (r : ℂ) • 1
  have hf : Continuous f := Complex.continuous_ofReal.smul continuous_const
  have h2 : √2 ∈ closure {r : ℝ | ∃ q : ℚ, 0 < q ∧ (q : ℝ) = r} := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_add_of_pos_right √2 hε)
    refine ⟨q, ⟨q, by exact_mod_cast (Real.sqrt_nonneg 2).trans_lt hq, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  obtain ⟨c, -, hc⟩ := h.mem_of_closure (f √2)
    (map_mem_closure hf h2 fun r ⟨q, hq, hr⟩ => ⟨q, hq, by
      rw [← hr, ← Complex.ofReal_ratCast]⟩)
    ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [f]))
  have hc' := congrFun (congrFun hc 0) 0
  simp only [f, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hc'
  exact irrational_sqrt_two ⟨c, by exact_mod_cast hc'.symm⟩

/-- The identification is to respect brackets: minus the inclusion of `sl₂` does not. -/
theorem not_differential_neg :
    ¬ IsDifferentialRepresentation (specialUnitaryGroup (Fin 2) ℂ) (-slInclusion)
      (specialUnitaryGroup (Fin 2) ℂ).subtype (-slInclusion) := fun h =>
  not_isSimplyConnectedCompactForm_neg
    ⟨fun _ hg => Gauge.isUnit_of_mem_specialUnitaryGroup hg, Gauge.isCompact_specialUnitaryGroup,
      Gauge.simplyConnectedSpace_specialUnitaryGroup_two, h.map_lie, h.injective, h.range_eq⟩

/-- The identification is to be injective, else the differential would not be determined. -/
theorem not_differential_zeroMap :
    ¬ IsDifferentialRepresentation (⊥ : Submonoid (Matrix (Fin 1) (Fin 1) ℂ))
      (0 : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ)
      (1 : (⊥ : Submonoid (Matrix (Fin 1) (Fin 1) ℂ)) →* Matrix (Fin 1) (Fin 1) ℂ) 0 := fun h =>
  one_ne_zero (h.injective (a₁ := 1) (a₂ := 0) rfl)

/-- The identification is onto: `0` is no complexified Lie algebra of `U(1)`. -/
theorem not_differential_small :
    ¬ IsDifferentialRepresentation (unitaryGroup (Fin 1) ℂ)
      (0 : Matrix (Fin 0) (Fin 0) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ)
      (unitaryGroup (Fin 1) ℂ).subtype 0 := fun h => by
  have h1 := h.range_eq
  rw [LinearMap.range_zero, span_lieAlgebra_circle] at h1
  exact bot_ne_top h1

/-- With complex scalars `g` is the complexification: the Lie algebra `ℂ` of `GL(1, ℂ)` is not
its own. -/
theorem not_differential_generalLinear :
    ¬ IsDifferentialRepresentation (IsUnit.submonoid (Matrix (Fin 1) (Fin 1) ℂ))
      (LinearMap.id : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ)
      (Submonoid.subtype _) LinearMap.id := fun h => by
  have h1 := congrFun (congrFun (h.I_smul_eq_zero 1 (mem_lieAlgebra_generalLinear _)
    (mem_lieAlgebra_generalLinear _)) 0) 0
  simp at h1

end FurtherTheory.DifferentialSanity

end
