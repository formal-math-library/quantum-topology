/-
The system of fields with values in a space that carries the Lie algebra, and its rotations.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Weights
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.ZeroOrder
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Fields acting on a space that carries the Lie algebra

The term of order zero of fields is linear in them, and the conjugation by `exp (θ H)` applied to
the eight components carries it to that of the conjugated fields.  The conjugation is orthogonal,
commutes with the symbols and depends smoothly on `θ`.

## Main definitions

* `KapustinWitten.KnotEstimate.IsLieCarrier G inc proj`: `V` carries the Lie algebra isometrically.
* `KapustinWitten.KnotEstimate.fieldTerm`: the term of order zero, linear in the fields.
* `KapustinWitten.KnotEstimate.blockRotation`: the conjugation on the components.

## Main results

* `KapustinWitten.KnotEstimate.IsLieCarrier.blockRotation_fieldTerm`: it carries the term to the
  turned one.
-/

open Matrix NahmPole
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Blocks

/-- The componentwise maps compose. -/
theorem blockDiag_blockDiag (f g : V →ₗ[ℝ] V) (x : Blocks V) :
    blockDiag f (blockDiag g x) = blockDiag (f ∘ₗ g) x := by
  refine (blockEquiv V).injective ?_
  simp only [blockEquiv_blockDiag]
  rfl

/-- The identity on each component. -/
theorem blockDiag_id (x : Blocks V) : blockDiag LinearMap.id x = x := by
  refine (blockEquiv V).injective ?_
  rw [blockEquiv_blockDiag]
  rfl

/-- The componentwise maps are linear in the map. -/
def blockDiagLinear : (V →ₗ[ℝ] V) →ₗ[ℝ] Blocks V →L[ℝ] Blocks V where
  toFun := blockDiag
  map_add' f g := ContinuousLinearMap.ext fun x => (blockEquiv V).injective (by
    rw [_root_.add_apply, map_add]
    simp only [blockEquiv_blockDiag]
    rfl)
  map_smul' r f := ContinuousLinearMap.ext fun x => (blockEquiv V).injective (by
    rw [RingHom.id_apply, _root_.smul_apply, map_smul]
    simp only [blockEquiv_blockDiag]
    rfl)

/-- An adjoint pair gives an adjoint pair. -/
theorem blockDiag_adjoint {f g : V →ₗ[ℝ] V} (h : ∀ p q, ⟪f p, q⟫ = ⟪p, g q⟫) (x y : Blocks V) :
    ⟪blockDiag f x, y⟫ = ⟪x, blockDiag g y⟫ := by
  simp only [inner_eq_modelInner, blockEquiv_blockDiag, modelInner, blockInner, mapPair,
    LinearMap.prodMap_apply, LinearMap.compLeft_apply, Function.comp_apply, h]

/-- An intertwiner carries one pole to the other. -/
theorem blockDiag_poleMap {f : V →ₗ[ℝ] V} {c c' : Fin 3 → V →ₗ[ℝ] V}
    (h : ∀ a p, f (c a p) = c' a (f p)) (x : Blocks V) :
    blockDiag f (poleMap c x) = poleMap c' (blockDiag f x) := by
  refine (blockEquiv V).injective ?_
  simp only [blockEquiv_blockDiag, blockEquiv_poleMap]
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
    simp [mapPair, modelPole, blockPole, h]

end Blocks

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}

/-- A space that carries the Lie algebra with the Frobenius inner product. -/
structure IsLieCarrier (G : Submonoid (Matrix n n ℂ)) (inc : V →ₗ[ℝ] Matrix n n ℂ)
    (proj : Matrix n n ℂ →ₗ[ℝ] V) : Prop where
  /-- The values lie in the Lie algebra. -/
  mem : ∀ X, inc X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)
  /-- The projection is a left inverse. -/
  proj_inc : ∀ X, proj (inc X) = X
  /-- Every element of the Lie algebra is a value. -/
  inc_proj : ∀ M ∈ Submodule.span ℝ (Gauge.lieAlgebra G), inc (proj M) = M
  /-- The inner product is that of Frobenius. -/
  inner : ∀ X Y, ⟪X, Y⟫ = ((inc X)ᴴ * inc Y).trace.re

variable {inc : V →ₗ[ℝ] Matrix n n ℂ} {proj : Matrix n n ℂ →ₗ[ℝ] V}

/-- The commutator with a matrix, on `V`. -/
def carrierAd (inc : V →ₗ[ℝ] Matrix n n ℂ) (proj : Matrix n n ℂ →ₗ[ℝ] V) :
    Matrix n n ℂ →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun X Y => proj (X * inc Y - inc Y * X))
    (fun X X' Y => by rw [← map_add]; congr 1; simp only [add_mul, mul_add]; abel)
    (fun r X Y => by rw [← map_smul]; congr 1; simp [smul_sub])
    (fun X Y Y' => by rw [← map_add]; congr 1; simp only [map_add, add_mul, mul_add]; abel)
    (fun r X Y => by rw [← map_smul]; congr 1; simp [smul_sub])

namespace IsLieCarrier

variable (hV : IsLieCarrier G inc proj)

include hV

omit [FiniteDimensional ℝ V] in
/-- The inclusion is injective. -/
theorem injective : Function.Injective inc :=
  Function.LeftInverse.injective hV.proj_inc

omit [FiniteDimensional ℝ V] in
/-- The commutator with an element of the Lie algebra. -/
theorem inc_carrierAd (hG : Gauge.IsCompactSimpleUnitaryGroup G) {X : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (Y : V) :
    inc (carrierAd inc proj X Y) = X * inc Y - inc Y * X :=
  hV.inc_proj _ (Submodule.subset_span (Gauge.commutator_mem_lieAlgebra hG.isClosed
    ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX)
    ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 (hV.mem Y))))

omit [FiniteDimensional ℝ V] in
/-- It is skew. -/
theorem carrierAd_skew (hG : Gauge.IsCompactSimpleUnitaryGroup G) {X : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (p q : V) :
    ⟪carrierAd inc proj X p, q⟫ = -⟪p, carrierAd inc proj X q⟫ := by
  simp only [hV.inner, hV.inc_carrierAd hG hX]
  exact Gauge.re_trace_commutator (conjTranspose_eq_neg_of_mem_span hG hX)

/-- The pole of a principal triple is at least one. -/
theorem norm_le_poleMap (hG : Gauge.IsCompactSimpleUnitaryGroup G) {t : Fin 3 → Matrix n n ℂ}
    (ht : Gauge.IsPrincipalTriple G t) (x : Blocks V) :
    ‖x‖ ≤ ‖poleMap (fun a => carrierAd inc proj (t a)) x‖ := by
  have hm : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun a =>
    Submodule.subset_span (ht.1 a)
  refine NahmPole.norm_le_poleMap (fun a => hV.carrierAd_skew hG (hm a)) ?_ (fun p => ?_) x
  · have key : ∀ a b c : Fin 3, t a * t b - t b * t a = t c → ∀ Y,
        carrierAd inc proj (t a) (carrierAd inc proj (t b) Y) -
          carrierAd inc proj (t b) (carrierAd inc proj (t a) Y) =
          carrierAd inc proj (t c) Y := fun a b c hc Y => hV.injective (by
      simp only [map_sub, hV.inc_carrierAd hG (hm _)]
      rw [← hc]
      noncomm_ring)
    obtain ⟨r0, r1, r2⟩ := ht.2.1
    exact ⟨LinearMap.ext (key 0 1 2 r0), LinearMap.ext (key 1 2 0 r1),
      LinearMap.ext (key 2 0 1 r2)⟩
  · simp only [hV.inner, NahmPole.casimir, map_neg, map_sum, hV.inc_carrierAd hG (hm _), mul_neg,
      trace_neg, Complex.neg_re]
    refine (Gauge.two_mul_re_trace_le_casimir hG ht (hV.mem p)).trans_eq ?_
    rw [Finset.mul_sum, trace_sum, Complex.re_sum]

end IsLieCarrier

/-- **The term of order zero of fields**, linear in them. -/
def fieldTerm (inc : V →ₗ[ℝ] Matrix n n ℂ) (proj : Matrix n n ℂ →ₗ[ℝ] V) :
    ((Fin 4 → Matrix n n ℂ) × (Fin 3 → Matrix n n ℂ)) →ₗ[ℝ] Blocks V →L[ℝ] Blocks V where
  toFun p := zeroTerm (fun μ => carrierAd inc proj (p.1 μ)) fun a => carrierAd inc proj (p.2 a)
  map_add' p p' := ContinuousLinearMap.ext fun x => (blockEquiv V).injective (by
    simp only [zeroTerm_apply, _root_.add_apply, map_add, map_sum, blockEquiv_symbolMap,
      blockEquiv_blockDiag, blockEquiv_poleMap]
    rw [show modelPole (fun a => carrierAd inc proj ((p + p').2 a)) (blockEquiv V x) =
      modelPole (fun a => carrierAd inc proj (p.2 a)) (blockEquiv V x) +
        modelPole (fun a => carrierAd inc proj (p'.2 a)) (blockEquiv V x) by
        refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
          simp [modelPole, blockPole] <;> abel]
    simp only [Prod.fst_add, Pi.add_apply, map_add]
    rw [add_add_add_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [show mapPair (carrierAd inc proj (p.1 μ) + carrierAd inc proj (p'.1 μ)) (blockEquiv V x) =
      mapPair (carrierAd inc proj (p.1 μ)) (blockEquiv V x) +
        mapPair (carrierAd inc proj (p'.1 μ)) (blockEquiv V x) from rfl,
      show ∀ ξ (a b : (Fin 4 → V) × (Fin 4 → V)), modelSymbol ξ (a + b) =
        modelSymbol ξ a + modelSymbol ξ b from fun ξ a b => map_add (symbolLinear ξ) a b,
      smul_add]
    abel)
  map_smul' r p := ContinuousLinearMap.ext fun x => (blockEquiv V).injective (by
    simp only [zeroTerm_apply, RingHom.id_apply, _root_.smul_apply, map_smul, map_add, map_sum,
      blockEquiv_symbolMap, blockEquiv_blockDiag, blockEquiv_poleMap, smul_add, Finset.smul_sum]
    rw [show modelPole (fun a => carrierAd inc proj ((r • p).2 a)) (blockEquiv V x) =
      r • modelPole (fun a => carrierAd inc proj (p.2 a)) (blockEquiv V x) by
        refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
          simp [modelPole, blockPole, smul_sub, smul_add]]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [show (r • p).1 μ = r • p.1 μ from rfl, map_smul,
      show mapPair (r • carrierAd inc proj (p.1 μ)) (blockEquiv V x) =
        r • mapPair (carrierAd inc proj (p.1 μ)) (blockEquiv V x) from rfl,
      show ∀ ξ (a : (Fin 4 → V) × (Fin 4 → V)), modelSymbol ξ (r • a) = r • modelSymbol ξ a from
        fun ξ a => map_smul (symbolLinear ξ) r a]
    module)

/-- Without a connection it is the pole. -/
theorem fieldTerm_pole (inc : V →ₗ[ℝ] Matrix n n ℂ) (proj : Matrix n n ℂ →ₗ[ℝ] V)
    (f : Fin 3 → Matrix n n ℂ) :
    fieldTerm inc proj (0, f) = poleMap fun a => carrierAd inc proj (f a) :=
  ContinuousLinearMap.ext fun x => by
    show zeroTerm (fun μ => carrierAd inc proj ((0 : Fin 4 → Matrix n n ℂ) μ)) _ x = _
    rw [zeroTerm_apply_two (by simp) (by simp)]
    have h : blockDiag (0 : V →ₗ[ℝ] V) x = 0 := (blockEquiv V).injective (by
      rw [blockEquiv_blockDiag, map_zero]
      refine Prod.ext ?_ ?_ <;> funext i <;> simp [mapPair])
    simp [h]

/-- The conjugation by `exp (θ H)`. -/
def turn (H : Matrix n n ℂ) (θ : ℝ) : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
  LinearMap.mulLeft ℝ (NormedSpace.exp (-(θ • H))) ∘ₗ LinearMap.mulRight ℝ (NormedSpace.exp (θ • H))

/-- Its value. -/
theorem turn_apply (H : Matrix n n ℂ) (θ : ℝ) (X : Matrix n n ℂ) :
    turn H θ X = NormedSpace.exp (-(θ • H)) * X * NormedSpace.exp (θ • H) :=
  (mul_assoc _ _ _).symm

/-- The conjugation on the eight components. -/
def blockRotation (inc : V →ₗ[ℝ] Matrix n n ℂ) (proj : Matrix n n ℂ →ₗ[ℝ] V) (H : Matrix n n ℂ)
    (θ : ℝ) : Blocks V →L[ℝ] Blocks V :=
  blockDiag (proj ∘ₗ turn H θ ∘ₗ inc)

/-- It depends smoothly on the angle. -/
theorem contDiff_blockRotation (inc : V →ₗ[ℝ] Matrix n n ℂ) (proj : Matrix n n ℂ →ₗ[ℝ] V)
    (H : Matrix n n ℂ) {k : ℕ∞} : ContDiff ℝ k (blockRotation inc proj H) := by
  let B : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] Blocks V →L[ℝ] Blocks V :=
    LinearMap.mk₂ ℝ
      (fun a b =>
        blockDiagLinear (proj ∘ₗ (LinearMap.mulLeft ℝ a ∘ₗ LinearMap.mulRight ℝ b) ∘ₗ inc))
      (fun a a' b => by rw [← map_add]; congr 1; ext x; simp [add_mul])
      (fun r a b => by rw [← map_smul]; congr 1; ext x; simp)
      (fun a b b' => by rw [← map_add]; congr 1; ext x; simp [mul_add])
      (fun r a b => by rw [← map_smul]; congr 1; ext x; simp)
  let Bc : Matrix n n ℂ →L[ℝ] Matrix n n ℂ →L[ℝ] Blocks V →L[ℝ] Blocks V :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B)
  have hexp : ContDiff ℝ k fun X : Matrix n n ℂ => NormedSpace.exp X :=
    contDiff_iff_contDiffAt.2 fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).contDiffAt
  exact (Bc.contDiff.comp (hexp.comp
    ((contDiff_id (E := ℝ) (𝕜 := ℝ)).smul (contDiff_const (c := H))).neg)).clm_apply
    (hexp.comp ((contDiff_id (E := ℝ) (𝕜 := ℝ)).smul (contDiff_const (c := H))))

namespace IsLieCarrier

variable (hV : IsLieCarrier G inc proj) (hG : Gauge.IsCompactSimpleUnitaryGroup G)
  {H : Matrix n n ℂ} (hH : H ∈ Submodule.span ℝ (Gauge.lieAlgebra G))

include hV hG hH

omit [FiniteDimensional ℝ V] hV in
/-- The conjugation preserves the Lie algebra. -/
theorem turn_mem (θ : ℝ) {X : Matrix n n ℂ} (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    turn H θ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  rw [turn_apply]
  have h := exp_conj_mem_lieAlgebra (G := G)
    ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 (Submodule.smul_mem _ (-θ) hH))
    ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX)
  simpa [neg_smul] using Submodule.subset_span h

omit [FiniteDimensional ℝ V] hV in
/-- The adjoint of the exponential is the inverse. -/
theorem conjTranspose_exp_smul (θ : ℝ) :
    (NormedSpace.exp (θ • H))ᴴ = NormedSpace.exp (-(θ • H)) := by
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial,
    conjTranspose_eq_neg_of_mem_span hG hH, smul_neg]

omit [FiniteDimensional ℝ V] hV hG hH in
/-- Two opposite angles undo each other. -/
theorem turn_turn (θ : ℝ) (X : Matrix n n ℂ) : turn H θ (turn H (-θ) X) = X := by
  have h : NormedSpace.exp (-(θ • H)) * NormedSpace.exp (θ • H) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (θ • H)).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  simp only [turn_apply, neg_smul, neg_neg, ← mul_assoc, h, one_mul]
  rw [mul_assoc, h, mul_one]

omit [FiniteDimensional ℝ V] hV in
/-- The parts commute with the conjugation. -/
theorem parts_turn (θ : ℝ) (W : Matrix n n ℂ) :
    skewPart n (turn H θ W) = turn H θ (skewPart n W) ∧
      crossPart n (turn H θ W) = turn H θ (crossPart n W) := by
  have h := conjTranspose_exp_smul hG hH θ
  have h' := conjTranspose_exp_smul hG hH (-θ)
  simp only [neg_smul, neg_neg] at h'
  simp only [skewPart_apply, crossPart_apply, turn_apply, conjTranspose_mul, h, h', mul_smul_comm,
    smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, mul_assoc, and_self]

/-- **The conjugation carries the term of order zero to that of the turned fields.** -/
theorem blockRotation_fieldTerm (θ : ℝ) {a : Fin 4 → Matrix n n ℂ} {f : Fin 3 → Matrix n n ℂ}
    (ha : ∀ μ, a μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hf : ∀ b, f b ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (x : Blocks V) :
    blockRotation inc proj H θ (fieldTerm inc proj (a, f) x) =
      fieldTerm inc proj (fun μ => turn H θ (a μ), fun b => turn H θ (f b))
        (blockRotation inc proj H θ x) := by
  have key : ∀ {X : Matrix n n ℂ}, X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) → ∀ p,
      proj (turn H θ (inc (carrierAd inc proj X p))) =
        carrierAd inc proj (turn H θ X) (proj (turn H θ (inc p))) :=
    fun {X} hX p => hV.injective (by
    rw [hV.inc_proj _ (turn_mem hG hH θ (hV.mem _)), hV.inc_carrierAd hG hX,
      hV.inc_carrierAd hG (turn_mem hG hH θ hX), hV.inc_proj _ (turn_mem hG hH θ (hV.mem _))]
    have h : NormedSpace.exp (θ • H) * NormedSpace.exp (-(θ • H)) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (θ • H)).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    simp only [turn_apply, mul_sub, sub_mul, mul_assoc]
    simp only [← mul_assoc (NormedSpace.exp (θ • H)) (NormedSpace.exp (-(θ • H))), h, one_mul])
  show blockDiag _ (zeroTerm _ _ x) = zeroTerm _ _ (blockDiag _ x)
  simp only [zeroTerm_apply, map_add, map_sum, blockDiag_symbolMap]
  congr 1
  · exact blockDiag_poleMap (fun b p => key (hf b) p) x
  · refine Finset.sum_congr rfl fun μ _ => congrArg _ ?_
    rw [blockDiag_blockDiag, blockDiag_blockDiag]
    exact congrArg (blockDiag · x) (LinearMap.ext fun p => key (ha μ) p)

/-- Two opposite conjugations undo each other. -/
theorem blockRotation_blockRotation (θ : ℝ) (x : Blocks V) :
    blockRotation inc proj H θ (blockRotation inc proj H (-θ) x) = x := by
  rw [blockRotation, blockRotation, blockDiag_blockDiag]
  conv_rhs => rw [← blockDiag_id x]
  refine congrArg (blockDiag · x) (LinearMap.ext fun p => hV.injective ?_)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, hV.inc_proj _ (turn_mem hG hH _ (hV.mem _)),
    hV.proj_inc, turn_turn]

/-- The adjoint is the conjugation by the opposite angle. -/
theorem blockRotation_adjoint (θ : ℝ) (x y : Blocks V) :
    ⟪blockRotation inc proj H θ x, y⟫ = ⟪x, blockRotation inc proj H (-θ) y⟫ := by
  refine blockDiag_adjoint (fun p q => ?_) x y
  rw [hV.inner, hV.inner, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hV.inc_proj _ (turn_mem hG hH _ (hV.mem _)),
    hV.inc_proj _ (turn_mem hG hH _ (hV.mem _))]
  have h' := conjTranspose_exp_smul hG hH (-θ)
  simp only [neg_smul, neg_neg] at h'
  simp only [turn_apply, neg_smul, neg_neg, conjTranspose_mul, conjTranspose_exp_smul hG hH, h',
    mul_assoc]
  rw [trace_mul_comm]
  simp only [mul_assoc]

end IsLieCarrier

end KapustinWitten.KnotEstimate

end
