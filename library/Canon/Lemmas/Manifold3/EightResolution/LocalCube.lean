/-
The map to `S² × S²` near the origin of the zero section.
-/
import Canon.Lemmas.Manifold3.EightResolution.Projection
import Canon.Lemmas.Manifold3.EightResolution.PairClass
import Canon.Lemmas.Manifold.LocalCyclePush
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The map to `S² × S²` near the origin

In suitable coordinates around the origin of the plane at zero the map to `S² × S²` is the
product of the two parametrisations at the poles.  So it carries every chain that represents
the orientation there to the product cube, up to one sign for all chains.

* `Manifold3.EightResolution.exists_localCube`
-/

open Set Topology Filter Module AlgebraicTopology ComplexConjugate
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The displacement from the first centre. -/
def firstShift (q : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ((q 0 - 4 / 5) / 16 : ℝ) + ((q 1 - 3 / 5) / 16 : ℝ) * Complex.I

/-- The displacement from the second centre. -/
def secondShift (q : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ((q 2 - 2 / 5) / 16 : ℝ) + ((q 3 - 1 / 5) / 16 : ℝ) * Complex.I

/-- The inner product of the displacements. -/
def shiftDot (q : EuclideanSpace ℝ (Fin 4)) : ℝ := (firstShift q * conj (secondShift q)).re

/-- The length of the first vector. -/
def shiftNorm (q : EuclideanSpace ℝ (Fin 4)) : ℝ := √(1 + Complex.normSq (firstShift q))

/-- The base coordinate of the point over a point of the cube. -/
def cubeBase (q : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  firstShift q * ((shiftNorm q + 1)⁻¹ : ℝ)

/-- The horizontal part of the tangent vector of the point over a point of the cube. -/
def cubeTangent (q : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ((shiftNorm q)⁻¹ : ℝ) * firstShift q + (shiftNorm q / (1 - shiftDot q) : ℝ) * secondShift q

/-- The point over a point of the cube, in the plane at zero. -/
def cubePoint (q : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  ((conj (cubeTangent q) + conj (cubeBase q) ^ 2 * cubeTangent q) *
    ((2 * (1 - Complex.normSq (cubeBase q) ^ 2))⁻¹ : ℝ), cubeBase q)

/-- The left inverse of the point over a point of the cube. -/
def cubeInverse (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  let d : ℂ := ((2 / (1 - Complex.normSq p.2) : ℝ)) * p.2
  let r : ℝ := (1 + Complex.normSq p.2)⁻¹
  let e : ℂ := ((4 * (p.2 * p.1).re - r * (Complex.normSq p.2 - 1))⁻¹ : ℝ) *
    (2 * (conj p.1 - p.2 ^ 2 * p.1) - r * (2 * p.2))
  !₂[16 * d.re + 4 / 5, 16 * d.im + 3 / 5, 16 * e.re + 2 / 5, 16 * e.im + 1 / 5]

/-- The domain of the coordinates. -/
def cubeDomain : Set (EuclideanSpace ℝ (Fin 4)) := {q | shiftDot q < 1}

/-- The first length is at least one. -/
theorem one_le_shiftNorm (q : EuclideanSpace ℝ (Fin 4)) : 1 ≤ shiftNorm q :=
  Real.one_le_sqrt.2 (le_add_of_nonneg_right (Complex.normSq_nonneg _))

/-- The square of the first length. -/
theorem shiftNorm_sq (q : EuclideanSpace ℝ (Fin 4)) :
    shiftNorm q ^ 2 = 1 + Complex.normSq (firstShift q) :=
  Real.sq_sqrt (add_nonneg zero_le_one (Complex.normSq_nonneg _))

/-- The square of the modulus of the base coordinate. -/
theorem normSq_cubeBase (q : EuclideanSpace ℝ (Fin 4)) :
    Complex.normSq (cubeBase q) = (shiftNorm q - 1) / (shiftNorm q + 1) := by
  have h1 := one_le_shiftNorm q
  have h2 := shiftNorm_sq q
  rw [cubeBase, map_mul, Complex.normSq_ofReal]
  field_simp
  linear_combination -h2

/-- The square of the modulus of the base coordinate is less than one. -/
theorem normSq_cubeBase_lt_one (q : EuclideanSpace ℝ (Fin 4)) :
    Complex.normSq (cubeBase q) < 1 := by
  have h1 := one_le_shiftNorm q
  rw [normSq_cubeBase, div_lt_one (by linarith)]
  linarith

/-- The base point over a point of the cube. -/
theorem zeroChartVec_cubeBase (q : EuclideanSpace ℝ (Fin 4)) :
    Ruled.zeroChartVec (cubeBase q) = (shiftNorm q)⁻¹ • sectionPoint (firstShift q) (-1) := by
  have h1 := one_le_shiftNorm q
  have e : (1 + Complex.normSq (cubeBase q))⁻¹ = (shiftNorm q + 1) / (2 * shiftNorm q) := by
    rw [normSq_cubeBase]
    have h2 : shiftNorm q ≠ 0 := by linarith
    have h3 : shiftNorm q + 1 ≠ 0 := by linarith
    field_simp
    ring_nf
    field_simp
  rw [Ruled.zeroChartVec, e, map_smul_sectionPoint, map_smul_sectionPoint, sectionPoint_inj]
  refine ⟨?_, ?_⟩
  · have h2 : ((shiftNorm q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have h3 : ((shiftNorm q : ℝ) : ℂ) + 1 ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.2 (by linarith)
    rw [cubeBase]
    push_cast
    field_simp
  · rw [normSq_cubeBase]
    have h2 : shiftNorm q ≠ 0 := by linarith
    have h3 : shiftNorm q + 1 ≠ 0 := by linarith
    field_simp
    ring

/-- The tangent vector over a point of the cube. -/
theorem tangentVec_cubePoint {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ cubeDomain) :
    Ruled.tangentVec (Ruled.inr (cubePoint q)) =
      sectionPoint (cubeTangent q) (shiftNorm q / (1 - shiftDot q) - (shiftNorm q)⁻¹) := by
  have hr := one_le_shiftNorm q
  have hz := normSq_cubeBase_lt_one q
  have hδ : 1 - shiftDot q ≠ 0 := sub_ne_zero.2 (ne_of_gt hq)
  have hn : (1 - (Complex.normSq (cubeBase q) : ℂ) ^ 2) ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    refine Complex.ofReal_ne_zero.2 ?_
    nlinarith [Complex.normSq_nonneg (cubeBase q)]
  have hc : 2 * (conj (cubePoint q).1 - (cubePoint q).2 ^ 2 * (cubePoint q).1) = cubeTangent q := by
    simp only [cubePoint, map_mul, map_add, map_pow, Complex.conj_conj, Complex.conj_ofReal]
    push_cast
    field_simp
    rw [← Complex.mul_conj]
    ring
  have horth := Ruled.inner_baseVec_tangentVec (Ruled.inr (cubePoint q))
  rw [Ruled.tangentVec_inr] at horth ⊢
  rw [hc] at horth ⊢
  rw [Ruled.baseVec_inr, show (cubePoint q).2 = cubeBase q from rfl, zeroChartVec_cubeBase,
    real_inner_smul_left, inner_sectionPoint,
    mul_eq_zero, or_iff_right (inv_ne_zero (by linarith))] at horth
  rw [sectionPoint_inj]
  refine ⟨rfl, ?_⟩
  have hV : (firstShift q * conj (cubeTangent q)).re =
      (shiftNorm q)⁻¹ * (shiftNorm q ^ 2 - 1) + shiftNorm q / (1 - shiftDot q) * shiftDot q := by
    rw [cubeTangent]
    generalize shiftNorm q / (1 - shiftDot q) = T
    rw [shiftNorm_sq, shiftDot]
    simp [Complex.normSq_apply]
    ring
  rw [show (cubePoint q).2 = cubeBase q from rfl]
  rw [hV] at horth
  field_simp at horth ⊢
  linear_combination -horth

/-- **In the coordinates the map to `S² × S²` is the product parametrisation.** -/
theorem pairMap_cubePoint {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ cubeDomain) :
    Ruled.pairMap (Ruled.inr (cubePoint q)) = pairParam q := by
  have hr := one_le_shiftNorm q
  have hδ : 0 < 1 - shiftDot q := sub_pos.2 hq
  have hp : Ruled.baseVec (Ruled.inr (cubePoint q)) =
      (shiftNorm q)⁻¹ • sectionPoint (firstShift q) (-1) := by
    rw [Ruled.baseVec_inr]
    exact zeroChartVec_cubeBase q
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change Ruled.baseVec _ = (Quadric.poleParam _ _ _ _ : EuclideanSpace ℝ (Fin 3))
    have hvec : Quadric.poleVec firstCentre (-1) !₂[q 0, q 1] = sectionPoint (firstShift q) (-1) := by
      rw [Quadric.poleVec_apply]
      simp [sectionPoint, firstShift, firstCentre]
    have hn : ‖sectionPoint (firstShift q) (-1)‖ = shiftNorm q := by
      rw [shiftNorm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_sectionPoint]
      ring_nf
    rw [hp, Quadric.poleParam_val, hvec, hn]
  · change Ruled.tiltVec _ = (Quadric.poleParam _ _ _ _ : EuclideanSpace ℝ (Fin 3))
    have hvec : Quadric.poleVec secondCentre 1 !₂[q 2, q 3] = sectionPoint (secondShift q) 1 := by
      rw [Quadric.poleVec_apply]
      simp [sectionPoint, secondShift, secondCentre]
    have e : Ruled.tangentVec (Ruled.inr (cubePoint q)) - Ruled.baseVec (Ruled.inr (cubePoint q)) =
        (shiftNorm q / (1 - shiftDot q)) • sectionPoint (secondShift q) 1 := by
      rw [tangentVec_cubePoint hq, hp]
      rw [cubeTangent]
      generalize shiftNorm q / (1 - shiftDot q) = T
      ext i
      fin_cases i <;> simp [sectionPoint]
    have hpos : 0 < shiftNorm q / (1 - shiftDot q) := div_pos (by linarith) hδ
    rw [Ruled.tiltVec, e, norm_smul, Real.norm_of_nonneg hpos.le, smul_smul,
      Quadric.poleParam_val, hvec]
    congr 1
    field_simp

/-- The left inverse undoes the coordinates. -/
theorem cubeInverse_cubePoint {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ cubeDomain) :
    cubeInverse (cubePoint q) = q := by
  have hr := one_le_shiftNorm q
  have hδ : 1 - shiftDot q ≠ 0 := sub_ne_zero.2 (ne_of_gt hq)
  have ht := tangentVec_cubePoint hq
  rw [Ruled.tangentVec_inr, sectionPoint_inj] at ht
  have hz := zeroChartVec_cubeBase q
  rw [Ruled.zeroChartVec, map_smul_sectionPoint, map_smul_sectionPoint, sectionPoint_inj] at hz
  obtain ⟨hz1, hz2⟩ := hz
  have hd : ((2 / (1 - Complex.normSq (cubeBase q)) : ℝ) : ℂ) * cubeBase q = firstShift q := by
    have h2 : ((shiftNorm q + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have e : 2 / (1 - Complex.normSq (cubeBase q)) = shiftNorm q + 1 := by
      rw [normSq_cubeBase]
      field_simp
      ring
    rw [e, cubeBase]
    push_cast at h2 ⊢
    field_simp
  have he : ((4 * ((cubePoint q).2 * (cubePoint q).1).re -
      (1 + Complex.normSq (cubePoint q).2)⁻¹ * (Complex.normSq (cubePoint q).2 - 1))⁻¹ : ℝ) *
      (2 * (conj (cubePoint q).1 - (cubePoint q).2 ^ 2 * (cubePoint q).1) -
        ((1 + Complex.normSq (cubePoint q).2)⁻¹ : ℝ) * (2 * (cubePoint q).2)) = secondShift q := by
    rw [show (cubePoint q).2 = cubeBase q from rfl] at ht ⊢
    rw [ht.1, ht.2, hz1, hz2, cubeTangent]
    have e : shiftNorm q / (1 - shiftDot q) - (shiftNorm q)⁻¹ - (shiftNorm q)⁻¹ * (-1) =
        shiftNorm q / (1 - shiftDot q) := by ring
    rw [e, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (div_ne_zero (by linarith) hδ), Complex.ofReal_one, one_mul]
  simp only [cubeInverse]
  rw [show (cubePoint q).2 = cubeBase q from rfl] at he ⊢
  rw [hd, he]
  ext i
  fin_cases i <;> simp [firstShift, secondShift] <;> ring

/-- The domain is open. -/
theorem isOpen_cubeDomain : IsOpen cubeDomain :=
  isOpen_lt (by unfold shiftDot firstShift secondShift; fun_prop) continuous_const

/-- The centre of the cube has displacements zero. -/
theorem shift_centre : firstShift (Manifold.FlatTorus.cubeCentre 4) = 0 ∧
    secondShift (Manifold.FlatTorus.cubeCentre 4) = 0 := by
  constructor <;> simp [firstShift, secondShift, Manifold.FlatTorus.cubeCentre_apply] <;> norm_num

/-- The centre of the cube lies over the origin. -/
theorem cubePoint_centre : cubePoint (Manifold.FlatTorus.cubeCentre 4) = 0 := by
  obtain ⟨h1, h2⟩ := shift_centre
  simp [cubePoint, cubeBase, cubeTangent, h1, h2]

/-- The coordinates are differentiable on their domain. -/
theorem differentiableAt_cubePoint {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ cubeDomain) :
    DifferentiableAt ℝ cubePoint q := by
  have hδ : 1 - shiftDot q ≠ 0 := sub_ne_zero.2 (ne_of_gt hq)
  have hp : 1 + Complex.normSq (firstShift q) ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)).ne'
  have hr : shiftNorm q ≠ 0 := (lt_of_lt_of_le one_pos (one_le_shiftNorm q)).ne'
  have hr1 : shiftNorm q + 1 ≠ 0 := by linarith [one_le_shiftNorm q]
  have hz : 2 * (1 - Complex.normSq (cubeBase q) ^ 2) ≠ 0 := by
    nlinarith [normSq_cubeBase_lt_one q, Complex.normSq_nonneg (cubeBase q)]
  have c0 : ∀ k : Fin 4, DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 4) => q k) q := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
  have hns : ∀ (f : EuclideanSpace ℝ (Fin 4) → ℂ), DifferentiableAt ℝ f q →
      DifferentiableAt ℝ (fun q => Complex.normSq (f q)) q := fun f hf =>
    (((Complex.reCLM.differentiableAt.comp q hf).mul (Complex.reCLM.differentiableAt.comp q hf)).add
      ((Complex.imCLM.differentiableAt.comp q hf).mul
        (Complex.imCLM.differentiableAt.comp q hf))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => Complex.normSq_apply _)
  have ho : ∀ (f : EuclideanSpace ℝ (Fin 4) → ℝ), DifferentiableAt ℝ f q →
      DifferentiableAt ℝ (fun q => ((f q : ℝ) : ℂ)) q := fun f hf =>
    Complex.ofRealCLM.differentiableAt.comp q hf
  have hc : ∀ (f : EuclideanSpace ℝ (Fin 4) → ℂ), DifferentiableAt ℝ f q →
      DifferentiableAt ℝ (fun q => conj (f q)) q := fun f hf =>
    Complex.conjCLE.differentiableAt.comp q hf
  have hd : DifferentiableAt ℝ firstShift q := by unfold firstShift; fun_prop
  have he : DifferentiableAt ℝ secondShift q := by unfold secondShift; fun_prop
  have hn : DifferentiableAt ℝ shiftNorm q :=
    ((differentiableAt_const 1).add (hns _ hd)).sqrt hp
  have hdot : DifferentiableAt ℝ shiftDot q :=
    Complex.reCLM.differentiableAt.comp q (hd.mul (hc _ he))
  have hb : DifferentiableAt ℝ cubeBase q :=
    hd.mul (ho _ ((hn.add_const 1).inv hr1))
  have hsub : DifferentiableAt ℝ (fun q => 1 - shiftDot q) q := hdot.const_sub 1
  have hquot : DifferentiableAt ℝ (fun q => shiftNorm q / (1 - shiftDot q)) q :=
    (hn.mul (hsub.inv hδ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  have ht : DifferentiableAt ℝ cubeTangent q :=
    ((ho _ (hn.inv hr)).mul hd).add
      ((ho _ hquot).mul he)
  exact (((hc _ ht).add (((hc _ hb).pow 2).mul ht)).mul (ho _ (((differentiableAt_const 2).mul
    ((differentiableAt_const 1).sub ((hns _ hb).pow 2))).inv hz))).prodMk hb

/-- The left inverse is differentiable at the origin. -/
theorem differentiableAt_cubeInverse : DifferentiableAt ℝ cubeInverse 0 := by
  have hns : ∀ (f : ℂ × ℂ → ℂ), DifferentiableAt ℝ f 0 →
      DifferentiableAt ℝ (fun q => Complex.normSq (f q)) 0 := fun f hf =>
    (((Complex.reCLM.differentiableAt.comp 0 hf).mul (Complex.reCLM.differentiableAt.comp 0 hf)).add
      ((Complex.imCLM.differentiableAt.comp 0 hf).mul
        (Complex.imCLM.differentiableAt.comp 0 hf))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => Complex.normSq_apply _)
  have ho : ∀ (f : ℂ × ℂ → ℝ), DifferentiableAt ℝ f 0 →
      DifferentiableAt ℝ (fun q => ((f q : ℝ) : ℂ)) 0 := fun f hf =>
    Complex.ofRealCLM.differentiableAt.comp 0 hf
  have h1 : DifferentiableAt ℝ (fun p : ℂ × ℂ => p.1) 0 := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun p : ℂ × ℂ => p.2) 0 := differentiableAt_snd
  have hs : DifferentiableAt ℝ (fun p : ℂ × ℂ => 1 - Complex.normSq p.2) 0 :=
    (hns _ h2).const_sub 1
  have hd0 : DifferentiableAt ℝ (fun p : ℂ × ℂ => 2 / (1 - Complex.normSq p.2)) 0 :=
    ((hs.inv (by simp)).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  have hd := (ho _ hd0).mul h2
  have hr : DifferentiableAt ℝ (fun p : ℂ × ℂ => (1 + Complex.normSq p.2)⁻¹) 0 :=
    ((differentiableAt_const (1 : ℝ)).add (hns _ h2)).inv (by simp)
  have he0 : DifferentiableAt ℝ (fun p : ℂ × ℂ => (4 * (p.2 * p.1).re -
      (1 + Complex.normSq p.2)⁻¹ * (Complex.normSq p.2 - 1))⁻¹) 0 :=
    (((differentiableAt_const (4 : ℝ)).mul (Complex.reCLM.differentiableAt.comp 0 (h2.mul h1))).sub
      (hr.mul ((hns _ h2).sub_const 1))).inv (by simp)
  have he := (ho _ he0).mul
    (((differentiableAt_const (2 : ℂ)).mul
      ((Complex.conjCLE.differentiableAt.comp 0 h1).sub ((h2.pow 2).mul h1))).sub
        ((ho _ hr).mul ((differentiableAt_const (2 : ℂ)).mul h2)))
  refine differentiableAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact (((Complex.reCLM.differentiableAt.comp 0 hd).const_mul 16).add_const _)
  · exact (((Complex.imCLM.differentiableAt.comp 0 hd).const_mul 16).add_const _)
  · exact (((Complex.reCLM.differentiableAt.comp 0 he).const_mul 16).add_const _)
  · exact (((Complex.imCLM.differentiableAt.comp 0 he).const_mul 16).add_const _)

/-- Points of affine simplices of the cube lie in the domain. -/
theorem affine_cubeVertex_mem (t : stdSimplex ℝ (Fin (4 + 1))) :
    SingularSimplex.affine (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))) t ∈
      cubeDomain := by
  have hb : ∀ j : Fin 4,
      0 ≤ (SingularSimplex.affine (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))) t) j ∧
      (SingularSimplex.affine (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))) t) j ≤ 1 := by
    intro j
    rw [Manifold.FlatTorus.affine_cubeVertex_apply]
    exact ⟨Manifold.FlatTorus.tailSum_nonneg t.2.1 _,
      (Manifold.FlatTorus.tailSum_le_sum t.2.1 _).trans_eq t.2.2⟩
  simp only [cubeDomain, mem_ofPred_eq, shiftDot, firstShift, secondShift, Complex.mul_re,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
  nlinarith [hb 0, hb 1, hb 2, hb 3]

/-- Chains homologous away from the origin go to chains homologous away from the pair of
poles. -/
theorem homologousRel_pairMap {c c' : singularChain Ruled 4}
    (h : HomologousRel {Ruled.inr 0}ᶜ c c') :
    HomologousRel {polePair}ᶜ (singularChainPush 4 Ruled.pairMap c)
      (singularChainPush 4 Ruled.pairMap c') := by
  obtain ⟨w, u, hu, hw⟩ := h
  refine ⟨singularChainPush 5 Ruled.pairMap w, singularChainPush 4 Ruled.pairMap u,
    singularChainPush_mem_singularChainsIn 4 Ruled.pairMap (T := {polePair}ᶜ) ?_ hu, ?_⟩
  · intro y hy h
    apply hy
    have hz : y ∈ Ruled.zeroSection := by
      by_contra hy'
      have h' := Ruled.pairMap_mem_antidiagonalCompl_iff.2 hy'
      rw [Set.mem_singleton_iff] at h
      rw [h] at h'
      exact h' (by simp [polePair, Quadric.southPole, Quadric.northPole])
    refine Ruled.eq_inr_zero_of_pairMap ?_ hz
    rw [Set.mem_singleton_iff] at h
    have h3 : (Ruled.pairMap y).1.1 = polePair.1.1 := by rw [h]
    refine h3.trans ?_
    ext i
    fin_cases i <;> simp [polePair, Quadric.southPole, sectionPoint]
  · rw [singularChainBoundary_singularChainPush]
    change singularChainPush 4 Ruled.pairMap (singularChainBoundary Ruled 5 w) = _
    rw [hw, map_sub, map_sub]

/-- **The map to `S² × S²` carries the local class at the origin to the product cube, up to a
universal sign.** -/
theorem exists_localCube : ∃ (ε : ℤ) (c₀ : singularChain Ruled 4), (ε = 1 ∨ ε = -1) ∧
    Manifold.IsLocalCycleAt Ruled.orientation c₀ (Ruled.inr 0) ∧
      HomologousRel {polePair}ᶜ (singularChainPush 4 Ruled.pairMap c₀)
        (ε • affineChain pairParam (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4)))) := by
  let q₀ := Manifold.FlatTorus.cubeCentre 4
  let gP : EuclideanSpace ℝ (Fin 4) → Plane := fun q => Plane.mk (cubePoint q)
  have hq₀ : q₀ ∈ cubeDomain := by
    simp [q₀, cubeDomain, shiftDot, shift_centre.1]
  have hgc : ContinuousOn gP cubeDomain := fun q hq =>
    (Plane.continuous_mk.continuousAt.comp
      (differentiableAt_cubePoint hq).continuousAt).continuousWithinAt
  have hg0 : gP q₀ = Plane.mk 0 := congrArg Plane.mk cubePoint_centre
  have huniq : ∀ q ∈ cubeDomain, gP q = Plane.mk 0 → q = q₀ := by
    intro q hq h
    have h1 : cubePoint q = cubePoint q₀ := by
      rw [cubePoint_centre]
      exact congrArg Plane.coe h
    rw [← cubeInverse_cubePoint hq, h1, cubeInverse_cubePoint hq₀]
  -- the derivative
  have hF := (differentiableAt_cubePoint hq₀).hasFDerivAt
  have hG := (cubePoint_centre ▸ differentiableAt_cubeInverse :
    DifferentiableAt ℝ cubeInverse (cubePoint q₀)).hasFDerivAt
  have hid : (fderiv ℝ cubeInverse (cubePoint q₀)).comp (fderiv ℝ cubePoint q₀) =
      ContinuousLinearMap.id ℝ _ :=
    (hG.comp q₀ hF).unique ((hasFDerivAt_id q₀).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_cubeDomain.mem_nhds hq₀) fun q hq => cubeInverse_cubePoint hq))
  have hinj : Function.Injective (fderiv ℝ cubePoint q₀) := fun v w h => by
    have := congrArg (fderiv ℝ cubeInverse (cubePoint q₀)) h
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hid] at this
  let L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℂ × ℂ :=
    (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ cubePoint q₀).toLinearMap hinj
      (by rw [← Plane.finrank_eq])).toContinuousLinearEquiv
  let L' : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := L.trans coordinates
  have hL : HasFDerivAt (fun q => extChartAt (𝓡∂ 4) (Plane.mk 0) (gP q))
      (L' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) q₀ := by
    have h0 : coordinates (cubePoint q₀) = 0 := by rw [cubePoint_centre, map_zero]
    have hexp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) =>
        WithLp.toLp 2 (Function.update x.ofLp 0 (Real.exp (x 0))))
        (ContinuousLinearMap.id ℝ _) (coordinates (cubePoint q₀)) := by
      rw [h0]
      refine ((hasStrictFDerivAt_piLp 2).2 fun i => ?_).hasFDerivAt
      have hi : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => x i)
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 :=
        PiLp.hasStrictFDerivAt_apply 2 0 i
      rcases eq_or_ne i 0 with rfl | h
      · simpa [ContinuousLinearMap.comp_id] using hi.exp
      · simpa [Function.update_of_ne h, ContinuousLinearMap.comp_id] using hi
    exact hexp.comp q₀ (coordinates.hasFDerivAt.comp q₀ hF)
  obtain ⟨B, hB1, -⟩ := Manifold.FlatTorus.exists_basis_cubeVertex (d := 4) one_pos
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
      (TangentSpace (𝓡∂ 4) (Plane.mk 0)) := B.map L'.toLinearEquiv
  have hb : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) (k : Fin (4 + 1)),
      (k : ℕ) = i + 1 → b i = L' (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4)) k -
        Manifold.FlatTorus.cubeVertex 1 0) := by
    intro i k hk
    have h := hB1 i k hk
    rw [one_smul] at h
    exact (Basis.map_apply B L'.toLinearEquiv i).trans (congrArg L' h)
  obtain ⟨ε, hε, hor⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (b.orientation = Plane.orientation.toFun (Plane.mk 0) ∧ ε = 1 ∨
        b.orientation = -Plane.orientation.toFun (Plane.mk 0) ∧ ε = -1) := by
    have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) (Plane.mk 0)) := Module.Finite.of_basis b
    rcases _root_.Orientation.eq_or_eq_neg b.orientation (Plane.orientation.toFun (Plane.mk 0))
      (Fintype.card_fin _) with h | h
    · exact ⟨1, Or.inl rfl, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨-1, Or.inr rfl, Or.inr ⟨h, rfl⟩⟩
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hloc := Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (o := Plane.orientation) hfin
    hgc (isOpen_cubeDomain.mem_nhds hq₀) hg0 (Plane.isInteriorPoint _) huniq L' hL
    (Manifold.FlatTorus.cubeVertex 1) affine_cubeVertex_mem stdSimplex.barycenter
    (fun k => lt_of_lt_of_eq (by positivity)
      (stdSimplex.barycenter_apply (𝕜 := ℝ) (X := Fin (4 + 1)) k).symm)
    Manifold.FlatTorus.affine_cubeVertex_one_barycenter b hb ε hor
  let ι : C(Plane, Ruled) := ⟨ruledGluing.inr, ruledGluing.continuous_inr⟩
  have hι := Manifold.OpenGluing.isLocalDiffeomorphAt_inr (I := 𝓡∂ 4) isSmooth_ruledGluing
    (Plane.mk (0 : ℂ × ℂ))
  have hx0 : (𝓡∂ 4).IsInteriorPoint (Ruled.inr 0) := baseStage.isInteriorPoint (Ruled.inr 0)
  have hpush : Manifold.IsLocalCycleAt Ruled.orientation
      (singularChainPush 4 ι (Finsupp.single
        (affineSimplexOn hgc (Manifold.FlatTorus.cubeVertex 1) affine_cubeVertex_mem) ε))
      (Ruled.inr 0) :=
    Manifold.IsLocalCycleAt.push hfin ι (Plane.isInteriorPoint _) hx0
      (hι.contMDiffAt.mdifferentiableAt (by simp)) (Ruled.preserves_inr _)
      (fun y hy => ruledGluing.inr_injective hy) hloc
  refine ⟨ε, _, hε, hpush, ?_⟩
  rw [singularChainPush_single, singularChainPush_single, affineChain, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  refine (HomologousRel.refl _ _).trans (Eq.subst ?_ (HomologousRel.refl _ _))
  congr 1
  refine SingularSimplex.ext_toMap fun t => ?_
  exact pairMap_cubePoint (affine_cubeVertex_mem t)

end EightResolution

end Manifold3
