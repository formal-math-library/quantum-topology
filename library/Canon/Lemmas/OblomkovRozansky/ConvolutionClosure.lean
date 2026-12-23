/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CechMap
import Canon.Lemmas.OblomkovRozansky.CyclicProduct

/-!
# The closure of a convolution

On the section `g₁ = g₂ = 1`, `Y₁ = Y₂` a convolution `X ⋆ Y` has values in the forms on the copy of
`G × 𝔫` that the convolution forgets.  Read at `(g_a⁻¹ X g_a, Y_a, g_a⁻¹ v)` and moved back by
`g_a`, they are the forms on the framed configurations `(X, g_a, Y_a, g_b, Y_b, v)` that are fixed
by `G`, with values in `X ⊗ σ^* Y`, and this identifies the two Čech homologies.

## Main definitions

* `OblomkovRozansky.closureField X Y`: evaluation at the second frame, as a field of degree zero.

## Main results

* `OblomkovRozansky.nonempty_convolutionClosure`: the closure of `X ⋆ Y` is the cyclic product.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization.BorelSpace.CopyMap

variable {n ℓ ℓ' : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S' : BorelSpace G' R₀' n ℓ'} {S : BorelSpace G R₀ n ℓ}
  (φ : CopyMap S' S) {W W' V V' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- Carrying forms commutes with the parity. -/
theorem pull_totalSign (σ : W →ₗ[ℂ] W) (m : Finset (Root n ℓ) → S.Point → W) :
    φ.pull (Forms.totalSign σ m) = Forms.totalSign σ (φ.pull m) := by
  funext T z
  simp only [Forms.totalSign, pull, Forms.reindex_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : Forms.reindexCoeff φ.rootMap A T = 0
  · simp [h]
  · rw [(Forms.eq_image_of_reindexCoeff_ne_zero _ h).2, _root_.map_smul, smul_comm]

/-- A translate of a map read through a map with copies. -/
theorem mapRep_toFun (ρ : Representation ℂ (EquivGroup G n ℓ) W) (h : EquivGroup G' n ℓ')
    (f : S.Point → W) (z : S'.Point) :
    S.mapRep ρ (φ.groupHom h) f (φ.toFun z) = ρ (φ.groupHom h) (f (φ.toFun (h⁻¹ • z))) := by
  rw [mapRep_apply, φ.toFun_smul, map_inv]

/-- Carrying a field acting on the left factor. -/
theorem pull_leftField (f : S.Field W W') :
    φ.pull (S.leftField V f) = S'.leftField V (φ.pull f) := by
  funext T z
  refine TensorProduct.ext' fun w v => ?_
  simp [BorelSpace.leftField, Forms.reindex_apply, LinearMap.sum_apply, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul']

/-- Carrying a field acting on the right factor. -/
theorem pull_rightField (σ : W →ₗ[ℂ] W) (p : ℤ) (g : S.Field V V') :
    φ.pull (S.rightField σ p g) = S'.rightField σ p (φ.pull g) := by
  funext T z
  refine TensorProduct.ext' fun w v => ?_
  simp only [BorelSpace.rightField, pull, Forms.reindex_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, TensorProduct.map_tmul, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : Forms.reindexCoeff φ.rootMap A T = 0
  · simp [h]
  · rw [(Forms.eq_image_of_reindexCoeff_ne_zero _ h).2, TensorProduct.tmul_smul]

end MatrixFactorization.BorelSpace.CopyMap

namespace OblomkovRozansky

variable {n : ℕ} (X Y : MixedFactorization (configurationSpace n 2) (potential n))

/-- The point of the section under a framed configuration: the configuration in the first frame. -/
def outerGaugePoint (z : FramedPoint n 2) : FramedPoint n 2 :=
  ⟨⟨((z.config.g 0)⁻¹).val * z.config.X * (z.config.g 0).val, fun _ => 1, fun _ => z.config.Y 0,
    fun _ => z.config.Y_strict 0⟩, ((z.config.g 0)⁻¹).val *ᵥ z.v⟩

theorem outerGaugePoint_mem (z : FramedPoint n 2) :
    outerGaugePoint z ∈ gaugeSet Finset.univ ∅ :=
  ⟨rfl, rfl, fun a _ => by simp [upperDifference, outerGaugePoint],
    fun a ha => absurd ha (Finset.notMem_empty a)⟩

theorem comp_outerGaugePoint_mem {a : FramedPoint n 2 → ℂ} (ha : a ∈ framedRing n 2) :
    (fun z => a (outerGaugePoint z)) ∈ framedRing n 2 := by
  have hg : ∀ i j, (fun z : FramedPoint n 2 => (z.config.g 0).val i j) ∈ framedRing n 2 :=
    fun i j => config_mem_framedRing (g_mem_configRing 0 i j)
  have hgi : ∀ i j, (fun z : FramedPoint n 2 => ((z.config.g 0)⁻¹).val i j) ∈ framedRing n 2 :=
    fun i j => by
      simpa [Matrix.coe_units_inv] using
        matrixInv_mem hg (config_mem_framedRing (detInv_mem_configRing 0)) i j
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨b, hb, rfl⟩ | ⟨i, rfl⟩
    · induction hb using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
        · exact matrixMul_mem (matrixMul_mem hgi fun i j =>
            config_mem_framedRing (X_mem_configRing i j)) hg q.1 q.2
        · exact Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val q.2.1 q.2.2)
        · exact Subalgebra.algebraMap_mem _ (((1 : GL (Fin n) ℂ).val).det)⁻¹
        · exact config_mem_framedRing (Y_mem_configRing 0 q.2.1 q.2.2)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · convert sum_mem (t := Finset.univ) fun (j : Fin n) _ =>
        mul_mem (hgi i j) (v_mem_framedRing j) using 1
      funext z
      simp [outerGaugePoint, mulVec, dotProduct, Finset.sum_apply]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The framed configurations over the section, the first copy of `B` acting as the one there. -/
def outerGauge (n : ℕ) : CopyMap (framedSpace n 2) (diagonalGauge n) where
  toFun z := ⟨outerGaugePoint z, outerGaugePoint_mem z⟩
  copies _ := 0
  groupPart := 1
  groupPart_regular a _ := by
    exact Subalgebra.algebraMap_mem _ (a ())
  regular := by
    rintro a ⟨b, hb, rfl⟩
    exact comp_outerGaugePoint_mem hb
  map_smul h z := by
    let b : EquivGroup Unit n 1 := ((), fun _ => h.2.1 0, h.2.2)
    refine Subtype.ext ?_
    show outerGaugePoint (h • z) =
      ((FreeTriple.matrixPart b, fun _ => h.2.1 0, h.2.2) : EquivGroup (GL (Fin n) ℂ) n 2) •
        outerGaugePoint z
    refine FramedPoint.ext (ConfigPoint.ext ?_ ?_ ?_) ?_
    · simp [b, outerGaugePoint, smul_config, smul_X, smul_g, Matrix.mul_assoc,
        _root_.mul_inv_rev]
    · funext k
      simp [b, outerGaugePoint, smul_config, smul_g]
    · funext k
      simp [b, outerGaugePoint, smul_config, smul_Y]
    · simp [b, outerGaugePoint, smul_config, smul_g, smul_v, mulVec_smul, mulVec_mulVec,
        Matrix.mul_assoc, _root_.mul_inv_rev]

/-- The second frame of a framed configuration, as a point of the fibre of `π₁₃`. -/
def innerPoint (z : FramedPoint n 2) : flagFibre n :=
  ⟨⟨0, fun _ => z.config.g 1, fun _ => z.config.Y 1, fun _ => z.config.Y_strict 1⟩, rfl⟩

/-- The configuration `(X; g_a, Y_a; g_b, Y_b; g_a, Y_a)`. -/
def tripleMap (n : ℕ) : CopyMap (framedSpace n 2) (configurationSpace n 3) where
  toFun z := ⟨z.config.X, fun k => z.config.g (![0, 1, 0] k), fun k => z.config.Y (![0, 1, 0] k),
    fun _ => z.config.Y_strict _⟩
  copies := ![0, 1, 0]
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
      · exact config_mem_framedRing (X_mem_configRing q.1 q.2)
      · exact config_mem_framedRing (g_mem_configRing _ q.2.1 q.2.2)
      · exact config_mem_framedRing (detInv_mem_configRing _)
      · exact config_mem_framedRing (Y_mem_configRing _ q.2.1 q.2.2)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul _ _ := rfl

/-- The convolution on the section `Y₁ = Y₂`. -/
abbrev closedConvolution : MixedFactorization (diagonalGauge n) fun z =>
    potential n ((gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).toFun z) :=
  gaugeObj (convolutionObj X Y) isNarrowClosed_univ isWideClosed_empty

/-- The element of the strongly acting group of the first frame. -/
def firstFrame (z : FramedPoint n 2) : EquivGroup (GL (Fin n) ℂ) n 3 :=
  (z.config.g 0, 1, 1)

/-- The value of a form on the fibre in the second frame, moved by the first frame. -/
def frameEval (z : FramedPoint n 2) (V : Finset (Root n 1)) :
    ((proj13 n).fibreModule (convolutionKernel X Y).rep) →ₗ[ℂ] (convolutionKernel X Y).carrier where
  toFun w := (convolutionKernel X Y).rep (firstFrame z)
    (w.1 V ((firstFrame z)⁻¹ • (show ((proj13 n).fibre).Point from innerPoint z)))
  map_add' _ _ := map_add ((convolutionKernel X Y).rep (firstFrame z)) _ _
  map_smul' c _ := map_smul ((convolutionKernel X Y).rep (firstFrame z)) c _

theorem fibreSign_convolution (w : ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    (proj13 n).fibreSign (convolutionKernel X Y).rep (convolutionKernel X Y).sign
        (convolutionKernel X Y).sign_rep
      ((proj13 n).fibreSign (convolutionKernel X Y).rep (convolutionKernel X Y).sign
        (convolutionKernel X Y).sign_rep w) = w :=
  (convolutionObj X Y).sign_sign w

/-- Evaluation at the second frame, a field from the convolution read in the first frame to the
cyclic product. -/
def closureField :
    (framedSpace n 2).Field ((proj13 n).fibreModule (convolutionKernel X Y).rep) (convolutionKernel X Y).carrier :=
  fun T z => if Root.outerPart (1 : Fin 2) T = ∅ then frameEval X Y z (Root.innerPart 1 T) else 0

/-- Cochains of the closure of a convolution carried to the framed configurations. -/
def closureCochain (m : Finset (Root n 1) → (diagonalGauge n).Point →
    ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    Finset (Root n 2) → FramedPoint n 2 → (convolutionKernel X Y).carrier :=
  (framedSpace n 2).act ((proj13 n).fibreSign (convolutionKernel X Y).rep (convolutionKernel X Y).sign (convolutionKernel X Y).sign_rep) (convolutionKernel X Y).sign (closureField X Y)
    ((outerGauge n).pull m)

theorem rootMap_outerGauge :
    (outerGauge n).rootMap = (Root.outer (1 : Fin 2) : Root n 1 ↪ Root n 2) := by
  funext a
  refine Root.ext' ?_ rfl rfl
  show (0 : Fin 2) = (1 : Fin 2).succAbove a.copy
  rw [Subsingleton.elim a.copy 0]
  rfl

theorem pull_outerGauge (m : Finset (Root n 1) → (diagonalGauge n).Point →
    ((proj13 n).fibreModule (convolutionKernel X Y).rep)) (U : Finset (Root n 1)) :
    (outerGauge n).pull m (U.map (Root.outer (1 : Fin 2))) =
      fun z => m U ((outerGauge n).toFun z) := by
  rw [CopyMap.pull, rootMap_outerGauge,
    ← Forms.comap_eq_reindex (π := (outerGauge n).toFun) _ (Root.mapCopy_strictMono _),
    Forms.comap_apply_map]

theorem pull_outerGauge_ne (m : Finset (Root n 1) → (diagonalGauge n).Point →
    ((proj13 n).fibreModule (convolutionKernel X Y).rep)) {T : Finset (Root n 2)}
    (h : Root.innerPart (1 : Fin 2) T ≠ ∅) : (outerGauge n).pull m T = 0 := by
  rw [CopyMap.pull, rootMap_outerGauge,
    ← Forms.comap_eq_reindex (π := (outerGauge n).toFun) _ (Root.mapCopy_strictMono _),
    Forms.comap_apply_of_forall_ne]
  rintro U rfl
  refine h ((congrArg (Root.innerPart 1) ?_).trans (Root.innerPart_join 1 U ∅))
  simp [Root.join]

theorem frameEval_sign (z : FramedPoint n 2) (V : Finset (Root n 1))
    (w : ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    (convolutionKernel X Y).sign (frameEval X Y z V w) =
      (-1 : ℂ) ^ V.card • frameEval X Y z V (((proj13 n).fibreSign (convolutionKernel X Y).rep (convolutionKernel X Y).sign (convolutionKernel X Y).sign_rep) w) := by
  show (convolutionKernel X Y).sign ((convolutionKernel X Y).rep _ _) =
    _ • (convolutionKernel X Y).rep _ (((proj13 n).fibreSign (convolutionKernel X Y).rep
      (convolutionKernel X Y).sign (convolutionKernel X Y).sign_rep w).1 V _)
  refine ((convolutionKernel X Y).sign_rep _ _).trans (Eq.symm ?_)
  refine (congrArg (fun u => (-1 : ℂ) ^ V.card • (convolutionKernel X Y).rep (firstFrame z) u)
    (Projection.fibreSign_apply _ _ _ _ _ _ _)).trans ?_
  rw [map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

theorem closureField_parity (T : Finset (Root n 2)) (z : FramedPoint n 2)
    (w : ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    (convolutionKernel X Y).sign (closureField X Y T z w) =
      (-1 : ℂ) ^ ((0 : ℤ) + T.card) • closureField X Y T z (((proj13 n).fibreSign (convolutionKernel X Y).rep (convolutionKernel X Y).sign (convolutionKernel X Y).sign_rep) w) := by
  unfold closureField
  split_ifs with h
  · rw [frameEval_sign, zero_add, zpow_natCast]
    congr 2
    conv_rhs => rw [← Root.join_parts (1 : Fin 2) T, Root.card_join, h]
    simp
  · simp

theorem conjParity_frameEval (k : ℕ) (z : FramedPoint n 2) (V : Finset (Root n 1)) :
    (conjParity ((proj13 n).fibreSign (convolutionKernel X Y).rep (convolutionKernel X Y).sign (convolutionKernel X Y).sign_rep) (convolutionKernel X Y).sign ^ k) (frameEval X Y z V) =
      ((-1 : ℂ) ^ V.card) ^ k • frameEval X Y z V := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul]
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.smul_apply, conjParity_apply, frameEval_sign,
      fibreSign_convolution X Y, LinearMap.smul_apply, smul_smul, pow_succ]

theorem closureField_inner (V : Finset (Root n 1)) (z : FramedPoint n 2) :
    closureField X Y (V.map (Root.inner (1 : Fin 2))) z = frameEval X Y z V := by
  have h : V.map (Root.inner (1 : Fin 2)) = Root.join 1 ∅ V := by simp [Root.join]
  rw [closureField, h, if_pos (Root.outerPart_join _ _ _), Root.innerPart_join]

theorem closureField_of_ne {A : Finset (Root n 2)} (h : Root.outerPart (1 : Fin 2) A ≠ ∅)
    (z : FramedPoint n 2) : closureField X Y A z = 0 :=
  if_neg h

/-- The value of a carried cochain on a monomial of the two copies. -/
theorem closureCochain_join (m : Finset (Root n 1) → (diagonalGauge n).Point →
    ((proj13 n).fibreModule (convolutionKernel X Y).rep)) (U V : Finset (Root n 1)) (z : FramedPoint n 2) :
    closureCochain X Y m (Root.join 1 U V) z =
      Root.joinSign 1 U V • frameEval X Y z V (m U ((outerGauge n).toFun z)) := by
  have hdisj := Root.disjoint_outer_inner (1 : Fin 2) U V
  have hsub : Root.join (1 : Fin 2) U V \ V.map (Root.inner 1) = U.map (Root.outer 1) := by
    rw [Root.join, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hdisj]
  simp only [closureCochain, BorelSpace.act, Forms.mul]
  rw [Finset.sum_eq_single (V.map (Root.inner 1))]
  · rw [hsub, pull_outerGauge, closureField_inner, conjParity_frameEval, LinearMap.id_apply,
      LinearMap.smul_apply, smul_smul]
    congr 1
    rw [Root.joinSign, Forms.shuffle_comm hdisj, Finset.card_map, Finset.card_map, ← pow_mul,
      mul_right_comm, ← pow_add, mul_comm V.card U.card, ← two_mul, pow_mul]
    simp
  · intro A hA hne
    have hsubset := Finset.mem_powerset.1 hA
    by_cases hA' : Root.outerPart (1 : Fin 2) A = ∅
    · rw [pull_outerGauge_ne X Y m, Pi.zero_apply, LinearMap.id_apply, map_zero, smul_zero]
      intro h0
      refine hne ?_
      rw [← Root.join_parts (1 : Fin 2) A, hA']
      simp only [Root.join, Finset.map_empty, Finset.empty_union]
      congr 1
      ext b
      simp only [Root.innerPart, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hb => (Root.inner_mem_join 1).1 (hsubset hb), fun hb => ?_⟩
      by_contra hb'
      have : b ∈ Root.innerPart (1 : Fin 2) (Root.join 1 U V \ A) := by
        simp [Root.innerPart, Root.inner_mem_join, hb, hb']
      simp [h0] at this
    · simp [closureField_of_ne X Y hA']
  · intro h
    refine absurd (Finset.mem_powerset.2 ?_) h
    exact Finset.subset_union_right

theorem closureCochain_ext (a : Root n 1) (m : Finset (Root n 1) → (diagonalGauge n).Point →
    ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    closureCochain X Y (Forms.ext a m) = Forms.ext (Root.outer 1 a) (closureCochain X Y m) := by
  have h := BorelSpace.act_scalarMul (S := framedSpace n 2) (p := 0)
    (fibreSign_convolution X Y) (closureField_parity X Y)
    (Forms.single {Root.outer (1 : Fin 2) a} fun _ => (1 : ℂ)) ((outerGauge n).pull m)
  rw [Forms.parityTwist_zero] at h
  simp only [closureCochain, CopyMap.pull, Forms.reindex_ext, rootMap_outerGauge]
  simp only [CopyMap.pull, rootMap_outerGauge] at h
  exact h

theorem flattenFibre_ext (a : Root n 2) (N : Finset (Root n 2) → (configurationSpace n 2).Point →
    ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    (proj13 n).flattenFibre (convolutionKernel X Y).rep (Forms.ext a N) =
      Forms.ext (Root.outer 1 a) ((proj13 n).flattenFibre (convolutionKernel X Y).rep N) := by
  refine ((proj13 n).flattenFibre_scalarMul (convolutionKernel X Y).rep
    (Forms.single {a} fun _ => (1 : ℂ)) N).trans ?_
  rw [Morphism.comap, Forms.comap_single, Finset.map_singleton]
  rfl

/-- The point of the section under a framed configuration, moved by the first frame. -/
theorem firstFrame_smul_gaugeMap (z : FramedPoint n 2) :
    (((z.config.g 0, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) •
      ((gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).toFun
        ((outerGauge n).toFun z) : ConfigPoint n 2)) = ((proj13 n).equiv ((tripleMap n).toFun z)).1 := by
  show ((z.config.g 0, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • (outerGaugePoint z).config = _
  refine ConfigPoint.ext ?_ ?_ ?_
  · simp [smul_X, outerGaugePoint, tripleMap, Matrix.mul_assoc]
    rfl
  · funext k
    fin_cases k <;> simp [smul_g, outerGaugePoint, tripleMap] <;> rfl
  · funext k
    fin_cases k <;> simp [smul_Y, outerGaugePoint, tripleMap] <;> rfl

/-- A fixed cochain of the convolution, flattened and read on `(X; g_a, g_b, g_a)`, is what its
restriction to the section carries to the framed configurations. -/
theorem closureCochain_pull {N : Finset (Root n 2) → (configurationSpace n 2).Point →
      ((proj13 n).fibreModule (convolutionKernel X Y).rep)}
    (hfix : ∀ g : GL (Fin n) ℂ,
      (configurationSpace n 2).formRep ((proj13 n).fibreRep (convolutionKernel X Y).rep) (g, 1, 1) N = N) :
    closureCochain X Y
        ((gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).pull N) =
      (tripleMap n).pull ((proj13 n).flattenFibre (convolutionKernel X Y).rep N) := by
  have hadd : ∀ x y : Finset (Root n 2) → (configurationSpace n 2).Point →
      ((proj13 n).fibreModule (convolutionKernel X Y).rep),
      closureCochain X Y ((gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).pull
          (x + y)) =
        closureCochain X Y ((gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).pull x) +
        closureCochain X Y
          ((gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).pull y) := fun x y => by
    simp only [closureCochain, map_add, BorelSpace.act_add]
  suffices h : ∀ (A : Finset (Root n 2)) (f : (configurationSpace n 2).Point →
      ((proj13 n).fibreModule (convolutionKernel X Y).rep)),
      (∀ g : GL (Fin n) ℂ, (configurationSpace n 2).mapRep ((proj13 n).fibreRep (convolutionKernel X Y).rep) (g, 1, 1) f =
        f) →
      closureCochain X Y
          ((gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).pull
            (Forms.single A f)) =
        (tripleMap n).pull
          ((proj13 n).flattenFibre (convolutionKernel X Y).rep (Forms.single A f)) by
    have hA : ∀ A g, (configurationSpace n 2).mapRep ((proj13 n).fibreRep (convolutionKernel X Y).rep) (g, 1, 1) (N A) =
        N A := fun A g => by
      have e := congrFun (hfix g) A
      simp only [formRep, monomialWeight_left, strongIncl_left, Units.val_one, one_smul] at e
      exact e
    rw [← Forms.sum_single N]
    generalize (Finset.univ : Finset (Finset (Root n 2))) = s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, map_zero, show (proj13 n).flattenFibre (convolutionKernel X Y).rep
          (0 : Finset (Root n 2) → (configurationSpace n 2).Point →
            ((proj13 n).fibreModule (convolutionKernel X Y).rep)) = 0 from Projection.flatten_zero _,
        map_zero]
      simp [closureCochain]
    | insert A s hAs ih =>
      rw [Finset.sum_insert hAs, hadd, ih, h A (N A) (hA A)]
      exact (map_add (tripleMap n).pull _ _).symm.trans
        (congrArg _ ((proj13 n).flattenFibre_add _ _ _).symm)
  intro A
  induction A using Finset.induction with
  | empty =>
    intro f hf
    rw [CopyMap.pull, Forms.reindex_single_empty]
    have hflat : (proj13 n).flattenFibre (convolutionKernel X Y).rep (Forms.single ∅ f) =
        Forms.comap (Root.inner (1 : Fin 3)) id fun V z =>
          (f ((proj13 n).equiv z).1).1 V ((proj13 n).equiv z).2 := by
      funext T z
      obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join (1 : Fin 3) U V = T :=
        ⟨_, _, Root.join_parts 1 T⟩
      by_cases hU : U = ∅
      · subst hU
        rw [show Root.join (1 : Fin 3) ∅ V = V.map (Root.inner 1) by simp [Root.join],
          Forms.comap_apply_map]
        simp [Projection.flattenFibre, Projection.flatten,
          show V.map (Root.inner (1 : Fin 3)) = Root.join 1 ∅ V by simp [Root.join],
          Forms.single_apply_self, show (proj13 n).copy = 1 from rfl]
      · rw [Forms.comap_apply_of_forall_ne]
        · simp [Projection.flattenFibre, Projection.flatten,
            Forms.single_apply_ne hU, show (proj13 n).copy = 1 from rfl]
        intro B hB
        refine hU ((Root.outerPart_join 1 U V).symm.trans ((congrArg _ hB).trans ?_))
        rw [show B.map (Root.inner (1 : Fin 3)) = Root.join 1 ∅ B by simp [Root.join],
          Root.outerPart_join]
    have hroot : (tripleMap n).rootMap ∘ (Root.inner (1 : Fin 3) : Root n 1 ↪ Root n 3) =
        (Root.inner (1 : Fin 2) : Root n 1 ↪ Root n 2) := by
      funext b
      exact Root.ext' rfl rfl rfl
    rw [hflat, CopyMap.pull, Forms.comap_eq_reindex id (Root.inner (1 : Fin 3)) (Root.mapCopy_strictMono _),
      Forms.reindex_reindex, hroot,
      ← Forms.comap_eq_reindex (π := id ∘ (tripleMap n).toFun) (Root.inner (1 : Fin 2))
        (Root.mapCopy_strictMono _)]
    funext T z
    obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join (1 : Fin 2) U V = T := ⟨_, _, Root.join_parts 1 T⟩
    rw [closureCochain_join]
    by_cases hU : U = ∅
    · subst hU
      rw [Forms.single_apply_self, Root.joinSign_empty, one_smul,
        show Root.join (1 : Fin 2) ∅ V = V.map (Root.inner 1) by simp [Root.join],
        Forms.comap_apply_map]
      have e := congrFun (hf (z.config.g 0)) ((proj13 n).equiv ((tripleMap n).toFun z)).1
      rw [mapRep_apply] at e
      simp only [Function.comp_apply, id_eq]
      rw [← e]
      simp only [← firstFrame_smul_gaugeMap, inv_smul_smul]
      have hext : extendHom (GL (Fin n) ℂ) n (1 : Fin 3) (z.config.g 0, 1, 1) = firstFrame z :=
        Prod.ext rfl (Prod.ext (funext fun j => by
          cases j using Fin.succAboveCases (1 : Fin 3) with
          | x => simp [extendHom, firstFrame]
          | p j => simp [extendHom, firstFrame]) rfl)
      have hy : ((proj13 n).equiv ((tripleMap n).toFun z)).2 = innerPoint z := rfl
      rw [hy]
      show (convolutionKernel X Y).rep _ _ = (proj13 n).rawRep (convolutionKernel X Y).rep
        (z.config.g 0, 1, 1) _ V (innerPoint z)
      refine Eq.trans ?_ (Projection.rawRep_apply (proj13 n) (convolutionKernel X Y).rep
        (z.config.g 0, 1, 1) _ V (innerPoint z)).symm
      simp [show (proj13 n).copy = 1 from rfl, hext]
    · rw [Forms.single_apply_ne hU, Pi.zero_apply, map_zero, smul_zero,
        Forms.comap_apply_of_forall_ne]
      · rfl
      intro B hB
      refine hU ((Root.outerPart_join 1 U V).symm.trans ((congrArg _ hB).trans ?_))
      rw [show B.map (Root.inner (1 : Fin 2)) = Root.join 1 ∅ B by simp [Root.join],
        Root.outerPart_join]
  | insert a s ha ih =>
    intro f hf
    have hroot : Root.outer (1 : Fin 2)
        ((gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).rootMap a) =
          (tripleMap n).rootMap (Root.outer (1 : Fin 3) a) := by
      refine Root.ext' ?_ rfl rfl
      show (0 : Fin 2) = (![0, 1, 0] : Fin 3 → Fin 2) ((1 : Fin 3).succAbove a.copy)
      generalize a.copy = k
      fin_cases k <;> rfl
    rw [Forms.single_insert ha, flattenFibre_ext, CopyMap.pull, Forms.reindex_ext,
      closureCochain_ext, hroot, CopyMap.pull, Forms.reindex_ext,
      ih _ fun g => by rw [map_smul, hf]]

theorem tripleMap_rep (h : EquivGroup (GL (Fin n) ℂ) n 2) :
    (convolutionKernel X Y).rep ((tripleMap n).groupHom h) = (cyclicObj X Y).rep h := by
  refine TensorProduct.ext' fun x y => ?_
  show X.rep _ x ⊗ₜ[ℂ] Y.rep _ y = X.rep _ x ⊗ₜ[ℂ] Y.rep _ y
  congr 3 <;>
  · refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
    fin_cases k <;> rfl

theorem pull_tripleMap_diff :
    (tripleMap n).pull (convolutionKernel X Y).diff = (cyclicObj X Y).diff := by
  show (tripleMap n).pull (EquivariantFactorization.tensorDiff ((proj12 n).pullbackObj X)
      ((proj23 n).pullbackObj Y)) =
    EquivariantFactorization.tensorDiff (frameObj (φ := forgetVector n 2) rfl X)
      (frameObj (φ := (forgetVector n 2).comp (framedSwap n)) rfl Y)
  rw [EquivariantFactorization.tensorDiff, map_add, (tripleMap n).pull_leftField,
    (tripleMap n).pull_rightField, EquivariantFactorization.tensorDiff]
  refine congrArg₂ (· + ·) (congrArg ((framedSpace n 2).leftField _) ?_)
    (congrArg ((framedSpace n 2).rightField _ 1) ?_) <;>
  · refine Eq.trans (congrArg (fun u => (tripleMap n).pull u)
      (Forms.comap_eq_reindex (V := _ →ₗ[ℂ] _) _ _ (Root.mapCopy_strictMono _) _)) ?_
    refine Eq.trans (Forms.reindex_reindex _ _ _ _ _) ?_
    refine congrArg₂ (fun e π => Forms.reindex e π _) (funext fun a => Root.ext' ?_ rfl rfl)
      (funext fun z => ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_))
    · obtain ⟨c, _, _, _⟩ := a
      fin_cases c <;> rfl
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl

/-- The total operator of the cyclic product on a cochain of `X_3` carried to the framed
configurations. -/
theorem cyclic_total_pull {M : Finset (Root n 3) → (configurationSpace n 3).Point →
      (convolutionKernel X Y).carrier}
    (hM : M ∈ (configurationSpace n 3).cochains (convolutionKernel X Y).carrier) :
    (cyclicObj X Y).total ((tripleMap n).pull M) =
      (tripleMap n).pull ((convolutionKernel X Y).total M) := by
  rw [← (tripleMap n).totalOp_pull (convolutionKernel X Y) (cyclicObj X Y).rational
    (fun r t w => by rw [tripleMap_rep]; rfl) rfl hM fun r t T => funext fun z => by
      rw [mapRep_apply, show (tripleMap n).rootPart r t = 1 by
        simp [CopyMap.rootPart, tripleMap, rootSubgroup], map_one, inv_one, one_smul,
        Module.End.one_apply], pull_tripleMap_diff]
  rfl

theorem closureCochain_add (m m' : Finset (Root n 1) → (diagonalGauge n).Point →
    ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    closureCochain X Y (m + m') = closureCochain X Y m + closureCochain X Y m' := by
  simp only [closureCochain, map_add, BorelSpace.act_add]

theorem closureCochain_scalarMul (α : Finset (Root n 1) → (diagonalGauge n).Point → ℂ)
    (m : Finset (Root n 1) → (diagonalGauge n).Point →
      ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    closureCochain X Y (Forms.scalarMul α m) =
      Forms.scalarMul ((outerGauge n).pull α) (closureCochain X Y m) := by
  have h := BorelSpace.act_scalarMul (S := framedSpace n 2) (p := 0)
    (fibreSign_convolution X Y) (closureField_parity X Y) ((outerGauge n).pull α)
    ((outerGauge n).pull m)
  rw [Forms.parityTwist_zero] at h
  refine Eq.trans ?_ h
  exact congrArg ((framedSpace n 2).act _ _ _) (Forms.reindex_mul _ _ _ _ _ _)

theorem firstFrame_mem {a : EquivGroup (GL (Fin n) ℂ) n 3 → ℂ}
    (ha : a ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n 3) :
    (fun z : FramedPoint n 2 => a (firstFrame z)) ∈ framedRing n 2 := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · induction hc using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with ⟨p, rfl⟩ | rfl
        · exact config_mem_framedRing (g_mem_configRing 0 p.1 p.2)
        · exact config_mem_framedRing (detInv_mem_configRing 0)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2)
    · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2 p.2)⁻¹
    · rcases hy with rfl | rfl | rfl | rfl <;> simp [firstFrame, ← Pi.one_def]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The second frame seen from the first, a point of the fibre. -/
def relativePoint (z : FramedPoint n 2) : flagFibre n :=
  ⟨⟨0, fun _ => (z.config.g 0)⁻¹ * z.config.g 1, fun _ => z.config.Y 1,
    fun _ => z.config.Y_strict 1⟩, rfl⟩

theorem firstFrame_inv_smul (z : FramedPoint n 2) :
    (firstFrame z)⁻¹ • (show ((proj13 n).fibre).Point from innerPoint z) = relativePoint z := by
  refine Subtype.ext (ConfigPoint.ext (funext fun i => funext fun j => ?_) ?_ ?_)
  · exact congrFun (congrFun ((((firstFrame z)⁻¹ •
      (show ((proj13 n).fibre).Point from innerPoint z)) : flagFibre n)).2 i) j
  · funext k
    show (z.config.g 0)⁻¹ * z.config.g 1 * (1 : GL (Fin n) ℂ)⁻¹ = _
    simp [relativePoint]
  · funext k
    show ((((1 : ℂˣ)⁻¹ ^ 2 * (1 : ℂˣ)⁻¹ ^ 2 : ℂˣ) : ℂ) •
      (((1 : borelSubgroup n) : GL (Fin n) ℂ)⁻¹.val * z.config.Y 1 *
        (((1 : borelSubgroup n) : GL (Fin n) ℂ)⁻¹⁻¹).val)) = _
    simp [relativePoint]

theorem comp_relativePoint_mem {a : flagFibre n → ℂ}
    (ha : a ∈ (configRing n 1).map (restrictFlag n)) :
    (fun z : FramedPoint n 2 => a (relativePoint z)) ∈ framedRing n 2 := by
  have hg : ∀ i j, (fun z : FramedPoint n 2 => (z.config.g 0).val i j) ∈ framedRing n 2 :=
    fun i j => config_mem_framedRing (g_mem_configRing 0 i j)
  have hgi : ∀ i j, (fun z : FramedPoint n 2 => ((z.config.g 0)⁻¹).val i j) ∈ framedRing n 2 :=
    fun i j => by
      simpa [Matrix.coe_units_inv] using
        matrixInv_mem hg (config_mem_framedRing (detInv_mem_configRing 0)) i j
  obtain ⟨b, hb, rfl⟩ := ha
  show (fun z => b (relativePoint z).1) ∈ framedRing n 2
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
    · exact Subalgebra.zero_mem _
    · exact matrixMul_mem hgi
        (fun i j => config_mem_framedRing (g_mem_configRing 1 i j)) q.2.1 q.2.2
    · convert mul_mem (matrixDet_mem hg)
        (config_mem_framedRing (detInv_mem_configRing 1)) using 1
      funext z
      simp [relativePoint, Matrix.coe_units_inv, Matrix.det_nonsing_inv, mul_comm]
    · exact config_mem_framedRing (Y_mem_configRing 1 q.2.1 q.2.2)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem frameEval_eq (z : FramedPoint n 2) (V : Finset (Root n 1))
    (w : (proj13 n).fibreModule (convolutionKernel X Y).rep) :
    frameEval X Y z V w = (convolutionKernel X Y).rep (firstFrame z)
      (w.1 V (relativePoint z)) :=
  congrArg (fun y => (convolutionKernel X Y).rep (firstFrame z) (w.1 V y)) (firstFrame_inv_smul z)

theorem frameEval_mem (V : Finset (Root n 1))
    (w : (proj13 n).fibreModule (convolutionKernel X Y).rep) :
    (fun z => frameEval X Y z V w) ∈
      regularMaps (framedSpace n 2).ring (convolutionKernel X Y).carrier := by
  simp only [frameEval_eq]
  exact apply_mem_regularMaps (S := framedSpace n 2) (L := fun z => (convolutionKernel X Y).rep (firstFrame z))
    (fun u => comp_mem_regularMaps firstFrame (fun _ ha => firstFrame_mem ha)
      ((convolutionKernel X Y).rational u))
    (comp_mem_regularMaps relativePoint (fun _ ha => comp_relativePoint_mem ha) (w.2.1 V))

theorem closureCochain_mem {m : Finset (Root n 1) → (diagonalGauge n).Point →
      ((proj13 n).fibreModule (convolutionKernel X Y).rep)}
    (hm : m ∈ (diagonalGauge n).cochains ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    closureCochain X Y m ∈ (framedSpace n 2).cochains (convolutionKernel X Y).carrier :=
  act_mem_cochains (fun T w => by
    unfold closureField
    split_ifs
    · exact frameEval_mem X Y _ w
    · exact Submodule.zero_mem _) ((outerGauge n).pull_mem_cochains hm)

/-- The representation of the convolution on the section. -/
abbrev closedRep :=
  (gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).pullRep
    ((proj13 n).fibreRep (convolutionKernel X Y).rep)

/-- The total operator of the convolution on the section. -/
abbrev closedTotal (m : Finset (Root n 1) → (diagonalGauge n).Point →
    ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    Finset (Root n 1) → (diagonalGauge n).Point →
      ((proj13 n).fibreModule (convolutionKernel X Y).rep) :=
  (diagonalGauge n).totalOp (closedRep X Y)
    ((proj13 n).fibreSign (convolutionKernel X Y).rep (convolutionKernel X Y).sign
      (convolutionKernel X Y).sign_rep)
    ((gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).pull
      ((proj13 n).pushDiff (convolutionKernel X Y))) m

/-- **The carried cochains commute with the total operators.** -/
theorem closureCochain_total {m : Finset (Root n 1) → (diagonalGauge n).Point →
      ((proj13 n).fibreModule (convolutionKernel X Y).rep)}
    (hm : m ∈ (diagonalGauge n).cochains ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    closureCochain X Y (closedTotal X Y m) =
      (cyclicObj X Y).total (closureCochain X Y m) := by
  refine BorelSpace.cochains_induction (P := fun m => closureCochain X Y (closedTotal X Y m) =
      (cyclicObj X Y).total (closureCochain X Y m))
    hm ?_ (fun x y hx hy ex ey => ?_) fun α hα v => ?_
  · rw [show closedTotal X Y 0 = 0 from (closedConvolution X Y).total_zero,
      show closureCochain X Y 0 = 0 by simp [closureCochain]]
    exact ((cyclicObj X Y).total_zero).symm
  · rw [show closedTotal X Y (x + y) = closedTotal X Y x + closedTotal X Y y from
        (closedConvolution X Y).total_add hx hy, closureCochain_add, closureCochain_add, ex, ey]
    exact ((cyclicObj X Y).total_add (closureCochain_mem X Y hx) (closureCochain_mem X Y hy)).symm
  · have hv := BorelSpace.const_mem_cochains (S := diagonalGauge n) v
    obtain ⟨f, hf, hfix, hv'⟩ :=
      exists_frameLift ((proj13 n).isRationalRep_fibreRep _ (convolutionKernel X Y).rational) v
    have hMmem := BorelSpace.single_mem_cochains (S := configurationSpace n 2) ∅ hf
    have hMfix : ∀ g : GL (Fin n) ℂ, (configurationSpace n 2).formRep
        ((proj13 n).fibreRep (convolutionKernel X Y).rep) (g, 1, 1) (Forms.single ∅ f) =
          Forms.single ∅ f := fun g => funext fun T => by
      simp only [formRep, monomialWeight_left, strongIncl_left, Units.val_one, one_smul]
      by_cases hT : T = ∅
      · subst hT; rw [Forms.single_apply_self, hfix]
      · rw [Forms.single_apply_ne hT, map_zero]
    have hpull : (gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).pull
        (Forms.single ∅ f) = Forms.single ∅ fun _ => v := by
      rw [CopyMap.pull, Forms.reindex_single_empty]
      exact congrArg _ (funext fun z => hv' _ z.2.1)
    have hbase : closureCochain X Y (closedTotal X Y (Forms.single ∅ fun _ => v)) =
        (cyclicObj X Y).total (closureCochain X Y (Forms.single ∅ fun _ => v)) := by
      have hfix' : (gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).IsRootFixed
          ((proj13 n).fibreRep (convolutionKernel X Y).rep) (Forms.single ∅ f) :=
        CopyMap.isRootFixed_single _ fun r t => hfix _
      have hg : closedTotal X Y ((gaugeMap Finset.univ ∅ isNarrowClosed_univ
          isWideClosed_empty).pull (Forms.single ∅ f)) =
          (gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).pull
            ((convolutionObj X Y).total (Forms.single ∅ f)) :=
        (gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).totalOp_pull
          (convolutionObj X Y) (closedConvolution X Y).rational (fun _ _ _ => rfl) rfl hMmem hfix'
      rw [← hpull, closureCochain_pull X Y hMfix, hg]
      exact ((closureCochain_pull X Y fun g => formRep_total (X := convolutionObj X Y)
          (M := Forms.single ∅ f) hMmem hMfix g).trans
        (congrArg (tripleMap n).pull (flatten_total_convolution X Y hMmem))).trans
        (cyclic_total_pull X Y ((proj13 n).flatten_mem_cochains _ hMmem)).symm
    have hL : closedTotal X Y (Forms.scalarMul α (Forms.single ∅ fun _ => v)) =
        Forms.scalarMul ((diagonalGauge n).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) α)
            (Forms.single ∅ fun _ => v) +
          Forms.scalarMul (Forms.totalSign LinearMap.id α)
            (closedTotal X Y (Forms.single ∅ fun _ => v)) :=
      EquivariantFactorization.totalOp_scalarMul (closedConvolution X Y).rational (closedConvolution X Y).sign_sign
        (closedConvolution X Y).homogeneous.parity hα hv
    have hce : (framedSpace n 2).ce (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
        ((outerGauge n).pull α) = (outerGauge n).pull
          ((diagonalGauge n).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) α) :=
      (outerGauge n).ce_pull isRationalRep_trivial isRationalRep_trivial (fun _ _ _ => rfl) hα
        fun r t T => funext fun z => by
          rw [mapRep_apply, show (outerGauge n).rootPart r t = 1 from rfl]
          simp
    rw [hL, closureCochain_add, closureCochain_scalarMul, closureCochain_scalarMul, hbase,
      closureCochain_scalarMul, (outerGauge n).pull_totalSign, ← hce]
    exact (EquivariantFactorization.totalOp_scalarMul (cyclicObj X Y).rational (cyclicObj X Y).sign_sign
      (cyclicObj X Y).homogeneous.parity ((outerGauge n).pull_mem_cochains hα)
      (closureCochain_mem X Y hv)).symm

/-- A point of the section and one of the fibre as a framed configuration with the first frame
the identity. -/
def pairPoint (x : (diagonalGauge n).Point) (y : flagFibre n) : FramedPoint n 2 :=
  ⟨⟨x.1.config.X, ![1, y.1.g 0], ![x.1.config.Y 0, y.1.Y 0], fun k => by
    fin_cases k
    · exact x.1.config.Y_strict 0
    · exact y.1.Y_strict 0⟩, x.1.v⟩

theorem gauge_Y_one (x : (diagonalGauge n).Point) : x.1.config.Y 1 = x.1.config.Y 0 := by
  ext i j
  by_cases h : i < j
  · exact (sub_eq_zero.1 (x.2.2.2.1 ⟨0, i, j, h⟩ (Finset.mem_univ _))).symm
  · rw [x.1.config.Y_strict 1 i j (not_lt.1 h), x.1.config.Y_strict 0 i j (not_lt.1 h)]

theorem outerGauge_pairPoint (x : (diagonalGauge n).Point) (y : flagFibre n) :
    (outerGauge n).toFun (pairPoint x y) = x := by
  refine Subtype.ext (FramedPoint.ext (ConfigPoint.ext ?_ ?_ ?_) ?_)
  · show ((1 : GL (Fin n) ℂ)⁻¹).val * x.1.config.X * (1 : GL (Fin n) ℂ).val = _
    simp
  · funext k
    show (1 : GL (Fin n) ℂ) = _
    fin_cases k
    · exact x.2.1.symm
    · exact x.2.2.1.symm
  · funext k
    show x.1.config.Y 0 = _
    fin_cases k
    · rfl
    · exact (gauge_Y_one x).symm
  · show ((1 : GL (Fin n) ℂ)⁻¹).val *ᵥ x.1.v = _
    simp

theorem relativePoint_pairPoint (x : (diagonalGauge n).Point) (y : flagFibre n) :
    relativePoint (pairPoint x y) = y := by
  refine Subtype.ext (ConfigPoint.ext y.2.symm ?_ ?_) <;>
  · funext k
    rw [Subsingleton.elim k 0]
    simp [relativePoint, pairPoint]

theorem pairPoint_relativePoint (z : FramedPoint n 2) :
    ((z.config.g 0, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2)⁻¹ • z =
      pairPoint ((outerGauge n).toFun z) (relativePoint z) := by
  rw [show ((z.config.g 0, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2)⁻¹ = ((z.config.g 0)⁻¹, 1, 1) by
    simp]
  refine FramedPoint.ext (ConfigPoint.ext ?_ ?_ ?_) ?_
  · simp [smul_config, smul_X, pairPoint, outerGauge, outerGaugePoint]
  · funext k
    fin_cases k <;> simp [smul_config, smul_g, pairPoint, relativePoint]
  · funext k
    fin_cases k <;> simp [smul_config, smul_Y, pairPoint, relativePoint, outerGauge, outerGaugePoint]
  · simp [smul_v, pairPoint, outerGauge, outerGaugePoint]

theorem comp_pairPoint_mem {a : FramedPoint n 2 → ℂ} (ha : a ∈ framedRing n 2) :
    (fun p : (diagonalGauge n).Point × flagFibre n => a (pairPoint p.1 p.2)) ∈
      prodRing (diagonalGauge n).ring ((configRing n 1).map (restrictFlag n)) := by
  have hfst : ∀ b ∈ framedRing n 2, (fun p : (diagonalGauge n).Point × flagFibre n => b p.1.1) ∈
      prodRing (diagonalGauge n).ring ((configRing n 1).map (restrictFlag n)) := fun b hb =>
    fst_mem_prodRing (a := fun x : (diagonalGauge n).Point => b x.1) ⟨b, hb, rfl⟩
  have hsnd : ∀ b ∈ configRing n 1, (fun p : (diagonalGauge n).Point × flagFibre n => b p.2.1) ∈
      prodRing (diagonalGauge n).ring ((configRing n 1).map (restrictFlag n)) := fun b hb =>
    snd_mem_prodRing (b := restrictFlag n b) ⟨b, hb, rfl⟩
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨b, hb, rfl⟩ | ⟨i, rfl⟩
    · induction hb using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with ((⟨q, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
        · exact hfst _ (config_mem_framedRing (X_mem_configRing q.1 q.2))
        all_goals fin_cases k
        · exact Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val i j)
        · exact hsnd _ (g_mem_configRing 0 i j)
        · exact Subalgebra.algebraMap_mem _ (((1 : GL (Fin n) ℂ).val).det)⁻¹
        · exact hsnd _ (detInv_mem_configRing 0)
        · exact hfst _ (config_mem_framedRing (Y_mem_configRing 0 i j))
        · exact hsnd _ (Y_mem_configRing 0 i j)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · exact hfst _ (v_mem_framedRing i)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The representation of the cyclic product, on the carrier of the kernel. -/
abbrev cyclicRep : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2)
    (convolutionKernel X Y).carrier :=
  (tripleMap n).pullRep (convolutionKernel X Y).rep

theorem cyclicRep_eq : cyclicRep X Y = (cyclicObj X Y).rep :=
  MonoidHom.ext fun h => tripleMap_rep X Y h

theorem closureCochain_fixed (m : Finset (Root n 1) → (diagonalGauge n).Point →
    ((proj13 n).fibreModule (convolutionKernel X Y).rep)) (g : GL (Fin n) ℂ) :
    (framedSpace n 2).formRep (cyclicRep X Y) (g, 1, 1) (closureCochain X Y m) =
      closureCochain X Y m := by
  funext T
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join (1 : Fin 2) U V = T := ⟨_, _, Root.join_parts 1 T⟩
  simp only [formRep, monomialWeight_left, strongIncl_left, Units.val_one, one_smul]
  funext z
  have hinv : ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2)⁻¹ = (g⁻¹, 1, 1) := by simp
  have ho : (outerGauge n).toFun (((g⁻¹, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) =
      (outerGauge n).toFun z := by
    refine Subtype.ext ?_
    show outerGaugePoint _ = outerGaugePoint z
    refine FramedPoint.ext (ConfigPoint.ext ?_ rfl ?_) ?_
    · simp [outerGaugePoint, smul_config, smul_X, smul_g, Matrix.mul_assoc, _root_.mul_inv_rev]
    · funext k
      simp [outerGaugePoint, smul_config, smul_Y]
    · simp [outerGaugePoint, smul_config, smul_g, smul_v, mulVec_mulVec, Matrix.mul_assoc,
        _root_.mul_inv_rev]
  have hr : relativePoint (((g⁻¹, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) =
      relativePoint z := by
    refine Subtype.ext (ConfigPoint.ext rfl (funext fun _ => ?_) (funext fun _ => ?_))
    · simp [relativePoint, smul_config, smul_g, mul_assoc]
    · simp [relativePoint, smul_config, smul_Y]
  have hd : (tripleMap n).groupHom (g, 1, 1) *
      firstFrame (((g⁻¹, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) = firstFrame z := by
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
    · show g * (g⁻¹ * z.config.g 0 * (1 : GL (Fin n) ℂ)⁻¹) = z.config.g 0
      simp
    · show (1 : borelSubgroup n) * 1 = 1
      simp
    · show (1 : ℂˣ × ℂˣ) * 1 = 1
      simp
  rw [mapRep_apply, hinv, closureCochain_join, closureCochain_join, ho, frameEval_eq, frameEval_eq,
    hr, map_smul]
  show _ • (convolutionKernel X Y).rep _ ((convolutionKernel X Y).rep _ _) = _
  rw [← Module.End.mul_apply, ← map_mul, hd]

theorem monomialWeight_join_torus (U V : Finset (Root n 1)) (s : ScaledTorus n 2) :
    (monomialWeight (GL (Fin n) ℂ) (Root.join 1 U V) ((1 : GL (Fin n) ℂ), s) : ℂ) =
      (monomialWeight Unit U ((1 : Unit), (outerGauge n).torusHom s) : ℂ) *
        (((s.2.2 : ℂ)⁻¹) ^ V.card *
          (monomialWeight (GL (Fin n) ℂ) (V.map (Root.inner (1 : Fin 3)))
            (copyTorus (GL (Fin n) ℂ) (1 : Fin 3) (s.1 1)) : ℂ)) := by
  rw [Root.join, monomialWeight_union (Root.disjoint_outer_inner _ U V)]
  simp only [monomialWeight, MonoidHom.mul_apply, MonoidHom.finsetProd_apply, Finset.prod_map,
    Units.val_mul, Units.coe_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ => ?_)
    (Finset.prod_congr rfl fun a _ => ?_)
  · have ha : (Root.outer (1 : Fin 2) a).copy = 0 := by
      show (1 : Fin 2).succAbove a.copy = 0
      rw [Subsingleton.elim a.copy 0]; rfl
    simp [rootWeight, ha, CopyMap.torusHom, outerGauge, show (Root.outer (1 : Fin 2) a).col = a.col
      from rfl, show (Root.outer (1 : Fin 2) a).row = a.row from rfl]
  · simp [rootWeight, copyTorus, show (Root.inner (1 : Fin 2) a).copy = 1 from rfl,
      show (Root.inner (1 : Fin 3) a).copy = 1 from rfl,
      show (Root.inner (1 : Fin 2) a).col = a.col from rfl,
      show (Root.inner (1 : Fin 2) a).row = a.row from rfl,
      show (Root.inner (1 : Fin 3) a).col = a.col from rfl,
      show (Root.inner (1 : Fin 3) a).row = a.row from rfl]
    ring

/-- The torus element of `X_3` under one of the framed configurations, split by the fibre. -/
theorem tripleMap_torus (s : ScaledTorus n 2) :
    (tripleMap n).groupHom (torusIncl (GL (Fin n) ℂ) n 2 s) =
      ((1 : GL (Fin n) ℂ), ![borelDiag (s.1 0), borelDiag (s.1 1), borelDiag (s.1 0)], s.2) := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  fin_cases k <;> rfl

/-- The torus element of the closure, extended to `X_3`, times that of the middle copy. -/
theorem gaugeTorus_mul (s : ScaledTorus n 2) :
    extendHom (GL (Fin n) ℂ) n (1 : Fin 3)
        ((gaugeMap Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).groupHom
          (torusIncl Unit n 1 ((outerGauge n).torusHom s))) *
      strongIncl (GL (Fin n) ℂ) n 3 (copyTorus (GL (Fin n) ℂ) (1 : Fin 3) (s.1 1)) =
      ((borelDiag (s.1 0) : GL (Fin n) ℂ),
        ![borelDiag (s.1 0), borelDiag (s.1 1), borelDiag (s.1 0)], s.2) := by
  refine Prod.ext (mul_one _) (Prod.ext (funext fun k => ?_) (mul_one _))
  fin_cases k
  · exact (congrArg₂ (· * ·) rfl (map_one borelDiag)).trans (mul_one _)
  · exact one_mul _
  · exact (congrArg₂ (· * ·) rfl (map_one borelDiag)).trans (mul_one _)

/-- The second frame of a configuration moved by a torus element. -/
theorem relativePoint_torus_smul (s : ScaledTorus n 2) (z : FramedPoint n 2) :
    relativePoint ((torusIncl (GL (Fin n) ℂ) n 2 s)⁻¹ • z) =
      (((borelDiag (s.1 0) : GL (Fin n) ℂ),
        ![borelDiag (s.1 0), borelDiag (s.1 1), borelDiag (s.1 0)], s.2) :
          EquivGroup (GL (Fin n) ℂ) n 3)⁻¹ •
        (show ((proj13 n).fibre).Point from relativePoint z) := by
  refine Subtype.ext (ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_))
  · have hz : ∀ y : flagFibre n, y.1.X = 0 := fun y => y.2
    exact (hz (relativePoint ((torusIncl (GL (Fin n) ℂ) n 2 s)⁻¹ • z))).trans (hz _).symm
  · show (((torusIncl (GL (Fin n) ℂ) n 2 s)⁻¹ • z).config.g 0)⁻¹ *
        ((torusIncl (GL (Fin n) ℂ) n 2 s)⁻¹ • z).config.g 1 =
      (borelDiag (s.1 0) : GL (Fin n) ℂ)⁻¹ * ((z.config.g 0)⁻¹ * z.config.g 1) *
        (((borelDiag (s.1 1))⁻¹ : borelSubgroup n) : GL (Fin n) ℂ)⁻¹
    simp [smul_config, smul_g, torusIncl, strongIncl, mul_assoc]
  · show ((torusIncl (GL (Fin n) ℂ) n 2 s)⁻¹ • z).config.Y 1 =
      ((((s.2.1)⁻¹ ^ 2 * (s.2.2)⁻¹ ^ 2 : ℂˣ) : ℂ)) •
        ((((borelDiag (s.1 1))⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val * z.config.Y 1 *
          ((((borelDiag (s.1 1))⁻¹ : borelSubgroup n) : GL (Fin n) ℂ)⁻¹).val)
    simp [smul_config, smul_Y, torusIncl, strongIncl]

/-- The first frame of a configuration moved by a torus element. -/
theorem firstFrame_torus_smul (s : ScaledTorus n 2) (z : FramedPoint n 2) :
    (tripleMap n).groupHom (torusIncl (GL (Fin n) ℂ) n 2 s) *
        firstFrame ((torusIncl (GL (Fin n) ℂ) n 2 s)⁻¹ • z) =
      firstFrame z * (((borelDiag (s.1 0) : GL (Fin n) ℂ),
        ![borelDiag (s.1 0), borelDiag (s.1 1), borelDiag (s.1 0)], s.2) :
          EquivGroup (GL (Fin n) ℂ) n 3) := by
  rw [tripleMap_torus]
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · show (1 : GL (Fin n) ℂ) * (((torusIncl (GL (Fin n) ℂ) n 2 s)⁻¹ • z).config.g 0) =
      z.config.g 0 * _
    simp [smul_config, smul_g, torusIncl, strongIncl]
  · show _ * (1 : borelSubgroup n) = (1 : borelSubgroup n) * _
    rw [mul_one, one_mul]
  · show _ * (1 : ℂˣ × ℂˣ) = (1 : ℂˣ × ℂˣ) * _
    rw [mul_one, one_mul]

/-- A value invariant under the torus of the middle copy, read backwards. -/
theorem fibre_torus_invariant (w : ((proj13 n).fibreModule (convolutionKernel X Y).rep))
    (c : Fin n → ℂˣ) (V : Finset (Root n 1)) (y : ((proj13 n).fibre).Point) :
    w.1 V y =
      (monomialWeight (GL (Fin n) ℂ) (V.map (Root.inner (1 : Fin 3)))
        (copyTorus (GL (Fin n) ℂ) (1 : Fin 3) c) : ℂ) •
        (convolutionKernel X Y).rep (strongIncl (GL (Fin n) ℂ) n 3
          (copyTorus (GL (Fin n) ℂ) (1 : Fin 3) c))
          (w.1 V ((strongIncl (GL (Fin n) ℂ) n 3
            (copyTorus (GL (Fin n) ℂ) (1 : Fin 3) c))⁻¹ • y)) :=
  (congrFun (congrFun (w.2.2 c) V) y).symm

/-- **The torus on carried cochains.** -/
theorem formsAction_closureCochain (s : ScaledTorus n 2)
    (m : Finset (Root n 1) → (diagonalGauge n).Point →
      ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    formsAction (framedSpace n 2) (cyclicRep X Y) s (closureCochain X Y m) =
      closureCochain X Y
        (formsAction (diagonalGauge n) (closedRep X Y) ((outerGauge n).torusHom s) m) := by
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join (1 : Fin 2) U V = T := ⟨_, _, Root.join_parts 1 T⟩
  have hR : formsAction (diagonalGauge n) (closedRep X Y) ((outerGauge n).torusHom s) m U
      ((outerGauge n).toFun z) =
      (monomialWeight Unit U ((1 : Unit), (outerGauge n).torusHom s) : ℂ) •
        (proj13 n).fibreRep (convolutionKernel X Y).rep
          ((gaugeMap (n := n) Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).groupHom
            (torusIncl Unit n 1 ((outerGauge n).torusHom s)))
          (m U ((outerGauge n).toFun ((torusIncl (GL (Fin n) ℂ) n 2 s)⁻¹ • z))) := by
    rw [formsAction_apply, Pi.smul_apply, show torusIncl Unit n 1 ((outerGauge n).torusHom s) =
      (outerGauge n).groupHom (torusIncl (GL (Fin n) ℂ) n 2 s) from rfl,
      (outerGauge n).mapRep_toFun]
    rfl
  rw [formsAction_apply, Pi.smul_apply, mapRep_apply, closureCochain_join, closureCochain_join, hR,
    frameEval_eq, frameEval_eq, monomialWeight_join_torus, map_smul, relativePoint_torus_smul]
  generalize m U ((outerGauge n).toFun ((torusIncl (GL (Fin n) ℂ) n 2 s)⁻¹ • z)) = w
  show _ • _ • (convolutionKernel X Y).rep _ ((convolutionKernel X Y).rep _ _) =
    _ • (convolutionKernel X Y).rep _
      ((monomialWeight Unit U ((1 : Unit), (outerGauge n).torusHom s) : ℂ) •
        ((((gaugeMap (n := n) Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).groupHom
            (torusIncl Unit n 1 ((outerGauge n).torusHom s))).2.2.2 : ℂ)⁻¹ ^ V.card •
          (convolutionKernel X Y).rep (extendHom (GL (Fin n) ℂ) n (1 : Fin 3) _)
            (w.1 V ((extendHom (GL (Fin n) ℂ) n (1 : Fin 3)
              ((gaugeMap (n := n) Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).groupHom
                (torusIncl Unit n 1 ((outerGauge n).torusHom s))))⁻¹ •
              (show ((proj13 n).fibre).Point from relativePoint z)))))
  rw [← Module.End.mul_apply, ← map_mul, firstFrame_torus_smul, map_mul, Module.End.mul_apply,
    ← gaugeTorus_mul s, map_mul, Module.End.mul_apply, _root_.mul_inv_rev, mul_smul]
  conv_rhs => rw [fibre_torus_invariant X Y w (s.1 1)]
  simp only [map_smul, smul_smul]
  congr 1
  rw [show ((gaugeMap (n := n) Finset.univ ∅ isNarrowClosed_univ
    isWideClosed_empty).groupHom (torusIncl Unit n 1 ((outerGauge n).torusHom s))).2.2.2 = s.2.2
    from rfl]
  · ring
  · exact congrArg (fun y => (convolutionKernel X Y).rep (firstFrame z)
      ((convolutionKernel X Y).rep _ ((convolutionKernel X Y).rep _ (w.1 V y)))) (mul_smul _ _ _)

/-- The parity on carried cochains. -/
theorem totalSign_closureCochain (m : Finset (Root n 1) → (diagonalGauge n).Point →
    ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    Forms.totalSign (convolutionKernel X Y).sign (closureCochain X Y m) =
      closureCochain X Y (Forms.totalSign
        ((proj13 n).fibreSign (convolutionKernel X Y).rep (convolutionKernel X Y).sign
          (convolutionKernel X Y).sign_rep) m) := by
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join (1 : Fin 2) U V = T := ⟨_, _, Root.join_parts 1 T⟩
  simp only [Forms.totalSign, closureCochain_join, Root.card_join]
  rw [map_smul, frameEval_sign, map_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [pow_add]
  ring_nf
  simp

/-- Carrying cochains to the framed configurations is injective. -/
theorem closureCochain_injective : Function.Injective (closureCochain X Y) := fun m m' h => by
  refine funext fun U => funext fun x => Subtype.ext (funext fun V => funext fun y => ?_)
  have e := congrFun (congrFun h (Root.join 1 U V)) (pairPoint x y)
  have key : ∀ m, closureCochain X Y m (Root.join 1 U V) (pairPoint x y) =
      Root.joinSign 1 U V • (m U x).1 V y := fun m => by
    refine ((closureCochain_join X Y m U V _).trans (congrArg _ (frameEval_eq X Y _ V _))).trans
      (congrArg _ ?_)
    refine (congrArg₂ (fun a b => (convolutionKernel X Y).rep (firstFrame (pairPoint x y))
      ((m U a).1 V b)) (outerGauge_pairPoint x y) (relativePoint_pairPoint x y)).trans ?_
    exact LinearMap.congr_fun (map_one (convolutionKernel X Y).rep) _
  exact smul_right_injective _ (fun h0 => one_ne_zero ((Root.joinSign_mul_self 1 U V).symm.trans
    (by rw [h0, mul_zero]))) ((key m).symm.trans (e.trans (key m')))

/-- The torus of the second copy on the pairs. -/
theorem torusIncl_inv_smul_pairPoint (c : Fin n → ℂˣ) (x : (diagonalGauge n).Point)
    (y : flagFibre n) :
    (torusIncl (GL (Fin n) ℂ) n 2 (![1, c], 1))⁻¹ • pairPoint x y =
        pairPoint x ((strongIncl (GL (Fin n) ℂ) n 3
          (copyTorus (GL (Fin n) ℂ) (1 : Fin 3) c))⁻¹ • (show ((proj13 n).fibre).Point from y)) := by
  refine FramedPoint.ext (ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)) ?_
  · simp [smul_config, smul_X, pairPoint, torusIncl, strongIncl]
  · fin_cases k
    · simp [smul_config, smul_g, pairPoint, torusIncl, strongIncl]
    · show (1 : GL (Fin n) ℂ)⁻¹ * y.1.g 0 * (((borelDiag c)⁻¹ : borelSubgroup n) :
        GL (Fin n) ℂ)⁻¹ = (1 : GL (Fin n) ℂ)⁻¹ * y.1.g 0 * _
      simp [copyTorus, strongIncl, innerCopy]
  · fin_cases k
    · simp [smul_config, smul_Y, pairPoint, torusIncl, strongIncl]
    · show _ • (_ * y.1.Y 0 * _) = _ • (_ * y.1.Y 0 * _)
      simp [torusIncl, copyTorus, strongIncl, innerCopy]
  · simp [smul_v, pairPoint, torusIncl, strongIncl]

theorem regular_pairValue {M : Finset (Root n 2) → FramedPoint n 2 → (convolutionKernel X Y).carrier}
    (hM : M ∈ (framedSpace n 2).cochains (convolutionKernel X Y).carrier) (U V : Finset (Root n 1)) :
    (fun p : (diagonalGauge n).Point × (proj13 n).fibre.Point =>
      Root.joinSign (1 : Fin 2) U V • M (Root.join 1 U V) (pairPoint p.1 p.2)) ∈
      regularMaps (prodRing (diagonalGauge n).ring (proj13 n).fibre.ring)
        (convolutionKernel X Y).carrier :=
  Submodule.smul_mem _ _ (comp_mem_regularMaps
    (fun p : (diagonalGauge n).Point × flagFibre n => pairPoint p.1 p.2)
    (fun _ ha => comp_pairPoint_mem ha) (hM _))

/-- The torus element `(1, c)` of the framed configurations in `X_3`. -/
theorem tripleMap_torus_middle (c : Fin n → ℂˣ) :
    (tripleMap n).groupHom (torusIncl (GL (Fin n) ℂ) n 2 (![1, c], 1)) =
      strongIncl (GL (Fin n) ℂ) n 3 (copyTorus (GL (Fin n) ℂ) (1 : Fin 3) c) := by
  rw [tripleMap_torus]
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  fin_cases k <;> rfl

/-- The weight of a monomial of the outer copy under `(1, c)`. -/
theorem monomialWeight_torus_middle (U : Finset (Root n 1)) (c : Fin n → ℂˣ) :
    (monomialWeight Unit U
      ((1 : Unit), (outerGauge n).torusHom ((![1, c], 1) : ScaledTorus n 2)) : ℂ) = 1 := by
  rw [show (outerGauge n).torusHom ((![1, c], 1) : ScaledTorus n 2) = 1 from
    Prod.ext (funext fun _ => rfl) rfl]
  exact Units.val_eq_one.2 (map_one _)

theorem pairValue_mem {M : Finset (Root n 2) → FramedPoint n 2 → (convolutionKernel X Y).carrier}
    (hM : M ∈ (framedSpace n 2).cochains (convolutionKernel X Y).carrier)
    (hinv : ∀ c : Fin n → ℂˣ,
      formsAction (framedSpace n 2) (cyclicRep X Y) (![1, c], 1) M = M)
    (U : Finset (Root n 1)) (x : (diagonalGauge n).Point) :
    (fun V (y : (proj13 n).fibre.Point) =>
      Root.joinSign (1 : Fin 2) U V • M (Root.join 1 U V) (pairPoint x y)) ∈
      (proj13 n).fibreModule (convolutionKernel X Y).rep := by
  refine ⟨fun V => section_vec_mem_regularMaps (regular_pairValue X Y hM U V) x, fun c => ?_⟩
  funext V y
  have e := congrFun (congrFun (hinv c) (Root.join 1 U V)) (pairPoint x y)
  rw [formsAction_apply, Pi.smul_apply, mapRep_apply, monomialWeight_join_torus,
    MonoidHom.coe_comp, Function.comp_apply, tripleMap_torus_middle,
    torusIncl_inv_smul_pairPoint c x y, monomialWeight_torus_middle] at e
  simp only [Units.val_one, one_mul, Prod.snd_one, inv_one, one_pow,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at e
  show (monomialWeight (GL (Fin n) ℂ) (V.map (Root.inner (1 : Fin 3)))
      (copyTorus (GL (Fin n) ℂ) (1 : Fin 3) c) : ℂ) • (convolutionKernel X Y).rep _
    (Root.joinSign (1 : Fin 2) U V • _) = Root.joinSign (1 : Fin 2) U V • _
  rw [map_smul, smul_comm]
  exact congrArg (Root.joinSign (1 : Fin 2) U V • ·) e

/-- A fixed cochain on the framed configurations, invariant under the torus of the second copy,
comes from the section. -/
theorem exists_closureCochain_eq
    {M : Finset (Root n 2) → FramedPoint n 2 → (convolutionKernel X Y).carrier}
    (hM : M ∈ (framedSpace n 2).cochains (convolutionKernel X Y).carrier)
    (hfix : ∀ g : GL (Fin n) ℂ, (framedSpace n 2).formRep (cyclicRep X Y) (g, 1, 1) M = M)
    (hinv : ∀ c : Fin n → ℂˣ,
      formsAction (framedSpace n 2) (cyclicRep X Y) (![1, c], 1) M = M) :
    ∃ m ∈ (diagonalGauge n).cochains ((proj13 n).fibreModule (convolutionKernel X Y).rep),
      closureCochain X Y m = M := by
  refine ⟨fun U x => ⟨_, pairValue_mem X Y hM hinv U x⟩, fun U => codRestrict_mem_regularMaps
    (regularMaps_pi fun V => curry_vec_mem_regularMaps (regular_pairValue X Y hM U V)) _, ?_⟩
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join (1 : Fin 2) U V = T := ⟨_, _, Root.join_parts 1 T⟩
  rw [closureCochain_join, frameEval_eq]
  have e := congrFun (congrFun (hfix (z.config.g 0)) (Root.join 1 U V)) z
  simp only [formRep, monomialWeight_left, strongIncl_left, Units.val_one, one_smul] at e
  show _ • (convolutionKernel X Y).rep _
    (Root.joinSign (1 : Fin 2) U V • M _ (pairPoint _ _)) = _
  rw [map_smul, smul_smul, Root.joinSign_mul_self, one_smul]
  refine Eq.trans ?_ ((mapRep_apply (framedSpace n 2) _ _ _ _).symm.trans e)
  rw [MonoidHom.coe_comp, Function.comp_apply, show (tripleMap n).groupHom
    ((z.config.g 0, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) = firstFrame z from
      Prod.ext rfl (Prod.ext (funext fun k => rfl) rfl), pairPoint_relativePoint]

/-- **The closure of a convolution is the cyclic product.** -/
theorem nonempty_convolutionClosure (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((gaugeObj (convolutionObj X Y) isNarrowClosed_univ isWideClosed_empty).cechModule
        (diagonalCover n)).Homology Finset.univ (cochainDegree n 1 q t ε) ≃ₗ[ℂ]
      ((cyclicObj X Y).cechModule (frameCover 0)).Homology Finset.univ
        (cochainDegree n 2 q t ε)) := by
  let Φ : (diagonalGauge n).fixedCochains (closedConvolution X Y).rep →ₗ[ℂ]
      (framedSpace n 2).fixedCochains (cyclicObj X Y).rep :=
    { toFun := fun m => ⟨closureCochain X Y m.1,
        closureCochain_mem X Y m.2.1, fun g =>
          (congrArg (fun ρ => (framedSpace n 2).formRep ρ (g, 1, 1) (closureCochain X Y m.1))
            (cyclicRep_eq X Y).symm).trans (closureCochain_fixed X Y m.1 g)⟩
      map_add' := fun m m' => Subtype.ext (closureCochain_add X Y m.1 m'.1)
      map_smul' := fun c m => Subtype.ext ((congrArg _ ((outerGauge n).pull.map_smul c m.1)).trans
        (BorelSpace.act_smul _ _ _)) }
  have hθ : Function.Surjective (outerGauge n).torusHom :=
    fun s => ⟨(fun _ => s.1 0, s.2), Prod.ext (funext fun k => by
      rw [Subsingleton.elim k 0]; rfl) rfl⟩
  have hscal : ∀ (f : (diagonalGauge n).Point → ℂ) (g : FramedPoint n 2 → ℂ),
      (∀ z, g z = f ((outerGauge n).toFun z)) → ∀ m,
        closureCochain X Y ((diagonalGauge n).potentialMul f m) =
          (framedSpace n 2).potentialMul g (closureCochain X Y m) := fun f g hfg m => by
    refine (congrArg (closureCochain X Y) (Forms.single_empty_scalarMul f m).symm).trans
      ((closureCochain_scalarMul X Y _ m).trans ?_)
    rw [CopyMap.pull, Forms.reindex_single_empty, Forms.single_empty_scalarMul]
    funext T z
    exact congrArg (· • _) (hfg z).symm
  have hc : cochainDegree n 2 q t ε =
      (cochainDegree n 1 q t ε).comp (signedTorusMap (outerGauge n).torusHom) *
        twistCharacter 1 0 := by
    rw [cochainDegree_signedTorusMap fun _ => rfl]
    refine MonoidHom.ext fun x => Units.ext ?_
    simp [twistCharacter]
  rw [hc]
  refine (closedConvolution X Y).nonempty_cechHomology_equiv (cyclicObj X Y) (diagonalCover n)
    (frameCover 0) (outerGauge n).torusHom hθ (fun _ => rfl) (fun i s => ?_) Φ ?_ ?_ ?_ 1 0 ?_ ?_ ?_
    (cochainDegree n 1 q t ε)
  · simp [diagonalCover, CoverFamily.pull, frameCover, frameWeight, CopyMap.torusHom,
      diagonalInclusion, sectionMap, gaugeData, outerGauge]
  · exact fun m m' h => Subtype.ext (closureCochain_injective X Y (congrArg Subtype.val h))
  · intro i m m' h
    refine (congrArg (closureCochain X Y) h).trans (hscal _ _ (fun z => ?_) m.1)
    show frameMinorFun 0 (ofLex i.1) z = frameMinorFun 1 (ofLex i.1) (outerGaugePoint z)
    simp [frameMinorFun, framePair, frameVec, outerGaugePoint]
  · intro m m' h
    exact (congrArg (closureCochain X Y) h).trans (closureCochain_total X Y m.2.1)
  · intro s m m' h
    refine ((congrArg (fun ρ => formsAction (framedSpace n 2) ρ s (closureCochain X Y m.1))
      (cyclicRep_eq X Y).symm).trans (formsAction_closureCochain X Y s m.1)).trans ?_
    refine (congrArg (closureCochain X Y) h).symm.trans ?_
    exact (one_smul ℂ _).symm
  · intro m m' h
    refine (totalSign_closureCochain X Y m.1).trans ?_
    rw [pow_zero, one_smul]
    exact (congrArg (closureCochain X Y) h).symm
  · intro w m' hm'
    obtain ⟨m₀, hm₀, he⟩ := exists_closureCochain_eq X Y (M := m'.1) m'.2.1 (fun g =>
      (congrArg (fun ρ => (framedSpace n 2).formRep ρ (g, 1, 1) m'.1)
        (cyclicRep_eq X Y)).trans (m'.2.2 g)) fun c => by
      let γ : ScaledTorus n 2 × ℤˣ := ((![1, c], 1), 1)
      have hγ : signedTorusMap (outerGauge n).torusHom γ = 1 :=
        Prod.ext (Prod.ext (funext fun _ => rfl) rfl) rfl
      have h1 : ((w.comp (signedTorusMap (outerGauge n).torusHom) * twistCharacter 1 0 :
          ScaledTorus n 2 × ℤˣ →* ℂˣ) γ : ℂ) = 1 := by
        rw [MonoidHom.mul_apply, MonoidHom.comp_apply, hγ, map_one, one_mul]
        simp [twistCharacter, γ]
      have e := congrArg Subtype.val
        ((((cyclicObj X Y).cechModule (frameCover 0)).mem_weightSpace).1 hm' γ)
      rw [h1] at e
      refine (congrArg (fun ρ => formsAction (framedSpace n 2) ρ (![1, c], 1) m'.1)
        (cyclicRep_eq X Y)).trans (((cyclicObj X Y).fixedAction_one_right _ m').symm.trans ?_)
      exact e.trans (one_smul ℂ _)
    refine ⟨⟨m₀, hm₀, fun g => funext fun T => ?_⟩, Subtype.ext he⟩
    simp only [formRep, monomialWeight_left, strongIncl_left, Units.val_one, one_smul]
    rw [show ((g, 1, 1) : EquivGroup Unit n 1) = 1 from rfl, map_one]
    rfl

end OblomkovRozansky
