/-
The block of the torus in the form of the twisted surface.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.SliceDerivative

/-!
# The block of the torus

On the block of the torus the cocycle of a tangent vector depends only on the variation of the
product of the commutators, through the derivative of the slice.  The form is the sum over the
blocks of the surface and the pairing `torusPairing` of these variations, which has no radical in
the sense of `FarTopology.SkeinFloer.eq_zero_of_torusPairing`.

## Main results

* `FarTopology.SkeinFloer.prefixDeriv_torus`: the prefixes inside the last block.
* `FarTopology.SkeinFloer.twistedSurfaceForm_eq_sum_blocks`: the form by blocks.
* `FarTopology.SkeinFloer.eq_zero_of_torusPairing`: the torus sees every infinitesimal conjugation.
-/

open Matrix Filter Topology
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ} {x : SurfaceTuple g}

/-- The pairing on the block of the torus of two variations of the product of the commutators. -/
def torusPairing {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C ∈ sliceDomain)
    (F G : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  blockPairing conjAction traceForm₂ (sliceSpecial hC).1 (sliceSpecial hC).2
    (sliceFstDeriv C F) (sliceSndDeriv C F) (sliceFstDeriv C G) (sliceSndDeriv C G)

/-- Conjugation preserves the trace. -/
theorem trace_conjAction (A : SL(2, ℂ)) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (conjAction A X).trace = X.trace := by
  rw [conjAction_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, adjugate_mul, A.2, one_smul,
    Matrix.one_mul]

/-- The product along a commutator is antisymmetric. -/
theorem blockPairing_swap {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M]
    (ad : G →* Module.End ℂ M) (β : LinearMap.BilinForm ℂ M) (A B : G) (a b a' b' : M) :
    blockPairing ad β A B a' b' a b = -blockPairing ad β A B a b a' b' := by
  simp only [blockPairing, ← Finset.sum_neg_distrib, neg_sub]

/-- The value at the whole commutator of an infinitesimal conjugation. -/
theorem blockCocycle_conj {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M]
    (ad : G →* Module.End ℂ M) (A B : G) (X : M) :
    blockCocycle ad A B (X - ad A X) (X - ad B X) 4 = X - ad (A * B * A⁻¹ * B⁻¹) X := by
  simp only [blockCocycle, map_sub, ← Module.End.mul_apply, ← map_mul, mul_assoc,
    inv_mul_cancel, mul_one]
  abel

/-- A traceless matrix orthogonal to all traceless matrices is zero. -/
theorem eq_zero_of_traceForm₂_eq_zero {a : Matrix (Fin 2) (Fin 2) ℂ} (ha : a.trace = 0)
    (h : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 → traceForm₂ a X = 0) : a = 0 := by
  have h01 : (a * !![0, 1; 0, 0]).trace = 0 := h _ (by simp [Matrix.trace_fin_two])
  have h10 : (a * !![0, 0; 1, 0]).trace = 0 := h _ (by simp [Matrix.trace_fin_two])
  have hd : (a * !![1, 0; 0, -1]).trace = 0 := h _ (by simp [Matrix.trace_fin_two])
  simp [Matrix.trace_fin_two, mul_apply, Fin.sum_univ_two] at h01 h10 hd
  rw [Matrix.trace_fin_two] at ha
  ext r c
  fin_cases r <;> fin_cases c <;> simp
  · linear_combination (1 / 2 : ℂ) * ha + (1 / 2 : ℂ) * hd
  · linear_combination h10
  · linear_combination h01
  · linear_combination (1 / 2 : ℂ) * ha - (1 / 2 : ℂ) * hd

/-- A pair of traceless matrices with no product, corrected by the values at the whole
commutator, is zero. -/
theorem eq_zero_of_blockPairing_eq_zero {A B : SL(2, ℂ)} {a b : Matrix (Fin 2) (Fin 2) ℂ}
    (ha : a.trace = 0) (hb : b.trace = 0)
    (h : ∀ a' b', a'.trace = 0 → b'.trace = 0 →
      blockPairing conjAction traceForm₂ A B a b a' b' +
        traceForm₂ (blockCocycle conjAction A B a b 4)
          (blockCocycle conjAction A B a' b' 4) = 0) : a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := eq_zero_of_traceForm₂_eq_zero ha fun X hX => by
    have h := h (X - conjAction A⁻¹ X) (conjAction (B * A⁻¹) X)
      (by rw [Matrix.trace_sub, trace_conjAction, sub_self]) (by rw [trace_conjAction, hX])
    rw [blockPairing_add_fst traceForm₂_conjAction traceForm₂_comm] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  refine ⟨ha0, eq_zero_of_traceForm₂_eq_zero hb fun X hX => ?_⟩
  have h := h (conjAction (A * B⁻¹) X) 0 (by rw [trace_conjAction, hX]) (Matrix.trace_zero _ _)
  rw [ha0, blockPairing_add_snd traceForm₂_conjAction traceForm₂_comm, neg_eq_zero] at h
  exact (mul_eq_zero.1 h).resolve_left two_ne_zero

/-- **The torus sees every infinitesimal conjugation.** -/
theorem eq_zero_of_torusPairing {C : Matrix (Fin 2) (Fin 2) ℂ} (hdet : C.det = 1)
    (hC : C ∈ sliceDomain) {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.trace = 0)
    (h : ∀ G : Matrix (Fin 2) (Fin 2) ℂ, G.trace = 0 →
      torusPairing hC (Y - C * Y * C.adjugate) G =
        -(traceForm₂ G (C * Y * C.adjugate) + traceForm₂ G Y)) : Y = 0 := by
  set A := (sliceSpecial hC).1 with hA
  set B := (sliceSpecial hC).2 with hB
  have hval : (A * B * A⁻¹ * B⁻¹).1 = -C.adjugate := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.SpecialLinearGroup.coe_inv, ← torusTarget, ← prod_commutatorLetters_slice hdet hC]
    simp [commutatorLetters, hA, hB, sliceSpecial, Matrix.mul_assoc]
  have hD : ∀ X, conjAction (A * B * A⁻¹ * B⁻¹) X = C.adjugate * X * C := fun X => by
    have hCC : (-C.adjugate).adjugate = -C := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    rw [conjAction_apply, hval, hCC]
    simp
  have hC' : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, C.adjugate * (C * X * C.adjugate) * C = X :=
      fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul, hdet, one_smul, Matrix.one_mul,
      Matrix.mul_assoc, adjugate_mul, hdet, one_smul, Matrix.mul_one]
  have hC'' : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, C * (C.adjugate * X * C) * C.adjugate = X :=
      fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate, hdet, one_smul, Matrix.one_mul,
      Matrix.mul_assoc, mul_adjugate, hdet, one_smul, Matrix.mul_one]
  have htr : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (X - C * X * C.adjugate).trace = 0 := fun X => by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, ← Matrix.mul_assoc, adjugate_mul, hdet, one_smul,
      Matrix.one_mul, sub_self]
  set s := fun G => sliceFstDeriv C G
  set s' := fun G => sliceSndDeriv C G
  set a := s (Y - C * Y * C.adjugate) - (Y - conjAction A Y) with ha
  set b := s' (Y - C * Y * C.adjugate) - (Y - conjAction B Y) with hb
  have hs : ∀ G, G.trace = 0 →
      blockCocycle conjAction A B (s G) (s' G) 4 = -(C.adjugate * G * C) := fun G hG =>
    blockCocycle_sliceDeriv hdet hC hG
  have hcob : ∀ X, blockCocycle conjAction A B (X - conjAction A X) (X - conjAction B X) 4 =
      X - C.adjugate * X * C := fun X => by rw [blockCocycle_conj, hD]
  have h4 : blockCocycle conjAction A B a b 4 = 0 := by
    rw [ha, hb, blockCocycle_sub, hs _ (htr Y), hcob, Matrix.mul_sub, Matrix.sub_mul, hC']
    abel
  have hconj : ∀ X, blockPairing conjAction traceForm₂ A B a b (X - conjAction A X)
      (X - conjAction B X) = 0 := fun X => by
    rw [blockPairing_conj traceForm₂_conjAction traceForm₂_comm, h4]
    simp
  have hslice : ∀ G : Matrix (Fin 2) (Fin 2) ℂ, G.trace = 0 →
      blockPairing conjAction traceForm₂ A B a b (s G) (s' G) = 0 := fun G hG => by
    have h' := h G hG
    rw [torusPairing] at h'
    rw [ha, hb, blockPairing_sub, blockPairing_swap _ _ A B (s G) (s' G),
      blockPairing_swap _ _ A B (s G) (s' G),
      blockPairing_conj traceForm₂_conjAction traceForm₂_comm, hs G hG, hD]
    rw [blockPairing_swap _ _ A B (s G) (s' G)] at h'
    rw [h']
    have e : ∀ X Z : Matrix (Fin 2) (Fin 2) ℂ, traceForm₂ (-X) Z = -traceForm₂ X Z := fun X Z => by
      simp
    have e1 : traceForm₂ (C.adjugate * G * C) Y = traceForm₂ G (C * Y * C.adjugate) := by
      change (C.adjugate * G * C * Y).trace = (G * (C * Y * C.adjugate)).trace
      rw [Matrix.mul_assoc C.adjugate, Matrix.mul_assoc C.adjugate, Matrix.trace_mul_comm,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have e2 : traceForm₂ (C.adjugate * G * C) (C.adjugate * Y * C) = traceForm₂ G Y := by
      change (C.adjugate * G * C * (C.adjugate * Y * C)).trace = (G * Y).trace
      rw [show C.adjugate * G * C * (C.adjugate * Y * C) =
          C.adjugate * (G * (C * C.adjugate) * Y * C) by simp [Matrix.mul_assoc],
        mul_adjugate, hdet, one_smul, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc,
        mul_adjugate, hdet, one_smul, Matrix.mul_one]
    rw [e, e, e1, e2]
    ring
  let W := LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
  let cob : SL(2, ℂ) → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := fun E =>
    LinearMap.id - conjAction E
  have hW : ∀ p : W × W, (s p.1.1 + cob A p.2.1).trace = 0 ∧
      (s' p.1.1 + cob B p.2.1).trace = 0 := fun p => by
    simp [s, s', cob, Matrix.trace_add, Matrix.trace_sub, trace_conjAction,
      trace_sliceDeriv hdet hC]
  let Ψ : W × W →ₗ[ℂ] W × W :=
    (LinearMap.codRestrict W (sliceFstDeriv C ∘ₗ W.subtype ∘ₗ LinearMap.fst ℂ W W +
        cob A ∘ₗ W.subtype ∘ₗ LinearMap.snd ℂ W W) fun p => (hW p).1).prod
      (LinearMap.codRestrict W (sliceSndDeriv C ∘ₗ W.subtype ∘ₗ LinearMap.fst ℂ W W +
        cob B ∘ₗ W.subtype ∘ₗ LinearMap.snd ℂ W W) fun p => (hW p).2)
  have hΨ : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun p hp => by
    obtain ⟨⟨G, hG⟩, ⟨X, hX⟩⟩ := p
    have h1 : s G + (X - conjAction A X) = 0 := congrArg (fun q : W × W => q.1.1) hp
    have h2 : s' G + (X - conjAction B X) = 0 := congrArg (fun q : W × W => q.2.1) hp
    rw [add_eq_zero_iff_eq_neg'] at h1 h2
    have h3 : X - C.adjugate * X * C = C.adjugate * G * C := by
      rw [← hcob, h1, h2, show -s G = 0 - s G from (zero_sub _).symm,
        show -s' G = 0 - s' G from (zero_sub _).symm, blockCocycle_sub, hs G hG]
      simp [blockCocycle]
    have hGX : G = C * X * C.adjugate - X := by
      rw [← hC'' G, ← h3, Matrix.mul_sub, Matrix.sub_mul, hC'']
    have hnG : X - C * X * C.adjugate = -G := by rw [hGX, neg_sub]
    obtain rfl : X = 0 := eq_zero_of_sliceDeriv_eq_conj hdet hC hX
      (by rw [hnG, map_neg]; exact h1.symm) (by rw [hnG, map_neg]; exact h2.symm)
    ext1 <;> simp [hGX]
  have hkey : ∀ a' b', a'.trace = 0 → b'.trace = 0 →
      blockPairing conjAction traceForm₂ A B a b a' b' = 0 := fun a' b' ha' hb' => by
    obtain ⟨⟨⟨G, hG⟩, ⟨X, hX⟩⟩, hp⟩ :=
      LinearMap.surjective_of_injective hΨ (⟨a', ha'⟩, ⟨b', hb'⟩)
    have e1 : s G + (X - conjAction A X) = a' := congrArg (fun q : W × W => q.1.1) hp
    have e2 : s' G + (X - conjAction B X) = b' := congrArg (fun q : W × W => q.2.1) hp
    rw [← e1, ← e2, ← sub_neg_eq_add (s G), ← sub_neg_eq_add (s' G), blockPairing_swap,
      neg_eq_zero, blockPairing_sub, sub_eq_zero, blockPairing_swap _ _ A B a b, hslice G hG,
      neg_zero, show -(X - conjAction A X) = -X - conjAction A (-X) by rw [map_neg]; abel,
      show -(X - conjAction B X) = -X - conjAction B (-X) by rw [map_neg]; abel,
      blockPairing_swap _ _ A B a b, hconj, neg_zero]
  obtain ⟨ha0, hb0⟩ := eq_zero_of_blockPairing_eq_zero (A := A) (B := B) (a := a) (b := b)
    (by simp [ha, s, Matrix.trace_sub, trace_conjAction, trace_sliceDeriv hdet hC])
    (by simp [hb, s', Matrix.trace_sub, trace_conjAction, trace_sliceDeriv hdet hC])
    (fun a' b' ha' hb' => by rw [hkey a' b' ha' hb', h4, map_zero, LinearMap.zero_apply, add_zero])
  exact eq_zero_of_sliceDeriv_eq_conj hdet hC hY (sub_eq_zero.1 ha0) (sub_eq_zero.1 hb0)

variable (hx : ∀ s, (matrixAt x s).det = 1)

include hx in
/-- The derivatives of the prefixes are traceless. -/
theorem trace_prefixDeriv {v : SurfaceTuple g} (hv : ∀ s, (letterVariation x v s).trace = 0) :
    ∀ c ≤ g, (prefixDeriv (4 * c) x v).trace = 0 := by
  intro c hc
  induction c with
  | zero => simp [prefixDeriv_zero]
  | succ c ih =>
    rw [show 4 * (c + 1) = 4 * c + 4 by ring, prefixDeriv_block hx ⟨c, hc⟩ le_rfl hv,
      Matrix.trace_add, ih (by omega), zero_add]
    refine (trace_conjAction _ _).trans ?_
    simp [blockCocycle, Matrix.trace_add, Matrix.trace_sub, trace_conjAction, hv]

variable (hC : commutatorProduct x ∈ sliceDomain)

/-- The element before the last block. -/
def productSpecial : SL(2, ℂ) :=
  ⟨commutatorProduct x, det_commutatorProduct_of_det hx⟩

include hC in
/-- **The prefixes inside the last block** are given by the variation of the product of the
commutators. -/
theorem prefixDeriv_torus {m : ℕ} (hm : m ≤ 4) (v : SurfaceTuple g) :
    prefixDeriv (4 * g + m) x v = prefixDeriv (4 * g) x v +
      conjAction (productSpecial hx) (blockCocycle conjAction (sliceSpecial hC).1
        (sliceSpecial hC).2 (sliceFstDeriv (commutatorProduct x) (prefixDeriv (4 * g) x v))
        (sliceSndDeriv (commutatorProduct x) (prefixDeriv (4 * g) x v)) m) := by
  have hP := hasLogDerivAt_prefixArray hx g le_rfl
  simp only [prefixArray_four_mul] at hP
  obtain ⟨R, hR, -, hR'⟩ := exists_hasLogDerivAt_commutatorLetters
    (hP.comp (det_sliceFst hC) fun r c => (differentiableAt_slice_entry hC r c).1)
    (hP.comp (det_sliceSnd hC) fun r c => (differentiableAt_slice_entry hC r c).2) hm
  have h := hP.mul hR
  rw [← funext fun y => prefixArray_torus y hm] at h
  have htr := trace_sliceDeriv (det_commutatorProduct_of_det hx) hC (prefixDeriv (4 * g) x v)
  rw [h.prefixDeriv_eq, hR' v htr.1 htr.2]
  rfl

include hx hC in
/-- The last block brings the derivative of the prefix back to zero. -/
theorem prefixDeriv_last {v : SurfaceTuple g} (hv : ∀ s, (letterVariation x v s).trace = 0) :
    prefixDeriv (4 * g + 4) x v = 0 := by
  rw [prefixDeriv_torus hx hC le_rfl v, blockCocycle_sliceDeriv (det_commutatorProduct_of_det hx)
    hC (trace_prefixDeriv hx hv g le_rfl), conjAction_apply]
  simp only [productSpecial, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, mul_adjugate,
    det_commutatorProduct_of_det hx, one_smul, Matrix.one_mul]
  rw [Matrix.mul_assoc, mul_adjugate, det_commutatorProduct_of_det hx, one_smul, Matrix.mul_one,
    add_neg_cancel]

/-- The product along the blocks of the surface of two tangent vectors. -/
def surfacePairing (x : SurfaceTuple g) (hx : ∀ s, (matrixAt x s).det = 1)
    (v w : SurfaceTuple g) : ℂ :=
  ∑ i : Fin g,
    (traceForm₂ (prefixDeriv (4 * i.1) x v)
        (prefixDeriv (4 * i.1 + 4) x w - prefixDeriv (4 * i.1) x w) -
      traceForm₂ (prefixDeriv (4 * i.1) x w)
        (prefixDeriv (4 * i.1 + 4) x v - prefixDeriv (4 * i.1) x v) +
      blockPairing conjAction traceForm₂ (specialAt hx (Sum.inl i)) (specialAt hx (Sum.inr i))
        (letterVariation x v (Sum.inl i)) (letterVariation x v (Sum.inr i))
        (letterVariation x w (Sum.inl i)) (letterVariation x w (Sum.inr i)))

/-- The sum over the four letters of a block. -/
theorem sum_block (P : SL(2, ℂ)) (A B : SL(2, ℂ)) (E E' a b a' b' : Matrix (Fin 2) (Fin 2) ℂ)
    {f f' : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ m ≤ 4, f m = E + conjAction P (blockCocycle conjAction A B a b m))
    (hf' : ∀ m ≤ 4, f' m = E' + conjAction P (blockCocycle conjAction A B a' b' m)) :
    ∑ m ∈ Finset.range 4, (traceForm₂ (f m) (f' (m + 1)) - traceForm₂ (f' m) (f (m + 1))) =
      traceForm₂ E (f' 4 - E') - traceForm₂ E' (f 4 - E) +
        blockPairing conjAction traceForm₂ A B a b a' b' := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceAdd, blockPairing]
  rw [hf 0 (by norm_num), hf 1 (by norm_num), hf 2 (by norm_num), hf 3 (by norm_num), hf 4 le_rfl,
    hf' 0 (by norm_num), hf' 1 (by norm_num), hf' 2 (by norm_num), hf' 3 (by norm_num),
    hf' 4 le_rfl]
  have hflip : ∀ X, traceForm₂ (conjAction P X) E = traceForm₂ E (conjAction P X) := fun X =>
    traceForm₂_comm _ _
  have hflip' : ∀ X, traceForm₂ (conjAction P X) E' = traceForm₂ E' (conjAction P X) := fun X =>
    traceForm₂_comm _ _
  simp only [blockCocycle, map_zero, add_zero, add_sub_cancel_left, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply, hflip, hflip',
    traceForm₂_conjAction, traceForm₂_comm E' E]
  ring

/-- **The form by blocks.** -/
theorem twistedSurfaceForm_eq_sum_blocks {v w : SurfaceTuple g}
    (hv : ∀ s, (letterVariation x v s).trace = 0) (hw : ∀ s, (letterVariation x w s).trace = 0) :
    2 * twistedSurfaceForm stabilise x v w = surfacePairing x hx v w +
      torusPairing hC (prefixDeriv (4 * g) x v) (prefixDeriv (4 * g) x w) := by
  rw [twistedSurfaceForm_eq_sum hC, mul_add 4 g 1, mul_one, Finset.sum_range_add]
  simp only [add_assoc (4 * g)]
  rw [sum_block (productSpecial hx) _ _ _ _ _ _ _ _ (f := fun m => prefixDeriv (4 * g + m) x v)
      (f' := fun m => prefixDeriv (4 * g + m) x w) (fun m hm => prefixDeriv_torus hx hC hm v)
      (fun m hm => prefixDeriv_torus hx hC hm w),
    prefixDeriv_last hx hC hv, prefixDeriv_last hx hC hw, ← mul_assoc,
    show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_mul, zero_sub, zero_sub, map_neg, map_neg,
    traceForm₂_comm (prefixDeriv (4 * g) x w), sub_self, zero_add, torusPairing]
  congr 1
  have hsplit : ∀ (n : ℕ) (f : ℕ → ℂ),
      ∑ j ∈ Finset.range (4 * n), f j = ∑ i : Fin n, ∑ m ∈ Finset.range 4, f (4 * i.1 + m) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Fin.sum_univ_castSucc]
      rfl
  rw [hsplit]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_assoc (4 * i.1)]
  exact sum_block _ _ _ _ _ _ _ _ _ (f := fun m => prefixDeriv (4 * i.1 + m) x v)
    (f' := fun m => prefixDeriv (4 * i.1 + m) x w) (fun m hm => prefixDeriv_block hx i hm hv)
    (fun m hm => prefixDeriv_block hx i hm hw)

end FarTopology.SkeinFloer
