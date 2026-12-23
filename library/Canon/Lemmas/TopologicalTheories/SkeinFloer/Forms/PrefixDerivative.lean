/-
The cocycles of tangent vectors along the relator of the stabilised surface.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.StabilisedPrefix
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.BlockPairing
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The derivatives of the prefixes of the relator

At a tuple of `SL₂(ℂ)` the right logarithmic derivatives of the prefixes of the stabilised relator
are computed block by block, and the form is a sum over the prefixes.

## Main results

* `FarTopology.SkeinFloer.prefixDeriv_block`: the prefixes inside a block.
* `FarTopology.SkeinFloer.HasLogDerivAt.comp`: the chain rule.
* `FarTopology.SkeinFloer.twistedSurfaceForm_eq_sum`: the form as a sum over the prefixes.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `F` has determinant one at `x` and right logarithmic derivative `D`. -/
def HasLogDerivAt (F : E → Matrix (Fin 2) (Fin 2) ℂ) (D : E → Matrix (Fin 2) (Fin 2) ℂ) (x : E) :
    Prop :=
  (F x).det = 1 ∧ ∀ r c, ∃ L : E →L[ℂ] ℂ,
    HasFDerivAt (fun y => F y r c) L x ∧ ∀ v, L v = (D v * F x) r c

/-- The constant `1`. -/
theorem hasLogDerivAt_one (x : E) :
    HasLogDerivAt (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (fun _ => 0) x :=
  ⟨det_one, fun r c => ⟨0, hasFDerivAt_const _ x, fun v => by simp⟩⟩

/-- **Leibniz' rule.** -/
theorem HasLogDerivAt.mul {F G : E → Matrix (Fin 2) (Fin 2) ℂ} {D D' : E → Matrix (Fin 2) (Fin 2) ℂ}
    {x : E} (hF : HasLogDerivAt F D x) (hG : HasLogDerivAt G D' x) :
    HasLogDerivAt (fun y => F y * G y) (fun v => D v + F x * D' v * (F x).adjugate) x := by
  refine ⟨by simp [det_mul, hF.1, hG.1], fun r c => ?_⟩
  choose LF hLF hLF' using hF.2
  choose LG hLG hLG' using hG.2
  refine ⟨∑ l, (F x r l • LG l c + G x l c • LF r l), ?_, fun v => ?_⟩
  · simp only [mul_apply]
    exact HasFDerivAt.fun_sum fun l _ => (hLF r l).mul (hLG l c)
  · have h : (D v + F x * D' v * (F x).adjugate) * (F x * G x) =
        D v * F x * G x + F x * (D' v * G x) := by
      rw [Matrix.add_mul, ← Matrix.mul_assoc (D v), Matrix.mul_assoc (F x * D' v),
        ← Matrix.mul_assoc (F x).adjugate, adjugate_mul, hF.1, one_smul, Matrix.one_mul,
        Matrix.mul_assoc (F x)]
    rw [h]
    simp only [_root_.add_apply,
      _root_.smul_apply, smul_eq_mul, hLF', hLG', Matrix.add_apply, mul_apply,
      Fin.sum_univ_two]
    ring

/-- The adjugate. -/
theorem HasLogDerivAt.adjugate {F : E → Matrix (Fin 2) (Fin 2) ℂ}
    {D : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E} (hF : HasLogDerivAt F D x) :
    HasLogDerivAt (fun y => (F y).adjugate)
      (fun v => (F x).adjugate * (D v).adjugate * F x) x := by
  refine ⟨by simp [det_adjugate, hF.1], fun r c => ?_⟩
  choose LF hLF hLF' using hF.2
  have h : ∀ v, (F x).adjugate * (D v).adjugate * F x * (F x).adjugate =
      (D v * F x).adjugate := fun v => by
    rw [Matrix.mul_assoc, mul_adjugate, hF.1, one_smul, Matrix.mul_one, adjugate_mul_distrib]
  fin_cases r <;> fin_cases c
  · exact ⟨LF 1 1, by simpa [adjugate_fin_two] using hLF 1 1,
      fun v => by rw [h v]; simpa [adjugate_fin_two] using hLF' 1 1 v⟩
  · exact ⟨-LF 0 1, by simpa [adjugate_fin_two] using (hLF 0 1).fun_neg,
      fun v => by rw [h v]; simpa [adjugate_fin_two] using hLF' 0 1 v⟩
  · exact ⟨-LF 1 0, by simpa [adjugate_fin_two] using (hLF 1 0).fun_neg,
      fun v => by rw [h v]; simpa [adjugate_fin_two] using hLF' 1 0 v⟩
  · exact ⟨LF 0 0, by simpa [adjugate_fin_two] using hLF 0 0,
      fun v => by rw [h v]; simpa [adjugate_fin_two] using hLF' 0 0 v⟩

/-- The logarithmic derivative at `C` of a function of the entries, along `G * C`. -/
def entryLogDeriv (S : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mulRight ℂ (S C).adjugate ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap ∘ₗ
    (LinearMap.pi fun r => LinearMap.pi fun c => (fderiv ℂ
      (fun M : Fin 2 → Fin 2 → ℂ => S (Matrix.of M) r c) (Matrix.of.symm C)).toLinearMap) ∘ₗ
    (Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ LinearMap.mulRight ℂ C

/-- **The chain rule** for a function of the entries. -/
theorem HasLogDerivAt.comp {F : E → Matrix (Fin 2) (Fin 2) ℂ}
    {D : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E} (hF : HasLogDerivAt F D x)
    {S : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hS : (S (F x)).det = 1)
    (hd : ∀ r c, DifferentiableAt ℂ (fun M : Fin 2 → Fin 2 → ℂ => S (Matrix.of M) r c)
      (Matrix.of.symm (F x))) :
    HasLogDerivAt (fun y => S (F y)) (fun v => entryLogDeriv S (F x) (D v)) x := by
  choose LF hLF hLF' using hF.2
  let L : E →L[ℂ] (Fin 2 → Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun r => ContinuousLinearMap.pi fun c => LF r c
  have hL : HasFDerivAt (fun y => Matrix.of.symm (F y)) L x :=
    hasFDerivAt_pi.2 fun r => hasFDerivAt_pi.2 fun c => hLF r c
  refine ⟨hS, fun r c => ⟨_, (hd r c).hasFDerivAt.comp x hL, fun v => ?_⟩⟩
  have hv : L v = Matrix.of.symm (D v * F x) := funext fun r => funext fun c => hLF' r c v
  simp only [entryLogDeriv, LinearMap.comp_apply, LinearMap.mulRight_apply, Matrix.mul_assoc,
    adjugate_mul, hS, one_smul, Matrix.mul_one, ContinuousLinearMap.comp_apply, hv]
  rfl

variable {g : ℕ}

/-- A logarithmic derivative of a prefix is the one of the definition. -/
theorem HasLogDerivAt.prefixDeriv_eq {i : ℕ} {x : SurfaceTuple g}
    {D : SurfaceTuple g → Matrix (Fin 2) (Fin 2) ℂ}
    (h : HasLogDerivAt (fun y => Matrix.of (prefixArray i y)) D x) (v : SurfaceTuple g) :
    prefixDeriv i x v = D v := by
  choose L hL hL' using h.2
  have hd : HasFDerivAt (prefixArray i)
      (ContinuousLinearMap.pi fun r => ContinuousLinearMap.pi fun c => L r c) x :=
    hasFDerivAt_pi.2 fun r => hasFDerivAt_pi.2 fun c => hL r c
  have he : (Matrix.of (fderiv ℂ (prefixArray i) x v) : Matrix (Fin 2) (Fin 2) ℂ) =
      D v * Matrix.of (prefixArray i x) := by
    rw [hd.fderiv]
    ext r c
    exact hL' r c v
  show Matrix.of (fderiv ℂ (prefixArray i) x v) * (Matrix.of (prefixArray i x)).adjugate = D v
  rw [he, Matrix.mul_assoc, mul_adjugate, h.1, one_smul, Matrix.mul_one]

/-- The right translate to the identity of a tangent vector at a generator. -/
def letterVariation (x v : SurfaceTuple g) (s : Fin g ⊕ Fin g) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (v s) * (matrixAt x s).adjugate

/-- The logarithmic derivative of a generator. -/
theorem hasLogDerivAt_matrixAt {x : SurfaceTuple g} {s : Fin g ⊕ Fin g}
    (hx : (matrixAt x s).det = 1) :
    HasLogDerivAt (fun y => matrixAt y s) (fun v => letterVariation x v s) x := by
  refine ⟨hx, fun r c => ?_⟩
  let L : SurfaceTuple g →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) c).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) r).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ⊕ Fin g => Fin 2 → Fin 2 → ℂ) s))
  refine ⟨L, L.hasFDerivAt, fun v => ?_⟩
  change L v = (Matrix.of (v s) * (matrixAt x s).adjugate * matrixAt x s) r c
  rw [Matrix.mul_assoc, adjugate_mul, hx, one_smul, Matrix.mul_one]
  rfl

/-- The adjugate of a traceless matrix is its negative. -/
theorem adjugate_eq_neg_of_trace_eq_zero {a : Matrix (Fin 2) (Fin 2) ℂ} (ha : a.trace = 0) :
    a.adjugate = -a := by
  rw [Matrix.trace_fin_two] at ha
  rw [adjugate_fin_two]
  ext r c
  fin_cases r <;> fin_cases c <;> simp <;> linear_combination ha

/-- The adjoint action of `SL₂(ℂ)` on the matrices. -/
def conjAction : SL(2, ℂ) →* Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun A := LinearMap.mulRight ℂ A.1.adjugate ∘ₗ LinearMap.mulLeft ℂ A.1
  map_one' := LinearMap.ext fun X => by simp
  map_mul' A B := LinearMap.ext fun X => by
    simp [adjugate_mul_distrib, Matrix.mul_assoc]

/-- The adjoint action is conjugation. -/
theorem conjAction_apply (A : SL(2, ℂ)) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    conjAction A X = A.1 * X * A.1.adjugate := rfl

/-- The form `tr (X Y)`. -/
def traceForm₂ : LinearMap.BilinForm ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  (LinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ)).compr₂ (Matrix.traceLinearMap (Fin 2) ℂ ℂ)

/-- The trace form is invariant. -/
theorem traceForm₂_conjAction (A : SL(2, ℂ)) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    traceForm₂ (conjAction A X) (conjAction A Y) = traceForm₂ X Y := by
  change (A.1 * X * A.1.adjugate * (A.1 * Y * A.1.adjugate)).trace = (X * Y).trace
  rw [show A.1 * X * A.1.adjugate * (A.1 * Y * A.1.adjugate) =
      A.1 * (X * (A.1.adjugate * A.1) * Y) * A.1.adjugate by noncomm_ring,
    adjugate_mul, A.2, one_smul, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    adjugate_mul, A.2, one_smul, Matrix.one_mul]

/-- The trace form is symmetric. -/
theorem traceForm₂_comm (X Y : Matrix (Fin 2) (Fin 2) ℂ) : traceForm₂ X Y = traceForm₂ Y X :=
  Matrix.trace_mul_comm X Y

/-- The values of a crossed homomorphism on the last two prefixes of a commutator, as matrices. -/
theorem blockCocycle_conjAction (A B : SL(2, ℂ)) (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    blockCocycle conjAction A B a b 3 =
        a + A.1 * b * A.1.adjugate -
          A.1 * B.1 * A.1.adjugate * a * (A.1 * B.1 * A.1.adjugate).adjugate ∧
    blockCocycle conjAction A B a b 4 =
        a + A.1 * b * A.1.adjugate -
            A.1 * B.1 * A.1.adjugate * a * (A.1 * B.1 * A.1.adjugate).adjugate -
          A.1 * B.1 * A.1.adjugate * B.1.adjugate * b *
            (A.1 * B.1 * A.1.adjugate * B.1.adjugate).adjugate := by
  constructor <;>
    simp [blockCocycle, conjAction_apply, Matrix.mul_assoc, adjugate_mul_distrib]

/-- The blocks of letters of the stabilised relator. -/
def stabilisedBlocks (x : SurfaceTuple g) : List (List (Matrix (Fin 2) (Fin 2) ℂ)) :=
  (List.ofFn fun i => commutatorLetters (matrixAt x (Sum.inl i)) (matrixAt x (Sum.inr i))) ++
    [commutatorLetters (sliceFst (commutatorProduct x)) (sliceSnd (commutatorProduct x))]

/-- The letters are those of the blocks. -/
theorem flatten_stabilisedBlocks (x : SurfaceTuple g) :
    (stabilisedBlocks x).flatten = stabilisedLetters x := by
  simp [stabilisedBlocks, stabilisedLetters, surfaceLetters]

/-- An initial segment of a list of blocks of length four. -/
theorem take_flatten_of_length {α : Type*} :
    ∀ (L : List (List α)), (∀ b ∈ L, b.length = 4) → ∀ (c m : ℕ) (hc : c < L.length), m ≤ 4 →
      L.flatten.take (4 * c + m) = (L.take c).flatten ++ (L[c]).take m
  | [], _, _, _, hc, _ => absurd hc (by simp)
  | b :: L, hL, 0, m, _, hm => by
    simp [List.take_append_of_le_length, hL b (by simp), hm]
  | b :: L, hL, c + 1, m, hc, hm => by
    have hb : b.length = 4 := hL b (by simp)
    have h := take_flatten_of_length L (fun d hd => hL d (by simp [hd])) c m
      (by simpa using hc) hm
    rw [show 4 * (c + 1) + m = b.length + (4 * c + m) by omega]
    simp [List.take_length_add_append, h]

/-- The prefixes by blocks. -/
theorem prefixArray_block (x : SurfaceTuple g) {c m : ℕ} (hc : c ≤ g) (hm : m ≤ 4) :
    Matrix.of (prefixArray (4 * c + m) x) = ((stabilisedBlocks x).take c).flatten.prod *
      (((stabilisedBlocks x)[c]'(by simp [stabilisedBlocks]; omega)).take m).prod := by
  have hl : ∀ b ∈ stabilisedBlocks x, b.length = 4 := by
    intro b hb
    simp only [stabilisedBlocks, List.mem_append, List.mem_ofFn', Set.mem_range,
      List.mem_singleton] at hb
    rcases hb with ⟨i, rfl⟩ | rfl <;> rfl
  rw [prefixArray, ← flatten_stabilisedBlocks, take_flatten_of_length _ hl c m _ hm,
    List.prod_append]
  rfl

/-- A prefix which ends inside a block of the surface. -/
theorem prefixArray_surface (x : SurfaceTuple g) (i : Fin g) {m : ℕ} (hm : m ≤ 4) :
    Matrix.of (prefixArray (4 * i.1 + m) x) = Matrix.of (prefixArray (4 * i.1) x) *
      ((commutatorLetters (matrixAt x (Sum.inl i)) (matrixAt x (Sum.inr i))).take m).prod := by
  have h0 := prefixArray_block x (c := i.1) (m := 0) i.2.le (by norm_num)
  rw [add_zero, List.take_zero, List.prod_nil, mul_one] at h0
  rw [prefixArray_block x i.2.le hm, ← h0]
  congr
  simp [stabilisedBlocks, List.getElem_append_left]

/-- The prefix before the last block is the product of the commutators. -/
theorem prefixArray_four_mul (x : SurfaceTuple g) :
    Matrix.of (prefixArray (4 * g) x) = commutatorProduct x := by
  have h := prefixArray_block x (c := g) (m := 0) le_rfl (by norm_num)
  rw [add_zero, List.take_zero, List.prod_nil, mul_one] at h
  rw [h, commutatorProduct, surfaceLetters]
  simp [stabilisedBlocks]

/-- A prefix which ends inside the last block. -/
theorem prefixArray_torus (x : SurfaceTuple g) {m : ℕ} (hm : m ≤ 4) :
    Matrix.of (prefixArray (4 * g + m) x) = commutatorProduct x *
      ((commutatorLetters (sliceFst (commutatorProduct x))
        (sliceSnd (commutatorProduct x))).take m).prod := by
  have h0 := prefixArray_block x (c := g) (m := 0) le_rfl (by norm_num)
  rw [add_zero, List.take_zero, List.prod_nil, mul_one, prefixArray_four_mul] at h0
  rw [prefixArray_block x le_rfl hm, ← h0]
  congr
  simp [stabilisedBlocks, List.getElem_append_right]

/-- The empty prefix has derivative zero. -/
theorem prefixDeriv_zero (x v : SurfaceTuple g) : prefixDeriv 0 x v = 0 :=
  HasLogDerivAt.prefixDeriv_eq (i := 0) (D := fun _ => 0)
    (by simp [prefixArray]; exact hasLogDerivAt_one x) v

variable {x : SurfaceTuple g}

/-- A tuple of `SL₂(ℂ)` and the value of a generator in it. -/
def specialAt (hx : ∀ s, (matrixAt x s).det = 1) (s : Fin g ⊕ Fin g) : SL(2, ℂ) :=
  ⟨matrixAt x s, hx s⟩

/-- The derivatives of the prefixes inside a commutator. -/
theorem exists_hasLogDerivAt_commutatorLetters {x : E} {F G : E → Matrix (Fin 2) (Fin 2) ℂ}
    {D D' : E → Matrix (Fin 2) (Fin 2) ℂ} (hF : HasLogDerivAt F D x)
    (hG : HasLogDerivAt G D' x) {m : ℕ} (hm : m ≤ 4) :
    ∃ R, HasLogDerivAt (fun y => ((commutatorLetters (F y) (G y)).take m).prod) R x ∧
      (∀ v, D v = 0 → D' v = 0 → R v = 0) ∧
      ∀ v, (D v).trace = 0 → (D' v).trace = 0 →
        R v = blockCocycle conjAction ⟨F x, hF.1⟩ ⟨G x, hG.1⟩ (D v) (D' v) m := by
  have h1 := hasLogDerivAt_one x
  have hA := hF.adjugate
  have hB := hG.adjugate
  have hab := hF.mul hG
  have habA := hab.mul hA
  have habAB := habA.mul hB
  interval_cases m <;> simp only [commutatorLetters, List.take_zero, List.take_succ_cons,
    List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  · exact ⟨_, h1, fun v _ _ => rfl, fun v _ _ => rfl⟩
  · exact ⟨_, hF, fun v h _ => h, fun v _ _ => rfl⟩
  · exact ⟨_, hab, fun v h h' => by simp [h, h'], fun v _ _ => rfl⟩
  · refine ⟨_, habA, fun v h h' => by simp [h, h'], fun v h h' => ?_⟩
    refine Eq.trans ?_ (blockCocycle_conjAction ⟨F x, hF.1⟩ ⟨G x, hG.1⟩ (D v) (D' v)).1.symm
    rw [adjugate_eq_neg_of_trace_eq_zero h]
    simp [Matrix.mul_assoc, adjugate_mul_distrib, sub_eq_add_neg, adjugate_adjugate]
  · refine ⟨_, habAB, fun v h h' => by simp [h, h'], fun v h h' => ?_⟩
    refine Eq.trans ?_ (blockCocycle_conjAction ⟨F x, hF.1⟩ ⟨G x, hG.1⟩ (D v) (D' v)).2.symm
    rw [adjugate_eq_neg_of_trace_eq_zero h, adjugate_eq_neg_of_trace_eq_zero h']
    simp [Matrix.mul_assoc, adjugate_mul_distrib, sub_eq_add_neg, adjugate_adjugate]

/-- The prefixes before the last block have logarithmic derivatives. -/
theorem hasLogDerivAt_prefixArray (hx : ∀ s, (matrixAt x s).det = 1) :
    ∀ c ≤ g, HasLogDerivAt (fun y => Matrix.of (prefixArray (4 * c) y))
      (fun v => prefixDeriv (4 * c) x v) x := by
  intro c hc
  suffices h : ∃ D, HasLogDerivAt (fun y => Matrix.of (prefixArray (4 * c) y)) D x by
    obtain ⟨D, hD⟩ := h
    rwa [show (fun v => prefixDeriv (4 * c) x v) = D from funext hD.prefixDeriv_eq]
  induction c with
  | zero => exact ⟨fun _ => 0, by simp [prefixArray]; exact hasLogDerivAt_one x⟩
  | succ c ih =>
    obtain ⟨D, hD⟩ := ih (by omega)
    obtain ⟨R, hR, -⟩ := exists_hasLogDerivAt_commutatorLetters
      (hasLogDerivAt_matrixAt (hx (Sum.inl ⟨c, hc⟩)))
      (hasLogDerivAt_matrixAt (hx (Sum.inr ⟨c, hc⟩))) le_rfl
    refine ⟨fun v => D v + Matrix.of (prefixArray (4 * c) x) * R v *
      (Matrix.of (prefixArray (4 * c) x)).adjugate, ?_⟩
    simp only [show 4 * (c + 1) = 4 * c + 4 by omega,
      fun y => prefixArray_surface y ⟨c, hc⟩ (m := 4) le_rfl]
    exact hD.mul hR

/-- **The prefixes inside a block.** -/
theorem prefixDeriv_block (hx : ∀ s, (matrixAt x s).det = 1) (i : Fin g) {m : ℕ} (hm : m ≤ 4)
    {v : SurfaceTuple g} (hv : ∀ s, (letterVariation x v s).trace = 0) :
    prefixDeriv (4 * i.1 + m) x v = prefixDeriv (4 * i.1) x v +
      conjAction ⟨Matrix.of (prefixArray (4 * i.1) x), (hasLogDerivAt_prefixArray hx _ i.2.le).1⟩
        (blockCocycle conjAction (specialAt hx (Sum.inl i)) (specialAt hx (Sum.inr i))
          (letterVariation x v (Sum.inl i)) (letterVariation x v (Sum.inr i)) m) := by
  obtain ⟨R, hR, -, hRv⟩ := exists_hasLogDerivAt_commutatorLetters
    (hasLogDerivAt_matrixAt (hx (Sum.inl i))) (hasLogDerivAt_matrixAt (hx (Sum.inr i))) hm
  have h := (hasLogDerivAt_prefixArray hx _ i.2.le).mul hR
  rw [← funext fun y => prefixArray_surface y i hm] at h
  rw [h.prefixDeriv_eq, hRv v (hv _) (hv _)]
  rfl

/-- The form as a sum over the prefixes. -/
theorem twistedSurfaceForm_eq_sum {x : SurfaceTuple g} (hx : commutatorProduct x ∈ sliceDomain)
    (v w : SurfaceTuple g) :
    twistedSurfaceForm stabilise x v w = (1 / 2 : ℂ) * ∑ j ∈ Finset.range (4 * (g + 1)),
      (traceForm₂ (prefixDeriv j x v) (prefixDeriv (j + 1) x w) -
        traceForm₂ (prefixDeriv j x w) (prefixDeriv (j + 1) x v)) :=
  twistedSurfaceForm_apply_eq hx v w

end FarTopology.SkeinFloer
