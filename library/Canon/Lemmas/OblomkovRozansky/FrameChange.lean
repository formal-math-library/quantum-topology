/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConfigurationSection
import Canon.Lemmas.OblomkovRozansky.CyclicProduct
import Canon.Lemmas.OblomkovRozansky.FreeHilbertFrameChange
import Canon.Lemmas.OblomkovRozansky.NullScalars

/-!
# The cyclic product in the two frames

Moving `Y_k` along a matrix unit above the diagonal, or `X` along one read in a frame, gives
homotopies of the leading operator of the cyclic product for the lower entries of `X` and the
entries of `Ad g₁ Y₁ - Ad g₂ Y₂` in the frames.  Modulo these functions the two frames read the
same upper triangular pair up to the change of frame, so the word minors of either frame give the
same Čech homology.

## Main results

* `OblomkovRozansky.nonempty_frameChange`: the two frames compute the same.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open scoped TensorProduct
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

variable {n : ℕ}

/-- The difference of the two conjugates of `Y₁` and `Y₂` read in a frame. -/
def frameGap (k : Fin 2) (x : ConfigPoint n 2) : Matrix (Fin n) (Fin n) ℂ :=
  ((x.g k)⁻¹).val *
    ((x.g 0).val * x.Y 0 * ((x.g 0)⁻¹).val - (x.g 1).val * x.Y 1 * ((x.g 1)⁻¹).val) * (x.g k).val

theorem framePair_left_smul (h : GL (Fin n) ℂ) (k : Fin 2) (z : FramedPoint n 2) :
    framePair k (((h, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) = framePair k z := by
  rw [framePair_smul]
  funext a
  fin_cases a <;> simp [conj, frameFactor, frameScale]

theorem frameVec_left_smul (h : GL (Fin n) ℂ) (k : Fin 2) (z : FramedPoint n 2) :
    frameVec k (((h, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) = frameVec k z := by
  simp [frameVec_smul]

theorem framePair_mem (k a : Fin 2) (i j : Fin n) :
    (fun z : FramedPoint n 2 => framePair k z a i j) ∈ framedRing n 2 := by
  fin_cases a
  · exact config_mem_framedRing
      (matrixMul_mem (matrixMul_mem (gInv_mem_configRing k) X_mem_configRing)
        (g_mem_configRing k) i j)
  · exact config_mem_framedRing (Y_mem_configRing k i j)

theorem frameVec_mem (k : Fin 2) (i : Fin n) :
    (fun z : FramedPoint n 2 => frameVec k z i) ∈ framedRing n 2 := by
  convert sum_mem (t := Finset.univ) fun (j : Fin n) _ =>
    mul_mem (config_mem_framedRing (gInv_mem_configRing k i j)) (v_mem_framedRing j) using 1
  funext z
  simp [frameVec, mulVec, dotProduct, Finset.sum_apply]

theorem trace_mul_conj_single (M : Matrix (Fin n) (Fin n) ℂ) (g : GL (Fin n) ℂ) (i j : Fin n) :
    (M * (g.val * Matrix.single i j 1 * (g⁻¹).val)).trace = ((g⁻¹).val * M * g.val) j i := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_single]
  simp

variable (X Y : MixedFactorization (configurationSpace n 2) (potential n))

/-- Homotopies from curves of configurations. -/
theorem isNullScalar_configCurve (c : ℂ → ConfigPoint n 2 → ConfigPoint n 2)
    (hc0 : ∀ x, c 0 x = x)
    (hc : ∀ (h : GL (Fin n) ℂ) t x, c t (((h, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • x) =
      ((h, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • c t x)
    (hreg : ∀ a ∈ configRing n 2, (fun p : ℂ × ConfigPoint n 2 => a (c p.1 p.2)) ∈
      prodRing polyRing (configRing n 2))
    {e : ConfigPoint n 2 → ℂ} (hF : ∀ t x, potential n (c t x) = potential n x + t * e x) :
    X.IsNullScalar e :=
  let ⟨L, h₁, h₂, _, h₃⟩ := X.exists_curve_homotopy c hc0 hc hreg hF
  ⟨L, h₁, h₂, h₃⟩

/-- A homotopy of the first factor gives one of the cyclic product. -/
theorem isNullScalar_cyclicObj {e : ConfigPoint n 2 → ℂ} (he : X.IsNullScalar e) :
    (cyclicObj X Y).IsNullScalar fun z : FramedPoint n 2 => e z.config := by
  obtain ⟨L, hL, hequiv, hodd, hsum⟩ := he.exists_odd
  have h₁ : ∀ w : X.carrier ⊗[ℂ] Y.carrier,
      (fun z : FramedPoint n 2 => (L z.config).rTensor Y.carrier w) ∈
        regularMaps (framedRing n 2) (X.carrier ⊗[ℂ] Y.carrier) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul a b =>
      exact linearMap_comp_mem_regularMaps ((TensorProduct.mk ℂ X.carrier Y.carrier).flip b)
        (f := fun z : FramedPoint n 2 => L z.config a)
        (comp_mem_regularMaps FramedPoint.config (fun _ ha => config_mem_framedRing ha) (hL a))
    | add a b ha hb => simpa [map_add, Pi.add_def] using add_mem ha hb
  have h₂ : ∀ (h : GL (Fin n) ℂ) (x : (configurationSpace n 2).Point)
      (w : X.carrier ⊗[ℂ] Y.carrier),
      (L (((h, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • x)).rTensor Y.carrier
          (TensorProduct.map (X.rep (h, 1, 1)) (Y.rep (h, 1, 1)) w) =
        TensorProduct.map (X.rep (h, 1, 1)) (Y.rep (h, 1, 1)) ((L x).rTensor Y.carrier w) :=
    fun h x w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => exact congrArg (fun v => v ⊗ₜ[ℂ] _) (hequiv h x a)
      | add a b ha hb => simp only [map_add, ha, hb]
  have h₃ : ∀ (x : (configurationSpace n 2).Point) (D : Y.carrier →ₗ[ℂ] Y.carrier)
      (w : X.carrier ⊗[ℂ] Y.carrier),
      ((X.diff ∅ x).rTensor Y.carrier + TensorProduct.map X.sign D) ((L x).rTensor Y.carrier w) +
        (L x).rTensor Y.carrier
          (((X.diff ∅ x).rTensor Y.carrier + TensorProduct.map X.sign D) w) = e x • w :=
    fun x D w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul, map_add]
        rw [hodd, TensorProduct.neg_tmul, TensorProduct.smul_tmul', ← hsum, TensorProduct.add_tmul]
        abel
      | add a b ha hb =>
        simp only [map_add, smul_add, ← ha, ← hb]
        abel
  refine ⟨fun z : FramedPoint n 2 => (L z.config).rTensor Y.carrier, h₁,
    fun h z w => h₂ h z.config w, fun z w => ?_⟩
  have hD : ∀ z : FramedPoint n 2, (cyclicObj X Y).diff ∅ z =
      (X.diff ∅ z.config).rTensor Y.carrier + TensorProduct.map X.sign
        (((forgetVector n 2).comp (framedSwap n)).pull Y.diff ∅ z :
          Y.carrier →ₗ[ℂ] Y.carrier) := fun z => by
    show ((forgetVector n 2).pull X.diff ∅ z).rTensor Y.carrier +
      TensorProduct.map (X.sign ^ ((1 : ℤ) + (∅ : Finset (Root n 2)).card).natAbs) _ = _
    rw [CopyMap.pull_apply_empty]
    simp
    rfl
  rw [hD]
  exact h₃ z.config _ w

/-- The lower entries of `X` read in a frame have homotopies. -/
theorem isNullScalar_lowerEntry (k : Fin 2) {i j : Fin n} (hij : i < j) :
    (cyclicObj X Y).IsNullScalar fun z : FramedPoint n 2 =>
      (-1 : ℂ) ^ (k : ℕ) * framePair k z 0 j i := by
  refine isNullScalar_cyclicObj X Y (e := fun x =>
    (-1 : ℂ) ^ (k : ℕ) * (((x.g k)⁻¹).val * x.X * (x.g k).val) j i)
    (isNullScalar_configCurve X (fun t x => ⟨x.X, x.g,
      fun l => x.Y l + (if l = k then t else 0) • Matrix.single i j 1,
      fun l p q hpq => ?_⟩)
    (fun x => by ext1 <;> simp)
    (fun h t x => ?_) (fun a ha => ?_) fun t x => ?_)
  · rw [Matrix.add_apply, x.Y_strict l p q hpq, zero_add, Matrix.smul_apply]
    have : ¬(i = p ∧ j = q) := fun e => not_lt.2 hpq (e.1 ▸ e.2 ▸ hij)
    simp [this]
  · ext1
    · rfl
    · rfl
    · funext l
      simp [smul_Y]
  · induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨l, rfl⟩) | ⟨q, rfl⟩
      · exact snd_mem_prodRing (X_mem_configRing q.1 q.2)
      · exact snd_mem_prodRing (g_mem_configRing q.1 q.2.1 q.2.2)
      · exact snd_mem_prodRing (detInv_mem_configRing l)
      · convert add_mem (snd_mem_prodRing (R := polyRing) (Y_mem_configRing q.1 q.2.1 q.2.2))
          (fst_mem_prodRing (R' := configRing n 2) (Subalgebra.smul_mem polyRing id_mem_polyRing
            ((if q.1 = k then 1 else 0) *
              (Matrix.single i j (1 : ℂ) : Matrix (Fin n) (Fin n) ℂ) q.2.1 q.2.2))) using 1
        funext p
        by_cases hq : q.1 = k <;> simp [hq, Matrix.single_apply, mul_comm]
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · rw [← trace_mul_conj_single]
    fin_cases k <;>
      simp [potential, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.trace_add,
        Matrix.trace_sub, Matrix.trace_smul, -Matrix.smul_single] <;> ring

/-- The entries of the gap of the matrices `Y` read in a frame have homotopies. -/
theorem isNullScalar_frameGap_self (k : Fin 2) (i j : Fin n) :
    X.IsNullScalar fun x => frameGap k x j i := by
  refine isNullScalar_configCurve X
    (fun t x => ⟨x.X + t • ((x.g k).val * Matrix.single i j 1 * ((x.g k)⁻¹).val), x.g, x.Y,
      x.Y_strict⟩)
    (fun x => by ext1 <;> simp)
    (fun h t x => ?_) (fun a ha => ?_) fun t x => ?_
  · ext1
    · simp [smul_X, smul_g, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    · rfl
    · rfl
  · induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨l, rfl⟩) | ⟨q, rfl⟩
      · have hM := matrixMul_mem
          (matrixMul_mem (g_mem_configRing (n := n) (ℓ := 2) k)
            fun p p' => (configRing n 2).algebraMap_mem (Matrix.single i j (1 : ℂ) p p'))
          (gInv_mem_configRing k) q.1 q.2
        convert add_mem (snd_mem_prodRing (R := polyRing) (X_mem_configRing q.1 q.2))
          (mul_mem (fst_mem_prodRing (R' := configRing n 2) id_mem_polyRing)
            (snd_mem_prodRing (R := polyRing) hM)) using 1
        funext p
        rfl
      · exact snd_mem_prodRing (g_mem_configRing q.1 q.2.1 q.2.2)
      · exact snd_mem_prodRing (detInv_mem_configRing l)
      · exact snd_mem_prodRing (Y_mem_configRing q.1 q.2.1 q.2.2)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · simp only [potential]
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm ((x.g k).val * Matrix.single i j 1 * ((x.g k)⁻¹).val),
      trace_mul_conj_single]
    rfl

/-- The entries of the gap have homotopies on the cyclic product. -/
theorem isNullScalar_frameGap (k : Fin 2) (i j : Fin n) :
    (cyclicObj X Y).IsNullScalar fun z : FramedPoint n 2 => frameGap k z.config j i :=
  isNullScalar_cyclicObj X Y (e := fun x => frameGap k x j i) (isNullScalar_frameGap_self X k i j)

/-- The functions with homotopies, among those fixed by `G`. -/
def nullScalars : Set (framedSpace n 2).leftInvariants :=
  {f | (cyclicObj X Y).IsNullScalar (f : FramedPoint n 2 → ℂ)}

theorem mem_span_of_lowerEntry (k : Fin 2) {i j : Fin n} (hij : i < j)
    {f : (framedSpace n 2).leftInvariants} (hf : ∀ z, f.1 z = framePair k z 0 j i) :
    f ∈ Ideal.span (nullScalars X Y) := by
  have h : (-1 : (framedSpace n 2).leftInvariants) ^ (k : ℕ) * f ∈ nullScalars X Y := by
    show EquivariantFactorization.IsNullScalar _ _
    convert isNullScalar_lowerEntry X Y k hij using 1
    funext z
    simp [← hf z]
  convert Ideal.mul_mem_left _ ((-1 : (framedSpace n 2).leftInvariants) ^ (k : ℕ))
    (Ideal.subset_span h) using 1
  refine Subtype.ext (funext fun z => ?_)
  show f.1 z = (-1 : ℂ) ^ (k : ℕ) * ((-1 : ℂ) ^ (k : ℕ) * f.1 z)
  rw [← mul_assoc, ← mul_pow]
  simp

/-- The minors of either frame lie in the radical of those of the other and the functions with
homotopies. -/
theorem coverInvariant_mem_radical (a : Fin 2) (l : Fin 2 ×ₗ ChartIndex n) :
    EquivariantFactorization.coverInvariant (bothFrames n) l ∈
      (Ideal.span (nullScalars X Y ∪ Set.range fun w =>
        EquivariantFactorization.coverInvariant (bothFrames n) (toLex (a, w)))).radical := by
  obtain ⟨⟨b, w'⟩, rfl⟩ := toLex.surjective l
  let R := (framedSpace n 2).leftInvariants
  set J := Ideal.span (nullScalars X Y ∪ Set.range fun w =>
    EquivariantFactorization.coverInvariant (bothFrames n) (toLex (a, w)))
  have hmem : ∀ w, EquivariantFactorization.coverInvariant (bothFrames n) (toLex (a, w)) ∈ J :=
    fun w => Ideal.subset_span (Or.inr ⟨w, rfl⟩)
  rcases eq_or_ne a b with rfl | hab
  · exact Ideal.le_radical (hmem w')
  obtain _ | m := n
  · have h1 : EquivariantFactorization.coverInvariant (bothFrames 0)
        (toLex (a, ⟨toLex Fin.elim0, Set.mem_univ _⟩)) = 1 := Subtype.ext (funext fun z => by
      show frameMinorFun a Fin.elim0 z = 1
      simp [frameMinorFun, cornerMinors])
    rw [(Ideal.eq_top_iff_one J).2 (h1 ▸ hmem ⟨toLex Fin.elim0, Set.mem_univ _⟩)]
    exact Ideal.le_radical Submodule.mem_top
  let ev : FramedPoint (m + 1) 2 → (R →+* ℂ) := fun z =>
    ((Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp (framedSpace (m + 1) 2).leftInvariants.val).toRingHom
  have hev : ∀ (f : R) z, ev z f = f.1 z := fun _ _ => rfl
  let Z : Fin 2 → Fin 2 → Matrix (Fin (m + 1)) (Fin (m + 1)) R := fun k p =>
    Matrix.of fun i j => ⟨fun z => framePair k z p i j, framePair_mem k p i j,
      fun h z => congrArg (fun M => M p i j) (framePair_left_smul h k z)⟩
  let v : Fin 2 → Fin (m + 1) → R := fun k i =>
    ⟨fun z => frameVec k z i, frameVec_mem k i,
      fun h z => congrArg (fun u => u i) (frameVec_left_smul h k z)⟩
  let T : Fin 2 → Fin 2 → Matrix (Fin (m + 1)) (Fin (m + 1)) R := fun p q =>
    Matrix.of fun i j => ⟨fun z => ((z.config.g q)⁻¹ * z.config.g p).val i j,
      config_mem_framedRing (a := fun x => ((x.g q)⁻¹.val * (x.g p).val) i j)
        (matrixMul_mem (gInv_mem_configRing q) (g_mem_configRing p) i j),
      fun h z => by simp [smul_config, smul_g, mul_assoc]⟩
  have hT : ∀ p q z, (T p q).map (ev z) = ((z.config.g q)⁻¹ * z.config.g p).val := fun p q z => rfl
  have hTT : ∀ p q, T p q * T q p = 1 := fun p q => by
    refine Matrix.ext fun i j => Subtype.ext (funext fun z => ?_)
    show ev z ((T p q * T q p) i j) = ev z ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j)
    rw [← Matrix.map_apply (f := ev z) (M := T p q * T q p), ← Matrix.map_apply (f := ev z)
      (M := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)), Matrix.map_mul, hT, hT,
      Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul]
    simp [mul_assoc]
  let g : GL (Fin (m + 1)) R := ⟨T a b, T b a, hTT a b, hTT b a⟩
  have hNull : Ideal.span (nullScalars X Y) ≤ J := Ideal.span_mono Set.subset_union_left
  have hZ : ∀ p i j, j < i → Z a p i j ∈ J := fun p i j hji => by
    fin_cases p
    · exact hNull (mem_span_of_lowerEntry X Y a hji fun z => rfl)
    · show Z a 1 i j ∈ J
      rw [show Z a 1 i j = 0 from Subtype.ext (funext fun z => z.config.Y_strict a i j hji.le)]
      exact Submodule.zero_mem _
  have hconj : ∀ p i j, conj g (Z a) p i j - Z b p i j ∈ J := fun p i j => by
    have hval : ∀ z, (conj g (Z a) p i j - Z b p i j).1 z =
        (((z.config.g b)⁻¹ * z.config.g a).val * framePair a z p *
          ((z.config.g a)⁻¹ * z.config.g b).val - framePair b z p) i j := fun z => by
      rw [← hev, map_sub]
      show ev z ((T a b * Z a p * T b a) i j) - _ = _
      rw [← Matrix.map_apply (f := ev z) (M := T a b * Z a p * T b a), Matrix.map_mul,
        Matrix.map_mul, hT, hT]
      rfl
    fin_cases p
    · convert Submodule.zero_mem J
      refine Subtype.ext (funext fun z => (hval z).trans ?_)
      simp [framePair, Matrix.mul_assoc]
    · refine hNull ?_
      fin_cases a <;> fin_cases b <;> simp at hab
      · refine Ideal.subset_span ?_
        show EquivariantFactorization.IsNullScalar _ _
        convert isNullScalar_frameGap X Y 1 j i using 1
        funext z
        refine (hval z).trans ?_
        simp [framePair, frameGap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      · refine neg_mem_iff.1 (Ideal.subset_span ?_)
        show EquivariantFactorization.IsNullScalar _ _
        convert isNullScalar_frameGap X Y 0 j i using 1
        funext z
        refine (congrArg Neg.neg (hval z)).trans ?_
        simp [framePair, frameGap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hvec : ∀ i, (g.val *ᵥ v a) i - v b i ∈ J := fun i => by
    convert Submodule.zero_mem J
    refine Subtype.ext (funext fun z => ?_)
    show ev z ((T a b *ᵥ v a) i - v b i) = 0
    rw [map_sub, RingHom.map_mulVec, hT]
    show (((z.config.g b)⁻¹ * z.config.g a).val *ᵥ frameVec a z) i - frameVec b z i = 0
    simp [frameVec, mulVec_mulVec, Matrix.mul_assoc]
  have hminor : ∀ k (u : ChartIndex (m + 1)),
      EquivariantFactorization.coverInvariant (bothFrames (m + 1)) (toLex (k, u)) =
        cornerMinors (wordMatrix (Z k) (v k) (ofLex u.1)) := fun k u => by
    refine Subtype.ext (funext fun z => ?_)
    show frameMinorFun k (ofLex u.1) z = ev z _
    rw [← cornerMinors_wordMatrix_map (ev z)]
    rfl
  rw [hminor]
  refine Ideal.radical_mono (sup_le le_rfl (Ideal.span_le.2 ?_))
    (cornerMinors_mem_radical (Z := Z a) (Z' := Z b) (v := v a) (v' := v b) g hZ hconj hvec
      (ofLex w'.1))
  rintro _ ⟨u, hu, rfl⟩
  show cornerMinors (wordMatrix (Z a) (v a) (ofLex (⟨toLex u, hu⟩ : ChartIndex (m + 1)).1)) ∈ J
  rw [← hminor]
  exact hmem _

/-- **The cyclic product in either frame**: the Čech homologies of the two covers agree in each
degree. -/
theorem nonempty_frameChange (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((cyclicObj X Y).cechModule (frameCover 0)).Homology Finset.univ
        (cochainDegree n 2 q t ε) ≃ₗ[ℂ]
      ((cyclicObj X Y).cechModule (frameCover 1)).Homology Finset.univ
        (cochainDegree n 2 q t ε)) := by
  have h : ∀ a : Fin 2, Nonempty (((cyclicObj X Y).cechModule (bothFrames n)).Homology Finset.univ
      (cochainDegree n 2 q t ε) ≃ₗ[ℂ] ((cyclicObj X Y).cechModule (frameCover a)).Homology
        Finset.univ (cochainDegree n 2 q t ε)) := fun a =>
    EquivariantFactorization.nonempty_subcover_equiv (bothFrames n) (cyclicObj X Y) (frameCover a)
      (OrderEmbedding.ofStrictMono (fun w => toLex (a, w))
        fun _ _ h => Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩))
      (fun _ => rfl) (fun _ => rfl) (I := nullScalars X Y) (fun _ h => h)
      (coverInvariant_mem_radical X Y a) _
  obtain ⟨f⟩ := h 0
  obtain ⟨f'⟩ := h 1
  exact ⟨f.symm.trans f'⟩

end OblomkovRozansky
