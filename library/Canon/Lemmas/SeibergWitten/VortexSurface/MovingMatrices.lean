/-
The exchange of two copies depends continuously on the matrices which mix the cores.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedSides
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Exchanges whose matrices move

The complex structure which exchanges two copies is an affine function of the matrices that mix the
cores. So it is a combination of finitely many such structures if these matrices move, and it moves
continuously with its commutators.

## Main result

* `SeibergWitten.VortexSurface.ExchangeSide.exists_isCopiesStructure_of_continuous`: **moving
  matrices.**
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open Set UniformSpace
open scoped ContDiff Matrix

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 40000

/-- The values of a continuous function in a space of finite dimension are combinations of finitely
many of them, with continuous coefficients whose sum is one. -/
private theorem exists_forall_eq_sum_smul {W V : Type*} [TopologicalSpace W] [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] {B : W → V} (hB : Continuous B) :
    ∃ (n : ℕ) (p : Fin n → W) (a : Fin n → W → ℝ), (∀ i, Continuous (a i)) ∧
      ∀ w, ∑ i, a i w = 1 ∧ ∑ i, a i w • B (p i) = B w := by
  let f (w : W) : ℝ × V := (1, B w)
  obtain ⟨b, hb, hs, hi⟩ := exists_linearIndependent ℝ (range f)
  have : Finite b := hi.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  let v (i : Fin n) : ℝ × V := e.symm i
  have hv : range v = b := by
    rw [show v = Subtype.val ∘ e.symm from rfl, e.symm.surjective.range_comp, Subtype.range_val]
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination ℝ v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hi.comp _ e.symm.injective))
  choose p hp using fun i : Fin n => hb (e.symm i).2
  have h1 (w : W) : ∑ i, g (f w) i • f (p i) = f w := by
    have h2 : f w ∈ Submodule.span ℝ (range v) := hv ▸ hs ▸ Submodule.subset_span ⟨w, rfl⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h2
    have h3 : g (f w) = c := hc ▸ LinearMap.congr_fun hg c
    rw [h3, ← hc]
    exact (Finset.sum_congr rfl fun i _ => by rw [hp]).trans
      (c.sum_fintype (fun i t => t • v i) fun _ => zero_smul ℝ _).symm
  refine ⟨n, p, fun i w => g (f w) i, fun i => ?_, fun w => ⟨?_, ?_⟩⟩
  · exact ((Finsupp.lapply i).comp g).continuous_of_finiteDimensional.comp
      (continuous_const.prodMk hB)
  · simpa [f, Prod.fst_sum] using congrArg Prod.fst (h1 w)
  · simpa [f, Prod.snd_sum] using congrArg Prod.snd (h1 w)

namespace FurtherProofs.InstantonKnot

variable {H H' S S' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S']

/-- Combinations of commutators. -/
private theorem HasCommutator.sum_smul {R : PathOperator H} {R' : PathOperator H'} {ι : Type*}
    (s : Finset ι) {X X' : ι → H →L[ℝ] H'} (h : ∀ i, HasCommutator R R' (X i) (X' i)) (a : ι → ℝ) :
    HasCommutator R R' (∑ i ∈ s, a i • X i) (∑ i ∈ s, a i • X' i) := fun f => by
  have h1 (X : ι → H →L[ℝ] H') (f : SquarePaths H) : (∑ i ∈ s, a i • X i).compLpL 2 volume f =
      ∑ i ∈ s, a i • (X i).compLpL 2 volume f := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h2 := add_compLpL_apply (0 : H →L[ℝ] H') 0 f
      simpa using h2
    | insert i s hi hs =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_compLpL_apply, hs]
      exact congrArg (· + _) (DFunLike.congr_fun (ContinuousLinearMap.smul_compLpL (a i) (X i)) f)
  simp only [h1, map_sum, map_smul, ← (h _ _), smul_sub, Finset.sum_sub_distrib]

private theorem blockTerm_sum {n : ℕ} (a : Fin n → ℝ) (A : Fin n → H →L[ℝ] H')
    (B : Fin n → S →L[ℝ] H') (C : Fin n → H →L[ℝ] S') (D : Fin n → S →L[ℝ] S') :
    blockTerm (∑ i, a i • A i) (∑ i, a i • B i) (∑ i, a i • C i) (∑ i, a i • D i) =
      ∑ i, a i • blockTerm (A i) (B i) (C i) (D i) := by
  refine ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (∑ i, a i • A i) x.fst + (∑ i, a i • B i) x.snd =
      WithLp.fstL 2 ℝ H' S' ((∑ i, a i • blockTerm (A i) (B i) (C i) (D i)) x)
    simp only [sum_apply, smul_apply, map_sum, map_smul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (smul_add _ _ _).symm
  · change (∑ i, a i • C i) x.fst + (∑ i, a i • D i) x.snd =
      WithLp.sndL 2 ℝ H' S' ((∑ i, a i • blockTerm (A i) (B i) (C i) (D i)) x)
    simp only [sum_apply, smul_apply, map_sum, map_smul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (smul_add _ _ _).symm

/-- The exchange of two copies is an affine function of the parts which are exchanged. -/
private theorem copiesExchange_sum [CompleteSpace H] [CompleteSpace H'] [CompleteSpace S]
    [CompleteSpace S'] {w : H →L[ℝ] H} {w' : H' →L[ℝ] H'} {k : S →L[ℝ] S}
    {k' : S' →L[ℝ] S'} {n : ℕ} {a : Fin n → ℝ} (ha : ∑ i, a i = 1) (b : Fin n → H →L[ℝ] H')
    (e : Fin n → S →L[ℝ] S') :
    copiesExchange w w' (∑ i, a i • b i) k k' (∑ i, a i • e i) =
      ∑ i, a i • copiesExchange w w' (b i) k k' (e i) := by
  let M (i : Fin n) : WithLp 2 (H × S) →L[ℝ] WithLp 2 (H' × S') := blockTerm (b i) 0 0 (e i)
  have h2 : blockTerm (∑ i, a i • b i) 0 0 (∑ i, a i • e i) = ∑ i, a i • M i := by
    have h3 := blockTerm_sum a b (fun _ => (0 : S →L[ℝ] H')) (fun _ => 0) e
    rwa [← Finset.sum_smul, ← Finset.sum_smul, ha, one_smul, one_smul] at h3
  have h3 : -adjoint (∑ i, a i • M i) = ∑ i, a i • -adjoint (M i) := by
    simp [map_sum, Finset.sum_neg_distrib]
  have h4 := blockTerm_sum a (fun _ => blockTerm w 0 0 k) (fun i => -adjoint (M i)) M
    fun _ => blockTerm w' 0 0 k'
  rw [← Finset.sum_smul, ← Finset.sum_smul, ha, one_smul, one_smul, ← h3, ← h2] at h4
  exact h4

/-- Combinations of finitely many exchanges. -/
private theorem exists_isCopiesStructure_of_sum [CompleteSpace H] [CompleteSpace H']
    [CompleteSpace S] [CompleteSpace S'] {W : Type*} [TopologicalSpace W] {n : ℕ} {p : Fin n → W}
    {a : Fin n → W → ℝ} (ha : ∀ i, Continuous (a i)) (hs : ∀ v, ∑ i, a i v = 1)
    {w : W → H →L[ℝ] H} {w' : W → H' →L[ℝ] H'} {k : W → S →L[ℝ] S} {k' : W → S' →L[ℝ] S'}
    {b : W → H →L[ℝ] H'} {e : W → S →L[ℝ] S'} (hb : ∀ v, b v = ∑ i, a i v • b (p i))
    (he : ∀ v, e v = ∑ i, a i v • e (p i)) {J : W → Copies H S H' S' →L[ℝ] Copies H S H' S'}
    (hJ : ∀ v₀ v, J v = copiesExchange (w v₀) (w' v₀) (b v) (k v₀) (k' v₀) (e v))
    {R : PathOperator H} {G : PathOperator S} {R' : PathOperator H'} {G' : PathOperator S'}
    (hC : ∀ v, ∃ C, IsCopiesStructure R G R' G' (J v) C) :
    Continuous J ∧ ∃ C, Continuous C ∧ ∀ v, IsCopiesStructure R G R' G' (J v) (C v) := by
  choose C hC using hC
  have h1 (v : W) : J v = ∑ i, a i v • J (p i) := by
    rw [hJ v, hb, he, copiesExchange_sum (hs v)]
    exact Finset.sum_congr rfl fun i _ => by rw [hJ v (p i)]
  refine ⟨(continuous_finsetSum _ fun i _ => (ha i).smul continuous_const).congr fun v =>
    (h1 v).symm, fun v => ∑ i, a i v • C (p i),
      continuous_finsetSum _ fun i _ => (ha i).smul continuous_const, fun v =>
        ⟨(hC v).comp_self, (hC v).adjoint_eq, (hC v).commute, ?_⟩⟩
  rw [h1]
  exact .sum_smul _ (fun i => (hC (p i)).hasCommutator) _

end FurtherProofs.InstantonKnot

private theorem FloerAnalysis.realMatrix_sum {d n : ℕ} (a : Fin n → ℝ)
    (B : Fin n → Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    realMatrix (∑ i, a i • B i) v = ∑ i, a i • realMatrix (B i) v := by
  ext k
  rw [realMatrix_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, realMatrix_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.smul_sum, Complex.real_smul, mul_assoc]
  exact Finset.sum_comm

/-- The parts of strips which are exchanged are linear in the matrices. -/
private theorem FloerAnalysis.IsStripExchange.mixTerm_eq_sum {d n : ℕ} {K : ℝ} {K' : Fin n → ℝ}
    {p : Fin d → Bool → ℝ} {υ : ℂ} {c s : ℝ → ℝ} {B : Bool → Matrix (Fin d) (Fin d) ℝ}
    {B' : Fin n → Bool → Matrix (Fin d) (Fin d) ℝ} (h : IsStripExchange K p B υ c s)
    (h' : ∀ i, IsStripExchange (K' i) p (B' i) υ c s) {a : Fin n → ℝ} (hB : ∑ i, a i • B' i = B)
    (α β : ℝ) : h.mixTerm α β = ∑ i, a i • (h' i).mixTerm α β := by
  have h1 : h.mixField = ∑ i, a i • (h' i).mixField := by
    refine BoundedContinuousFunction.ext fun x => ContinuousLinearMap.ext fun v => ?_
    simp only [BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul,
      Finset.sum_apply, sum_apply, smul_apply]
    change c x • realMatrix (B (decide (1 / 2 < x))) v =
      ∑ i, a i • c x • realMatrix (B' i (decide (1 / 2 < x))) v
    rw [← hB, Finset.sum_apply]
    refine (congrArg (c x • ·) (realMatrix_sum a _ v)).trans ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [IsStripExchange.mixTerm, h1, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

section Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} {a b : Fin n → ℝ}

private theorem smul_eq_smul_of {b c : ℝ} {x y : V} (hx : c = 0 → x = 0) (hy : b = 0 → y = 0)
    (h : c ≠ 0 → b ≠ 0 → ∃ x' y', x = x' ∧ y = y' ∧ b • x' = c • y') : b • x = c • y := by
  by_cases hc : c = 0
  · rw [hx hc, hc, smul_zero, zero_smul]
  by_cases hb : b = 0
  · rw [hy hb, hb, smul_zero, zero_smul]
  obtain ⟨_, _, rfl, rfl, h⟩ := h hc hb
  exact h

private theorem eq_sum_smul_of {c : ℝ} {x : V} {y : Fin n → V} (hc : ∑ i, a i * b i = c)
    (h : ∀ i, b i • x = c • y i) (h' : ∀ i j, b i • y j = b j • y i) (hx : c = 0 → x = 0)
    (hy : ∀ i, b i = 0 → y i = 0) : x = ∑ i, a i • y i := by
  by_cases h1 : ∃ i, b i ≠ 0
  · obtain ⟨i, hi⟩ := h1
    refine smul_right_injective _ hi ?_
    change b i • x = b i • ∑ j, a j • y j
    rw [h, ← hc, Finset.sum_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul, smul_comm (b i), h' i j]
  · push Not at h1
    rw [hx (by simp [← hc, h1])]
    exact (Finset.sum_eq_zero fun i _ => by rw [hy i (h1 i), smul_zero]).symm

private theorem sum_sum_eq_sum_smul {ι : Type*} [Fintype ι] {x : ι → ι → V}
    {y : Fin n → ι → ι → V} (h : ∀ k i, x k i = ∑ l, a l • y l k i) :
    ∑ k, ∑ i, x k i = ∑ l, a l • ∑ k, ∑ i, y l k i := by
  simp only [h, Finset.smul_sum]
  exact (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans Finset.sum_comm

end Module

private theorem completion_ext {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S T : Completion E →L[ℝ] F} {b c : ℝ}
    (h : ∀ v : E, b • S v = c • T v) : b • S = c • T :=
  ContinuousLinearMap.ext fun x => Completion.induction_on x
    (isClosed_eq (S.continuous.const_smul b) (T.continuous.const_smul c)) h

private theorem coe_smul_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : F →ₗ[ℝ] E) {b c : ℝ} {x y : F} (h : b • x = c • y) :
    b • (e x : Completion E) = c • (e y : Completion E) := by
  rw [← Completion.coe_smul, ← Completion.coe_smul, ← map_smul, ← map_smul, h]

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D D' : SliceDatum}

/-- Fields that are carried and multiplied by multiples of one function. -/
private theorem smul_carryTerm {j : OpenPartialHomeomorph D'.Slice D.Slice}
    (hj : IsFrameIdentification D'.frame D.frame j) {A A' : D'.Slice → SpinorPair →L[ℝ] SpinorPair}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A) (hAj : tsupport A ⊆ j.source)
    (hA' : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A') (hAj' : tsupport A' ⊆ j.source)
    {c c' : ℝ} (h : ∀ y, c • A y = c' • A' y) :
    c • carryTerm hj hA hAj = c' • carryTerm hj hA' hAj' := by
  refine completion_ext fun v => ?_
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
  rw [carryTerm_coe hj hA hAj v, carryTerm_coe hj hA' hAj' v]
  refine coe_smul_eq D'.sectionEquiv.toLinearEquiv.toLinearMap
    (FarTopology.InstantonClosed.FrameFields.ext' (funext fun y => ?_))
  exact DFunLike.congr_fun (h y) (v (j y))

namespace AreCores

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]
  {H : ι → OpenPartialHomeomorph X D.Slice} {H' : ι → OpenPartialHomeomorph X D'.Slice}
  {B B' : Matrix ι ι ℝ} {χ : D.Slice → ℝ} {χ' : D'.Slice → ℝ}

omit [Fintype ι] in
/-- The entries are multiples of each other. -/
private theorem smul_coreEntry (h : AreCores D D' H H' B χ χ') (h' : AreCores D D' H H' B' χ χ')
    (k i : ι) : B' k i • h.coreEntry k i = B k i • h'.coreEntry k i := by
  refine smul_eq_smul_of h.coreEntry_of_eq h'.coreEntry_of_eq fun hB hB' => ?_
  have h1 (y : D'.Slice) : B' k i • coreField (B k i) (H' k).target χ' y =
      B k i • coreField (B' k i) (H' k).target χ' y := by
    rw [coreField, coreField, smul_smul, smul_smul]
    congr 1
    ring
  exact ⟨_, _, h.coreEntry_of_ne hB, h'.coreEntry_of_ne hB', smul_carryTerm _ _ _ _ _ h1⟩

/-- The fields in the cores are linear in the matrix. -/
private theorem coreTerm_eq_sum {n : ℕ} {B' : Fin n → Matrix ι ι ℝ}
    (h : AreCores D D' H H' B χ χ') (h' : ∀ i, AreCores D D' H H' (B' i) χ χ') {a : Fin n → ℝ}
    (hB : ∑ i, a i • B' i = B) : h.coreTerm = ∑ i, a i • (h' i).coreTerm :=
  sum_sum_eq_sum_smul fun k i => eq_sum_smul_of (b := fun l => B' l k i)
    (by rw [← hB, Matrix.sum_apply]; rfl) (fun l => h.smul_coreEntry (h' l) k i)
    (fun l j => (h' j).smul_coreEntry (h' l) k i) h.coreEntry_of_eq fun l => (h' l).coreEntry_of_eq

end AreCores

end FurtherProofs.MonopoleKnot.SliceDatum

namespace SeibergWitten.VortexSurface.ExchangeSide

variable {D D' : SliceDatum} {g : ℕ} {Z : StripSize g} {W : Type*} [TopologicalSpace W]
  {B : W → Bool → Matrix (Fin g) (Fin g) ℝ} {E : ExchangeSide D.Slice g}
  {E' : ExchangeSide D'.Slice g}

/-- **The exchange of two copies depends continuously** on the matrices which mix the cores, and so
does its commutator with the equations. -/
theorem exists_isCopiesStructure_of_continuous (hB : Continuous B)
    (h : ∀ w, AreSides D D' Z (B w) E E') {β : D.ZeroTerm} {β' : D'.ZeroTerm}
    (hC : ∀ w, ∃ C,
      IsCopiesStructure Z.green (-D.green β) Z.green (-D'.green β') (h w).exchange C) :
    Continuous (fun w => (h w).exchange) ∧ ∃ C, Continuous C ∧ ∀ w,
      IsCopiesStructure Z.green (-D.green β) Z.green (-D'.green β') (h w).exchange (C w) := by
  obtain ⟨n, p, a, ha, hs⟩ := exists_forall_eq_sum_smul hB
  have h1 (v : W) : ∑ i, a i v • (fun s => (B (p i) s)ᵀ) = fun s => (B v s)ᵀ := by
    ext s j k
    simpa [Matrix.sum_apply] using congrFun (congrFun (congrFun (hs v).2 s) k) j
  have h2 (v : W) : ∑ i, a i v • (Matrix.blockDiagonal fun s => (B (p i) s)ᵀ) =
      Matrix.blockDiagonal fun s => (B v s)ᵀ := by
    rw [← h1, ← Matrix.blockDiagonalAddMonoidHom_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (Matrix.blockDiagonal_smul _ _).symm
  have h3 := exists_isCopiesStructure_of_sum (H := IntervalFunctions g Z.α Z.β)
    (H' := IntervalFunctions g Z.α Z.β) (S := Completion (SmoothSection D.pairs))
    (S' := Completion (SmoothSection D'.pairs)) (p := p) ha (fun v => (hs v).1)
    (w := fun v => (h v).isStripExchange.turnTerm Z.α Z.β)
    (w' := fun v => -(h v).isStripExchange.turnTerm Z.α Z.β)
    (k := fun v => D.fieldTerm (h v).isSmooth.turn)
    (k' := fun v => D'.fieldTerm (h v).isSmooth'.turn)
    (b := fun v => (h v).isStripExchange.mixTerm Z.α Z.β) (e := fun v => (h v).areCores.coreTerm)
    (J := fun v => (h v).exchange) (R := Z.green) (R' := Z.green) (G := -D.green β)
    (G' := -D'.green β')
    (fun v => (h v).isStripExchange.mixTerm_eq_sum (fun i => (h (p i)).isStripExchange) (h1 v) _ _)
    (fun v => (h v).areCores.coreTerm_eq_sum (fun i => (h (p i)).areCores) (h2 v))
    fun _ _ => rfl
  exact h3 hC

end SeibergWitten.VortexSurface.ExchangeSide
