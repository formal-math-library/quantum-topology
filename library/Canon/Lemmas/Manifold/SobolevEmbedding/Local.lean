/-
Local Sobolev classes along a frame on a manifold which need not be compact.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Smooth

/-!
# Local Sobolev classes

On a framed manifold a function is locally of class `L²_k` if its product with each smooth
function of compact support is of class `L²_k`.  These classes are preserved by smooth fields of
linear maps, the derivatives lose one order, and in dimension three a smooth field of bilinear
maps loses one order.  Being a weak derivative is local, so the rule of Leibniz holds for two
functions which are locally of class `L²_1`.

## Main definitions

* `Manifold.MemLocFrameL2Sobolev`: the local classes.

## Main results

* `Manifold.isWeakFrameDeriv_of_forall_eqOn`: being a weak derivative is local.
* `Manifold.MemLocFrameL2Sobolev.bilin_field`: the local multiplication.
* `Manifold.MemLocFrameL2Sobolev.isWeakFrameDeriv_bilin_field`: the local rule of Leibniz.
* `Manifold.exists_contMDiff_ae_eq_of_forall_memLocFrameL2Sobolev`: smoothness.
-/

open MeasureTheory Set Module Filter Function
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A function is locally of class `L²_k` if its product with each smooth function of compact
support is of class `L²_k`. -/
def MemLocFrameL2Sobolev (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) (f : M → V) : Prop :=
  ∀ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ → HasCompactSupport θ →
    MemFrameL2Sobolev he k fun x => θ x • f x

variable {he : IsLocalFrameOn I E ∞ e univ} {k : ℕ} {f : M → V} {i : ι}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [Fintype ι] in
/-- A smooth function of compact support equal to one, with vanishing derivatives, on a compact
set. -/
theorem exists_testCutoff [T2Space M] [SigmaCompactSpace M]
    (e : ι → (x : M) → TangentSpace I x) {K : Set M} (hK : IsCompact K) :
    ∃ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ ∧ HasCompactSupport θ ∧
      ∀ x ∈ K, θ x = 1 ∧ ∀ i, frameDeriv e i θ x = 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ1, hθ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  refine ⟨θ, θ.contMDiff, HasCompactSupport.intro hL hθ0, fun x hx => ?_⟩
  have hev : (θ : M → ℝ) =ᶠ[𝓝 x] fun _ => 1 := hθ1.filter_mono (nhds_le_nhdsSet hx)
  refine ⟨hev.self_of_nhds, fun i => ?_⟩
  unfold frameDeriv
  rw [hev.mfderiv_eq, mfderiv_const]
  rfl

omit [FiniteDimensional ℝ V] in
/-- **Being a weak derivative is local**: it is enough that on each compact set the two functions
agree with a function and its weak derivative. -/
theorem isWeakFrameDeriv_of_forall_eqOn [CompleteSpace V] {g : M → V}
    (h : ∀ K : Set M, IsCompact K → ∃ f₁ g₁ : M → V,
      IsWeakFrameDeriv he i f₁ g₁ ∧ EqOn f₁ f K ∧ EqOn g₁ g K) :
    IsWeakFrameDeriv he i f g := by
  intro w hw hwc
  obtain ⟨f₁, g₁, h₁, hf, hg⟩ := h _ hwc.isCompact
  obtain ⟨i1, i2, i3⟩ := h₁ w hw hwc
  have e1 : (fun x => w x • g₁ x) = fun x => w x • g x := funext fun x => by
    by_cases hx : x ∈ tsupport w
    · rw [hg hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have e2 : (fun x => (frameDeriv e i w x + frameDivergence he i x * w x) • f₁ x) =
      fun x => (frameDeriv e i w x + frameDivergence he i x * w x) • f x := funext fun x => by
    by_cases hx : x ∈ tsupport w
    · rw [hf hx]
    · simp [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e i hx]
  rw [e1] at i1 i3
  rw [e2] at i2 i3
  exact ⟨i1, i2, i3⟩

namespace MemLocFrameL2Sobolev

/-- The classes decrease with the order. -/
theorem of_succ (h : MemLocFrameL2Sobolev he (k + 1) f) : MemLocFrameL2Sobolev he k f :=
  fun θ hθ hθc => (h θ hθ hθc).of_succ

/-- The classes only depend on the function up to equality almost everywhere. -/
theorem congr_ae {f' : M → V} (h : MemLocFrameL2Sobolev he k f)
    (hf : f =ᵐ[frameVolume e] f') : MemLocFrameL2Sobolev he k f' := fun θ hθ hθc =>
  (h θ hθ hθc).congr_ae (hf.mono fun x hx => by simp only [hx])

/-- Sums. -/
theorem add {f' : M → V} (h : MemLocFrameL2Sobolev he k f) (h' : MemLocFrameL2Sobolev he k f') :
    MemLocFrameL2Sobolev he k fun x => f x + f' x := fun θ hθ hθc => by
  simpa only [smul_add] using (h θ hθ hθc).add (h' θ hθ hθc)

/-- Multiples. -/
theorem const_smul (h : MemLocFrameL2Sobolev he k f) (c : ℝ) :
    MemLocFrameL2Sobolev he k fun x => c • f x := fun θ hθ hθc => by
  simpa only [smul_comm (θ _) c] using (h θ hθ hθc).const_smul c

/-- Differences. -/
theorem sub {f' : M → V} (h : MemLocFrameL2Sobolev he k f) (h' : MemLocFrameL2Sobolev he k f') :
    MemLocFrameL2Sobolev he k fun x => f x - f' x := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.add (h'.const_smul (-1))

/-- Images under continuous linear maps. -/
theorem clm_comp (h : MemLocFrameL2Sobolev he k f) (L : V →L[ℝ] W) :
    MemLocFrameL2Sobolev he k fun x => L (f x) := fun θ hθ hθc => by
  simpa only [map_smul] using (h θ hθ hθc).clm_comp L

variable [T2Space M] [SigmaCompactSpace M]

/-- A function locally of class `L²` is locally integrable. -/
theorem locallyIntegrable (h : MemLocFrameL2Sobolev he k f) :
    LocallyIntegrable f (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  intro x
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨θ, hθ, hθc, h1⟩ := exists_testCutoff e hK
  refine ⟨K, hKx, ?_⟩
  exact (((h θ hθ hθc).memLp.locallyIntegrable one_le_two).integrableOn_isCompact hK).congr_fun
    (fun y hy => by simp only [(h1 y hy).1, one_smul]) hK.measurableSet

/-- A weak derivative of a function locally of class `L²_{k+1}` is locally of class `L²_k`. -/
theorem of_isWeakFrameDeriv {g : M → V} (h : MemLocFrameL2Sobolev he (k + 1) f)
    (hg : IsWeakFrameDeriv he i f g) : MemLocFrameL2Sobolev he k g := fun θ hθ hθc => by
  have hd : ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i θ) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hθ
  have h1 := (h θ hθ hθc).of_isWeakFrameDeriv
    (hg.smul_left hθ hd.continuous h.locallyIntegrable)
  have h2 := (h.of_succ _ hd (hasCompactSupport_frameDeriv e i hθc)).const_smul (-1)
  simpa using h1.add h2

omit [T2Space M] [SigmaCompactSpace M] in
/-- A function with weak derivatives locally of class `L²_k` which is locally square integrable
is locally of class `L²_{k+1}`. -/
theorem succ_of_isWeakFrameDeriv [T2Space M] {g : ι → M → V} (hf : MemLocFrameL2Sobolev he 0 f)
    (hfi : LocallyIntegrable f (frameVolume e)) (hfg : ∀ i, IsWeakFrameDeriv he i f (g i))
    (hg : ∀ i, MemLocFrameL2Sobolev he k (g i)) : MemLocFrameL2Sobolev he (k + 1) f := by
  induction k with
  | zero =>
    intro θ hθ hθc
    refine ⟨hf θ hθ hθc, fun i x => θ x • g i x + frameDeriv e i θ x • f x, fun i => ?_⟩
    have hd : ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i θ) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hθ
    exact ⟨(hfg i).smul_left hθ hd.continuous hfi,
      (hg i θ hθ hθc).add (hf _ hd (hasCompactSupport_frameDeriv e i hθc))⟩
  | succ k ih =>
    intro θ hθ hθc
    refine ⟨hf θ hθ hθc, fun i x => θ x • g i x + frameDeriv e i θ x • f x, fun i => ?_⟩
    have hd : ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i θ) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hθ
    exact ⟨(hfg i).smul_left hθ hd.continuous hfi,
      (hg i θ hθ hθc).add
        (ih (fun i => (hg i).of_succ) _ hd (hasCompactSupport_frameDeriv e i hθc))⟩

/-- Smooth fields of linear maps preserve the classes. -/
theorem clm_field {A : M → V →L[ℝ] W} (hA : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ A)
    (h : MemLocFrameL2Sobolev he k f) : MemLocFrameL2Sobolev he k fun x => A x (f x) :=
  fun θ hθ hθc => by
    obtain ⟨θ', hθ', hθ'c, h1⟩ := exists_testCutoff e hθc.isCompact
    refine ((h θ' hθ' hθ'c).clm_field_of_hasCompactSupport (A := fun x => θ x • A x)
      (hθ.smul hA) hθc.smul_right).congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport θ
    · simp [(h1 x hx).1]
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **The local Sobolev multiplication.**  In dimension three a smooth field of bilinear maps
sends two functions locally of class `L²_{k+1}` to one locally of class `L²_k`. -/
theorem bilin_field (hE : finrank ℝ E = 3) {B : M → V →L[ℝ] V' →L[ℝ] W}
    (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] V' →L[ℝ] W) ∞ B) (h : MemLocFrameL2Sobolev he (k + 1) f)
    {f' : M → V'} (h' : MemLocFrameL2Sobolev he (k + 1) f') :
    MemLocFrameL2Sobolev he k fun x => B x (f x) (f' x) := fun θ hθ hθc => by
  obtain ⟨θ', hθ', hθ'c, h1⟩ := exists_testCutoff e hθc.isCompact
  refine ((h.clm_field hB θ hθ hθc).bilin_of_compact hE (ContinuousLinearMap.id ℝ (V' →L[ℝ] W))
    (hθc.isCompact.union hθ'c.isCompact) (fun x hx => ?_) (h' θ' hθ' hθ'c)
    fun x hx => ?_).congr_ae (ae_of_all _ fun x => ?_)
  · simp [image_eq_zero_of_notMem_tsupport fun hx' => hx (Or.inl hx')]
  · simp [image_eq_zero_of_notMem_tsupport fun hx' => hx (Or.inr hx')]
  · by_cases hx : x ∈ tsupport θ
    · simp [(h1 x hx).1]
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **The local rule of Leibniz** for a smooth field of bilinear maps on two functions locally of
class `L²_1`. -/
theorem isWeakFrameDeriv_bilin_field {B : M → V →L[ℝ] V' →L[ℝ] W}
    (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] V' →L[ℝ] W) ∞ B) (h : MemLocFrameL2Sobolev he 1 f)
    {g : ι → M → V} (hg : ∀ i, IsWeakFrameDeriv he i f (g i)) {f' g' : M → V'}
    (h' : MemLocFrameL2Sobolev he 1 f') (hg' : IsWeakFrameDeriv he i f' g') :
    IsWeakFrameDeriv he i (fun x => B x (f x) (f' x))
      fun x => B x (g i x) (f' x) + B x (f x) (g' x) + frameDeriv e i B x (f x) (f' x) := by
  refine isWeakFrameDeriv_of_forall_eqOn fun K hK => ?_
  obtain ⟨θ, hθ, hθc, h1⟩ := exists_testCutoff e hK
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  set A : M → V →L[ℝ] V' →L[ℝ] W := fun x => θ x • B x
  have hA : ContMDiff I 𝓘(ℝ, V →L[ℝ] V' →L[ℝ] W) ∞ A := hθ.smul hB
  have hAc : HasCompactSupport A := HasCompactSupport.intro hθc.isCompact fun x hx => by
    simp [A, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨θ', hθ', hθ'c, h2⟩ := exists_testCutoff e hθc.isCompact
  have hd' : ∀ j, Continuous (frameDeriv e j θ') := fun j =>
    (contMDiff_frameDeriv (hei j) hθ').continuous
  have hu := fun j => ((hg j).smul_left hθ' (hd' j) h.locallyIntegrable)
  have hfm : MemFrameL2Sobolev he 1 fun x => θ' x • f x := h θ' hθ' hθ'c
  have hgm : ∀ j, MemLp (fun x => θ' x • g j x + frameDeriv e j θ' x • f x) 2 (frameVolume e) :=
    fun j => (hfm.of_isWeakFrameDeriv (hu j)).memLp
  have hw := hg'.smul_left hθ' (hd' i) h'.locallyIntegrable
  have hf'm : MemFrameL2Sobolev he 1 fun x => θ' x • f' x := h' θ' hθ' hθ'c
  have hw2 : MemLp (fun x => θ' x • g' x + frameDeriv e i θ' x • f' x) 2 (frameVolume e) :=
    (hf'm.of_isWeakFrameDeriv hw).memLp
  set dA : ι → M → V' →L[ℝ] W := fun j x => A x (θ' x • g j x + frameDeriv e j θ' x • f x) +
    frameDeriv e j A x (θ' x • f x)
  have hAf : MemLp (fun x => A x (θ' x • f x)) 2 (frameVolume e) :=
    memLp_clm_field_of_hasCompactSupport hA.continuous hAc hfm.memLp
  have hdAm : ∀ j, MemLp (dA j) 2 (frameVolume e) := fun j =>
    (memLp_clm_field_of_hasCompactSupport hA.continuous hAc (hgm j)).add
      (memLp_clm_field_of_hasCompactSupport (contMDiff_frameDeriv (hei j) hA).continuous
        (hasCompactSupport_frameDeriv e j hAc) hfm.memLp)
  have hdAw : ∀ j, IsWeakFrameDeriv he j (fun x => A x (θ' x • f x)) (dA j) := fun j =>
    (hu j).clm_field hA (hfm.memLp.locallyIntegrable one_le_two)
  have hA0 : ∀ x ∉ tsupport θ, A x = 0 := fun x hx => by
    simp [A, image_eq_zero_of_notMem_tsupport hx]
  have hdA0 : ∀ j, ∀ x ∉ tsupport θ, dA j x = 0 := fun j x hx => by
    have hts : x ∉ tsupport A := fun hx' => hx (tsupport_smul_subset_left θ B hx')
    simp [dA, hA0 x hx, frameDeriv_eq_zero_of_notMem_tsupport e j hts]
  have hp := SobolevEmbedding.isWeakFrameDeriv_bilin_of_compact he
    (ContinuousLinearMap.id ℝ (V' →L[ℝ] W)) hθc.isCompact hAf hdAm hdAw
    (fun x hx => by simp [hA0 x hx]) hdA0 hf'm.memLp hw2 hw
  refine ⟨_, _, hp, fun x hx => ?_, fun x hx => ?_⟩
  all_goals
    have hts : x ∈ tsupport θ := subset_tsupport θ (by simp [(h1 x hx).1])
  · simp [A, (h1 x hx).1, (h2 x hts).1]
  · have hdA : frameDeriv e i A x = frameDeriv e i B x := by
      rw [show frameDeriv e i A x =
          θ x • frameDeriv e i B x + frameDeriv e i θ x • B x from
        frameDeriv_fun_smul e i (hθ.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))]
      simp [(h1 x hx).1, (h1 x hx).2 i]
    simp [A, dA, hdA, (h1 x hx).1, (h2 x hts).1, (h2 x hts).2 i]
    abel

end MemLocFrameL2Sobolev

variable [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- A function of class `L²_k` is locally so. -/
theorem MemFrameL2Sobolev.memLocFrameL2Sobolev (h : MemFrameL2Sobolev he k f) :
    MemLocFrameL2Sobolev he k f := fun θ hθ hθc =>
  h.clm_field_of_hasCompactSupport (A := fun x => θ x • ContinuousLinearMap.id ℝ V)
    (hθ.smul contMDiff_const) hθc.smul_right

/-- Smooth functions are locally of every class. -/
theorem memLocFrameL2Sobolev_of_contMDiff (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) : MemLocFrameL2Sobolev he k f := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h0 : ∀ {g : M → V}, ContMDiff I 𝓘(ℝ, V) ∞ g → MemLocFrameL2Sobolev he 0 g :=
    fun {g} hg θ hθ hθc =>
      (hθ.continuous.smul hg.continuous).memLp_of_hasCompactSupport hθc.smul_right
  induction k generalizing f with
  | zero => exact h0 hf
  | succ k ih =>
    exact MemLocFrameL2Sobolev.succ_of_isWeakFrameDeriv (h0 hf) hf.continuous.locallyIntegrable
      (fun i => isWeakFrameDeriv_frameDeriv he i (hf.of_le (by simp)))
      fun i => ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf)

/-- **Smoothness.**  A function locally of every class is almost everywhere equal to a smooth
one. -/
theorem exists_contMDiff_ae_eq_of_forall_memLocFrameL2Sobolev
    (he : IsLocalFrameOn I E ∞ e univ) (hf : ∀ k, MemLocFrameL2Sobolev he k f) :
    ∃ f₀ : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f₀ ∧ f =ᵐ[frameVolume e] f₀ :=
  SobolevEmbedding.exists_contMDiff_ae_eq_of_forall_smul_memFrameL2Sobolev he
    fun θ hθ hθc k => hf k θ hθ hθc

end Manifold

end
