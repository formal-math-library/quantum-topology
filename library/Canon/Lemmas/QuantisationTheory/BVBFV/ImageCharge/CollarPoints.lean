/-
Points of a glued manifold near the seam in coordinates of the pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.PieceCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SideLeg

/-!
# Points near the seam in coordinates

The retraction and the height of a collar give, on each side, coordinates of the points of the
piece on that side, whose vectors undo the differential of the map to the glued manifold; so do
charts of a piece at points off the seam.

## Main results

* `QuantisationTheory.BVBFV.mfderiv_collarPointMap_sideCoordinates`: the differential.
* `QuantisationTheory.BVBFV.IsSideLeg.exists_piecePoint`, `exists_chartPoint`: the coordinates.
* `QuantisationTheory.BVBFV.exists_bumpNhd`: where a cut-off at the seam is one.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The differential of a pair of maps into normed spaces. -/
theorem mfderiv_prodMk_space_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : M → F} {g : M → F'} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (hg : MDifferentiableAt I 𝓘(ℝ, F') g x)
    (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, F × F') (fun z => (f z, g z)) x v =
      (mfderiv I 𝓘(ℝ, F) f x v, mfderiv I 𝓘(ℝ, F') g x v) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
    (hf.hasMFDerivAt.prodMk hg.hasMFDerivAt).mfderiv]
  rfl

variable {n : ℕ} {P Q : PolarisedManifold n} {S : Type} [TopologicalSpace S]
  [ChartedSpace (SeamVector n) S] {seam : S → P.M} {V : Set P.M}
  {B : S × ℝ → P.M} {p : P.M → S} {t : P.M → ℝ} {δ : ℝ}

/-- The foot of a seam point. -/
theorem _root_.QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.retraction_seam
    (hC : IsSeamCollar (k := n) seam V B p t δ) (s : S) : p (seam s) = s := by
  have h := (hC.param_mem (s, 0) ⟨mem_univ _, neg_neg_of_pos hC.pos, hC.pos⟩).2.1
  rwa [hC.param_zero] at h

/-- In the collar the seam is where the height is zero. -/
theorem _root_.QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.height_eq_zero_iff
    (hC : IsSeamCollar (k := n) seam V B p t δ) {x : P.M} (hx : x ∈ V) :
    t x = 0 ↔ x ∈ range seam := by
  refine ⟨fun h => ⟨p x, ?_⟩, ?_⟩
  · rw [← hC.param_zero, ← h]
    exact (hC.param_inverse x hx).2
  · rintro ⟨s, rfl⟩
    have h := (hC.param_mem (s, 0) ⟨mem_univ _, neg_neg_of_pos hC.pos, hC.pos⟩).2.2
    rwa [hC.param_zero] at h

variable [IsManifold (𝓡 n) ∞ S] (hC : IsSeamCollar (k := n) seam V B p t δ) {s₀ : S}
include hC

/-- The differential of the coordinates of the seam after the retraction. -/
theorem mfderiv_extChartAt_retraction {y : P.M} (hy : y ∈ V)
    (hs : p y ∈ (extChartAt (𝓡 n) s₀).source) (v : PointVector n) :
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s₀ (p y)) y v =
      mfderiv (𝓡 n) 𝓘(ℝ, SeamVector n) (extChartAt (𝓡 n) s₀) (p y)
        (mfderiv (𝓡∂ (n + 1)) (𝓡 n) p y v) := by
  rw [show (fun y => extChartAt (𝓡 n) s₀ (p y)) = extChartAt (𝓡 n) s₀ ∘ p from rfl,
    mfderiv_comp y (mdifferentiableAt_extChartAt (by simpa using hs))
      ((hC.contMDiffOn_retraction.contMDiffAt (hC.isOpen.mem_nhds hy)).mdifferentiableAt
        (by simp))]
  rfl

/-- **The differential of the coordinates on a side.** -/
theorem mfderiv_collarPointMap_sideCoordinates (c : ℝ) {y : P.M} (hy : y ∈ V)
    (hs : p y ∈ (extChartAt (𝓡 n) s₀).source) (v : PointVector n) :
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) (collarPointMap ∘ sideCoordinates s₀ p t c) y v =
      polarPoint (c * mvfderiv (𝓡∂ (n + 1)) t y v)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s₀ (p y)) y v) := by
  have he : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n)
      (fun y => extChartAt (𝓡 n) s₀ (p y)) y :=
    (mdifferentiableAt_extChartAt (by simpa using hs)).comp y
      ((hC.contMDiffOn_retraction.contMDiffAt (hC.isOpen.mem_nhds hy)).mdifferentiableAt (by simp))
  let L : ℝ →L[ℝ] (Unit → ℝ) := ContinuousLinearMap.pi fun _ => c • ContinuousLinearMap.id ℝ ℝ
  have ht : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) t y :=
    (hC.contMDiff_height y).mdifferentiableAt (by simp)
  have hσ : sideCoordinates s₀ p t c = fun z => (extChartAt (𝓡 n) s₀ (p z), L (t z)) :=
    funext fun z => Prod.ext rfl (funext fun _ => by simp [sideCoordinates, L])
  rw [mfderiv_comp y (collarPointMap (n := n)).differentiableAt.mdifferentiableAt
      ((contMDiffAt_sideCoordinates hC c hy hs).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, hσ]
  refine (congrArg collarPointMap (mfderiv_prodMk_space_apply he
    (L.differentiableAt.mdifferentiableAt.comp y ht) v)).trans ?_
  refine (collarPointMap_apply _).trans (congrArg₂ polarPoint ?_ rfl)
  have hd : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Unit → ℝ) (L ∘ t) y =
      L.comp (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) t y) := by
    rw [mfderiv_comp y L.differentiableAt.mdifferentiableAt ht, mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    rfl
  exact congrFun (DFunLike.congr_fun hd v) ()

omit hC in
/-- Cut-offs at the seam are one on an open set of coordinates. -/
theorem exists_bumpNhd {κ : PointVector n → ℝ} {U : Set (SeamVector n)} {δ₁ : ℝ} (hU : IsOpen U)
    {T : Set (PointVector n)} (hκ1 : ∀ a ∈ U, κ (seamInclusion a) = 1) (hκT : tsupport κ ⊆ T)
    (hnear : ∀ a ∈ U, ∀ r : ℝ, 0 < r → r < δ₁ → κ (polarPoint r a) = 1) :
    IsOpen {u : PointVector n | horizontal u ∈ U ∧ |u 0| < δ₁} ∧
      ∀ u ∈ {u : PointVector n | horizontal u ∈ U ∧ |u 0| < δ₁}, 0 ≤ u 0 →
        u ∈ T ∧ κ u = 1 := by
  refine ⟨(hU.preimage horizontal.continuous).inter
    (isOpen_lt (f := fun u : PointVector n => |u 0|) (by fun_prop) continuous_const),
    fun u hu h0 => ?_⟩
  have hpol : polarPoint (u 0) (horizontal u) = u :=
    PiLp.ext fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [polarPoint]
  have h1 : κ u = 1 := by
    rcases h0.lt_or_eq with h | h
    · exact hpol ▸ hnear _ hu.1 _ h (abs_lt.1 hu.2).2
    · rw [← hpol, ← h, show polarPoint (0 : ℝ) (horizontal u) = seamInclusion (horizontal u) by
        simp [polarPoint]]
      exact hκ1 _ hu.1
  exact ⟨hκT (subset_tsupport _ (by rw [mem_support, h1]; norm_num)), h1⟩

variable {f : Q.M → P.M} {c : ℝ} {j : S → Q.M} {η : Q.PairForm n}
  {Φ : PointVector n → PointVector n} {O : Set (PointVector n)} {W : Set (SeamVector n)}
  {T : Set (PointVector n)}
  {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}

/-- **A point near the seam on the side of a piece**, in the coordinates of the piece. -/
theorem IsSideLeg.exists_piecePoint (hL : IsSideLeg f B s₀ c j η Φ O W T A)
    (hc : c = 1 ∨ c = -1) (hj : range j ⊆ range Q.incl) (hjc : IsClosed (range j))
    (hinj : InjOn f (range j)ᶜ) {x : P.M} (hx : x ∈ V)
    (hs : p x ∈ (extChartAt (𝓡 n) s₀).source) (ht : 0 < c * t x)
    (hxT : collarPointMap (sideCoordinates s₀ p t c x) ∈ T) :
    ∃ x' : Q.M, x' ∉ range j ∧ f x' = x ∧
      (extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ (collarPointMap (sideCoordinates s₀ p t c x))) =
        x' ∧
      ∀ v, collarTangent (j s₀) Φ (collarPointMap (sideCoordinates s₀ p t c x))
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) (collarPointMap ∘ sideCoordinates s₀ p t c) x
          (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x' v)) = v := by
  set φ := collarPointMap ∘ sideCoordinates s₀ p t c
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hpt : ∀ z ∈ V, p z ∈ (extChartAt (𝓡 n) s₀).source → 0 < c * t z → φ z ∈ T →
      (extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ (φ z)) ∉ range j ∧
        f ((extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ (φ z))) = z := by
    intro z hz hzs hzt hzT
    have h0 : (0 : ℝ) < φ z 0 := by simpa [φ, sideCoordinates] using hzt
    refine ⟨(hL.notMem_range hj _ hzT h0).2, ?_⟩
    rw [(hL.mem _ (hL.subset hzT) h0.le).2.2.2.2.1,
      show horizontal (φ z) = extChartAt (𝓡 n) s₀ (p z) by simp [φ, sideCoordinates],
      (extChartAt (𝓡 n) s₀).left_inv hzs,
      show c * φ z 0 = t z by simp [φ, sideCoordinates, ← mul_assoc, hcc]]
    exact (hC.param_inverse z hz).2
  obtain ⟨hx', hfx⟩ := hpt x hx hs ht hxT
  refine ⟨_, hx', hfx, rfl, fun v => ?_⟩
  let x' := (extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ (φ x))
  replace hfx : f x' = x := hfx
  have h0 : (0 : ℝ) < φ x 0 := by simpa [φ, sideCoordinates] using ht
  have hsrc : x' ∈ (extChartAt (𝓡∂ (n + 1)) (j s₀)).source :=
    (extChartAt (𝓡∂ (n + 1)) (j s₀)).map_target (hL.mem _ (hL.subset hxT) h0.le).1
  have hφd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) φ (f x') := by
    rw [hfx]
    exact (collarPointMap (n := n)).differentiableAt.mdifferentiableAt.comp x
      ((contMDiffAt_sideCoordinates hC c hx hs).mdifferentiableAt (by simp))
  have hfd : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x' :=
    hL.contMDiff.mdifferentiableAt (by simp)
  have hev : extChartAt (𝓡∂ (n + 1)) (j s₀) =ᶠ[𝓝 x'] Φ ∘ (φ ∘ f) := by
    have hf := hL.contMDiff.continuous
    have hpc : ContinuousAt p (f x') := hfx ▸
      (hC.contMDiffOn_retraction.contMDiffAt (hC.isOpen.mem_nhds hx)).continuousAt
    filter_upwards [(hf.continuousAt (x := x')).preimage_mem_nhds
        (hfx.symm ▸ hC.isOpen.mem_nhds hx),
      (hpc.comp hf.continuousAt).preimage_mem_nhds
        ((isOpen_extChartAt_source s₀).mem_nhds (show p (f x') ∈ _ from hfx.symm ▸ hs)),
      ((hC.contMDiff_height.continuous.comp hf).continuousAt.const_smul c).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (show (0 : ℝ) < c • t (f x') by rw [hfx]; exact ht)),
      (hφd.continuousAt.comp hf.continuousAt).preimage_mem_nhds
        (hL.isPolarLeg.isOpen_points.mem_nhds (show φ (f x') ∈ T from hfx.symm ▸ hxT)),
      hjc.isOpen_compl.mem_nhds hx', (isOpen_extChartAt_source _).mem_nhds hsrc]
      with z h1 h2 h3 h4 h5 h6
    obtain ⟨h7, h8⟩ := hpt (f z) h1 h2 h3 h4
    have hz : (extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ (φ (f z))) = z := hinj h7 h5 h8
    have h0' : (0 : ℝ) < φ (f z) 0 := by simpa [φ, sideCoordinates] using h3
    exact (congrArg _ hz.symm).trans ((extChartAt (𝓡∂ (n + 1)) (j s₀)).right_inv
      (hL.mem _ (hL.subset h4) h0'.le).1)
  have h := collarTangent_comp_mfderiv (u := φ ∘ f) (x := x') (hφd.comp x' hfd)
    ((hL.contDiffOn.contDiffAt (hL.isOpen.mem_nhds
      (show φ (f x') ∈ O from hfx.symm ▸ hL.subset hxT))).differentiableAt (by simp))
    hsrc hev v
  rw [mfderiv_comp x' hφd hfd, comp_apply, hfx] at h
  exact h

omit hC [TopologicalSpace S] [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S] in
/-- **A point off the seam in a chart of its piece**, with the coordinates near it. -/
theorem exists_chartPoint {j : S → Q.M} (hjc : IsClosed (range j)) {y' : Q.M}
    (hy' : y' ∉ range j) (hf : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f y') :
    ∃ (N : Set P.M) (ψ : P.M → PointVector n) (T : Set (PointVector n)), IsOpen N ∧ f y' ∈ N ∧
      ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) ∞ ψ N ∧ IsOpen T ∧
      extChartAt (𝓡∂ (n + 1)) y' y' ∈ T ∧ ψ (f y') = extChartAt (𝓡∂ (n + 1)) y' y' ∧
      (∀ w ∈ T, 0 ≤ w 0 → w ∈ (extChartAt (𝓡∂ (n + 1)) y').target ∧
        (extChartAt (𝓡∂ (n + 1)) y').symm w ∉ range j ∧
        f ((extChartAt (𝓡∂ (n + 1)) y').symm w) ∈ N ∧
        ψ (f ((extChartAt (𝓡∂ (n + 1)) y').symm w)) = w) ∧
      ∀ z ∈ N, ψ z ∈ T ∧ 0 ≤ ψ z 0 ∧ f ((extChartAt (𝓡∂ (n + 1)) y').symm (ψ z)) = z ∧
        ∀ v, collarTangent y' id (ψ z) (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) ψ z
          (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) y').symm (ψ z)) v)) =
          v := by
  obtain ⟨e, he, hfe⟩ := hf
  set χ := extChartAt (𝓡∂ (n + 1)) y'
  set D : Set Q.M := e.source ∩ χ.source ∩ (range j)ᶜ
  have hD : IsOpen D := (e.open_source.inter (isOpen_extChartAt_source y')).inter hjc.isOpen_compl
  have hDy : y' ∈ D := ⟨⟨he, mem_extChartAt_source y'⟩, hy'⟩
  obtain ⟨T₀, hT₀, htgt⟩ := exists_open_inter_target (Q := Q) y'
  obtain ⟨T₁, hT₁, hT₁e⟩ :=
    continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) y') _ hD
  set N : Set P.M := e '' D
  have hN : IsOpen N := e.toOpenPartialHomeomorph.isOpen_image_of_subset_source hD
    fun z hz => hz.1.1
  set ψ : P.M → PointVector n := fun z => χ (e.symm z)
  have hψ : ∀ z ∈ D, ψ (e z) = χ z ∧ f z = e z := fun z hz =>
    ⟨congrArg χ (e.left_inv hz.1.1), hfe hz.1.1⟩
  have hmemT : ∀ w, w ∈ T₀ ∩ T₁ → 0 ≤ w 0 → w ∈ χ.target ∧ χ.symm w ∈ D := fun w hw h0 => by
    have ht : w ∈ χ.target := (htgt w).2 ⟨hw.1, h0⟩
    exact ⟨ht, ((Set.ext_iff.1 hT₁e w).2 ⟨hw.2, ht⟩).1⟩
  have hinT : ∀ z ∈ D, χ z ∈ T₀ ∩ T₁ ∧ 0 ≤ χ z 0 := fun z hz => by
    have ht : χ z ∈ χ.target := χ.map_source hz.1.2
    refine ⟨⟨((htgt _).1 ht).1, ((Set.ext_iff.1 hT₁e (χ z)).1 ⟨?_, ht⟩).1⟩, ((htgt _).1 ht).2⟩
    show χ.symm (χ z) ∈ D
    rwa [χ.left_inv hz.1.2]
  refine ⟨N, ψ, T₀ ∩ T₁, hN, ⟨y', hDy, (hψ y' hDy).2.symm⟩, ?_, hT₀.inter hT₁, (hinT y' hDy).1,
    by rw [(hψ y' hDy).2]; exact (hψ y' hDy).1, fun w hw h0 => ?_, ?_⟩
  · exact (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := y')).comp
      ((e.symm).contMDiffOn.mono (image_subset_iff.2 fun z hz => e.map_source hz.1.1))
      (fun z hz => by
        obtain ⟨r, hr, rfl⟩ := hz
        show e.symm (e r) ∈ (chartAt _ y').source
        rw [show e.symm (e r) = r from e.left_inv hr.1.1, ← extChartAt_source (𝓡∂ (n + 1))]
        exact hr.1.2)
  · obtain ⟨ht, hd⟩ := hmemT w hw h0
    refine ⟨ht, hd.2, ⟨_, hd, (hψ _ hd).2.symm⟩, ?_⟩
    rw [(hψ _ hd).2, (hψ _ hd).1, χ.right_inv ht]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzT, hz0⟩ := hinT z hz
    have hsymm : χ.symm (ψ (e z)) = z := by rw [(hψ z hz).1, χ.left_inv hz.1.2]
    refine ⟨(hψ z hz).1 ▸ hzT, (hψ z hz).1 ▸ hz0, by rw [hsymm]; exact (hψ z hz).2, fun v => ?_⟩
    rw [hsymm]
    have hev : χ =ᶠ[𝓝 z] id ∘ (ψ ∘ f) := eventually_of_mem (hD.mem_nhds hz) fun r hr => by
      simp only [comp_apply, id_eq, (hψ r hr).2, (hψ r hr).1]
    have hψd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) ψ (f z) := by
      rw [(hψ z hz).2]
      exact (mdifferentiableAt_extChartAt (by
        rw [show e.symm (e z) = z from e.left_inv hz.1.1, ← extChartAt_source (𝓡∂ (n + 1))]
        exact hz.1.2)).comp _
        ((e.symm.contMDiffOn.contMDiffAt
          (e.open_target.mem_nhds (e.map_source hz.1.1))).mdifferentiableAt (by simp))
    have hfd : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f z :=
      (((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz.1.1))).congr_of_eventuallyEq
        (eventually_of_mem (e.open_source.mem_nhds hz.1.1) hfe)).mdifferentiableAt (by simp)
    have h := collarTangent_comp_mfderiv (u := ψ ∘ f) (hψd.comp z hfd) differentiableAt_id
      hz.1.2 hev v
    rw [mfderiv_comp z hψd hfd, comp_apply, (hψ z hz).2] at h
    exact h

end QuantisationTheory.BVBFV

end
