import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.TQFT.Bordism
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The interior of a bordism and the index of its critical points

The interior of a bordism is a manifold without boundary, with charts in Euclidean space, on
which flows and gradient-like fields live. Critical points of an adapted function are interior
points and stay critical there, and the index read from the Hessian in a chart of the bordism is
that of any Morse chart of the interior.

## Main definitions

* `Canon.Bordism.Interior`, `Canon.Bordism.interiorIncl`, `Canon.Bordism.interiorOrientation`.

## Main results

* `Canon.chartHessian_comp_isLocalDiffeomorphAt`, `Canon.hessianIndex_comp_isLocalDiffeomorphAt`:
  the Hessian and the index are preserved by local diffeomorphisms;
* `Canon.IsMorseChart.hessianIndex_eq`: it is the index of a Morse chart;
* `Canon.Bordism.hessianIndex_interiorIncl`: the index in the bordism from a Morse chart inside.
-/

noncomputable section

open Module Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

section Index

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {φ : M → N} {g : N → ℝ} {x : M}

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A critical point pulls back along a local diffeomorphism, and conversely. -/
theorem isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    (hg : MDifferentiableAt J 𝓘(ℝ, ℝ) g (φ x)) :
    IsCriticalPoint I (g ∘ φ) x ↔ IsCriticalPoint J g (φ x) := by
  have hφd := hφ.mdifferentiableAt (by simp)
  let e := hφ.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v, e v = mfderiv I J φ x v := fun v =>
    DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hφ (by simp)) v
  refine ⟨fun h => ⟨hg, ?_⟩, fun h => ⟨hg.comp x hφd, ?_⟩⟩
  · have h0 := h.2
    rw [mfderiv_comp x hg hφd] at h0
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [he]
    exact DFunLike.congr_fun h0 v
  · rw [mfderiv_comp x hg hφd, h.2]
    exact ContinuousLinearMap.zero_comp _

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The Hessian at an interior critical point is pulled back by local diffeomorphisms. -/
theorem chartHessian_comp_isLocalDiffeomorphAt (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    (hint : J.IsInteriorPoint (φ x)) (hg : ContMDiffAt J 𝓘(ℝ, ℝ) 2 g (φ x))
    (hc : IsCriticalPoint J g (φ x)) (u v : E) :
    chartHessian I (g ∘ φ) x u v =
      chartHessian J g (φ x) (differential I J φ x u) (differential I J φ x v) := by
  have hx : I.IsInteriorPoint x := (hφ.isInteriorPoint_iff (by simp)).2 hint
  have hφd : MDifferentiableAt I J φ x := hφ.mdifferentiableAt (by simp)
  have hφ2 : ContMDiffAt I J 2 φ x := hφ.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  set ψ := extChartAt J (φ x) ∘ φ ∘ (extChartAt I x).symm with hψ
  have hψd : ContDiffAt ℝ 2 ψ (extChartAt I x x) :=
    (contMDiffAt_iff.1 hφ2).2.contDiffAt (range_mem_nhds_isInteriorPoint hx)
  have hψx : ψ (extChartAt I x x) = extChartAt J (φ x) (φ x) := by simp [hψ]
  have hψ' : fderiv ℝ ψ (extChartAt I x x) = mfderiv I J φ x := by
    rw [hφd.mfderiv]
    exact (fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx)).symm
  have hev : (g ∘ φ) ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)]
      (g ∘ (extChartAt J (φ x)).symm) ∘ ψ := by
    have hcont : ContinuousAt (φ ∘ (extChartAt I x).symm) (extChartAt I x x) :=
      ContinuousAt.comp (by rw [extChartAt_to_inv]; exact hφ.contMDiffAt.continuousAt)
        (continuousAt_extChartAt_symm x)
    have hs : (extChartAt J (φ x)).source ∈ 𝓝 ((φ ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
      rw [comp_apply, extChartAt_to_inv]
      exact extChartAt_source_mem_nhds (φ x)
    filter_upwards [hcont.preimage_mem_nhds hs] with y hy
    exact congrArg g ((extChartAt J (φ x)).left_inv hy).symm
  have hG := contDiffAt_comp_extChartAt_symm hint hg
  have h0 : fderiv ℝ (g ∘ (extChartAt J (φ x)).symm) (ψ (extChartAt I x x)) = 0 := by
    rw [hψx]
    exact (isCriticalPoint_iff_fderiv_eq_zero hint (hg.mdifferentiableAt (by simp))).1 hc
  rw [chartHessian, chartHessian, hev.fderiv.fderiv_eq,
    fderiv_fderiv_comp_apply (hψx ▸ hG) hψd h0 u v, hψx, hψ']
  rfl

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The index of an interior critical point is preserved by local diffeomorphisms. -/
theorem hessianIndex_comp_isLocalDiffeomorphAt (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    (hint : J.IsInteriorPoint (φ x)) (hg : ContMDiffAt J 𝓘(ℝ, ℝ) 2 g (φ x))
    (hc : IsCriticalPoint J g (φ x)) :
    hessianIndex I (g ∘ φ) x = hessianIndex J g (φ x) := by
  let e := hφ.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v, e v = mfderiv I J φ x v := fun v =>
    DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hφ (by simp)) v
  refine QuadraticMap.Equivalent.sigNeg_eq ⟨⟨e.toLinearEquiv, fun u => ?_⟩⟩
  show chartHessian J g (φ x) (e u) (e u) = chartHessian I (g ∘ φ) x u u
  rw [chartHessian_comp_isLocalDiffeomorphAt hφ hint hg hc]
  exact congrArg₂ (fun a b : E' => chartHessian J g (φ x) a b) (he u) (he u)

variable {n : ℕ}

/-- The index of the diagonal form is the number of its negative signs. -/
theorem hessianIndex_morseForm {i : ℕ} (hi : i ≤ n) (c : ℝ) :
    hessianIndex (𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) => c + morseForm i v) 0 = i := by
  have hH : ∀ u, chartHessian (𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) => c + morseForm i v) 0 u u =
      ∑ l, 2 * morseSign i l * (u l * u l) := fun u => by
    have hu : u = ∑ l, u l • EuclideanSpace.single l (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u).symm
    simp only [chartHessian, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      OpenPartialHomeomorph.refl_partialEquiv]
    conv_lhs => arg 2; rw [hu]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    erw [fderiv_fderiv_morseForm i c 0 u l]
    ring
  rw [hessianIndex, QuadraticForm.sigNeg_of_equiv_weightedSumSquares
    (w := fun l : Fin n => 2 * morseSign i (l : Fin n))
    ⟨⟨(EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv, fun u => ?_⟩⟩]
  · have : {l : Fin n | 2 * morseSign i l < 0} = {l : Fin n | (l : ℕ) < i} := by
      ext l
      simp only [morseSign, mem_ofPred_eq]
      split_ifs with h <;> simp [h]
    rw [this, show {l : Fin n | (l : ℕ) < i} = range (Fin.castLE hi) from Set.ext fun l =>
        ⟨fun h => ⟨⟨l, h⟩, rfl⟩, by rintro ⟨m, rfl⟩; exact m.2⟩,
      Set.ncard_range_of_injective (Fin.castLE_injective hi), Nat.card_fin]
  · simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    exact (hH u).symm

/-- The index read from the Hessian at the centre of a Morse chart is the index of the chart. -/
theorem IsMorseChart.hessianIndex_eq {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] {f : X → ℝ} {p : X}
    {i : ℕ} {χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))}
    (h : IsMorseChart f p i χ) (hi : i ≤ n) (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f p) :
    hessianIndex (𝓡 n) f p = i := by
  obtain ⟨hχ, hp, h0, -⟩ := id h
  have hd : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ χ.symm 0 :=
    ⟨⟨χ.symm.toPartialEquiv, χ.open_target, χ.open_source, contMDiffOn_symm_of_mem_maximalAtlas hχ,
      contMDiffOn_of_mem_maximalAtlas hχ⟩, h0 ▸ χ.map_source hp, fun _ _ => rfl⟩
  have hsp : χ.symm 0 = p := h0 ▸ χ.left_inv hp
  have hc := (h.isNondegenerateCriticalPoint hf).2.2.1
  rw [← hsp, ← hessianIndex_comp_isLocalDiffeomorphAt hd BoundarylessManifold.isInteriorPoint
    (hsp.symm ▸ hf) (hsp.symm ▸ hc)]
  have hev : f ∘ χ.symm =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun v => f p + morseForm i v := by
    simpa using h.eventuallyEq
  rw [hessianIndex, show chartHessian (𝓡 n) (f ∘ χ.symm) 0 =
    chartHessian (𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) => f p + morseForm i v) 0 from ?_]
  · exact hessianIndex_morseForm hi (f p)
  · simp only [chartHessian, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq]
    exact hev.fderiv.fderiv_eq

end Index

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The interior as an open subset. -/
def interiorOpens : TopologicalSpace.Opens W.carrier :=
  ⟨(collarModel d).interior W.carrier, (collarModel d).isOpen_interior (n := ∞) (by simp)⟩

/-- The interior of a bordism. -/
def Interior : Type := W.interiorOpens

instance : TopologicalSpace W.Interior := inferInstanceAs (TopologicalSpace W.interiorOpens)

instance : T2Space W.Interior := inferInstanceAs (T2Space W.interiorOpens)

/-- The inclusion of the interior. -/
def interiorIncl : W.Interior → W.carrier := fun x => x.1

/-- The interior is open in the bordism. -/
theorem isOpenEmbedding_interiorIncl : IsOpenEmbedding W.interiorIncl :=
  W.interiorOpens.2.isOpenEmbedding_subtypeVal

/-- The image of the inclusion is the interior. -/
theorem range_interiorIncl : range W.interiorIncl = (collarModel d).interior W.carrier :=
  Subtype.range_coe

/-- The linear coordinates of the model of a bordism. -/
def modelEquiv : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin (d + 1)) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

private theorem isInteriorPoint_interiorOpens (x : W.interiorOpens) :
    (collarModel d).IsInteriorPoint x :=
  (collarModel d).isInteriorPoint_iff_isInteriorPoint_val.2 x.2

instance : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) W.Interior :=
  rechartedSpace (Homeomorph.refl W.interiorOpens) W.isInteriorPoint_interiorOpens modelEquiv

instance : IsManifold (𝓡 (d + 1)) ∞ W.Interior :=
  isManifold_rechartedSpace (Homeomorph.refl W.interiorOpens) W.isInteriorPoint_interiorOpens
    modelEquiv

instance : SecondCountableTopology W.Interior :=
  have : SecondCountableTopology (EuclideanHalfSpace 1) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have : SecondCountableTopology (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (SecondCountableTopology (EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 1))
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W.carrier
  W.isOpenEmbedding_interiorIncl.toIsEmbedding.secondCountableTopology

/-- The inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorph_interiorIncl :
    IsLocalDiffeomorph (𝓡 (d + 1)) (collarModel d) ∞ W.interiorIncl := fun x => by
  obtain ⟨hf, hg⟩ := contMDiff_rechartedSpace (Homeomorph.refl W.interiorOpens)
    W.isInteriorPoint_interiorOpens (modelEquiv (d := d))
  let D : Diffeomorph (𝓡 (d + 1)) (collarModel d) W.Interior W.interiorOpens ∞ :=
    ⟨Equiv.refl _, hf, hg⟩
  exact (D.isLocalDiffeomorph x).comp (K := collarModel d) (P := W.carrier)
    (W.interiorOpens.isLocalDiffeomorph_val (D x))

/-- The inclusion is smooth. -/
theorem contMDiff_interiorIncl : ContMDiff (𝓡 (d + 1)) (collarModel d) ∞ W.interiorIncl :=
  W.isLocalDiffeomorph_interiorIncl.contMDiff

/-- Points of the interior are interior points. -/
theorem isInteriorPoint_interiorIncl (x : W.Interior) :
    (collarModel d).IsInteriorPoint (W.interiorIncl x) :=
  x.2

/-- The orientation of the interior. -/
def interiorOrientation : ManifoldOrientation (𝓡 (d + 1)) W.Interior :=
  W.orientation.comap W.interiorIncl (W.contMDiff_interiorIncl.of_le (by simp)) fun x =>
    ((W.isLocalDiffeomorph_interiorIncl x).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- The inclusion preserves orientation. -/
theorem isOrientationPreserving_interiorIncl :
    IsOrientationPreserving W.interiorOrientation W.orientation W.interiorIncl :=
  W.orientation.isOrientationPreserving_comap _ _ _

/-- Critical points of a smooth function correspond in the interior. -/
theorem isCriticalPoint_interiorIncl_iff {f : W.carrier → ℝ}
    (hf : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ f) (x : W.Interior) :
    IsCriticalPoint (𝓡 (d + 1)) (f ∘ W.interiorIncl) x ↔
      IsCriticalPoint (collarModel d) f (W.interiorIncl x) :=
  isCriticalPoint_comp_isLocalDiffeomorphAt_iff (W.isLocalDiffeomorph_interiorIncl x)
    (hf.mdifferentiableAt (by simp))

/-- An adapted function restricts to a Morse function on the interior. -/
theorem isMorseFunction_comp_interiorIncl {f : W.carrier → ℝ}
    (hf : IsMorseFunction (collarModel d) f) :
    IsMorseFunction (𝓡 (d + 1)) (f ∘ W.interiorIncl) :=
  ⟨hf.1.comp W.contMDiff_interiorIncl, fun x hx =>
    (hf.2 _ ((W.isCriticalPoint_interiorIncl_iff hf.1 x).1 hx)).comp_isLocalDiffeomorphAt
      (W.isLocalDiffeomorph_interiorIncl x)⟩

/-- The index of a critical point is that of a Morse chart in the interior. -/
theorem hessianIndex_interiorIncl {f : W.carrier → ℝ} (hf : IsMorseFunction (collarModel d) f)
    {x : W.Interior} {i : ℕ} (hi : i ≤ d + 1)
    {χ : OpenPartialHomeomorph W.Interior (EuclideanSpace ℝ (Fin (d + 1)))}
    (h : IsMorseChart (f ∘ W.interiorIncl) x i χ) :
    hessianIndex (collarModel d) f (W.interiorIncl x) = i := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hF := ((W.isMorseFunction_comp_interiorIncl hf).1.contMDiffAt (x := x)).of_le h2
  rw [← hessianIndex_comp_isLocalDiffeomorphAt (W.isLocalDiffeomorph_interiorIncl x)
    (W.isInteriorPoint_interiorIncl x) (hf.1.contMDiffAt.of_le h2)
    ((W.isCriticalPoint_interiorIncl_iff hf.1 x).1 (h.isNondegenerateCriticalPoint hF).2.2.1)]
  exact h.hessianIndex_eq hi hF

/-- A compact set of interior points is the image of a compact set of the interior. -/
theorem isCompact_preimage_interiorIncl {K : Set W.carrier} (hK : IsCompact K)
    (hi : K ⊆ (collarModel d).interior W.carrier) : IsCompact (W.interiorIncl ⁻¹' K) :=
  W.isOpenEmbedding_interiorIncl.toIsEmbedding.isInducing.isCompact_preimage' hK
    (W.range_interiorIncl ▸ hi)

end Bordism

namespace Bordism

variable {d : ℕ} {X : ClosedOrientedManifold d}
  {W : Bordism X (ClosedOrientedManifold.empty d)} {f : W.carrier → ℝ}

/-- Below one an adapted function of a filling has only interior points. -/
theorem isInteriorPoint_of_lt_one (hf : IsAdaptedMorseFunction (collarModel d) f ∅ W.inBoundary)
    {x : W.carrier} (hx : f x < 1) : (collarModel d).IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have hb : x ∈ (∅ : Set W.carrier) ∪ W.inBoundary := hf.boundary_eq ▸ h
  rw [empty_union, ← hf.preimage_one] at hb
  exact hx.ne hb

/-- The sublevels of an adapted function of a filling below one are compact in the interior. -/
theorem isCompact_interior_sublevel
    (hf : IsAdaptedMorseFunction (collarModel d) f ∅ W.inBoundary) {c : ℝ} (hc : c < 1) :
    IsCompact {x : W.Interior | f (W.interiorIncl x) ≤ c} :=
  W.isCompact_preimage_interiorIncl
    (isClosed_le hf.isMorse.1.continuous continuous_const).isCompact
    fun _ hx => isInteriorPoint_of_lt_one hf (lt_of_le_of_lt hx hc)

end Bordism

end Canon

end
