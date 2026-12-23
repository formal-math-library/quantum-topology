/-
Outward vectors under maps with bijective differentials, for any model with corners.
-/
import Canon.Manifold.OrientedBoundary
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Outward vectors and boundary orientations, for any model with corners

The model domain is convex with interior points, so there are outward vectors at every boundary
point, none of them is a velocity of a manifold without boundary, and a map with bijective
differential carries outward vectors to outward vectors when it carries the point to the
boundary.  So a map of boundaries covered by an orientation preserving map preserves the boundary
orientations.

## Main results

* `Manifold.exists_isOutwardPointing`
* `Manifold.IsOutwardPointing.notMem_range_mfderiv`
* `Manifold.IsOutwardPointing.map_mfderiv`
* `Manifold.Orientation.IsBoundary.preserves_of_comp_eq`
* `Manifold.Orientation.IsBoundary.of_diffeomorph`
-/

open scoped Manifold Topology
open Module Set Filter Function

noncomputable section

namespace Manifold

/-- If `f t` lies in the convex set `s` and `t⁻¹ (f t - y)` tends to `z` as `t → 0⁺`, then
`z + δ (a - y)` points into the interior at `y`, for an interior point `a` and `δ > 0`. -/
theorem exists_pos_add_smul_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {y z a : E} {f : ℝ → E}
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ s)
    (hlim : Tendsto (fun t => t⁻¹ • (f t - y)) (𝓝[>] 0) (𝓝 z))
    (ha : a ∈ interior s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ y + τ • (z + δ • (a - y)) ∈ interior s := by
  have ha' : ∀ᶠ t in 𝓝[>] (0 : ℝ), a + δ⁻¹ • (z - t⁻¹ • (f t - y)) ∈ interior s := by
    refine Tendsto.eventually_mem ?_ (isOpen_interior.mem_nhds ha)
    simpa using ((hlim.const_sub z).const_smul δ⁻¹).const_add a
  obtain ⟨t, hft, hat, ht⟩ := (hf.and (ha'.and eventually_mem_nhdsWithin)).exists
  rw [mem_Ioi] at ht
  have hpos : 0 < t⁻¹ + δ := by positivity
  refine ⟨(t⁻¹ + δ)⁻¹, by positivity, ?_⟩
  convert hs.combo_interior_self_mem_interior hat hft (a := δ * (t⁻¹ + δ)⁻¹)
    (b := t⁻¹ * (t⁻¹ + δ)⁻¹) (by positivity) (by positivity) (by field_simp; ring) using 1
  have h1 : y = ((δ * (t⁻¹ + δ)⁻¹) + (t⁻¹ * (t⁻¹ + δ)⁻¹)) • y := by
    rw [← add_mul, add_comm, mul_inv_cancel₀ hpos.ne', one_smul]
  nth_rw 1 [h1]
  match_scalars <;> field_simp <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]

/-- At a boundary point there is an outward vector. -/
theorem exists_isOutwardPointing {p : M} (hp : I.IsBoundaryPoint p) :
    ∃ v : TangentSpace I p, IsOutwardPointing I p v := by
  obtain ⟨a, ha⟩ := I.nonempty_interior
  refine ⟨(extChartAt I p p - a : E), hp, 1, one_pos, fun t h0 h1 => ?_⟩
  convert I.convex_range.add_smul_sub_mem_interior (x := extChartAt I p p) (mem_range_self _) ha
    (t := t) ⟨h0, h1.le⟩ using 1
  show extChartAt I p p - t • (extChartAt I p p - a) = _
  module

/-- The chart at an image point of the image of a line is in the model domain, and its velocity
is given by the differential. -/
theorem tendsto_slope_writtenInExtChartAt {f : M → W} {p : M} (hf : MDifferentiableAt I J f p)
    (u : E) (hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I p p + t • u ∈ range I) :
    (∀ t : ℝ, writtenInExtChartAt I J p f (extChartAt I p p + t • u) ∈ range J) ∧
      Tendsto (fun t : ℝ => t⁻¹ • (writtenInExtChartAt I J p f (extChartAt I p p + t • u) -
          extChartAt J (f p) (f p))) (𝓝[>] 0)
        (𝓝 (mfderiv I J f p u : E')) := by
  refine ⟨fun t => mem_range_self _, ?_⟩
  obtain ⟨D, hD, hd⟩ : ∃ D : E →L[ℝ] E', D u = (mfderiv I J f p u : E') ∧
      HasFDerivWithinAt (writtenInExtChartAt I J p f) D (range I) (extChartAt I p p) :=
    ⟨_, rfl, hf.hasMFDerivAt.2⟩
  have h0 : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 ((0 : ℝ) • u)) :=
    (continuous_id.smul continuous_const).tendsto 0
  rw [zero_smul] at h0
  have hc : Tendsto (fun t : ℝ => t⁻¹ • (t • u)) (𝓝[>] 0) (𝓝 u) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht => by
      simp [smul_smul, inv_mul_cancel₀ (ne_of_gt (mem_Ioi.1 ht))])
  have h := hd.lim (h0.mono_left nhdsWithin_le_nhds) hu hc
  have hy : writtenInExtChartAt I J p f (extChartAt I p p) = extChartAt J (f p) (f p) := by
    simp [writtenInExtChartAt]
  rw [hy, hD] at h
  exact h

/-- An outward vector is no velocity of a manifold without boundary. -/
theorem IsOutwardPointing.notMem_range_mfderiv {f : M → W} {x : M}
    (hx : I.IsInteriorPoint x) (hf : MDifferentiableAt I J f x)
    {v : TangentSpace J (f x)} (hv : IsOutwardPointing J (f x) v) :
    v ∉ range (mfderiv I J f x) := by
  rintro ⟨w, rfl⟩
  obtain ⟨hb, ε, hε, hin⟩ := hv
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I x x + t • @id E w ∈ range I := by
    refine Tendsto.eventually_mem ?_ (mem_interior_iff_mem_nhds.1 hx)
    have h0 : Tendsto (fun t : ℝ => extChartAt I x x + t • @id E w) (𝓝 0)
        (𝓝 (extChartAt I x x + (0 : ℝ) • @id E w)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨hmem, hlim⟩ := tendsto_slope_writtenInExtChartAt hf _ hu
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨τ, -, hτ⟩ := exists_pos_add_smul_mem_interior J.convex_range (.of_forall hmem) hlim
    (hin _ hε2 (by linarith)) (inv_pos.2 hε2)
  refine Set.disjoint_left.1 disjoint_interior_frontier ?_ hb
  convert hτ using 1
  rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hε2.ne', one_smul]
  erw [add_neg_cancel]
  rw [smul_zero, add_zero]

/-- A map with bijective differential that carries a boundary point to the boundary carries
outward vectors there to outward vectors. -/
theorem IsOutwardPointing.map_mfderiv [FiniteDimensional ℝ E] {f : M → W} {p : M}
    (hf : MDifferentiableAt I J f p) (hbij : Bijective (mfderiv I J f p))
    (hb : J.IsBoundaryPoint (f p)) {v : TangentSpace I p} (hv : IsOutwardPointing I p v) :
    IsOutwardPointing J (f p) (mfderiv I J f p v) := by
  obtain ⟨-, ε, hε, hin⟩ := hv
  obtain ⟨a, ha⟩ := J.nonempty_interior
  set y₀ := extChartAt I p p
  set y := extChartAt J (f p) (f p)
  set D : E →L[ℝ] E' := mfderiv I J f p with hDdef
  obtain ⟨b, hD⟩ : ∃ b : E, D b = a - y := hbij.2 (a - y)
  -- move the inward vector a little against the one that goes to `a - y`
  have hε2 : 0 < ε / 2 := by positivity
  have hcont : Tendsto (fun δ : ℝ => y₀ + (ε / 2) • (-(@id E v) - δ • @id E b)) (𝓝[>] 0)
      (𝓝 (y₀ - (ε / 2) • @id E v)) := by
    have h0 : Tendsto (fun δ : ℝ => y₀ + (ε / 2) • (-(@id E v) - δ • @id E b)) (𝓝 0)
        (𝓝 (y₀ + (ε / 2) • (-(@id E v) - (0 : ℝ) • @id E b))) :=
      (continuous_const.add ((continuous_const.sub
        (continuous_id.smul continuous_const)).const_smul _)).tendsto 0
    rw [zero_smul, sub_zero, smul_neg, ← sub_eq_add_neg] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδin, hδ⟩ := ((hcont.eventually_mem (isOpen_interior.mem_nhds
    (hin _ hε2 (by linarith)))).and eventually_mem_nhdsWithin).exists
  rw [mem_Ioi] at hδ
  set u : E := -(@id E v) - δ • @id E b with hu
  have hline : ∀ᶠ t in 𝓝[>] (0 : ℝ), y₀ + t • u ∈ range I := by
    filter_upwards [Ioo_mem_nhdsGT hε2] with t ht
    refine interior_subset ?_
    have h := I.convex_range.add_smul_mem_interior (x := y₀) (mem_range_self _) hδin
      (t := t / (ε / 2)) ⟨by have := ht.1; positivity, (div_le_one hε2).2 ht.2.le⟩
    rwa [smul_smul, div_mul_cancel₀ _ hε2.ne'] at h
  obtain ⟨hmem, hlim⟩ := tendsto_slope_writtenInExtChartAt hf u hline
  obtain ⟨τ, hτ0, hτ⟩ :=
    exists_pos_add_smul_mem_interior J.convex_range (.of_forall hmem) hlim ha hδ
  refine ⟨hb, τ, hτ0, fun t h0 h1 => ?_⟩
  have h := J.convex_range.add_smul_mem_interior (x := y) (mem_range_self _) hτ (t := t / τ)
    ⟨by positivity, (div_le_one hτ0).2 h1.le⟩
  rw [smul_smul, div_mul_cancel₀ _ hτ0.ne'] at h
  convert h using 1
  have e : D u = -D v - δ • (a - y) := by
    rw [← hD, hu]
    simp only [map_sub, map_neg, map_smul]
    rfl
  show y - t • D v = y + t • (D u + δ • (a - y))
  rw [e]
  module

/-- **Boundary orientations under a map covered by an orientation preserving map.** -/
theorem Orientation.IsBoundary.preserves_of_comp_eq [IsManifold I 1 M] [IsManifold J 1 W]
    [FiniteDimensional ℝ E'] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [I₂.Boundaryless]
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace H₂ N'] [IsManifold I₂ 1 N']
    [FiniteDimensional ℝ E] {oW : Orientation J W} {oM : Orientation I M}
    {oN : Orientation I₁ N} {oN' : Orientation I₂ N'} {j : N → W} {j' : N' → M}
    {π : M → W} {φ : N → N'} (h : oN.IsBoundary j oW) (h' : oN'.IsBoundary j' oM)
    (hπ : MDifferentiable I J π) (ho : oM.Preserves oW π) (hφ : MDifferentiable I₁ I₂ φ)
    (he : π ∘ j' ∘ φ = j) : oN.Preserves oN' φ := by
  subst he
  obtain ⟨-, -, hrange, hinj, hd, hor⟩ := h
  obtain ⟨hj'c, -, hrange', hinj', hd', hor'⟩ := h'
  intro x
  set p := j' (φ x)
  have hj' : MDifferentiableAt I₂ I j' (φ x) := (hj'c _).mdifferentiableAt one_ne_zero
  have hchain : ∀ w, mfderiv I₁ J (π ∘ j' ∘ φ) x w =
      mfderiv I J π p (mfderiv I₂ I j' (φ x) (mfderiv I₁ I₂ φ x w)) := fun w => by
    rw [mfderiv_comp x (hπ _) (hj'.comp x (hφ x)), mfderiv_comp x hj' (hφ x)]
    rfl
  have hφinj : Injective (mfderiv I₁ I₂ φ x) := fun v w hvw => hinj x (by
    rw [hchain, hchain, hvw])
  have hdim : finrank ℝ E₁ = finrank ℝ E₂ := by
    obtain ⟨B, -, -⟩ := ho p
    have : finrank ℝ E = finrank ℝ E' := B.finrank_eq
    omega
  obtain ⟨B, hB, hBo⟩ := ho p
  have : FiniteDimensional ℝ (TangentSpace I₁ x) := inferInstanceAs (FiniteDimensional ℝ E₁)
  have : FiniteDimensional ℝ (TangentSpace I₂ (φ x)) := inferInstanceAs (FiniteDimensional ℝ E₂)
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  let A : TangentSpace I₁ x ≃ₗ[ℝ] TangentSpace I₂ (φ x) :=
    (mfderiv I₁ I₂ φ x).toLinearMap.linearEquivOfInjective hφinj hdim
  refine ⟨A, fun v => rfl, ?_⟩
  let b : Basis (Fin (finrank ℝ E₁)) ℝ (TangentSpace I₁ x) := finBasis ℝ E₁
  let b' := (b.map A).reindex (finCongr A.finrank_eq)
  have hpb : I.IsBoundaryPoint p := by
    show p ∈ I.boundary M
    exact hrange' ▸ mem_range_self _
  have hxb : J.IsBoundaryPoint (π p) := by
    show π p ∈ J.boundary W
    exact hrange ▸ (⟨x, rfl⟩ : π p ∈ range (π ∘ j' ∘ φ))
  obtain ⟨ν, hν⟩ := exists_isOutwardPointing hpb
  have hli : LinearIndependent ℝ
      (Fin.cons ν fun i => mfderiv I₂ I j' (φ x) (b' i) : Fin (finrank ℝ E₂ + 1) →
        TangentSpace I p) := by
    refine linearIndependent_finCons.2 ⟨b'.linearIndependent.map'
      (mfderiv I₂ I j' (φ x)).toLinearMap (LinearMap.ker_eq_bot.2 (hinj' _)), fun hmem => ?_⟩
    refine hν.notMem_range_mfderiv BoundarylessManifold.isInteriorPoint hj' ?_
    have hle : Submodule.span ℝ (range fun i => mfderiv I₂ I j' (φ x) (b' i)) ≤
        LinearMap.range (mfderiv I₂ I j' (φ x)).toLinearMap :=
      Submodule.span_le.2 (range_subset_iff.2 fun i => ⟨b' i, rfl⟩)
    exact hle hmem
  let c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p) :=
    (basisOfLinearIndependentOfCardEqFinrank hli
      ((Fintype.card_fin _).trans hd')).reindex (finCongr hd')
  have hc : ∀ i, c (Fin.cast hd' i) =
      (Fin.cons ν fun i => mfderiv I₂ I j' (φ x) (b' i) : Fin (finrank ℝ E₂ + 1) →
        TangentSpace I p) i := fun i => by
    simp only [c, Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  let d := (c.map B).reindex (finCongr B.finrank_eq)
  have hd0 : d (Fin.cast hd 0) = mfderiv I J π p ν := by
    rw [← hB]
    simp only [d, Basis.reindex_apply, Basis.map_apply]
    refine congrArg B ((congrArg c ?_).trans ((hc 0).trans (Fin.cons_zero _ _)))
    exact Fin.ext rfl
  have hdi : ∀ i : Fin (finrank ℝ E₁),
      d (Fin.cast hd i.succ) = mfderiv I₁ J (π ∘ j' ∘ φ) x (b i) := fun i => by
    rw [hchain, ← hB]
    simp only [d, Basis.reindex_apply, Basis.map_apply]
    refine congrArg B ((congrArg c ?_).trans ((hc (Fin.cast hdim i).succ).trans ?_))
    · exact Fin.ext rfl
    rw [Fin.cons_succ]
    refine congrArg (mfderiv I₂ I j' (φ x)) ?_
    refine ((b.map A).reindex_apply (finCongr A.finrank_eq) (Fin.cast hdim i)).trans ?_
    refine ((b.map_apply A _).trans (congrArg A (congrArg b ?_)))
    exact Fin.ext rfl
  have hbij : Bijective (mfderiv I J π p) :=
    (funext hB : ⇑B = ⇑(mfderiv I J π p)) ▸ B.bijective
  have h1 := hor x b d (hd0 ▸ hν.map_mfderiv (hπ p) hbij hxb) hdi
  have h2 := hor' (φ x) b' c (by rw [hc, Fin.cons_zero]; exact hν) fun i => by
    rw [hc, Fin.cons_succ]
    rfl
  have h3 : d.orientation = oW.toFun (π p) ↔ c.orientation = oM.toFun p := by
    rw [Basis.orientation_reindex, Basis.orientation_map, ← hBo]
    exact (_root_.Orientation.reindex ℝ _ _).injective.eq_iff.trans
      (_root_.Orientation.map _ B).injective.eq_iff
  have hb' : b'.orientation = _root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E₁)) A b.orientation) :=
    (Basis.orientation_reindex _ _).trans (congrArg _ (Basis.orientation_map _ _))
  have key : b.orientation = oN.toFun x ↔ b'.orientation = oN'.toFun (φ x) :=
    (h1.trans h3).trans h2.symm
  rcases eq_or_ne b.orientation (oN.toFun x) with hb | hb
  · rw [← hb, ← hb']
    exact key.1 hb
  · rw [(b.orientation_ne_iff_eq_neg _).1 hb.symm, _root_.Orientation.map_neg]
    erw [_root_.Orientation.reindex_neg, ← hb']
    exact ((b'.orientation_ne_iff_eq_neg _).1 fun h => hb (key.2 h.symm)).symm

/-- A diffeomorphism that preserves orientation carries an oriented boundary to one. -/
theorem Orientation.IsBoundary.of_diffeomorph [IsManifold I 1 M] [IsManifold J 1 W]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
    {oN : Orientation I₁ N} {oW : Orientation J W} {oM : Orientation I M} {j : N → W}
    (h : oN.IsBoundary j oW) (hdim : finrank ℝ E = finrank ℝ E') (Ψ : M ≃ₘ^1⟮I, J⟯ W)
    (ho : oM.Preserves oW Ψ) : oN.IsBoundary (Ψ.symm ∘ j) oM := by
  obtain ⟨hjc, hje, hrange, hinj, hd, hor⟩ := h
  have hj' : ContMDiff I₁ I 1 (Ψ.symm ∘ j) := Ψ.symm.contMDiff.comp hjc
  have hchain : ∀ x w, mfderiv I J Ψ (Ψ.symm (j x)) (mfderiv I₁ I (Ψ.symm ∘ j) x w) =
      mfderiv I₁ J j x w := fun x w => by
    have hcomp : j = Ψ ∘ Ψ.symm ∘ j := funext fun y => (Ψ.apply_symm_apply _).symm
    conv_rhs => rw [hcomp]
    rw [mfderiv_comp x ((Ψ.contMDiff _).mdifferentiableAt one_ne_zero)
      ((hj' x).mdifferentiableAt one_ne_zero)]
    rfl
  refine ⟨hj', Ψ.symm.toHomeomorph.isEmbedding.comp hje, ?_, fun x v w hvw => ?_,
    hd.trans hdim.symm, fun x b c hc0 hci => ?_⟩
  · rw [range_comp, hrange]
    exact Ψ.symm.image_boundary one_ne_zero
  · have h' := congrArg (mfderiv I J Ψ (Ψ.symm (j x))) hvw
    rw [hchain, hchain] at h'
    exact hinj x h'
  set p := Ψ.symm (j x) with hp
  obtain ⟨B, hB, hBo⟩ := ho p
  have hpj : Ψ p = j x := Ψ.apply_symm_apply _
  have hbij : Bijective (mfderiv I J Ψ p) :=
    (funext hB : ⇑B = ⇑(mfderiv I J Ψ p)) ▸ B.bijective
  have hpb : J.IsBoundaryPoint (Ψ p) := by
    show Ψ p ∈ J.boundary W
    rw [hpj, ← hrange]
    exact mem_range_self x
  let d := (c.map B).reindex (finCongr B.finrank_eq)
  have hdc : ∀ i : Fin (finrank ℝ E₁ + 1),
      d (Fin.cast hd i) = mfderiv I J Ψ p (c (Fin.cast (hd.trans hdim.symm) i)) := fun i => by
    rw [← hB]
    simp only [d, Basis.reindex_apply, Basis.map_apply]
    exact congrArg B (congrArg c (Fin.ext rfl))
  have key : b.orientation = oN.toFun x ↔ d.orientation = oW.toFun (Ψ p) := by
    have hcast : ∀ (q : W) (hq : j x = q) (d' : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J q)),
        IsOutwardPointing J q (d' (Fin.cast hd 0)) →
          (∀ i : Fin (finrank ℝ E₁), d' (Fin.cast hd i.succ) = mfderiv I₁ J j x (b i)) →
            (b.orientation = oN.toFun x ↔ d'.orientation = oW.toFun q) := by
      rintro q rfl d' h0 hi
      exact hor x b d' h0 hi
    refine hcast (Ψ p) hpj.symm d ?_ fun i => ?_
    · erw [hdc]
      exact hc0.map_mfderiv ((Ψ.contMDiff p).mdifferentiableAt one_ne_zero) hbij hpb
    · erw [hdc, hci, hchain]
  refine key.trans ?_
  rw [Basis.orientation_reindex, Basis.orientation_map, ← hBo]
  exact (_root_.Orientation.reindex ℝ _ _).injective.eq_iff.trans
    (_root_.Orientation.map _ B).injective.eq_iff

end Manifold

end
