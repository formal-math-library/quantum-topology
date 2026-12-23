/-
Sets where a moving field with zeros does not move, from coordinates near the zeros and a vacuum.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.ZeroCutoffs
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse

/-!
# Sets where nothing moves

A moving field does not move in an open set that contains its zeros. There it has a vacuum, which
has zeros only near those of the field. We choose a closed set, and a compact set on which the
vacuum has no zeros, as they are used for approximate solutions along surfaces.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.HasBoxes N D`: the boxes `D` are the part of the set `N` that is
  not in its core.

## Main result

* `SeibergWitten.VortexEnd.exists_hasSurface`
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {F : Y → Fin 3 → ℝ} {s : Y → ℍ[ℝ]} {y : Y}

private theorem dotProduct_self_pos {w : Fin 3 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  simpa using Matrix.dotProduct_star_self_pos_iff.2 hw

/-- The multiple of a section whose square is the field. -/
theorem contMDiffAt_sqrt_div_smul (hF : ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F y)
    (hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y) (hF0 : F y ≠ 0) (hs0 : s y ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (√√(F y ⬝ᵥ F y) / ‖s y‖) • s y) y := by
  have h : ContDiffAt ℝ ∞ (fun q : (Fin 3 → ℝ) × ℍ[ℝ] => (√√(q.1 ⬝ᵥ q.1) / ‖q.2‖) • q.2)
      (F y, s y) := by
    have h1 : ContDiffAt ℝ ∞ (fun q : (Fin 3 → ℝ) × ℍ[ℝ] => q.1 ⬝ᵥ q.1) (F y, s y) := by
      simp only [dotProduct]
      fun_prop
    have h2 := dotProduct_self_pos hF0
    exact (((h1.sqrt h2.ne').sqrt (Real.sqrt_pos.2 h2).ne').div (contDiffAt_snd.norm ℝ hs0)
      (norm_ne_zero_iff.2 hs0)).smul contDiffAt_snd
  exact h.contMDiffAt.comp y (hF.prodMk_space hs)

/-- The square of the multiple of a section that is fixed by the field. -/
theorem sqrt_div_smul_mul_imQ {w n : Fin 3 → ℝ} {q : ℍ[ℝ]} (hw : w ≠ 0) (hq : q ≠ 0)
    (h : imQ w * q = √(w ⬝ᵥ w) • (q * imQ n)) :
    (√√(w ⬝ᵥ w) / ‖q‖) • q * imQ n * star ((√√(w ⬝ᵥ w) / ‖q‖) • q) = imQ w := by
  have h2 : 0 < √(w ⬝ᵥ w) := Real.sqrt_pos.2 (dotProduct_self_pos hw)
  have h3 : q * imQ n = (√(w ⬝ᵥ w))⁻¹ • (imQ w * q) := by
    rw [h, inv_smul_smul₀ h2.ne']
  have h4 : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  have h5 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  rw [Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, h3,
    smul_mul_assoc, mul_assoc, h4, Quaternion.mul_coe_eq_smul, smul_smul, smul_smul]
  convert one_smul ℝ (imQ w)
  field_simp
  exact Real.sq_sqrt h2.le

variable [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {V₁ V O : Set Y}

/-- The boxes `D j` in the flat coordinates are the part of the still set `N` that is not in its
core: exactly in the interior of `N`, and up to the border elsewhere. -/
structure StillSet.HasBoxes {J : Type*} (N : StillSet he u J) (D : J → Set (ℝ × ℂ)) : Prop where
  interior_sdiff_core : interior N.carrier \ N.core = ⋃ j, (N.chart j).toFun '' D j
  carrier_subset : N.carrier ⊆ interior N.core ∪ ⋃ j, (N.chart j).toFun '' closure (D j)

/-- **The set where nothing moves**, from flat coordinates near the zeros and a vacuum. It serves
for all surfaces that continue the vacuum. -/
theorem exists_hasSurface {J : Type*} [Finite J]
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F) (hV₁ : IsClosed V₁) (hV : IsOpen V)
    (hV₁V : V₁ ⊆ V) (hO : IsOpen O) (hV₁O : V₁ ⊆ O)
    (hs : ∀ y ∈ V, F y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y ∧
      imQ (F y) * s y = √(F y ⬝ᵥ F y) • (s y * imQ (direction he u y))) (Z : J → FlatChart he u F)
    (hZ : Pairwise fun i j =>
      Disjoint ((Z i).toFun '' (Z i).source) ((Z j).toFun '' (Z j).source))
    (hZs : ∀ j, ∀ p ∈ (Z j).source, let y := (Z j).toFun p
      y ∈ V ∧ (F y ≠ 0 → s y = ‖(Z j).rate‖⁻¹ •
        alphaPart ((√(F y ⬝ᵥ F y))⁻¹ • F y) (direction he u y) (Z j).spinor))
    {D : J → Set (ℝ × ℂ)} (hD : ∀ j, IsOpen (D j)) (hDc : ∀ j, Convex ℝ (D j))
    (hDZ : ∀ j, closure (D j) ⊆ (Z j).region)
    (hDO : ∀ j, ∀ p ∈ closure (D j), (Z j).toFun p ∈ O)
    (h0 : ∀ y ∈ V₁, F y = 0 ∨ s y = 0 → ∃ j, y ∈ (Z j).toFun '' D j) {δ : ℝ}
    (hδ : ∀ j, (∀ t, |deriv (Z j).length t| ≤ δ * ‖(Z j).rate‖) ∧
      ∀ p ∈ closure (Z j).region, p ∉ D j ∨ (Z j).toFun p ∉ V₁ →
        (Z j).length p.1 * |deriv (Z j).length p.1| ≤ δ * (‖(Z j).rate‖ ^ 2 * ‖p.2‖))
    (hZ0 : ∀ j, ∃ (n : ℕ) (C : ℝ), ∀ p ∈ closure (Z j).region, |p.1| ^ n ≤ C * |(Z j).length p.1|)
    {η : ℝ} {b : J → Y → ℝ} (hb : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (b j) ∧ (∀ y, b j y ∈ Icc 0 1) ∧
      tsupport (b j) ⊆ (Z j).toFun '' (Z j).region)
    (hb1 : ∀ j, ∀ p ∈ closure (D j), ∀ᶠ y in 𝓝 ((Z j).toFun p), b j y = 1)
    (hbη : ∀ j, ∃ Λ > 0, ∃ c > 0, ∀ p ∈ (Z j).region, (Z j).toFun p ∈ tsupport (b j) →
      |(Z j).length p.1| ≤ Λ * ‖(Z j).rate‖ ∧ (‖p.2‖ < c → 0 < (Z j).length p.1 →
        ∀ i, |frameDeriv e i (b j) ((Z j).toFun p)| ≤ η / Λ)) :
    ∃ N : StillSet he u J, N.field = F ∧
      (∀ y, N.vacuum y = (√√(F y ⬝ᵥ F y) / ‖s y‖) • s y) ∧
      (∀ j, (N.chart j).toFun = (Z j).toFun ∧ (N.chart j).region = (Z j).region ∧
        (N.chart j).rate = (Z j).rate ∧ (N.chart j).length = (Z j).length ∧
        (N.chart j).spinor = (Z j).spinor) ∧
      N.HasBoxes D ∧ N.carrier ∪ N.domain ⊆ V ∧ N.carrier ⊆ O ∧ N.IsSlow δ ∧ N.AreCutoffs η b ∧
      ∀ {ι : Type*} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
        {k m m' : ι → ℕ} {ν : ι → ℝ} {V₀ : Set Y} {S : Set (ℝ × Y)}
        {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]},
        IsSurfaceSection he u v T k m m' ν V₀ S a a' σ → IsClosed V₀ → V₀ ⊆ V₁ →
        (∀ t, ∀ y ∈ V \ V₀, F y = μ t y • v t y ∧ σ t y = s y) →
        (∃ M, ∀ j, ∀ p ∈ closure (Z j).region, p ∈ closure (D j) ∨ (Z j).toFun p ∉ V₁ →
          ∀ᶠ q in 𝓝 p, ∀ t, ‖v t ((Z j).toFun q) - (Z j).line‖ ≤ M * ‖q.2‖) →
        IsSteady e μ → (∃ c > 0, ∀ t y, c ≤ μ t y) →
        (∃ M, ∀ t, ∀ y ∉ V₀, |μ t y - 1| ≤ M * ‖σ t y‖ ^ 2) →
        (∀ i t, (T i).IsAdapted he u (v t) 0 ∧ ∀ p, ‖p.2‖ < (T i).radius → μ t (T i p) = 1) →
        (Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius)) →
        (∀ i, Disjoint V ((T i).image (T i).radius)) → N.HasSurface v μ T k m m' ν V₀ S a a' σ := by
  have hZo (j : J) {A : Set (ℝ × ℂ)} (hA : IsOpen A) (hAZ : A ⊆ (Z j).source) :
      IsOpen ((Z j).toFun '' A) := (Z j).isFlatLine.isFlatRegion.isOpen_image he hA hAZ
  have hRs (j : J) : (Z j).region ⊆ (Z j).source := subset_closure.trans (Z j).closure_subset
  have hDs (j : J) : D j ⊆ (Z j).source := subset_closure.trans ((hDZ j).trans (hRs j))
  have hU : IsOpen (⋃ j, (Z j).toFun '' D j) := isOpen_iUnion fun j => hZo j (hD j) (hDs j)
  -- the points where neither the field nor the section vanishes
  let W : Set Y := {y | y ∈ V ∧ F y ≠ 0 ∧ s y ≠ 0}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [hV.mem_nhds hy.1, (hF y).continuousAt.eventually_ne hy.2.1,
      (hs y hy.1 hy.2.1).1.continuousAt.eventually_ne hy.2.2] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hV₁W : V₁ ⊆ W ∪ ⋃ j, (Z j).toFun '' D j := fun y hy => by
    by_cases h : F y = 0 ∨ s y = 0
    · exact Or.inr (mem_iUnion.2 (h0 y hy h))
    · exact Or.inl ⟨hV₁V hy, not_or.1 h⟩
  obtain ⟨C, hC, hV₁C, hCWO⟩ := exists_compact_between hV₁.isCompact ((hW.union hU).inter hO)
    (subset_inter hV₁W hV₁O)
  have hCW : C ⊆ W ∪ ⋃ j, (Z j).toFun '' D j := hCWO.trans inter_subset_left
  obtain ⟨K, hK, hCK, hKW⟩ := exists_compact_between hC (hW.union hU) hCW
  have hKUW : K \ ⋃ j, (Z j).toFun '' D j ⊆ W := fun y hy => (hKW hy.1).resolve_right hy.2
  have hKU : IsCompact (K \ ⋃ j, (Z j).toFun '' D j) := hK.diff hU
  have hDi : IsClosed (⋃ j, (Z j).toFun '' closure (D j)) :=
    (isCompact_iUnion fun j => ((Z j).isCompact_closure.of_isClosed_subset isClosed_closure
      ((hDZ j).trans subset_closure)).image_of_continuousOn
        ((Z j).isFlatLine.isFlatRegion.contMDiffOn.continuousOn.mono
          ((hDZ j).trans (hRs j)))).isClosed
  have hcore (y : Y) (hy : y ∈ interior K) (h : y ∉ ⋃ j, (Z j).toFun '' closure (D j)) :
      y ∈ interior (K \ ⋃ j, (Z j).toFun '' D j) :=
    mem_interior.2 ⟨interior K \ ⋃ j, (Z j).toFun '' closure (D j),
      sdiff_subset_sdiff interior_subset (iUnion_mono fun j => image_mono subset_closure),
      isOpen_interior.sdiff hDi, hy, h⟩
  let N : StillSet he u J := {
    carrier := C ∪ ⋃ j, (Z j).toFun '' closure (D j)
    field := F
    chart := Z
    core := K \ ⋃ j, (Z j).toFun '' D j
    vacuum := fun y => (√√(F y ⬝ᵥ F y) / ‖s y‖) • s y
    isClosed_carrier := hC.isClosed.union hDi
    isCompact_core := hKU
    carrier_subset := by
      intro y hy
      by_cases h : y ∈ ⋃ j, (Z j).toFun '' closure (D j)
      · exact Or.inr (iUnion_mono (fun j => image_mono (hDZ j)) h)
      · exact Or.inl (hcore y (hCK (hy.resolve_right h)) h)
    disjoint := hZ
    exists_pow_le := hZ0
    eventually_vacuum := by
      filter_upwards [hW.mem_nhdsSet.2 hKUW] with y hy
      obtain ⟨h1, h2⟩ := hs y hy.1 hy.2.1
      exact ⟨hF y, contMDiffAt_sqrt_div_smul (hF y) h1 hy.2.1 hy.2.2, smul_ne_zero
        (div_ne_zero (Real.sqrt_pos.2 (Real.sqrt_pos.2 (dotProduct_self_pos hy.2.1))).ne'
          (norm_ne_zero_iff.2 hy.2.2)) hy.2.2, sqrt_div_smul_mul_imQ hy.2.1 hy.2.2 h2⟩
    eventually_eq_smul := by
      intro j
      filter_upwards [hW.mem_nhdsSet.2 hKUW] with y hy hyj
      obtain ⟨p, hp, rfl⟩ := hyj
      have h1 := Real.sqrt_pos.2 (dotProduct_self_pos hy.2.1)
      refine ⟨(√(F ((Z j).toFun p) ⬝ᵥ F ((Z j).toFun p)))⁻¹ • F ((Z j).toFun p), _,
        √√(F ((Z j).toFun p) ⬝ᵥ F ((Z j).toFun p)) / ‖s ((Z j).toFun p)‖ * ‖(Z j).rate‖⁻¹, h1,
        mul_pos (div_pos (Real.sqrt_pos.2 h1) (norm_pos_iff.2 hy.2.2))
          (inv_pos.2 (norm_pos_iff.2 (Z j).isFlatLine.rate_ne_zero)), ?_,
        (smul_inv_smul₀ h1.ne' _).symm, ?_⟩
      · rw [smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, ← sq, Real.sq_sqrt
          (dotProduct_self_pos hy.2.1).le, smul_eq_mul, inv_mul_cancel₀
          (dotProduct_self_pos hy.2.1).ne']
      · rw [mul_smul, ← (hZs j p hp).2 hy.2.1] }
  have hsc : ContinuousOn s (K \ ⋃ j, (Z j).toFun '' D j) := fun y hy =>
    (hs y (hKUW hy).1 (hKUW hy).2.1).1.continuousAt.continuousWithinAt
  obtain ⟨r, hr, hsr⟩ := hKU.exists_forall_le' hsc.norm fun y hy => norm_pos_iff.2 (hKUW hy).2.2
  have hWV : W ∪ ⋃ j, (Z j).toFun '' D j ⊆ V := union_subset (fun y hy => hy.1)
    (iUnion_subset fun j => image_subset_iff.2 fun p hp => (hZs j p (hDs j hp)).1)
  have hND : interior N.carrier \ N.core = ⋃ j, (Z j).toFun '' D j := by
    refine Subset.antisymm (fun y hy => not_not.1 fun hyD => ?_) fun y hy =>
      ⟨mem_interior.2 ⟨_, (iUnion_mono fun j => image_mono subset_closure).trans
        subset_union_right, hU, hy⟩, fun h => h.2 hy⟩
    refine hy.2 ⟨interior_subset (hCK ?_), hyD⟩
    obtain h | h := interior_subset hy.1
    · exact h
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h
    have hps := hRs j (hDZ j hp)
    -- the point is on the border of the box, so points of `C` are near it
    have h1 : ∃ᶠ q in 𝓝 p, q ∉ closure (D j) := fun h1 => by
      have h2 : p ∈ interior (closure (D j)) :=
        mem_interior_iff_mem_nhds.2 (h1.mono fun _ => not_not.1)
      rw [(hDc j).interior_closure_eq_interior_of_nonempty_interior
        ((hD j).interior_eq.symm ▸ closure_nonempty_iff.1 ⟨p, hp⟩), (hD j).interior_eq] at h2
      exact hyD (mem_iUnion.2 ⟨j, p, h2, rfl⟩)
    refine hC.isClosed.closure_subset (mem_closure_iff_frequently.2 ?_)
    have h2 : ContinuousAt (Z j).toFun p := ((Z j).isFlatLine.isFlatRegion.contMDiffOn.contMDiffAt
      ((Z j).isFlatLine.isFlatRegion.isOpen.mem_nhds hps)).continuousAt
    refine h2.frequently ((h1.and_eventually ((h2.eventually (mem_interior_iff_mem_nhds.1
      hy.1)).and ((Z j).isFlatLine.isFlatRegion.isOpen.mem_nhds hps))).mono fun q hq => ?_)
    refine hq.2.1.resolve_right fun h3 => hq.1 ?_
    obtain ⟨i, q', hq', h4⟩ := mem_iUnion.1 h3
    have hqs := hRs i (hDZ i hq')
    obtain rfl : i = j := not_not.1 fun hij => (hZ hij).le_bot ⟨⟨q', hqs, h4⟩, q, hq.2.2, rfl⟩
    exact (Z i).isFlatLine.injOn hqs hq.2.2 h4 ▸ hq'
  have hCN : interior C ⊆ interior N.carrier := interior_mono subset_union_left
  have hDV : ⋃ j, (Z j).toFun '' closure (D j) ⊆ V := iUnion_subset fun j =>
    image_subset_iff.2 fun p hp => (hZs j p (hRs j (hDZ j hp))).1
  refine ⟨N, rfl, fun y => rfl, fun j => ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hND, fun y hy => or_iff_not_imp_right.2 fun h => hcore y (hCK (hy.resolve_right h)) h⟩,
    union_subset (union_subset (hCW.trans hWV) hDV)
    (union_subset (fun y hy => (hKUW hy).1) (iUnion_subset fun j => image_subset_iff.2 fun p hp =>
      (hZs j p ((Z j).closure_subset hp)).1)), union_subset (hCWO.trans inter_subset_right)
      (iUnion_subset fun j => image_subset_iff.2 (hDO j)),
    fun j => ⟨(hδ j).1, fun p hp hpN => (hδ j).2 p hp (.inl fun h =>
      hpN (hND ▸ mem_iUnion.2 ⟨j, p, h, rfl⟩))⟩,
    ⟨fun j => (hb j).1, fun j => (hb j).2.1, fun j => (hb j).2.2, fun y hy hyc => ?_, hbη⟩, ?_⟩
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 fun h =>
      hyc (hcore y (hCK (hy.resolve_right h)) h))
    exact ⟨j, hb1 j p hp⟩
  intro ι v μ T k m m' ν V₀ S a a' σ hσ hV₀ hV₀₁ hsV hvZ hμ hμ0 hμσ hT hTT hVT
  obtain ⟨c, hc, hμc⟩ := hμ0
  have hμ0 (t : ℝ) (y : Y) : 0 < μ t y := hc.trans_le (hμc t y)
  have hFμ (t : ℝ) {y : Y} (hy : y ∈ V \ V₀) : F y ≠ 0 ∧ √(F y ⬝ᵥ F y) = μ t y := by
    have h1 : F y ⬝ᵥ F y = μ t y ^ 2 := by
      rw [(hsV t y hy).1, smul_dotProduct, dotProduct_smul, hσ.dotProduct_self]
      simp [sq]
    refine ⟨fun h => (hμ0 t y).ne' ?_, by rw [h1, Real.sqrt_sq (hμ0 t y).le]⟩
    rw [h, zero_dotProduct] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 h1.symm
  exact {
    toIsSurfaceSection := hσ
    exists_vacuum_eq := by
      refine ⟨r / 2, half_pos hr, mem_nhdsSet_iff_forall.2 fun y hy => ?_⟩
      filter_upwards [hW.mem_nhds (hKUW hy.1), hV₀.isOpen_compl.mem_nhds hy.2,
        (hs y (hKUW hy.1).1 (hKUW hy.1).2.1).1.continuousAt.norm.eventually_const_lt
          ((half_lt_self hr).trans_le (hsr y hy.1))] with x h1 h2 h3 t
      have hx : x ∈ V \ V₀ := ⟨h1.1, h2⟩
      rw [(hsV t x hx).2, ← (hFμ t hx).2]
      exact ⟨h3.le, rfl⟩
    eventually_eq := by
      intro j p hp hpV
      filter_upwards [(hZo j (Z j).isFlatLine.isFlatRegion.isOpen subset_rfl).mem_nhds
        ⟨p, (Z j).closure_subset hp, rfl⟩, hV₀.isOpen_compl.mem_nhds hpV] with y hy hyV t
      obtain ⟨q, hq, rfl⟩ := hy
      have hx : (Z j).toFun q ∈ V \ V₀ := ⟨(hZs j q hq).1, hyV⟩
      have h1 : (μ t ((Z j).toFun q))⁻¹ • F ((Z j).toFun q) = v t ((Z j).toFun q) := by
        rw [(hsV t _ hx).1, inv_smul_smul₀ (hμ0 t _).ne']
      refine ⟨(hsV t _ hx).1, ?_⟩
      rw [(hsV t _ hx).2, (hZs j q hq).2 (hFμ t hx).1, (hFμ t hx).2, h1]
    isClosed := hV₀
    subset_interior := hV₀₁.trans (hV₁C.trans hCN)
    isSteady_length := hμ
    exists_pos := ⟨c, hc, hμc⟩
    exists_abs_sub_le := hμσ
    isAdapted := fun i t => (hT i t).1
    length_eq_one := fun i t => (hT i t).2
    disjoint_tube := hTT
    disjoint_domain := fun i => (hVT i).mono_left (union_subset (hV₀₁.trans hV₁V) (union_subset
      (fun y hy => (hKUW hy).1) (iUnion_subset fun j => image_subset_iff.2 fun p hp =>
        (hZs j p ((Z j).closure_subset hp)).1)))
    exists_norm_sub_line_le := by
      obtain ⟨M, hM⟩ := hvZ
      refine ⟨M, fun j p hp hpN => hM j p hp ?_⟩
      by_cases h : (Z j).toFun p ∈ interior K
      · obtain ⟨i, q, hq, hqp⟩ := mem_iUnion.1 (not_not.1 fun h2 => hpN (hcore _ h h2))
        have hqs := (Z i).closure_subset (subset_closure (hDZ i hq))
        obtain rfl : i = j := not_not.1 fun hij => (hZ hij).le_bot
          ⟨⟨q, hqs, hqp⟩, p, (Z j).closure_subset hp, rfl⟩
        exact .inl ((Z i).isFlatLine.injOn hqs ((Z i).closure_subset hp) hqp ▸ hq)
      · exact .inr fun h1 => h (hCK (interior_subset (hV₁C h1))) }

end SeibergWitten.VortexEnd
