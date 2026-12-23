import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Compress
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.HeightShift
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelDiscBand
import Canon.Other.Proofs.Lemmas.Topology.DiscPlane

/-!
# A compression chart round a smooth level disc

Let a smooth disc be given as a level set: the points of an open set in the interior where `G`
vanishes and `H` is nonnegative, `H` being zero exactly on the surface, with independent
differentials on the rim. No diffeomorphism with the round disc is needed: product coordinates
near the disc and a topological parametrisation of it give a compression chart, in which, after a
change of heights, the smooth function `flatProfile (H / δ) - compressionProfile (G / ε)` has the
sign of the model function.

## Main results

* `Canon.exists_compressionChart_of_levelDisc`: the chart and its function.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The change of heights over an open disc that straightens a compression: at the point `x` it
takes the compression height of `‖x‖ ^ 2` to that of a given value `q x`. -/
theorem exists_heightStraightening {q : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 → ℝ}
    (hq : Continuous q) (hq0 : ∀ x, 0 ≤ q x) :
    ∃ Φ : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 × Ioo (-1 : ℝ) 1 ≃ₜ
        ball (0 : EuclideanSpace ℝ (Fin 2)) 2 × Ioo (-1 : ℝ) 1,
      (∀ p, (Φ p).1 = p.1) ∧
      ∀ p, ((Φ p).2 : ℝ) =
        heightShift (compressionHeight (min (‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) 1))
        (compressionHeight (min (q p.1) 1)) p.2 := by
  let A := ball (0 : EuclideanSpace ℝ (Fin 2)) 2
  let a : A → ℝ := fun x => compressionHeight (min (‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2) 1)
  let b : A → ℝ := fun x => compressionHeight (min (q x) 1)
  have hI : ∀ s : ℝ, 0 ≤ s → compressionHeight (min s 1) ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨compressionHeight.pos ⟨le_min hs zero_le_one, min_le_right _ _⟩,
      (compressionHeight.spec ⟨le_min hs zero_le_one, min_le_right _ _⟩).1.2.trans_lt (by norm_num)⟩
  have ha : ∀ x, a x ∈ Ioo (0 : ℝ) 1 := fun x => hI _ (sq_nonneg _)
  have hb : ∀ x, b x ∈ Ioo (0 : ℝ) 1 := fun x => hI _ (hq0 x)
  have hac : Continuous a := compressionHeight.continuousOn.comp_continuous
    ((continuous_norm.comp continuous_subtype_val).pow 2 |>.min continuous_const)
    fun x => ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩
  have hbc : Continuous b := compressionHeight.continuousOn.comp_continuous
    (hq.min continuous_const) fun x => ⟨le_min (hq0 x) zero_le_one, min_le_right _ _⟩
  have hmem : ∀ {c d : A → ℝ}, (∀ x, c x ∈ Ioo (0 : ℝ) 1) → (∀ x, d x ∈ Ioo (0 : ℝ) 1) →
      ∀ p : A × Ioo (-1 : ℝ) 1, heightShift (c p.1) (d p.1) p.2 ∈ Ioo (-1 : ℝ) 1 :=
    fun hc hd p => abs_lt.1 (heightShift.spec (hc _) (hd _) (abs_lt.2 p.2.2)).1
  have hcont : ∀ {c d : A → ℝ}, Continuous c → Continuous d → (∀ x, c x ∈ Ioo (0 : ℝ) 1) →
      Continuous fun p : A × Ioo (-1 : ℝ) 1 => heightShift (c p.1) (d p.1) p.2 :=
    fun hcc hdc hc => continuousOn_univ.1 (heightShift.continuousOn
      (hcc.comp continuous_fst).continuousOn (hdc.comp continuous_fst).continuousOn
      (continuous_subtype_val.comp continuous_snd).continuousOn fun p _ => hc _)
  exact ⟨{ toFun := fun p => (p.1, ⟨_, hmem ha hb p⟩)
           invFun := fun p => (p.1, ⟨_, hmem hb ha p⟩)
           left_inv := fun p => Prod.ext rfl (Subtype.ext
             (heightShift.spec (ha _) (hb _) (abs_lt.2 p.2.2)).2.2.2)
           right_inv := fun p => Prod.ext rfl (Subtype.ext
             (heightShift.spec (hb _) (ha _) (abs_lt.2 p.2.2)).2.2.2)
           continuous_toFun := continuous_fst.prodMk ((hcont hac hbc ha).subtype_mk _)
           continuous_invFun := continuous_fst.prodMk ((hcont hbc hac hb).subtype_mk _) },
    fun p => rfl, fun p => rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The function of a level disc is regular on its zeros near the disc. -/
theorem exists_mfderiv_discFunction_ne_zero {O : Set M} (hO : IsOpen O)
    (hOi : O ⊆ (𝓡∂ 3).interior M) {G H : M → ℝ} (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G O)
    (hH : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H O) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {x : M}
    (hx : x ∈ O) (hA : x ∈ pairDomain O G H ∨ δ < H x)
    (hdG : δ < H x → ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ))
    (h0 : flatProfile (H x / δ) = compressionProfile (G x / ε)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun y => flatProfile (H y / δ) - compressionProfile (G y / ε)) x v ≠ (0 : ℝ) := by
  -- either the height derivative is non-zero or the point is on the surface
  have hcase : deriv compressionProfile (G x / ε) ≠ 0 ∨ H x = 0 := by
    rcases lt_or_ge |G x / ε| (3 / 4) with h | h
    · refine .inl (compressionProfile.deriv_ne_zero h fun ht => ?_)
      rw [ht, compressionProfile.apply_zero] at h0
      linarith [flatProfile.nonneg (H x / δ)]
    · rw [compressionProfile.eq_one h] at h0
      exact .inr ((div_eq_zero_iff.1 (flatProfile.eq_one_iff.1 h0)).resolve_right hδ.ne')
  have hη : ∀ t, HasDerivAt compressionProfile (deriv compressionProfile t) t := fun t =>
    ((compressionProfile.contDiff.differentiable (by simp)) t).hasDerivAt
  have hproj : ∀ (k : Fin 3) (c : ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      HasFDerivAt (fun b : EuclideanSpace ℝ (Fin 3) => b k / c)
        (c⁻¹ • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) b := fun k c b => by
    simpa [div_eq_inv_mul] using
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := b)).const_mul c⁻¹
  have key : ∀ (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)),
      e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M → x ∈ e.source →
      ∀ (h : EuclideanSpace ℝ (Fin 3) → ℝ) (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
        HasFDerivAt h L (e x).val →
        (fun y => flatProfile (H y / δ) - compressionProfile (G y / ε)) =ᶠ[𝓝 x]
          (fun y => h (e y).val) → (∃ w, L w ≠ 0) →
        ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
          (fun y => flatProfile (H y / δ) - compressionProfile (G y / ε)) x v ≠ (0 : ℝ) := by
    intro e he hxe h L hL heq ⟨w, hw⟩
    obtain ⟨hd, hsurj⟩ := exists_fderiv_chart he hxe (hOi hx) hL.differentiableAt heq
    obtain ⟨v, hv⟩ := hsurj w
    refine ⟨v, fun h0 => hw ?_⟩
    rw [← hL.fderiv, ← hv]
    exact (hd v).symm.trans h0
  rcases hA with ⟨e, he, heO, hxe⟩ | hHx
  · obtain ⟨h1, h2⟩ := he.coord x hxe
    refine key e he.mem_maximalAtlas hxe
      (fun b => flatProfile (b 2 / δ) - compressionProfile (b 1 / ε)) _
      ((((flatProfile.contDiff.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt _
        (hproj 2 δ _)).sub ((hη _).comp_hasFDerivAt _ (hproj 1 ε _))) ?_ ?_
    · filter_upwards [e.open_source.mem_nhds hxe] with y hy
      rw [(he.coord y hy).1, (he.coord y hy).2]
    · rcases hcase with h | h
      · refine ⟨EuclideanSpace.single 1 1, ?_⟩
        simp [h1, h, hε.ne']
      · refine ⟨EuclideanSpace.single 2 1, ?_⟩
        simp [h2, h, flatProfile.hasDerivAt_zero.deriv, hδ.ne']
  · have hη0 : deriv compressionProfile (G x / ε) ≠ 0 :=
      hcase.resolve_right (hδ.trans hHx).ne'
    obtain ⟨v, hv⟩ := hdG hHx
    have hB : IsOpen (O ∩ H ⁻¹' Ioi δ) := hH.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
    obtain ⟨e, he, hxe, heU, hcoord⟩ := exists_levelChart hB (hG.mono inter_subset_left)
      ⟨hx, hHx⟩ ⟨v, fun hb => absurd hb fun hb =>
        disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary (hOi hx) hb, hv⟩
    refine key e he hxe (fun b => -compressionProfile (b 2 / ε)) _
      ((hη _).comp_hasFDerivAt _ (hproj 2 ε _)).neg ?_ ⟨EuclideanSpace.single 2 1, ?_⟩
    · filter_upwards [e.open_source.mem_nhds hxe] with y hy
      rw [flatProfile.eq_zero ((one_le_div₀ hδ).2 (le_of_lt (heU hy).2)), hcoord y hy, zero_sub]
    · simp [hcoord x hxe, hη0, hε.ne']

/-- A smooth level disc with its rim on a surface gives a compression chart inside the open set of
the disc, whose middle disc is the given one and in which the second function is non-negative
exactly over that disc, and a compression function for it. -/
theorem exists_compressionChart_of_levelDisc [T2Space M] [SigmaCompactSpace M] {S O : Set M}
    {G H : M → ℝ} (hO : IsOpen O) (hOi : O ⊆ (𝓡∂ 3).interior M)
    (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G O) (hH : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H O)
    (hSO : ∀ x ∈ O, x ∈ S ↔ H x = 0)
    {φ₀ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (hφ : Continuous φ₀)
    (hinj : Injective φ₀) (hrange : range φ₀ = {x | x ∈ O ∧ G x = 0 ∧ 0 ≤ H x})
    (hrim : ∀ p, H (φ₀ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (hdG : ∀ x ∈ range φ₀, ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ))
    (hdH : ∀ x ∈ range φ₀, H x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ))
    (hind : ∀ x ∈ range φ₀, H x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v = (0 : ℝ) ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ)) :
    ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M) (F : M → ℝ),
      IsCompressionChart S e ∧ IsCompressionFunction e F ∧
      (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        e ((p : EuclideanSpace ℝ (Fin 2)), 0) = φ₀ p) ∧
      (∀ p ∈ e.source, 0 ≤ H (e p) ↔ ‖p.1‖ ≤ 1) ∧ e.target ⊆ O := by
  classical
  set T : Set M := {y | y ∈ O ∧ G y = 0}
  have hDc : IsCompact (range φ₀) := isCompact_range hφ
  have hDmem : ∀ p, φ₀ p ∈ O ∧ G (φ₀ p) = 0 ∧ 0 ≤ H (φ₀ p) := fun p => hrange.le ⟨p, rfl⟩
  have hpair : ∀ x ∈ range φ₀, H x = 0 → x ∈ pairDomain O G H := by
    rintro _ ⟨p, rfl⟩ h0
    obtain ⟨e, he, hxe, heO, hc⟩ := exists_pairChart hO hOi hG hH (hDmem p).1
      (hdH _ ⟨p, rfl⟩ h0) (hind _ ⟨p, rfl⟩ h0)
    exact ⟨e, ⟨he, hc⟩, heO, hxe⟩
  have : Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨⟨0, by simp⟩⟩
  -- shrink to where the differential of `G` does not vanish
  obtain ⟨O', hO', hO'O, hDO', hdG'⟩ : ∃ O', IsOpen O' ∧ O' ⊆ O ∧ range φ₀ ⊆ O' ∧
      ∀ x ∈ O', ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ) := by
    choose! v hv using hdG
    have hch : ∀ x ∈ range φ₀, ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, x ∈ e.source ∧
        e.source ⊆ O ∧ ∀ y ∈ e.source, (e y).val 2 = G y := fun x hx =>
      exists_levelChart hO hG (hrange.le hx).1 ⟨v x, fun hb => absurd hb fun hb =>
        disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary (hOi (hrange.le hx).1) hb, hv x hx⟩
    choose e he hxe heO hc using hch
    refine ⟨⋃ x, ⋃ hx, (e x hx).source, isOpen_iUnion fun x => isOpen_iUnion fun hx =>
      (e x hx).open_source, iUnion₂_subset heO, fun x hx => mem_iUnion₂.2 ⟨x, hx, hxe x hx⟩,
      fun y hy => ?_⟩
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨hd, hsurj⟩ := exists_fderiv_chart (he x hx) (f := G)
      (h := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) hy (hOi (heO x hx hy))
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt (by
        filter_upwards [(e x hx).open_source.mem_nhds hy] with z hz
        simp [hc x hx z hz])
    obtain ⟨w, hw⟩ := hsurj (EuclideanSpace.single 2 1)
    refine ⟨w, fun h => one_ne_zero (α := ℝ) ?_⟩
    rw [← h, hd w, hw, ContinuousLinearMap.fderiv]
    simp
  obtain ⟨δ, X, Ψ, hδ, hX, hXO, hDX, hXA, hΨ, hΨp⟩ := exists_levelBand hO hOi hG hH hDc
    (range_nonempty φ₀) (fun x hx => ⟨(hrange.le hx).1, (hrange.le hx).2.1⟩) hdG fun x hx =>
      (eq_or_lt_of_le (hrange.le hx).2.2).imp (fun h => hpair x hx h.symm) id
  -- a band of the zero set
  set X₁ := X ∩ O'
  have hX₁ : IsOpen X₁ := hX.inter hO'
  have hΨ₁ : IsOpenEmbedding fun y : X₁ => Ψ y :=
    hΨ.comp (.of_comp (inclusion (inter_subset_left (s := X) (t := O')))
      hX.isOpenEmbedding_subtypeVal hX₁.isOpenEmbedding_subtypeVal)
  have hDT : IsCompact ((↑) ⁻¹' range φ₀ : Set T) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe]
    have hsub : range φ₀ ⊆ T := fun x hx => ⟨(hrange.le hx).1, (hrange.le hx).2.1⟩
    exact (inter_eq_left.2 hsub).symm ▸ hDc
  have hΨfix : ∀ x : T, (x : M) ∈ X₁ → Ψ x = (x, 0) := fun x hx => by
    obtain ⟨h1, h2, -⟩ := hΨp _ hx.1
    exact Prod.ext (Subtype.ext (h2 x.2.2)) (h1.trans x.2.2)
  obtain ⟨V, J, hV, hJ, hDV, hJ0, hVJ⟩ := generalized_tube_lemma hDT
    (isCompact_singleton (x := (0 : ℝ))) hΨ₁.isOpen_range (by
      rintro ⟨x, t⟩ ⟨hx, rfl : t = _⟩
      exact ⟨⟨x, hDX hx, hDO' hx⟩, hΨfix x ⟨hDX hx, hDO' hx⟩⟩)
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJ _ (hJ0 rfl)
  obtain ⟨V', hV', hVV'⟩ := isOpen_induced_iff.1 hV
  -- the collar of the rim and the plane extending the disc
  have hK : {y | y ∈ O ∧ G y = 0 ∧ H y = 0} = φ₀ '' {p | H (φ₀ p) = 0} := by
    ext x
    refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨p, hp, hpx⟩ => hpx ▸ ⟨(hDmem p).1, (hDmem p).2.1, hp⟩⟩
    obtain ⟨p, rfl⟩ := hrange.ge ⟨h1, h2, h3.ge⟩
    exact ⟨p, h3, rfl⟩
  have hKD : {y | y ∈ O ∧ G y = 0 ∧ H y = 0} ⊆ range φ₀ := hK.le.trans (image_subset_range _ _)
  have hHφ : Continuous fun p => H (φ₀ p) :=
    hH.continuousOn.comp_continuous hφ fun p => (hDmem p).1
  obtain ⟨ε₀, γ, hε₀, hγ, hγH, hγ0, hγX⟩ := exists_rimCollar (O := O) (X := X₁ ∩ V')
    (hX₁.inter hV') hOi (fun y hy => hXO hy.1.1) hG hH
    (hK ▸ ((isClosed_eq hHφ continuous_const).isCompact).image hφ)
    (hK ▸ Nonempty.image φ₀ (s := {p | H (φ₀ p) = 0})
      ⟨(⟨EuclideanSpace.single 0 1, by simp⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
        (hrim _).2 (by simp)⟩)
    (fun y hy => ⟨⟨hDX (hKD hy), hDO' (hKD hy)⟩,
      hVV'.ge (hDV (show (⟨y, hy.1, hy.2.1⟩ : T) ∈ (↑) ⁻¹' range φ₀ from hKD hy))⟩)
    fun y hy => hpair y (hKD hy) hy.2.2
  have hHT : Continuous fun t : T => H t :=
    hH.continuousOn.comp_continuous continuous_subtype_val fun t => t.2.1
  obtain ⟨φ, hφe, hφr, hφφ, hφH⟩ := exists_openDisc_of_collar hHT
    (φ₀ := fun p => (⟨φ₀ p, (hDmem p).1, (hDmem p).2.1⟩ : T)) (hφ.subtype_mk _)
    (fun p q hpq => hinj (congrArg (fun t : T => (t : M)) hpq)) (by
      ext t
      refine ⟨fun ⟨p, hp⟩ => hp ▸ (hDmem p).2.2, fun ht => ?_⟩
      obtain ⟨p, hp⟩ := hrange.ge (show (t : M) ∈ _ from ⟨t.2.1, t.2.2, ht⟩)
      exact ⟨p, Subtype.ext hp⟩) hrim hε₀ hγ hγH hγ0
  have hφV : ∀ p, φ p ∈ V ∧ ((φ p : T) : M) ∈ X₁ := fun p => by
    rcases hφr ⟨p, rfl⟩ with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [← hq]
      exact ⟨hDV ⟨q, rfl⟩, hDX ⟨q, rfl⟩, hDO' ⟨q, rfl⟩⟩
    · rw [← hq]
      exact ⟨hVV'.le (hγX q).2, (hγX q).1⟩
  -- the product over the plane, with straightened heights
  let E := EuclideanSpace ℝ (Fin 2)
  set Q : ball (0 : E) 2 → ℝ := fun x => flatProfile (H (φ x : T) / δ)
  obtain ⟨Φ, hΦ1, hΦ2⟩ := exists_heightStraightening (q := Q)
    (flatProfile.contDiff.continuous.comp ((hHT.comp hφe.continuous).div_const δ))
    fun x => flatProfile.nonneg _
  let σ : Ioo (-1 : ℝ) 1 → ℝ := fun t => ε * t
  have hσ : IsOpenEmbedding σ := (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hlift : ∀ p, Prod.map φ σ (Φ p) ∈ range fun y : X₁ => Ψ y := fun p =>
    hVJ ⟨(hφV _).1, hεJ (by
      show ε * ((Φ p).2 : ℝ) ∈ ball (0 : ℝ) ε
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      exact mul_lt_of_lt_one_right hε (abs_lt.2 (Φ p).2.2))⟩
  choose d hd using hlift
  have hde : IsOpenEmbedding d := .of_comp d hΨ₁ (by
    rw [show (fun y : X₁ => Ψ y) ∘ d = Prod.map φ σ ∘ Φ from funext hd]
    exact (hφe.prodMap hσ).comp Φ.isOpenEmbedding)
  have : Nonempty (ball (0 : E) 2 × Ioo (-1 : ℝ) 1) :=
    ⟨(⟨0, by simp⟩, ⟨0, by norm_num⟩)⟩
  have hι : IsOpenEmbedding fun p : ball (0 : E) 2 × Ioo (-1 : ℝ) 1 => ((p.1 : E), (p.2 : ℝ)) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hg := hX₁.isOpenEmbedding_subtypeVal.comp hde
  set e := (hι.toOpenPartialHomeomorph _).symm.trans (hg.toOpenPartialHomeomorph _)
  have hsrc : e.source = ball (0 : E) 2 ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨x, t⟩
    simp [e, Subtype.exists, and_comm]
  have he : ∀ p : ball (0 : E) 2 × Ioo (-1 : ℝ) 1, e ((p.1 : E), (p.2 : ℝ)) = (d p : M) :=
    fun p => congrArg (fun q => ((d q : X₁) : M))
      ((hι.toOpenPartialHomeomorph _).left_inv (mem_univ p))
  have hsub : ∀ x ∈ e.target, ∃ p, (d p : M) = x := fun x hx => by
    have hs := e.map_target hx
    rw [hsrc] at hs
    exact ⟨(⟨_, hs.1⟩, ⟨_, hs.2⟩), (he _).symm.trans (e.right_inv hx)⟩
  -- the values of the two functions at the points of the chart
  have hval : ∀ p, G (d p : M) = ε * ((Φ p).2 : ℝ) ∧
      min (H (φ p.1 : T)) δ = min (H (d p : M)) δ := fun p => by
    obtain ⟨h1, -, h3⟩ := hΨp _ (d p).2.1
    have hdp : Ψ (d p : M) = (φ (Φ p).1, ε * ((Φ p).2 : ℝ)) := hd p
    rw [hdp] at h1 h3
    rw [hΦ1] at h3
    exact ⟨h1.symm, h3⟩
  have hflat : ∀ p, flatProfile (H (d p : M) / δ) = Q p.1 := fun p => by
    have h := (hval p).2
    rcases lt_or_ge (H (d p : M)) δ with h' | h'
    · rw [min_eq_left h'.le] at h
      rcases min_choice (H (φ p.1 : T)) δ with h'' | h'' <;> rw [h''] at h
      · show _ = flatProfile _; rw [h]
      · exact absurd h h'.ne'
    · rw [min_eq_right h'] at h
      show _ = flatProfile _
      rw [flatProfile.eq_zero ((one_le_div₀ hδ).2 h'),
        flatProfile.eq_zero ((one_le_div₀ hδ).2 (h ▸ min_le_left _ _))]
  have hQ : ∀ x : ball (0 : E) 2,
      (‖(x : E)‖ ^ 2 < 1 ↔ Q x < 1) ∧ (‖(x : E)‖ ^ 2 = 1 ↔ Q x = 1) := fun x => by
    rw [pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq_lt_one_iff₀ (norm_nonneg _),
      ← (hφH x).2, ← (hφH x).1]
    refine ⟨⟨fun h => flatProfile.lt_one (div_pos h hδ), fun h => ?_⟩,
      ⟨fun h => flatProfile.eq_one_iff.2 (div_eq_zero_iff.2 (.inl h)),
        fun h => (div_eq_zero_iff.1 (flatProfile.eq_one_iff.1 h)).resolve_right hδ.ne'⟩⟩
    by_contra h0
    rcases (not_lt.1 h0).lt_or_eq with h0 | h0
    · exact (flatProfile.one_lt (div_neg_of_neg_of_pos h0 hδ)).not_gt h
    · exact h.ne (flatProfile.eq_one_iff.2 (div_eq_zero_iff.2 (.inl h0)))
  set F : M → ℝ := fun y => flatProfile (H y / δ) - compressionProfile (G y / ε)
  have hF : ∀ p, F (d p : M) = Q p.1 - compressionProfile (heightShift
      (compressionHeight (min (‖(p.1 : E)‖ ^ 2) 1)) (compressionHeight (min (Q p.1) 1)) p.2) :=
    fun p => by
      show flatProfile _ - compressionProfile _ = _
      rw [hflat p, (hval p).1, mul_div_cancel_left₀ _ hε.ne', hΦ2]
  have hsign : ∀ p : ball (0 : E) 2 × Ioo (-1 : ℝ) 1, (F (e ((p.1 : E), (p.2 : ℝ))) = 0 ↔
      ‖(p.1 : E)‖ ^ 2 = compressionProfile p.2) ∧ (0 < F (e ((p.1 : E), (p.2 : ℝ))) ↔
      compressionProfile p.2 < ‖(p.1 : E)‖ ^ 2) := fun p => by
    obtain ⟨h1, h2⟩ := profile_compare (sq_nonneg ‖(p.1 : E)‖) (flatProfile.nonneg _)
      (hQ p.1).1 (hQ p.1).2 (abs_lt.2 p.2.2)
    rw [he, hF, sub_eq_zero, sub_pos, h1, h2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have htO : e.target ⊆ O := fun x hx => by
    obtain ⟨p, rfl⟩ := hsub x hx
    exact hXO (d p).2.1
  refine ⟨e, F, ⟨hsrc, htO.trans hOi, fun p hp => ?_⟩, ⟨?_, fun p hp => ?_, fun p hp => ?_,
    fun x hx h0 => ?_⟩, fun p => ?_, fun p hp => ?_, htO⟩
  · rw [hsrc] at hp
    obtain ⟨⟨x, t⟩, rfl⟩ : ∃ q : ball (0 : E) 2 × Ioo (-1 : ℝ) 1, ((q.1 : E), (q.2 : ℝ)) = p :=
      ⟨(⟨_, hp.1⟩, ⟨_, hp.2⟩), rfl⟩
    rw [he, hSO _ (hXO (d (x, t)).2.1), ← (hφH x).1]
    have h := (hval (x, t)).2
    constructor <;> intro h0 <;> rw [h0, min_eq_left hδ.le] at h
    · exact (min_choice _ δ).elim (fun h' => h'.symm.trans h) fun h' =>
        absurd (h'.symm.trans h) hδ.ne'
    · exact (min_choice _ δ).elim (fun h' => (h'.symm.trans h.symm)) fun h' =>
        absurd (h'.symm.trans h.symm) hδ.ne'
  · exact ((flatProfile.contDiff.contMDiff.comp_contMDiffOn
      ((hH.mono htO).div_const δ)).sub (compressionProfile.contDiff.contMDiff.comp_contMDiffOn
        ((hG.mono htO).div_const ε)))
  · rw [hsrc] at hp
    exact (hsign (⟨_, hp.1⟩, ⟨_, hp.2⟩)).1
  · rw [hsrc] at hp
    exact (hsign (⟨_, hp.1⟩, ⟨_, hp.2⟩)).2
  · obtain ⟨p, rfl⟩ := hsub x hx
    exact exists_mfderiv_discFunction_ne_zero hO hOi hG hH hδ hε (hXO (d p).2.1)
      (hXA _ (d p).2.1) (fun _ => hdG' _ (d p).2.2) (sub_eq_zero.1 h0)
  · have h0 : ∀ x : ball (0 : E) 2, e ((x : E), (0 : ℝ)) = ((φ x : T) : M) := fun x => by
      refine (he (x, ⟨0, by norm_num⟩)).trans ?_
      have h1 : (d (x, ⟨0, by norm_num⟩) : M) = ((⟨_, (hφV x).2⟩ : X₁) : M) := by
        refine congrArg (fun y : X₁ => (y : M)) (hΨ₁.injective ((hd _).trans ?_))
        refine Eq.trans ?_ (hΨfix (φ x) (hφV x).2).symm
        refine Prod.ext (congrArg φ (hΦ1 _)) ?_
        show ε * ((Φ (x, _)).2 : ℝ) = 0
        rw [hΦ2, heightShift.eq_of_abs_le 0 (by
          rw [abs_zero]
          exact (compressionHeight.spec ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩).1.1),
          mul_zero, mul_zero]
      exact h1
    rw [h0 ⟨p, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 p.2).trans_lt one_lt_two)⟩,
      hφφ _ p rfl]
  · rw [hsrc] at hp
    obtain ⟨⟨x, t⟩, rfl⟩ : ∃ q : ball (0 : E) 2 × Ioo (-1 : ℝ) 1, ((q.1 : E), (q.2 : ℝ)) = p :=
      ⟨(⟨_, hp.1⟩, ⟨_, hp.2⟩), rfl⟩
    have hm : ∀ a, 0 ≤ a ↔ 0 ≤ min a δ := fun a => (le_min_iff.trans (and_iff_left hδ.le)).symm
    rw [he, hm, ← (hval (x, t)).2, ← hm, le_iff_eq_or_lt, eq_comm, (hφH x).1, (hφH x).2,
      ← le_iff_eq_or_lt]

end Canon

end
