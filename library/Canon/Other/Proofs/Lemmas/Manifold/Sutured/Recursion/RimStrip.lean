import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Small
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeSurface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Mathlib.Analysis.Complex.Circle

/-!
# The strip between a rim circle and a filled suture

An annulus of the edge from a circle of the rim to a filled suture, with the suture function
positive and coherent, is near each of its ends the side on which the imaginary part is negative, or
the suture function positive; sliding along the band shrinks it off a narrow band about the
suture.

## Main definitions

* `Canon.Sutured.Piece.IsRimStrip`

## Main results

* `Canon.Sutured.Piece.IsRimStrip.eventually_mem_inner_iff_im`
* `Canon.Sutured.Piece.IsRimStrip.eventually_eq_of_eq_one`
* `Canon.Sutured.Piece.IsRimStrip.eventually_mem_inner_iff_sign`
* `Canon.Sutured.Piece.IsRimStrip.eventually_exists_squeeze`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The map `c` is an annulus of the edge from a circle of the rim at time zero to filled sutures at
time one, inside of which the map is not one; there the suture function is positive and, near the
circle, the imaginary part is negative. -/
structure IsRimStrip (P : Piece N) (φ : N → ℂ) (c : Circle × ℝ → N) : Prop where
  continuousOn : ContinuousOn c (univ ×ˢ Icc 0 1)
  injOn : InjOn c (univ ×ˢ Icc 0 1)
  mapsTo : MapsTo c (univ ×ˢ Icc 0 1) P.edge
  apply_zero : ∀ θ, φ (c (θ, 0)) = 1
  apply_one : ∀ θ, c (θ, 1) ∈ P.filled
  sign_pos : ∀ θ, ∀ s ∈ Ico (0 : ℝ) 1, 0 < P.sign (c (θ, s))
  ne_one : ∀ θ, ∀ s ∈ Ioo (0 : ℝ) 1, φ (c (θ, s)) ≠ 1
  exists_im_neg : ∃ η > (0 : ℝ), ∀ θ, ∀ s ∈ Ioo 0 η, (φ (c (θ, s))).im < 0

namespace IsRimStrip

variable {P : Piece N} {φ : N → ℂ} {c : Circle × ℝ → N}

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A point of the strip is inside or at an end. -/
theorem mem_cases {y : N} (hy : y ∈ c '' (univ ×ˢ Icc 0 1)) :
    y ∈ c '' (univ ×ˢ Ioo 0 1) ∨ (∃ θ, y = c (θ, 0)) ∨ ∃ θ, y = c (θ, 1) := by
  obtain ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩ := hy
  rcases hs.1.eq_or_lt with h | h
  · exact .inr (.inl ⟨θ, by rw [show s = 0 from h.symm]⟩)
  rcases hs.2.eq_or_lt with h' | h'
  · exact .inr (.inr ⟨θ, by rw [show s = 1 from h']⟩)
  · exact .inl ⟨(θ, s), ⟨mem_univ _, h, h'⟩, rfl⟩

variable (hS : P.IsRimStrip φ c)
include hS

/-- The strip is compact. -/
theorem isCompact : IsCompact (c '' (univ ×ˢ Icc 0 1)) :=
  (isCompact_univ.prod isCompact_Icc).image_of_continuousOn hS.continuousOn

/-- At the far end the suture function is zero. -/
theorem sign_one (θ : Circle) : P.sign (c (θ, 1)) = 0 :=
  (P.filled_subset (hS.apply_one θ)).2

/-- Inside, the suture function is positive. -/
theorem sign_pos_of_mem {y : N} (hy : y ∈ c '' (univ ×ˢ Ioo 0 1)) : 0 < P.sign y := by
  obtain ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩ := hy
  exact hS.sign_pos θ s ⟨hs.1.le, hs.2⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- The inside is open in the edge. -/
theorem exists_isOpen_inner : ∃ O, IsOpen O ∧ P.edge ∩ O = c '' (univ ×ˢ Ioo 0 1) := by
  classical
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have := hι.isManifold
  let d : ℂ → Circle := fun z => Circle.exp (Complex.arg z)
  let U : Set ℂ := {z | ‖z‖ ∈ Ioo (1 : ℝ) 2}
  have hne : ∀ z ∈ U, z ≠ 0 := fun z hz h => by
    simp only [U, mem_ofPred, h, norm_zero, mem_Ioo] at hz
    linarith [hz.1]
  have hd : ∀ z ∈ U, (d z : ℂ) = z / (‖z‖ : ℂ) := fun z hz => by
    rw [eq_div_iff (by simpa using hne z hz), mul_comm, Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hmem : ∀ z ∈ U, (d z, ‖z‖ - 1) ∈ (univ : Set Circle) ×ˢ Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨mem_univ _, by linarith [hz.1], by linarith [hz.2]⟩
  have h0 : P.height (c (1, 0)) = 0 := hS.mapsTo ⟨mem_univ _, le_rfl, zero_le_one⟩
  let G : ℂ → {y // P.height y = 0} := fun z =>
    if h : P.height (c (d z, ‖z‖ - 1)) = 0 then ⟨_, h⟩ else ⟨c (1, 0), h0⟩
  have hG : ∀ z ∈ U, (G z : N) = c (d z, ‖z‖ - 1) := fun z hz => by
    simp only [G, dif_pos (show P.height (c (d z, ‖z‖ - 1)) = 0 from
      hS.mapsTo (prod_mono_right Ioo_subset_Icc_self (hmem z hz)))]
  have hGc : ContinuousOn G U := IsEmbedding.subtypeVal.continuousOn_iff.2 <| ContinuousOn.congr
    (hS.continuousOn.comp (ContinuousOn.prodMk (IsInducing.subtypeVal.continuousOn_iff.2
      ((continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun z hz => by simpa using hne z hz).congr hd)) (by fun_prop))
      fun z hz => prod_mono_right Ioo_subset_Icc_self (hmem z hz)) hG
  have hGi : InjOn G U := fun z hz w hw h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hS.injOn (prod_mono_right Ioo_subset_Icc_self (hmem z hz))
      (prod_mono_right Ioo_subset_Icc_self (hmem w hw)) (by rw [← hG z hz, ← hG w hw, h]))
    have h1' := congrArg Subtype.val (show d z = d w from h1)
    have h2' : ‖z‖ = ‖w‖ := sub_left_inj.1 (show ‖z‖ - 1 = ‖w‖ - 1 from h2)
    rw [hd z hz, hd w hw, h2', div_left_inj' (by simpa using hne w hw)] at h1'
    exact h1'
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (isOpen_image_of_planeCharts hasPlaneCharts_plane
    (hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace)
    ((isOpen_Ioo.preimage continuous_norm) : IsOpen U) hGc hGi)
  refine ⟨O, hO, Subset.antisymm (fun y hy => ?_) ?_⟩
  · obtain ⟨z, hz, hzy⟩ := hOe.le (show (⟨y, hy.1⟩ : {y // P.height y = 0}) ∈ Subtype.val ⁻¹' O
      from hy.2)
    exact ⟨_, hmem z hz, (hG z hz).symm.trans (congrArg Subtype.val hzy)⟩
  · rintro _ ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
    refine ⟨hS.mapsTo ⟨mem_univ _, hs.1.le, hs.2.le⟩, ?_⟩
    set z : ℂ := ((1 + s : ℝ) : ℂ) * (θ : ℂ)
    have hn : ‖z‖ = 1 + s := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hs.1])]
    have hz : z ∈ U := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdz : d z = θ := Circle.ext (by
      rw [hd z hz, hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith [hs.1]))])
    have := hOe.ge (mem_image_of_mem G hz)
    rwa [mem_preimage, hG z hz, hdz, hn, add_sub_cancel_left] at this

/-- A connected part of the edge that meets the inside and not the ends is inside. -/
theorem subset_inner [T2Space N] {T : Set N} (hT : IsPreconnected T) (hTE : T ⊆ P.edge)
    (h0 : ∀ θ, c (θ, 0) ∉ T) (h1 : ∀ θ, c (θ, 1) ∉ T)
    (hne : (T ∩ c '' (univ ×ˢ Ioo 0 1)).Nonempty) : T ⊆ c '' (univ ×ˢ Ioo 0 1) := by
  obtain ⟨O, hO, hOe⟩ := hS.exists_isOpen_inner
  intro y hy
  by_contra hyI
  have hcases : ∀ v ∈ T, v ∈ O ∨ v ∈ (c '' (univ ×ˢ Icc 0 1))ᶜ := fun v hv => by
    by_cases hv' : v ∈ c '' (univ ×ˢ Icc 0 1)
    · rcases mem_cases hv' with h | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
      exacts [Or.inl (hOe.ge h).2, absurd hv (h0 θ), absurd hv (h1 θ)]
    · exact Or.inr hv'
  obtain ⟨w, hwT, hwI⟩ := hne
  obtain ⟨v, hvT, hvO, hvc⟩ := hT O _ hO hS.isCompact.isClosed.isOpen_compl hcases
    ⟨w, hwT, (hOe.ge hwI).2⟩ ⟨y, hy, fun h => by
      rcases mem_cases h with h | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
      exacts [hyI h, h0 θ hy, h1 θ hy]⟩
  exact hvc ((image_mono (prod_mono_right Ioo_subset_Icc_self)) (hOe.le ⟨hTE hvT, hvO⟩))

/-- Where the inside is on one side of a function that is independent of the height and zero at
the ends, it is that side. -/
private theorem eventually_mem_inner_iff [T2Space N] {u : N → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {x : N} (hx : x ∈ closure (c '' (univ ×ˢ Ioo 0 1)))
    (htr : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, u y)) x))
    (hpos : ∀ᶠ y in 𝓝 x, y ∈ c '' (univ ×ˢ Ioo 0 1) → 0 < u y)
    (hzero : ∀ᶠ y in 𝓝 x, ∀ θ, (y = c (θ, 0) ∨ y = c (θ, 1)) → u y = 0) :
    ∀ᶠ y in 𝓝[P.edge] x, (y ∈ c '' (univ ×ˢ Ioo 0 1) ↔ 0 < u y) := by
  obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
    (P.isCompactSide.contMDiff.prodMk_space hu) htr (inter_mem hpos hzero)
  set T := W ∩ (fun y => (P.height y, u y)) ⁻¹' (({0} : Set ℝ) ×ˢ Ioi 0)
  have hT : ∀ y, y ∈ T ↔ y ∈ W ∧ y ∈ P.edge ∧ 0 < u y := fun _ => Iff.rfl
  have hsub : T ⊆ c '' (univ ×ˢ Ioo 0 1) := by
    obtain ⟨w, hwW, hwI⟩ := mem_closure_iff.1 hx W hW hxW
    have hwT : w ∈ T := (hT w).2
      ⟨hwW, hS.mapsTo.image_subset ((image_mono (prod_mono_right Ioo_subset_Icc_self)) hwI),
        (hWU hwW).1 hwI⟩
    refine hS.subset_inner (hbox _ ((convex_singleton 0).prod (convex_Ioi 0))).1
      (fun y hy => ((hT y).1 hy).2.1) (fun θ hθ => ?_) (fun θ hθ => ?_) ⟨w, hwT, hwI⟩
    · exact ((hT _).1 hθ).2.2.ne' ((hWU ((hT _).1 hθ).1).2 θ (Or.inl rfl))
    · exact ((hT _).1 hθ).2.2.ne' ((hWU ((hT _).1 hθ).1).2 θ (Or.inr rfl))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW), self_mem_nhdsWithin]
    with y hy hyE
  exact ⟨fun h => (hWU hy).1 h, fun h => hsub ((hT y).2 ⟨hy, hyE, h⟩)⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The ends are in the closure of the inside. -/
theorem mem_closure_inner (θ : Circle) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    c (θ, s) ∈ closure (c '' (univ ×ˢ Ioo 0 1)) := by
  refine ((hS.continuousOn (θ, s) ⟨mem_univ _, hs⟩).mono
    (prod_mono_right Ioo_subset_Icc_self)).mem_closure_image ?_
  rw [closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
  exact ⟨mem_univ _, hs⟩

/-- At the circle the inside is the side on which the imaginary part is negative. -/
theorem eventually_mem_inner_iff_im [T2Space N] (hφ : P.IsSheet φ) (θ : Circle) :
    ∀ᶠ y in 𝓝[P.edge] c (θ, 0), (y ∈ c '' (univ ×ˢ Ioo 0 1) ↔ (φ y).im < 0) := by
  obtain ⟨η, hη, hneg⟩ := hS.exists_im_neg
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => -(φ y).im := hφ.contMDiff_im.neg
  have htr : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, -(φ y).im))
      (c (θ, 0))) := surjective_mfderiv_clm_comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun v => ⟨(v.1, -v.2), Prod.ext rfl (neg_neg v.2)⟩)
    ((P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im _).mdifferentiableAt (by simp))
    (hφ.transverse _ (hS.mapsTo ⟨mem_univ _, le_rfl, zero_le_one⟩) (hS.apply_zero θ))
  have hfar : ∀ᶠ y in 𝓝 (c (θ, 0)), y ∉ c '' (univ ×ˢ Icc (min η 1) 1) := by
    refine (((isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hS.continuousOn.mono
      (prod_mono_right (Icc_subset_Icc_left (lt_min hη one_pos).le)))).isClosed.isOpen_compl
        ).mem_nhds ?_
    rintro ⟨⟨θ', s⟩, ⟨-, hs⟩, he⟩
    have := (Prod.ext_iff.1 (hS.injOn ⟨mem_univ _, (lt_min hη one_pos).le.trans hs.1, hs.2⟩
      ⟨mem_univ _, le_rfl, zero_le_one⟩ he)).2
    linarith [lt_min hη one_pos, hs.1, show s = 0 from this]
  refine (hS.eventually_mem_inner_iff hu (hS.mem_closure_inner θ ⟨le_rfl, zero_le_one⟩) htr
    (hfar.mono fun y hy => ?_) (hfar.mono fun y hy θ' h => ?_)).mono fun y hy => ?_
  · rintro ⟨⟨θ', s⟩, ⟨-, hs⟩, rfl⟩
    have hlt : s < η := lt_of_not_ge fun h =>
      hy ⟨(θ', s), ⟨mem_univ _, (min_le_left _ _).trans h, hs.2.le⟩, rfl⟩
    linarith [hneg θ' s ⟨hs.1, hlt⟩]
  · rcases h with rfl | rfl
    · simp [hS.apply_zero θ']
    · exact absurd ⟨(θ', 1), ⟨mem_univ _, min_le_right _ _, le_rfl⟩, rfl⟩ hy
  · rw [hy, neg_pos]

/-- Near the circle the rim is the circle. -/
theorem eventually_eq_of_eq_one [T2Space N] (hφ : P.IsSheet φ) (θ : Circle) :
    ∀ᶠ y in 𝓝[P.edge] c (θ, 0), φ y = 1 → ∃ θ', y = c (θ', 0) := by
  obtain ⟨O, hOi, hO, hxO⟩ := eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hS.eventually_mem_inner_iff_im hφ θ))
  have hflat : ∀ᶠ y in 𝓝 (c (θ, 0)), ∀ θ', y ≠ c (θ', 1) := by
    filter_upwards [(isOpen_ne.preimage P.continuous_sign).mem_nhds
      (show P.sign (c (θ, 0)) ≠ 0 from (hS.sign_pos θ 0 ⟨le_rfl, one_pos⟩).ne')] with y hy θ' h
    exact hy (h ▸ hS.sign_one θ')
  obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
    (P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im)
    (hφ.transverse _ (hS.mapsTo ⟨mem_univ _, le_rfl, zero_le_one⟩) (hS.apply_zero θ))
    (inter_mem (hO.mem_nhds hxO) hflat)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW), self_mem_nhdsWithin]
    with y hy hyE h1
  have hcl := (hbox _ ((convex_singleton 0).prod (convex_Iio 0))).2 y hy (by
    rw [closure_prod_eq, closure_singleton, closure_Iio]
    exact ⟨hyE, by simp [h1]⟩)
  have hsub : W ∩ (fun y => (P.height y, (φ y).im)) ⁻¹' ({0} ×ˢ Iio 0) ⊆
      c '' (univ ×ˢ Icc 0 1) := fun z hz => image_mono (prod_mono_right Ioo_subset_Icc_self)
    ((hOi z (hWU hz.1).1 hz.2.1).2 hz.2.2)
  have hys := hS.isCompact.isClosed.closure_subset_iff.2 hsub hcl
  rcases mem_cases hys with ⟨⟨θ', s⟩, ⟨-, hs⟩, rfl⟩ | h | ⟨θ', h⟩
  exacts [absurd h1 (hS.ne_one θ' s hs), h, absurd h ((hWU hy).2 θ')]

/-- At the suture the inside is the side on which the suture function is positive. -/
theorem eventually_mem_inner_iff_sign [T2Space N] (θ : Circle) :
    ∀ᶠ y in 𝓝[P.edge] c (θ, 1), (y ∈ c '' (univ ×ˢ Ioo 0 1) ↔ 0 < P.sign y) := by
  have hx := hS.mapsTo (show (θ, (1 : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 from
    ⟨mem_univ _, zero_le_one, le_rfl⟩)
  have htr := P.transverse _ hx (by rw [hS.sign_one θ, abs_zero]; exact zero_le_one)
  refine hS.eventually_mem_inner_iff P.contMDiff_sign
    (hS.mem_closure_inner θ ⟨zero_le_one, le_rfl⟩) htr
    (.of_forall fun y hy => hS.sign_pos_of_mem hy) ?_
  have hfar : ∀ᶠ y in 𝓝 (c (θ, 1)), y ∉ c '' (univ ×ˢ {0}) := by
    refine (((isCompact_univ.prod isCompact_singleton).image_of_continuousOn (hS.continuousOn.mono
      (prod_mono_right (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩)))).isClosed.isOpen_compl
        ).mem_nhds ?_
    rintro ⟨⟨θ', s⟩, ⟨-, rfl⟩, he⟩
    exact zero_ne_one (Prod.ext_iff.1 (hS.injOn ⟨mem_univ _, le_rfl, zero_le_one⟩
      ⟨mem_univ _, zero_le_one, le_rfl⟩ he)).2
  filter_upwards [hfar] with y hy θ' h
  rcases h with rfl | rfl
  · exact absurd ⟨(θ', 0), ⟨mem_univ _, rfl⟩, rfl⟩ hy
  · exact hS.sign_one θ'

variable [T2Space N]

/-- A slide along the band shrinks the strip off each narrow band about the suture. -/
theorem eventually_exists_squeeze : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ q : N → N,
    ContinuousOn q (c '' (univ ×ˢ Icc 0 1)) ∧ InjOn q (c '' (univ ×ˢ Icc 0 1)) ∧
      q '' (c '' (univ ×ˢ Icc 0 1)) = {y ∈ c '' (univ ×ˢ Icc 0 1) | d ≤ P.sign y} ∧
      (∀ θ, q (c (θ, 0)) = c (θ, 0)) ∧
      ∀ y ∈ c '' (univ ×ˢ Icc 0 1), P.sign (q y) = d ↔ y ∈ c '' (univ ×ˢ {1}) := by
  obtain ⟨Φ, V, h0, hadd, hΦ, -, hBV, hlin⟩ := P.exists_bandFlow
  have hΦc : Continuous fun p : ℝ × N => Φ p.1 p.2 := hΦ.continuous
  obtain ⟨O, hO, hOe⟩ := hS.exists_isOpen_inner
  have hvc : ContinuousOn (fun θ : Circle => P.sign (c (θ, 0))) univ :=
    (P.continuous_sign.comp_continuousOn (hS.continuousOn.comp
      (Continuous.prodMk_left (0 : ℝ)).continuousOn
      fun θ _ => ⟨mem_univ θ, le_rfl, zero_le_one⟩))
  obtain ⟨θ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hvc
  set m := P.sign (c (θ₀, 0))
  have hm : 0 < m := hS.sign_pos θ₀ 0 ⟨le_rfl, one_pos⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (m / 3) (1 / 3) by positivity)] with d hd
  obtain ⟨hd0, hd⟩ := hd
  have hdm : 3 * d < m := by linarith [hd.trans_le (min_le_left (m / 3) (1 / 3))]
  have hd1 : 3 * d < 1 := by linarith [hd.trans_le (min_le_right (m / 3) (1 / 3))]
  have hv : ∀ y ∈ c '' (univ ×ˢ Icc 0 1), 0 ≤ P.sign y := fun y hy => by
    rcases mem_cases hy with h | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
    exacts [(hS.sign_pos_of_mem h).le, (hS.sign_pos θ 0 ⟨le_rfl, one_pos⟩).le,
      (hS.sign_one θ).ge]
  -- the orbit of a point of the edge between two narrow levels
  have horb : ∀ y ∈ P.edge, ∀ r, |P.sign y| ≤ 1 → |P.sign y + r| ≤ 1 →
      ∀ s ∈ uIcc 0 r, Φ s y ∈ P.edge ∧ P.sign (Φ s y) = P.sign y + s := by
    intro y hy r h1 h2 s hs
    obtain ⟨h, h'⟩ := hlin y (min 0 r) (max 0 r) ⟨min_le_left _ _, le_max_left _ _⟩
      (fun v hv' ⟨he, he'⟩ => hBV ⟨he.trans hy, by
        rw [he', abs_le] at *
        rcases mem_uIcc.1 (show v ∈ uIcc 0 r from hv') with ⟨u, w⟩ | ⟨u, w⟩ <;> constructor <;>
          linarith⟩) s hs
    exact ⟨h.trans hy, h'⟩
  -- a slide between nonnegative levels stays in the strip
  have hstay : ∀ y ∈ c '' (univ ×ˢ Icc 0 1), ∀ r, P.sign y ≤ 2 * d →
      0 ≤ P.sign y + r → P.sign y + r ≤ 2 * d →
      Φ r y ∈ c '' (univ ×ˢ Icc 0 1) := by
    intro y hy r h2 h3 h4
    have hyE : y ∈ P.edge := hS.mapsTo.image_subset hy
    have hy0 := hv y hy
    rcases eq_or_ne r 0 with rfl | hr
    · rwa [h0]
    have hlev := horb y hyE r (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    set I := Ioo (min 0 r) (max 0 r)
    have hI : closure I = uIcc 0 r := closure_Ioo (min_lt_max.2 hr.symm).ne
    have hIpos : ∀ s ∈ I, 0 < P.sign y + s ∧ P.sign y + s < 3 * d := by
      rintro s ⟨u, w⟩
      rcases le_total 0 r with h | h
      · rw [min_eq_left h] at u; rw [max_eq_right h] at w; constructor <;> linarith
      · rw [min_eq_right h] at u; rw [max_eq_left h] at w; constructor <;> linarith
    have hγ : Continuous fun s => Φ s y :=
      hΦc.comp (continuous_id.prodMk continuous_const)
    have hnear : ∀ᶠ z in 𝓝[P.edge] y, 0 < P.sign z → z ∈ c '' (univ ×ˢ Ioo 0 1) := by
      rcases mem_cases hy with h | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hOe.ge h).2), self_mem_nhdsWithin]
          with z hz hzE _ using hOe.le ⟨hzE, hz⟩
      · linarith [show m ≤ P.sign (c (θ, 0)) from hmin (mem_univ θ)]
      · exact (hS.eventually_mem_inner_iff_sign θ).mono fun z hz => hz.2
    have := mem_closure_iff_nhdsWithin_neBot.1 (hI.ge left_mem_uIcc)
    have htend : Tendsto (fun s => Φ s y) (𝓝[I] 0) (𝓝[P.edge] y) :=
      tendsto_nhdsWithin_iff.2 ⟨((hγ.tendsto' 0 y (h0 y)).mono_left
        nhdsWithin_le_nhds), eventually_mem_nhdsWithin.mono fun s hs =>
          (hlev s (hI.le (subset_closure hs))).1⟩
    obtain ⟨s, hs, hsI⟩ := ((htend.eventually hnear).and self_mem_nhdsWithin).exists
    have hsub : (fun s => Φ s y) '' I ⊆ c '' (univ ×ˢ Ioo 0 1) := by
      refine hS.subset_inner (isPreconnected_Ioo.image _ hγ.continuousOn)
        (image_subset_iff.2 fun u hu => (hlev u (hI.le (subset_closure hu))).1) ?_ ?_
        ⟨_, mem_image_of_mem _ hsI, hs ?_⟩
      · rintro θ ⟨u, hu, he⟩
        have := (hlev u (hI.le (subset_closure hu))).2
        rw [show Φ u y = c (θ, 0) from he] at this
        linarith [(hIpos u hu).2, show m ≤ P.sign (c (θ, 0)) from hmin (mem_univ θ)]
      · rintro θ ⟨u, hu, he⟩
        have := (hlev u (hI.le (subset_closure hu))).2
        rw [show Φ u y = c (θ, 1) from he, hS.sign_one θ] at this
        linarith [(hIpos u hu).1]
      · rw [(hlev s (hI.le (subset_closure hsI))).2]
        exact (hIpos s hsI).1
    exact hS.isCompact.isClosed.closure_subset_iff.2
      (hsub.trans (image_mono (prod_mono_right Ioo_subset_Icc_self)))
      (image_closure_subset_closure_image hγ ⟨r, hI.ge right_mem_uIcc, rfl⟩)
  -- the slide
  let a : ℝ → ℝ := fun v => max 0 ((2 * d - v) / 2)
  let q : N → N := fun y => Φ (a (P.sign y)) y
  have hq : ∀ y ∈ c '' (univ ×ˢ Icc 0 1), q y ∈ c '' (univ ×ˢ Icc 0 1) ∧
      P.sign (q y) = P.sign y + a (P.sign y) := fun y hy => by
    rcases le_or_gt (2 * d) (P.sign y) with h | h
    · simp only [q, a, max_eq_left (show (2 * d - P.sign y) / 2 ≤ 0 by linarith),
        h0, add_zero, and_true, hy]
    have ha : a (P.sign y) = (2 * d - P.sign y) / 2 := max_eq_right (by linarith)
    have := hv y hy
    exact ⟨hstay y hy _ h.le (by rw [ha]; linarith) (by rw [ha]; linarith),
      (horb y (hS.mapsTo.image_subset hy) (a (P.sign y)) (abs_le.2 ⟨by linarith, by linarith⟩)
        (by rw [ha, abs_le]; constructor <;> linarith) _ right_mem_uIcc).2⟩
  refine ⟨q, ?_, fun y hy z hz he => ?_, Subset.antisymm ?_ ?_, fun θ => ?_, fun y hy => ?_⟩
  · exact (hΦc.comp ((continuous_const.max
      ((continuous_const.sub P.continuous_sign).div_const 2)).prodMk
        continuous_id)).continuousOn
  · have := congrArg (fun w => P.sign w) he
    simp only [(hq y hy).2, (hq z hz).2, a] at this
    have hvz : P.sign y = P.sign z := by
      rcases max_cases (0 : ℝ) ((2 * d - P.sign y) / 2) with ⟨e, u⟩ | ⟨e, u⟩ <;>
        rcases max_cases (0 : ℝ) ((2 * d - P.sign z) / 2) with ⟨e', u'⟩ | ⟨e', u'⟩ <;>
        linarith
    have he' := congrArg (Φ (-a (P.sign z))) he
    simp only [q, hvz, ← hadd, neg_add_cancel, h0] at he'
    exact he'
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(hq y hy).1, ?_⟩
    rw [(hq y hy).2]
    have := hv y hy
    linarith [le_max_right 0 ((2 * d - P.sign y) / 2)]
  · rintro y ⟨hy, hyd⟩
    rcases le_or_gt (2 * d) (P.sign y) with h | h
    · refine ⟨y, hy, ?_⟩
      simp only [q, a, max_eq_left (show (2 * d - P.sign y) / 2 ≤ 0 by linarith), h0]
    set r := P.sign y - 2 * d
    have hx := hstay y hy r h.le (by linarith) (by linarith)
    have hxv := (horb y (hS.mapsTo.image_subset hy) r (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) _ right_mem_uIcc).2
    refine ⟨_, hx, ?_⟩
    simp only [q, a, hxv, max_eq_right (show 0 ≤ (2 * d - (P.sign y + r)) / 2 by linarith),
      ← hadd]
    rw [show (2 * d - (P.sign y + r)) / 2 + r = 0 by ring, h0]
  · simp only [q, a, max_eq_left (show (2 * d - P.sign (c (θ, 0))) / 2 ≤ 0 by
      linarith [show m ≤ P.sign (c (θ, 0)) from hmin (mem_univ θ)]), h0]
  · rw [(hq y hy).2]
    refine ⟨fun h => ?_, ?_⟩
    · have h0' : P.sign y ≤ 0 := by
        rcases max_cases (0 : ℝ) ((2 * d - P.sign y) / 2) with ⟨e, u⟩ | ⟨e, u⟩ <;>
          simp only [a, e] at h <;> linarith
      rcases mem_cases hy with h' | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
      exacts [absurd (hS.sign_pos_of_mem h') h0'.not_gt,
        absurd (hS.sign_pos θ 0 ⟨le_rfl, one_pos⟩) h0'.not_gt, ⟨(θ, 1), ⟨trivial, rfl⟩, rfl⟩]
    · rintro ⟨⟨θ, s⟩, ⟨-, rfl : s = 1⟩, rfl⟩
      simp only [a, hS.sign_one θ, zero_add, sub_zero]
      rw [max_eq_right (by linarith)]
      ring

end IsRimStrip

end Canon.Sutured.Piece

end
