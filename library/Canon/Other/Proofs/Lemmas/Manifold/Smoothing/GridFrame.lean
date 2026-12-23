import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.DiscFamily
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgeDiscModel
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgeTwist
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridCover
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridDiscLift

/-!
# The frame map of the grid

Given thickened discs in the line times the torus whose rims are moved inside the collars of the
edges, the chart of the walls after the motions of the rims and the lifted discs make one injective
map near the frontiers of the pieces and the ends: the identity on the ends, the chart near the
axis, at a bounded distance from the identity.

## Main results

* `Canon.Smoothing.exists_gridFrame`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The complex number with the coordinates of a point of the plane. -/
theorem planeOfComplex_symm_apply (v : E2) : planeOfComplex.symm v = ⟨v 0, v 1⟩ := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp [planeOfComplex]

variable {a b : ℝ}

/-- A point of a band is the collar point of its level and its direction. -/
theorem exists_collarPoint_eq (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2) {x : E3}
    (hx : x ∈ edgeBand a b) :
    ‖(‖sliceVector x‖⁻¹ • (⟨sliceVector x 0, sliceVector x 1⟩ : ℂ))‖ = 1 ∧
      (|x 2| < 1 / 8 → ((1 + 4 * x 2) •
          (‖sliceVector x‖⁻¹ • (⟨sliceVector x 0, sliceVector x 1⟩ : ℂ)), edgeLevel a b x) ∈
        collarDomain ∧
      collarPoint a b ((1 + 4 * x 2) •
          (‖sliceVector x‖⁻¹ • (⟨sliceVector x 0, sliceVector x 1⟩ : ℂ)),
          edgeLevel a b x) = x) := by
  have hv := sliceVector_ne_zero ha ha' hb hb' hx
  rw [← planeOfComplex_symm_apply]
  have hn : ‖‖sliceVector x‖⁻¹ • planeOfComplex.symm (sliceVector x)‖ = 1 := by
    rw [norm_smul, LinearIsometryEquiv.norm_map, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  refine ⟨hn, fun h2 => ⟨⟨?_, hx.1.2.2.2, hx.2⟩, ?_⟩⟩
  · obtain ⟨h3, h4⟩ := abs_lt.1 h2
    show 1 / 2 < ‖_‖ ∧ ‖_‖ < 3 / 2
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith
  · rw [collarPoint]
    simp only [map_smul, LinearIsometryEquiv.apply_symm_apply]
    exact edgeCollar_edgeCoord ha ha' hb hb' hx

variable [ChartedSpace E3 holeFreeTorus] {W : ∀ k, CellWall (cellMap k)}

/-- A thickened disc with its rim in the collar of an edge lifts, the rim by the chart of the
walls. -/
theorem exists_gridDisc_lift (k : Fin 2 → ℤ) (j : Fin 2) {T : ℝ → ℂ ≃ₜ ℂ}
    (hT : Continuous fun p : ℝ × ℂ => T p.1 p.2) {s η δ : ℝ} (hη : 0 < η) (hη' : η < 1)
    {disc : ℂ × ℝ → holeFreeTorus} (hdc : ContinuousOn disc (closedBall 0 1 ×ˢ Icc (-1) 1))
    (hrim : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ r ∈ Icc 0 η, ∀ u ∈ Icc (-1 : ℝ) 1,
      (T r ((1 + δ * u) • θ), s * r) ∈ collarDomain ∧
        disc ((1 - r) • θ, u) = gridCollar W k j (T r ((1 + δ * u) • θ), s * r)) :
    ∃ L : ℂ × ℝ → E3, ContinuousOn L (closedBall 0 1 ×ˢ Icc (-1) 1) ∧
      MapsTo L (closedBall 0 1 ×ˢ Icc (-1) 1) holeFree ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, holeQuot (L p) = disc p) ∧
      ∀ θ : ℂ, ‖θ‖ = 1 → ∀ r ∈ Icc 0 η, ∀ u ∈ Icc (-1 : ℝ) 1,
        L ((1 - r) • θ, u) = gridChart gridCentre W (edgePlace k j
          (collarPoint (W k).width (W (k + Pi.single j 1)).width
            (T r ((1 + δ * u) • θ), s * r))) := by
  set a := (W k).width
  set b := (W (k + Pi.single j 1)).width
  set A := sphere (0 : ℂ) 1 ×ˢ Icc 0 η ×ˢ Icc (-1 : ℝ) 1
  set f := fun q : ℂ × ℝ × ℝ => (T q.2.1 ((1 + δ * q.2.2) • q.1), s * q.2.1)
  have hmem : MapsTo f A collarDomain := fun q hq =>
    (hrim q.1 (mem_sphere_zero_iff_norm.1 hq.1) q.2.1 hq.2.1 q.2.2 hq.2.2).1
  have hf : ContinuousOn f A := ((hT.comp (f := fun q : ℂ × ℝ × ℝ =>
    (q.2.1, (1 + δ * q.2.2) • q.1)) (by fun_prop)).prodMk (by fun_prop)).continuousOn
  have hcol : ContinuousOn (fun q => edgePlace k j (collarPoint a b (f q))) A :=
    (edgePlaceDiffeomorph k j).continuous.comp_continuousOn ((continuousOn_collarPoint
      (W k).width_pos (width_le_half k) (W _).width_pos (width_le_half _)).comp hf hmem)
  have hg : ContinuousOn (gridChart gridCentre W) (gridDomain gridCentre W) :=
    continuousOn_of_forall_continuousAt fun x hx =>
      continuousAt_gridChart gridCentre_pairwise W hx
  exact exists_disc_lift (G := fun q => gridChart gridCentre W (edgePlace k j
    (collarPoint a b (f q)))) hdc hη hη' (hg.comp hcol fun q hq =>
      (edgePlace_mem_of_mem_edgeBand W k j (collarPoint_spec (W k).width_pos (width_le_half k)
        (W _).width_pos (width_le_half _) (hmem hq)).1).1)
    (fun q hq => gridChart_edgePlace_collarPoint_mem k j (hmem hq))
    fun θ hθ r hr u hu => (hrim θ hθ r hr u hu).2

/-- Away from a band at its rim the level on a disc is large. -/
theorem le_level_disc {H : holeFreeTorus → ℝ}
    (hH : ∀ x ∈ holeFree, H (holeQuot x) = gridLevel gridCentre W x) (k : Fin 2 → ℤ) (j : Fin 2)
    {T : ℝ → ℂ ≃ₜ ℂ} {s η δ μ : ℝ} (hs : 0 < s) (hη : η < 1 / 2) (hμ : μ ≤ s * η)
    {disc : ℂ × ℝ → holeFreeTorus}
    (hrim : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ r ∈ Icc 0 η, ∀ u ∈ Icc (-1 : ℝ) 1,
      (T r ((1 + δ * u) • θ), s * r) ∈ collarDomain ∧
        disc ((1 - r) • θ, u) = gridCollar W k j (T r ((1 + δ * u) • θ), s * r))
    (hdeep : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖p.1‖ < 1 - η → s * η < H (disc p))
    {q : ℂ × ℝ} (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) (hqn : ‖q.1‖ ≤ 1 - μ / s) :
    μ ≤ H (disc q) := by
  by_cases hq1 : ‖q.1‖ < 1 - η
  · linarith [hdeep q hq hq1]
  have hne : ‖q.1‖ ≠ 0 := by linarith
  set θ := (‖q.1‖⁻¹ : ℝ) • q.1
  have hθ : ‖θ‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
  have hq' : q = ((1 - (1 - ‖q.1‖)) • θ, q.2) := by
    rw [sub_sub_cancel, smul_inv_smul₀ hne]
  have hr : 1 - ‖q.1‖ ∈ Icc 0 η :=
    ⟨by linarith [mem_closedBall_zero_iff.1 hq.1], by linarith⟩
  obtain ⟨hdom, heq⟩ := hrim θ hθ _ hr q.2 hq.2
  rw [hq', heq, gridCollar, hH _ (gridChart_edgePlace_collarPoint_mem _ _ hdom),
    gridLevel_gridCollar _ _ hdom]
  have : μ / s ≤ 1 - ‖q.1‖ := by linarith
  rw [div_le_iff₀ hs] at this
  linarith

/-- The frame map: near the frontiers of the pieces and the ends an injective continuous map at a
bounded distance from the identity, which keeps the slab between the ends, is the identity on the
ends and near the axis is the chart of the walls. -/
theorem exists_gridFrame (hW : IsPeriodicWalls W) {H : holeFreeTorus → ℝ}
    (hH : ∀ x ∈ holeFree, H (holeQuot x) = gridLevel gridCentre W x)
    (d : ∀ c : (Fin 2 → Fin 2) × Fin 2, RimDisc H (gridCollar W (edgeRep c.1) c.2))
    (hdisj : Pairwise (Disjoint on fun c => (d c).e '' (closedBall 0 1 ×ˢ Icc (-1) 1))) :
    ∃ (U : Set E3) (g : E3 → E3) (C : ℝ), IsOpen U ∧ (∀ i, frontier (gridPiece i) ⊆ U) ∧
      {x | 4 ≤ |x 0|} ⊆ U ∧ ContinuousOn g U ∧ InjOn g U ∧ (∀ x, 4 ≤ |x 0| → g x = x) ∧
      (∀ x ∈ U, |x 0| ≤ 4 → |g x 0| ≤ 4) ∧ (∀ x ∈ U, ‖g x - x‖ ≤ C) ∧
      ∀ x, Cone.planeProj x = 0 → g =ᶠ[𝓝 x] gridChart gridCentre W := by
  classical
  set T := fun c => (d c).T
  set K := fun c => (d c).K
  set s := fun c => (d c).c
  set η := fun c => (d c).η
  set δ := fun c => (d c).δ
  set disc := fun c => (d c).e
  have hs : ∀ c, 0 < s c ∧ s c ≤ 1 := fun c => ⟨(d c).c_pos, (d c).c_le⟩
  have hη : ∀ c, 0 < η c ∧ η c < 1 / 2 := fun c => ⟨(d c).η_pos, (d c).η_lt⟩
  have hδ : ∀ c, 0 < δ c ∧ δ c < 1 / 2 := fun c => ⟨(d c).δ_pos, (d c).δ_lt⟩
  have hwl : ∀ k, (W k).width ≤ 1 / 2 := fun k => width_le_half k
  -- the classes, a common level and the motions of all edges
  choose cls shift hcls using exists_edgeRep
  let cl : (Fin 2 → ℤ) → Fin 2 → (Fin 2 → Fin 2) × Fin 2 := fun k j => (cls k, j)
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_min_image Finset.univ (fun c => s c * η c)
    Finset.univ_nonempty
  set μ := s c₀ * η c₀
  have hμ : 0 < μ := mul_pos (hs c₀).1 (hη c₀).1
  have hμle : ∀ c, μ ≤ s c * η c := fun c => hc₀ c (Finset.mem_univ c)
  have hμ2 : μ < 1 / 2 :=
    (mul_le_of_le_one_left (hη c₀).1.le (hs c₀).2).trans_lt (hη c₀).2
  obtain ⟨τ, hτc, hτi, hτm, hτl, hτlow, hτf, hτb⟩ := exists_edgeTwist W
    (T := fun k j r => T (cl k j) (r / s (cl k j))) (K := fun k j => K (cl k j))
    (ε := μ / 2) (fun k j => (d (cl k j)).continuous_T.comp
      ((continuous_fst.div_const _).prodMk continuous_snd))
    (fun k j => (d (cl k j)).isCompact_K) (fun k j => (d (cl k j)).norm_mem)
    (fun k j r => (d (cl k j)).T_eq_self _) (half_pos hμ) fun k j r hr => by
      refine (d (cl k j)).T_of_le _ ?_
      rw [div_le_iff₀ (hs _).1]
      linarith [hμle (cl k j)]
  -- the lifts of the discs
  choose L hLc hLm hLe hLrim using fun c : (Fin 2 → Fin 2) × Fin 2 =>
    exists_gridDisc_lift (edgeRep c.1) c.2 (d c).continuous_T (hη c).1 (by linarith [(hη c).2])
      (d c).continuousOn (d c).rim
  -- the models of the slabs
  have hη' : ∀ c, 0 < μ / s c ∧ μ / s c ≤ η c ∧ μ / s c < 1 / 2 := fun c => by
    have h : μ / s c ≤ η c := by rw [div_le_iff₀ (hs c).1]; linarith [hμle c]
    exact ⟨div_pos hμ (hs c).1, h, h.trans_lt (hη c).2⟩
  choose Φ hΦc hΦi hΦm hΦlow hΦdeep using fun c : (Fin 2 → Fin 2) × Fin 2 =>
    exists_edgeDiscModel (a := (W (edgeRep c.1)).width)
      (b := (W (edgeRep c.1 + Pi.single c.2 1)).width) (W _).width_pos (hwl _) (W _).width_pos
      (hwl _) ⟨(hη' c).1, (hη' c).2.2⟩ (μ := μ) ⟨hμ, by linarith⟩ (d := δ c)
      ⟨(hδ c).1, by linarith [(hδ c).2]⟩
  let S : (Fin 2 → ℤ) → Fin 2 → Set E3 := fun k j =>
    edgeSlab (W k).width (W (k + Pi.single j 1)).width (δ (cl k j))
  have hwidth : ∀ k j, (W k).width = (W (edgeRep (cls k))).width ∧
      (W (k + Pi.single j 1)).width = (W (edgeRep (cls k) + Pi.single j 1)).width := fun k j =>
    ⟨(congrArg (fun l => (W l).width) (hcls k)).trans (hW _ _).1,
      (congrArg (fun l => (W (l + Pi.single j 1)).width) (hcls k)).trans (hW.width_single _ _ j)⟩
  have hSd : ∀ k j, S k j ⊆ edgeDomain (W k).width (W (k + Pi.single j 1)).width := fun k j =>
    edgeSlab_subset_edgeDomain (by linarith [(hδ (cl k j)).2])
  have hSm : ∀ k j, ∀ p ∈ S k j, p ∈ {x : E3 | 0 < x 1 ∧ x 1 < 5 ∧ |x 2| ≤ δ (cl k j) / 4 ∧
      0 ≤ edgeLevel (W (edgeRep (cls k))).width
        (W (edgeRep (cls k) + Pi.single j 1)).width x} := fun k j p hp => by
    refine ⟨hp.1, hp.2.1, hp.2.2.1.le, ?_⟩
    rw [← (hwidth k j).1, ← (hwidth k j).2]
    exact hp.2.2.2.le
  let D : (Fin 2 → ℤ) → Fin 2 → E3 → E3 := fun k j p =>
    L (cl k j) (Φ (cl k j) p) + sideVec (shift k)
  have hDq : ∀ k j, ∀ p ∈ S k j,
      D k j p ∈ holeFree ∧ holeQuot (D k j p) = disc (cl k j) (Φ (cl k j) p) := fun k j p hp => by
    have hq := hΦm (cl k j) (hSm k j p hp)
    exact ⟨add_sideVec_mem_holeFree_iff.2 (hLm _ hq),
      (holeQuot_add_sideVec _ _).trans (hLe _ _ hq)⟩
  set U₁ := gridDomain gridCentre W ∩ {x | roundLevel gridCentre W x < μ}
  set U₂ := ⋃ k, ⋃ j, edgePlace k j '' S k j
  have hU₁sub : U₁ ⊆ gridDomain gridCentre W ∩ {x | roundLevel gridCentre W x < 1} :=
    fun x hx => ⟨hx.1, show roundLevel gridCentre W x < 1 by
      linarith [show roundLevel gridCentre W x < μ from hx.2]⟩
  -- the overlap
  have hover : ∀ k j, ∀ p ∈ S k j, edgePlace k j p ∈ U₁ →
      gridChart gridCentre W (τ (edgePlace k j p)) = D k j p := by
    intro k j p hp hU
    set a := (W k).width
    set b := (W (k + Pi.single j 1)).width
    set c := cl k j
    set l := edgeLevel a b p
    have hl0 : 0 < l := hp.2.2.2
    have hlμ : l < μ := by
      have h : roundLevel gridCentre W (edgePlace k j p) < μ := hU.2
      rwa [roundLevel_edgePlace W k j hp.1 hp.2.1
        (hp.2.2.1.trans_le (by linarith [(hδ c).2]))] at h
    have hband : p ∈ edgeBand a b := ⟨hSd k j hp, show l < 1 by linarith⟩
    obtain ⟨hn, hcol⟩ := exists_collarPoint_eq (W k).width_pos (hwl k) (W _).width_pos (hwl _) hband
    obtain ⟨hdom, hpt⟩ := hcol (hp.2.2.1.trans (by linarith [(hδ c).2]))
    set θ : ℂ := ‖sliceVector p‖⁻¹ • (⟨sliceVector p 0, sliceVector p 1⟩ : ℂ)
    have hr : l / s c ∈ Icc 0 (η c) := ⟨(div_pos hl0 (hs c).1).le, by
      rw [div_le_iff₀ (hs c).1]; linarith [hμle c]⟩
    have hu : 4 * p 2 / δ c ∈ Icc (-1 : ℝ) 1 := by
      obtain ⟨u1, u2⟩ := abs_lt.1 hp.2.2.1
      rw [mem_Icc, le_div_iff₀ (hδ c).1, div_le_iff₀ (hδ c).1]
      constructor <;> linarith
    have hz : (1 + δ c * (4 * p 2 / δ c)) • θ = (1 + 4 * p 2) • θ := by
      rw [mul_div_cancel₀ _ (hδ c).1.ne']
    have hΦ : Φ c p = ((1 - l / s c) • θ, 4 * p 2 / δ c) := by
      rw [hΦlow c p (hSm k j p hp) (by rw [← (hwidth k j).1, ← (hwidth k j).2]; exact hlμ.le),
        ← (hwidth k j).1, ← (hwidth k j).2]
      congr 2
      field_simp
      ring
    show _ = L c (Φ c p) + sideVec (shift k)
    rw [hΦ, hLrim c θ hn _ hr _ hu, hz, mul_div_cancel₀ _ (hs c).1.ne', ← hW.gridChart_add_sideVec,
      ← edgePlace_add_two_mul, ← (hwidth k j).1, ← (hwidth k j).2, ← hcls k]
    conv_lhs => rw [← hpt, hτf k j _ hdom]
  -- the map
  let g : E3 → E3 := fun x =>
    if x ∈ U₁ then gridChart gridCentre W (τ x)
    else if h : ∃ k j p, p ∈ S k j ∧ edgePlace k j p = x then
      D h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
    else x
  have hg₁ : ∀ x ∈ U₁, g x = gridChart gridCentre W (τ x) := fun x hx => if_pos hx
  have hg₂ : ∀ k j, ∀ p ∈ S k j, g (edgePlace k j p) = D k j p := fun k j p hp => by
    by_cases hU : edgePlace k j p ∈ U₁
    · rw [hg₁ _ hU, hover k j p hp hU]
    have h : ∃ k' j' p', p' ∈ S k' j' ∧ edgePlace k' j' p' = edgePlace k j p := ⟨k, j, p, hp, rfl⟩
    simp only [g, if_neg hU, dif_pos h]
    obtain ⟨hp', he⟩ := h.choose_spec.choose_spec.choose_spec
    generalize h.choose_spec.choose_spec.choose = p' at hp' he ⊢
    generalize h.choose_spec.choose = j' at hp' he ⊢
    generalize h.choose = k' at hp' he ⊢
    obtain ⟨rfl, rfl⟩ := eq_of_edgePlace_eq (W k').width_pos (hwl _) (W _).width_pos (hwl _)
      (W k).width_pos (hwl _) (W _).width_pos (hwl _) (hSd k' j' hp') (hSd k j hp) he
    rw [edgePlace_injective _ _ he]
  have hU₁o : IsOpen U₁ := (isOpen_gridDomain W).inter
    (isOpen_lt (contDiff_roundLevel gridCentre_pairwise W).continuous continuous_const)
  have hplace : ∀ k j, IsOpen (edgePlace k j '' S k j) := fun k j =>
    (edgePlaceDiffeomorph k j).toHomeomorph.isOpenMap _
      (isOpen_edgeSlab (W k).width_pos (hwl _) (W _).width_pos (hwl _))
  have hlev₁ : ∀ x ∈ U₁,
      gridLevel gridCentre W (g x) = roundLevel gridCentre W x := fun x hx => by
    rw [hg₁ x hx, gridLevel_gridChart gridCentre_pairwise W (hτm (hU₁sub hx)).1,
      hτl x (hU₁sub hx)]
  have hlev₂ : ∀ k j, ∀ p ∈ S k j, edgePlace k j p ∉ U₁ →
      μ ≤ gridLevel gridCentre W (g (edgePlace k j p)) := fun k j p hp hU => by
    rw [hg₂ k j p hp, ← hH _ (hDq k j p hp).1, (hDq k j p hp).2]
    refine le_level_disc hH _ _ (hs _).1 (hη _).2 (hμle _) (d (cl k j)).rim (d (cl k j)).above
      (hΦm _ (hSm k j p hp)) ?_
    have hl : μ ≤ edgeLevel (W k).width (W (k + Pi.single j 1)).width p := by
      by_contra hlt
      rw [not_le] at hlt
      have hband : p ∈ edgeBand (W k).width (W (k + Pi.single j 1)).width :=
        ⟨hSd k j hp, show edgeLevel _ _ p < 1 by linarith⟩
      refine hU ⟨(edgePlace_mem_of_mem_edgeBand W k j hband).1, ?_⟩
      show roundLevel gridCentre W _ < μ
      rwa [roundLevel_edgePlace W k j hband.1.1 hband.1.2.1 hband.1.2.2.1]
    rw [(hwidth k j).1, (hwidth k j).2] at hl
    rcases hl.lt_or_eq with hlt | heq
    · exact (hΦdeep _ p (hSm k j p hp) hlt).le
    · rw [hΦlow _ p (hSm k j p hp) heq.ge, ← heq, norm_smul]
      refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) ?_
      rotate_left
      · rw [Real.norm_eq_abs, mul_div_cancel_right₀ _ hμ.ne',
          abs_of_nonneg (by linarith [(hη' (cl k j)).2.2])]
      · rw [norm_smul, norm_inv, norm_norm, ← planeOfComplex_symm_apply,
          LinearIsometryEquiv.norm_map]
        exact inv_mul_le_one
  have hends : ∀ x, 4 ≤ |x 0| → x ∈ U₁ := fun x hx =>
    ⟨.inl (by linarith), (roundLevel_nonpos_of_four_le W hx).trans_lt hμ⟩
  obtain ⟨R, hR⟩ : ∃ R, ∀ c, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ‖L c q - cellVec gridCentre (edgeRep c.1)‖ ≤ R := by
    choose Rc hRc using fun c =>
      ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).exists_bound_of_continuousOn
        ((hLc c).sub (continuousOn_const (c := cellVec gridCentre (edgeRep c.1))))
    exact ⟨∑ c, |Rc c|, fun c q hq => (hRc c q hq).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun c => |Rc c|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ c)))⟩
  refine ⟨U₁ ∪ U₂, g, |R| + 30,
    hU₁o.union (isOpen_iUnion fun k => isOpen_iUnion fun j => hplace k j),
    fun i => (frontier_gridPiece_subset_cover W hμ (by linarith) (fun k j => (hδ (cl k j)).1)
      i : _), fun x hx => .inl (hends x hx), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity
    rintro x (hx | hx)
    · refine ContinuousAt.continuousWithinAt (ContinuousAt.congr_of_eventuallyEq ?_
        (eventually_of_mem (hU₁o.mem_nhds hx) hg₁))
      exact (continuousAt_gridChart gridCentre_pairwise W (hτm (hU₁sub hx)).1).comp
        (hτc.continuousAt (((isOpen_gridDomain W).inter (isOpen_lt
          (contDiff_roundLevel gridCentre_pairwise W).continuous continuous_const)).mem_nhds
            (hU₁sub hx)))
    · obtain ⟨k, j, p, hp, rfl⟩ : ∃ k j p, p ∈ S k j ∧ edgePlace k j p = x := by
        simpa [U₂] using hx
      refine ContinuousAt.continuousWithinAt (ContinuousAt.congr_of_eventuallyEq
        (f := fun y => D k j ((edgePlaceDiffeomorph k j).symm y)) ?_ ?_)
      · have hinv : (edgePlaceDiffeomorph k j).symm (edgePlace k j p) = p :=
          (edgePlaceDiffeomorph k j).symm_apply_apply p
        have hmem : MapsTo (Φ (cl k j)) (S k j) (closedBall 0 1 ×ˢ Icc (-1) 1) := fun p hp =>
          hΦm _ (hSm k j p hp)
        have hDc : ContinuousOn (D k j) (S k j) :=
          ((hLc _).comp ((hΦc _).mono fun p hp => hSm k j p hp) hmem).add continuousOn_const
        exact (hDc.continuousAt
          ((isOpen_edgeSlab (W k).width_pos (hwl _) (W _).width_pos
            (hwl _)).mem_nhds hp)).comp_of_eq
          (f := fun y => (edgePlaceDiffeomorph k j).symm y)
          (edgePlaceDiffeomorph k j).symm.continuous.continuousAt hinv
      · filter_upwards [(hplace k j).mem_nhds ⟨p, hp, rfl⟩] with y hy
        obtain ⟨p', hp', rfl⟩ := hy
        rw [hg₂ k j p' hp']
        exact congrArg (D k j) ((edgePlaceDiffeomorph k j).symm_apply_apply p').symm
  · -- injectivity
    intro x hx y hy hxy
    wlog hord : y ∈ U₁ → x ∈ U₁ generalizing x y
    · exact (this hy hx hxy.symm fun _ => (Classical.not_imp.1 hord).1).symm
    by_cases hx₁ : x ∈ U₁
    · by_cases hy₁ : y ∈ U₁
      · rw [hg₁ x hx₁, hg₁ y hy₁] at hxy
        exact hτi (hU₁sub hx₁) (hU₁sub hy₁) (injOn_gridChart gridCentre_pairwise W
          (hτm (hU₁sub hx₁)).1 (hτm (hU₁sub hy₁)).1 hxy)
      · obtain ⟨k, j, p, hp, rfl⟩ : ∃ k j p, p ∈ S k j ∧ edgePlace k j p = y := by
          simpa [U₂] using hy.resolve_left hy₁
        have h := hlev₂ k j p hp hy₁
        rw [← hxy, hlev₁ x hx₁] at h
        exact absurd h (not_le.2 hx₁.2)
    have hy₁ : y ∉ U₁ := fun h => hx₁ (hord h)
    obtain ⟨k, j, p, hp, rfl⟩ : ∃ k j p, p ∈ S k j ∧ edgePlace k j p = x := by
      simpa [U₂] using hx.resolve_left hx₁
    obtain ⟨k', j', p', hp', rfl⟩ : ∃ k j p, p ∈ S k j ∧ edgePlace k j p = y := by
      simpa [U₂] using hy.resolve_left hy₁
    rw [hg₂ k j p hp, hg₂ k' j' p' hp'] at hxy
    have hd : disc (cl k j) (Φ (cl k j) p) = disc (cl k' j') (Φ (cl k' j') p') := by
      rw [← (hDq k j p hp).2, ← (hDq k' j' p' hp').2, hxy]
    have hc : cl k j = cl k' j' := by_contra fun hne => disjoint_left.1 (hdisj hne)
      ⟨_, hΦm _ (hSm k j p hp), rfl⟩ ⟨_, hΦm _ (hSm k' j' p' hp'), hd.symm⟩
    obtain rfl : j = j' := congrArg Prod.snd hc
    have hm' := hSm k' j p' hp'
    rw [← hc] at hd
    rw [show cls k' = cls k from (congrArg Prod.fst hc).symm, ← hc] at hm'
    have hΦ := (d (cl k j)).injOn (hΦm _ (hSm k j p hp)) (hΦm _ hm') hd
    obtain rfl : p = p' := hΦi _ (hSm k j p hp) hm' hΦ
    have hsv : sideVec (shift k) = sideVec (shift k') := by
      have hxy' : L (cl k j) (Φ (cl k j) p) + sideVec (shift k) =
          L (cl k' j) (Φ (cl k' j) p) + sideVec (shift k') := hxy
      rw [← hc] at hxy'
      exact add_left_cancel hxy'
    have hsh : shift k = shift k' := funext fun i => by
      have := congrArg (fun v : E3 => Cone.planeProj v i) hsv
      simpa [planeProj_sideVec] using this
    rw [hcls k, hcls k', hsh, show cls k' = cls k from (congrArg Prod.fst hc).symm]
  · -- the ends
    intro x hx
    rw [hg₁ x (hends x hx), hτlow x (by linarith [roundLevel_nonpos_of_four_le W hx]),
      gridChart_end gridCentre_pairwise W (by linarith)]
  · -- the slab
    intro x hx hx4
    by_cases hx₁ : x ∈ U₁
    · rcases le_or_gt (roundLevel gridCentre W x) 0 with hl | hl
      · rw [hg₁ x hx₁, hτlow x (by linarith)]
        exact abs_gridChart_le_four W hx₁.1 hx4
      · exact abs_le_four_of_gridLevel_pos W (hlev₁ x hx₁ ▸ hl)
    · obtain ⟨k, j, p, hp, rfl⟩ : ∃ k j p, p ∈ S k j ∧ edgePlace k j p = x := by
        simpa [U₂] using hx.resolve_left hx₁
      exact abs_le_four_of_gridLevel_pos W (hμ.trans_le (hlev₂ k j p hp hx₁))
  · -- the bound
    intro x hx
    by_cases hx₁ : x ∈ U₁
    · rw [hg₁ x hx₁]
      have h1 := norm_gridChart_sub_le W (hτm (hU₁sub hx₁)).1
      linarith [norm_sub_le_norm_sub_add_norm_sub (gridChart gridCentre W (τ x)) (τ x) x, hτb x,
        abs_nonneg R]
    · obtain ⟨k, j, p, hp, rfl⟩ : ∃ k j p, p ∈ S k j ∧ edgePlace k j p = x := by
        simpa [U₂] using hx.resolve_left hx₁
      rw [hg₂ k j p hp]
      have hk : edgePlace k j p = edgeTurn j p + cellVec gridCentre (edgeRep (cls k)) +
          sideVec (shift k) := by
        rw [edgePlace, add_assoc, ← cellVec_add_two_mul, ← hcls k]
      have hDx : D k j p - edgePlace k j p =
          L (cl k j) (Φ (cl k j) p) - cellVec gridCentre (edgeRep (cls k)) - edgeTurn j p := by
        rw [hk]; simp only [D]; abel
      rw [hDx]
      have h11 := norm_le_of_mem_edgeSlab (by linarith [(hδ (cl k j)).2]) hp
      refine (norm_sub_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      linarith [hR (cl k j) _ (hΦm _ (hSm k j p hp)), le_abs_self R]
  · -- the axis
    intro x hx
    have hr : cylinderRadius (x - cellVec gridCentre 0) = 3 / 2 := by
      rw [cylinderRadius_sub_cellVec, hx, zero_sub, norm_neg, norm_gridCentre_zero]
    have hle : roundLevel gridCentre W x ≤ 0 := by
      rw [roundLevel, roundTerm_of_near gridCentre_pairwise W (i := 0) (by linarith), hr, wallTerm,
        sub_self, zero_div, sub_zero, ramp_one, endTerm]
      linarith [ramp_nonneg (|x 0| - 3)]
    have hx₁ : x ∈ U₁ :=
      ⟨.inr ⟨0, roundWall_subset_wallBand (W 0).width_pos hr⟩, hle.trans_lt hμ⟩
    filter_upwards [hU₁o.mem_nhds hx₁,
      (contDiff_roundLevel gridCentre_pairwise W).continuous.continuousAt.eventually_lt
        continuousAt_const (hle.trans_lt (half_pos hμ))] with y hy hy'
    rw [hg₁ y hy, hτlow y hy'.le]

end Canon.Smoothing

end
