import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.CornerRegionArc
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.QuadrantChart
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.QuadrantStraightening
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.SquareLevel

/-!
# Quadrant coordinates in the plane of a square

The square of a ray whose arc reaches the edge is, in coordinates `Y + X i` on its plane, the
closed quadrant with one corner at infinity: the imaginary axis along the core, the real one along
the edge, the finger read linearly near the segment of the ray, and the arc a graph `X = a Y`.

## Main results

* `Canon.Sutured.Frame.IsSquareLevel.exists_quadrant`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- An injective map keeps components in a compact set on which it is continuous. -/
private theorem image_connectedComponentIn_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (hi : Injective f) {K : Set X}
    (hK : IsCompact K) :
    (∀ S ⊆ K, IsPreconnected (f '' S) → IsPreconnected S) ∧
      ∀ S ⊆ K, ∀ x ∈ S,
        f '' connectedComponentIn S x = connectedComponentIn (f '' S) (f x) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb := ((hf.comp continuous_subtype_val).isClosedEmbedding
    (hi.comp Subtype.val_injective : Injective (f ∘ (Subtype.val : K → X)))).isInducing
  have key : ∀ S ⊆ K, IsPreconnected (f '' S) → IsPreconnected S := fun S hS hpre => by
    have h1 : IsPreconnected ((Subtype.val : K → X) ⁻¹' S) := by
      rw [← hemb.isPreconnected_image, image_comp, Subtype.image_preimage_coe,
        inter_eq_right.2 hS]
      exact hpre
    simpa [Subtype.image_preimage_coe, inter_eq_right.2 hS] using
      h1.image _ continuous_subtype_val.continuousOn
  refine ⟨key, fun S hS x hx => ?_⟩
  refine (isPreconnected_connectedComponentIn.image f hf.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem f (mem_connectedComponentIn hx))
    (image_mono (connectedComponentIn_subset _ _)) |>.antisymm fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := connectedComponentIn_subset _ _ hy
  refine mem_image_of_mem f ?_
  have hsub : connectedComponentIn (f '' S) (f x) ⊆ f '' S := connectedComponentIn_subset _ _
  have hpre := key {w ∈ S | f w ∈ connectedComponentIn (f '' S) (f x)}
    (fun w hw => hS hw.1) (by
      rw [show f '' {w ∈ S | f w ∈ connectedComponentIn (f '' S) (f x)} =
        connectedComponentIn (f '' S) (f x) from ?_]
      · exact isPreconnected_connectedComponentIn
      · refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hw.2) fun y hy => ?_
        obtain ⟨w, hw, rfl⟩ := hsub hy
        exact ⟨w, ⟨hw, hy⟩, rfl⟩)
  exact hpre.subset_connectedComponentIn
    ⟨hx, mem_connectedComponentIn (mem_image_of_mem f hx)⟩ (fun w hw => hw.1) ⟨hz, hy⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}
  {i : Fin F.card} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {v : ℂ} {c : ℝ} {W : Set N}
  {k : ℂ → N} {Θ : OpenPartialHomeomorph (ℂ × ℝ) N} {κ : ℝ × ℝ → ℂ} {V : Set ((ℝ × ℝ) × ℝ)}

namespace Frame.IsSquareLevel

variable {D : Set N} (L : F.IsSquareLevel φ i e v c W D k Θ κ V)
include L

omit [T2Space N] in
/-- A point of the plane is in the square when it is off the core in the piece. -/
theorem mem_iff {w : ℂ} : k w ∈ D ↔ F.core i (k w) ≤ 0 ∧ 0 ≤ P.height (k w) := by
  conv_lhs => rw [← L.image_eq]
  exact L.injective_plane.mem_set_image

omit [T2Space N] in
/-- The reading of a point of the finger. -/
theorem plane_reading {r : ℝ × ℝ} (hr : (r, (0 : ℝ)) ∈ V) :
    (κ r, (0 : ℝ)) ∈ Θ.source ∧ k (κ r) = e ((r.1 : ℂ) * v, r.2) := by
  obtain ⟨-, -, -, hs, h⟩ := L.finger _ hr
  refine ⟨hs, (L.apply_zero _ hs).symm.trans (h.trans ?_)⟩
  simp

omit [T2Space N] in
/-- Where the sheet meets the core on the finger in the square, both cross in the plane, as the
sheet climbs there. -/
private theorem surjective_climb (hφ : P.IsSheet φ) {M : Finset ℂ} {Lv : Finset ℝ}
    (he : F.IsFingerChart φ i M Lv e) (hDs : D ⊆ discSet P F.core F.disc) {x : ℂ}
    (hxD : k x ∈ D) (hx0 : F.core i (k x) = 0) {p : ℂ × ℝ} (hp : p ∈ fingerBox)
    (hpe : e p = k x) (hp1 : ‖p.1‖ = 1) (hpL : p.2 ∈ Lv) (hp0 : 0 < p.2) (hp2 : p.2 < 1 / 2) :
    Surjective (fderiv ℝ (fun z => ((φ (k z)).im, F.core i (k z))) x) := by
  set A : ℂ → ℝ := F.core i ∘ k
  set u : ℂ → ℝ := fun w => (φ (k w)).im
  have hA : ContDiff ℝ ∞ A :=
    contMDiff_iff_contDiff.1 ((F.isStage i).isCompactSide.contMDiff.comp L.contMDiff_plane)
  have hu : ContDiff ℝ ∞ u := contMDiff_iff_contDiff.1 (hφ.contMDiff_im.comp L.contMDiff_plane)
  obtain ⟨s, hs⟩ := he.climbs
  have hpM : p.1 / (‖p.1‖ : ℂ) ∈ M := ((he.disc_iff p hp hp0.le).1 (hpe ▸ hDs hxD)).2
  have hxs := L.mem_source x hxD
  have hxt : e p ∈ Θ.target := by
    rw [hpe, ← L.apply_zero x hxs]; exact Θ.map_source hxs
  have hcl : Continuous fun t : ℝ => (p.1, t) := by fun_prop
  set γ : ℝ → ℂ := fun t => (Θ.symm (e (p.1, t))).1
  have hγd : DifferentiableAt ℝ γ p.2 := by
    refine DifferentiableAt.fst (mdifferentiableAt_iff_differentiableAt.1 ?_)
    exact ((L.contMDiffOn_symm.contMDiffAt (Θ.open_target.mem_nhds hxt)).mdifferentiableAt
      (by simp)).comp p.2 (((he.isLevelChart.contMDiffOn.contMDiffAt
        (e.open_source.mem_nhds (he.box_subset hp))).mdifferentiableAt (by simp)).comp p.2
          (((differentiableAt_const p.1).prodMk differentiableAt_id).mdifferentiableAt))
  have hγ0 : γ p.2 = x := by
    show (Θ.symm (e p)).1 = x
    rw [hpe, ← L.apply_zero x hxs, Θ.left_inv hxs]
  have hev : ∀ᶠ t in 𝓝 p.2, k (γ t) = e (p.1, t) ∧ A (γ t) = 0 := by
    filter_upwards [Ioo_mem_nhds hp0 (show p.2 < 1 by linarith),
      ((e.continuousAt (he.box_subset hp)).comp_of_eq hcl.continuousAt rfl).preimage_mem_nhds
        (Θ.open_target.mem_nhds hxt)] with t ht htt
    replace htt : e (p.1, t) ∈ Θ.target := htt
    have hbt : (p.1, t) ∈ fingerBox := ⟨hp.1, abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩⟩
    have hdisc := (he.disc_iff _ hbt ht.1.le).2 ⟨hp1.ge, hpM⟩
    have h0 : (Θ.symm (e (p.1, t))).2 = 0 :=
      L.off_discs _ (Θ.map_target htt) (by rw [Θ.right_inv htt]; exact hdisc)
    have hk : k (γ t) = e (p.1, t) := by
      have h1 : (γ t, (0 : ℝ)) = Θ.symm (e (p.1, t)) := Prod.ext rfl h0.symm
      rw [← L.apply_zero _ (h1 ▸ Θ.map_target htt), h1, Θ.right_inv htt]
    refine ⟨hk, ?_⟩
    show F.core i (k (γ t)) = 0
    rw [hk]
    exact (he.core_iff _ hbt ht.1.le).2.2 hp1
  have hu' : fderiv ℝ u x (deriv γ p.2) ≠ 0 := by
    have h1 := ((hu.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq p.2
      hγd.hasDerivAt hγ0.symm).congr_of_eventuallyEq
        (f₁ := fun t => (φ (e (p.1, t))).im) (hev.mono fun t ht => by simp [u, ht.1])
    rw [← h1.deriv]
    intro h
    simpa [h] using hs p hp hpL
  have hA' : fderiv ℝ A x (deriv γ p.2) = 0 :=
    (((hA.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq p.2 hγd.hasDerivAt
      hγ0.symm).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ))
        (hev.mono fun t ht => ht.2.symm)).unique (hasDerivAt_const p.2 (0 : ℝ))
  obtain ⟨y, hy⟩ : ∃ y, fderiv ℝ A x y ≠ 0 := by
    by_contra! h
    exact L.regular_core x hx0 (ContinuousLinearMap.ext h)
  intro q
  show ∃ a, fderiv ℝ (fun z => (u z, A z)) x a = q
  rw [(hu.differentiable (by simp) x).fderiv_prodMk (hA.differentiable (by simp) x)]
  refine ⟨((q.1 - q.2 / fderiv ℝ A x y * fderiv ℝ u x y) / fderiv ℝ u x (deriv γ p.2)) •
    deriv γ p.2 + (q.2 / fderiv ℝ A x y) • y, ?_⟩
  simp only [ContinuousLinearMap.prod_apply, map_add, map_smul, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul, hA', mul_zero,
    zero_add, div_mul_cancel₀ _ hu', div_mul_cancel₀ _ hy, sub_add_cancel, Prod.mk.eta]

/-- **Quadrant coordinates.** -/
theorem exists_quadrant (hφ : P.IsSheet φ) {M : Finset ℂ} {Lv : Finset ℝ}
    (he : F.IsFingerChart φ i M Lv e) (hv : v ∈ M) {T : ℝ} (hT : T ∈ Lv) (hTc : T < c) (hc1 : c < 1)
    (hD : D = connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T)))
    (hedge : (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (e ((2 : ℂ) * v, T)) ∩ P.edge).Nonempty) :
    ∃ (R : OpenPartialHomeomorph ℂ ℂ) (a : ℝ → ℝ) (c₁ η r : ℝ) (cc : ℂ),
      (1 ≤ c₁ ∧ 0 < η ∧ η < r) ∧
      (ContDiff ℝ ∞ a ∧ Antitone a ∧ (∀ Y ≤ η, a Y = T / c) ∧ a r = 0 ∧ (∀ Y < r, 0 < a Y) ∧
        ∀ Y, r < Y → a Y < 0) ∧
      (ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
        {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} ⊆ R.source) ∧
      (P.height (k cc) = 0 ∧ R '' {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} = {w | k w ∈ D} \ {cc}) ∧
      (∀ z ∈ R.source, (0 < P.height (k (R z)) ↔ 0 < z.im) ∧
        (P.height (k (R z)) = 0 ↔ z.im = 0)) ∧
      (∀ z ∈ R.source, 0 ≤ z.im →
        (F.core i (k (R z)) < 0 ↔ 0 < z.re) ∧ (F.core i (k (R z)) = 0 ↔ z.re = 0)) ∧
      (∀ z : ℂ, |z.re| ≤ η → z.im ∈ Icc (-η) (1 + η) →
        (((1 + z.re / c₁ : ℝ), c * z.im), (0 : ℝ)) ∈ V ∧ z ∈ R.source ∧
          R z = κ (1 + z.re / c₁, c * z.im)) ∧
      k '' (R '' ((fun Y : ℝ => (Y : ℂ) + a Y * Complex.I) '' Icc 0 r)) =
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T)) := by
  classical
  set A : ℂ → ℝ := F.core i ∘ k
  set B : ℂ → ℝ := P.height ∘ k
  set u : ℂ → ℝ := fun w => (φ (k w)).im
  have hA : ContDiff ℝ ∞ A :=
    contMDiff_iff_contDiff.1 ((F.isStage i).isCompactSide.contMDiff.comp L.contMDiff_plane)
  have hB : ContDiff ℝ ∞ B :=
    contMDiff_iff_contDiff.1 (P.isCompactSide.contMDiff.comp L.contMDiff_plane)
  have hu : ContDiff ℝ ∞ u := contMDiff_iff_contDiff.1 (hφ.contMDiff_im.comp L.contMDiff_plane)
  have hT0 : 0 < T := (he.levels hT).1
  have hT2 : T < 1 / 2 := (he.levels hT).2
  have hc0 : 0 < c := hT0.trans hTc
  have hv1 := he.norm_ray v hv
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT0.le, by linarith⟩
  have hray : ∀ ρ ∈ Icc (1 : ℝ) 4, ∀ x ∈ Icc (0 : ℝ) 1, e ((ρ : ℂ) * v, x) ∈ D :=
    fun ρ hρ x hx => hD ▸ he.ray_mem hv hρ hTI hx
  have hDs : D ⊆ discSet P F.core F.disc := by
    rw [hD]
    exact connectedComponentIn_subset _ _
  have hbox : ∀ ρ x : ℝ, ρ ∈ Icc (0 : ℝ) 4 → |x| ≤ 1 → ((ρ : ℂ) * v, x) ∈ fingerBox ∧
      ‖(ρ : ℂ) * v‖ = ρ := fun ρ x hρ hx => by
    have hn : ‖(ρ : ℂ) * v‖ = ρ := by simp [hv1, hρ.1]
    exact ⟨⟨hn.trans_le hρ.2, hx⟩, hn⟩
  -- the square in the plane
  set Δ : Set ℂ := {w | A w ≤ 0 ∧ 0 ≤ B w}
  obtain ⟨d, hd, hdΔ⟩ := L.exists_disc
  have hΔc : IsCompact Δ := by
    rw [show Δ = d '' closedBall 0 1 from hdΔ.symm]
    exact hd.isCompact_image
  obtain ⟨hpre, hcomp⟩ :=
    image_connectedComponentIn_of_isCompact L.contMDiff_plane.continuous L.injective_plane hΔc
  have hsub : ∀ {p : N → Prop}, k '' {w ∈ Δ | p (k w)} = {y ∈ D | p y} := fun {p} => by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨L.mem_iff.2 hw.1, hw.2⟩
    · rintro ⟨hy, hp⟩
      obtain ⟨w, hw, rfl⟩ := L.image_eq.symm ▸ hy
      exact ⟨w, ⟨hw, hp⟩, rfl⟩
  have hDd : D ∈ F.discs := by
    rw [hD]
    refine mem_image_of_mem _ (connectedComponentIn_subset _ (e ((2 : ℂ) * v, T)) ?_)
    simpa using he.ray_mem hv (ρ := 2) ⟨by norm_num, by norm_num⟩ hTI hTI
  have hconn : IsPreconnected {w | A w = 0 ∧ 0 ≤ B w} := by
    refine hpre _ (fun w hw => ⟨hw.1.le, hw.2⟩) ?_
    rw [show {w | A w = 0 ∧ 0 ≤ B w} = {w ∈ Δ | F.core i (k w) = 0} from
      Set.ext fun w => ⟨fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩,
      hsub (p := fun y => F.core i y = 0)]
    exact F.isPreconnected_inter_coreZero hDd i
  -- the corners and the two sides
  have hrV : ∀ x ∈ Icc (0 : ℝ) c, (((1 : ℝ), x), (0 : ℝ)) ∈ V := L.segment_mem
  have hκ : ∀ x ∈ Icc (0 : ℝ) c, k (κ (1, x)) = e (v, x) ∧ A (κ (1, x)) = 0 ∧
      k (κ (1, x)) ∈ D ∧ (0 < B (κ (1, x)) ↔ 0 < x) ∧ (B (κ (1, x)) = 0 ↔ x = 0) := fun x hx => by
    have hk : k (κ (1, x)) = e (v, x) := by simpa using (L.plane_reading (hrV x hx)).2
    obtain ⟨hb, hn⟩ := hbox 1 x ⟨by norm_num, by norm_num⟩
      (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [Complex.ofReal_one, one_mul] at hb hn
    refine ⟨hk, ?_, ?_, ?_⟩
    · show F.core i (k (κ (1, x))) = 0
      rw [hk]
      exact (he.core_iff _ hb hx.1).2.2 hn
    · rw [hk]
      simpa using hray 1 ⟨le_rfl, by norm_num⟩ x ⟨hx.1, by linarith [hx.2]⟩
    · show (0 < P.height (k (κ (1, x))) ↔ _) ∧ _
      simp only [B, comp_apply, hk]
      exact ⟨he.isLevelChart.pos_iff _ (he.box_subset hb),
        he.isLevelChart.eq_zero_iff _ (he.box_subset hb)⟩
  obtain ⟨w₂, hw₂, hw₂k⟩ : e ((2 : ℂ) * v, (0 : ℝ)) ∈ k '' Δ := by
    rw [show k '' Δ = D from L.image_eq]
    simpa using hray 2 ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨Q, cc, hQ, hQ', hQs, hQ0, hcne, hccA, hccB, hQim, hQB, hQA⟩ :=
    PlaneCurves.exists_quadrantChart hA hB hd hdΔ L.regular_core L.regular_height L.cross hconn
      ⟨κ (1, c), (hκ c ⟨hc0.le, le_rfl⟩).2.1, (hκ c ⟨hc0.le, le_rfl⟩).2.2.2.1.2 hc0⟩
      ⟨w₂, by
        obtain ⟨hb, hn⟩ := hbox 2 0 ⟨by norm_num, by norm_num⟩ (by simp)
        have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
        rw [h2] at hb hn
        refine ⟨?_, ?_⟩
        · show F.core i (k w₂) < 0
          rw [hw₂k]
          exact lt_of_not_ge fun h => by linarith [(he.core_iff _ hb le_rfl).1.1 h]
        · show P.height (k w₂) = 0
          rw [hw₂k]
          exact (he.isLevelChart.eq_zero_iff _ (he.box_subset hb)).2 rfl⟩
      (c₀ := κ (1, 0)) ⟨(hκ 0 ⟨le_rfl, hc0.le⟩).2.1, (hκ 0 ⟨le_rfl, hc0.le⟩).2.2.2.2.2 rfl⟩
  have hΔt : ∀ w ∈ Δ, w ≠ cc → w ∈ Q.target := fun w hw hne => by
    obtain ⟨z, hz, rfl⟩ := hQim.symm.subset (⟨hw, hne⟩ : w ∈ Δ \ {cc})
    exact Q.map_source (hQs hz)
  -- the finger in the coordinates
  set g : ℂ → ℝ × ℝ := fun z => (1 + z.re, c * z.im)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.add Complex.reCLM.contDiff).prodMk (contDiff_const.mul Complex.imCLM.contDiff)
  set V₀ : Set (ℝ × ℝ) := {r | (r, (0 : ℝ)) ∈ V}
  have hV₀ : IsOpen V₀ := L.isOpen_domain.preimage (by fun_prop)
  have hV₀U : IsOpen (g ⁻¹' V₀) := hV₀.preimage hg.continuous
  have hκg : ContDiffOn ℝ ∞ (κ ∘ g) (g ⁻¹' V₀) :=
    L.contDiffOn_reading.comp hg.contDiffOn (mapsTo_preimage g V₀)
  set U : Set ℂ := g ⁻¹' V₀ ∩ (κ ∘ g) ⁻¹' Q.target
  have hU : IsOpen U := hκg.continuousOn.isOpen_inter_preimage hV₀U Q.open_target
  set ν : ℂ → ℂ := Q.symm ∘ κ ∘ g
  have hν : ContDiffOn ℝ ∞ ν U :=
    hQ'.comp (hκg.mono inter_subset_left) fun z hz => hz.2
  have hkν : ∀ z ∈ U, ν z ∈ Q.source ∧ k (Q (ν z)) = e (((1 + z.re : ℝ) : ℂ) * v, c * z.im) ∧
      (((1 + z.re : ℝ) : ℂ) * v, c * z.im) ∈ fingerBox ∧
      ‖((1 + z.re : ℝ) : ℂ) * v‖ = 1 + z.re ∧ 0 < 1 + z.re := fun z hz => by
    obtain ⟨-, hρ, hx, -⟩ := L.finger _ hz.1
    obtain ⟨hb, hn⟩ := hbox (1 + z.re) (c * z.im) ⟨hρ.1.le, hρ.2.le⟩ hx.le
    refine ⟨Q.map_target hz.2, ?_, hb, hn, hρ.1⟩
    rw [show Q (ν z) = κ (g z) from Q.right_inv hz.2]
    exact (L.plane_reading hz.1).2
  -- the left inverse
  set ℓ : ℂ → ℂ := fun w => ((‖(e.symm (k (Q w))).1‖ - 1 : ℝ) : ℂ) +
    (((e.symm (k (Q w))).2 / c : ℝ) : ℂ) * Complex.I
  have hℓ : ∀ z ∈ U, ℓ (ν z) = z := fun z hz => by
    obtain ⟨-, hk, hb, hn, -⟩ := hkν z hz
    simp only [ℓ, hk, e.left_inv (he.box_subset hb), hn]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc0.ne']
    exact Complex.re_add_im z
  have hd' : ∀ z ∈ U, Bijective (fderiv ℝ ν z) := fun z hz => by
    obtain ⟨hs, hk, hb, hn, hρ⟩ := hkν z hz
    have hsymm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (k (Q (ν z))) := by
      rw [hk]
      exact (he.isLevelChart.contMDiffOn_symm.contMDiffAt
        (e.open_target.mem_nhds (e.map_source (he.box_subset hb)))).mdifferentiableAt (by simp)
    have h1 : DifferentiableAt ℝ (fun w => e.symm (k (Q w))) (ν z) :=
      mdifferentiableAt_iff_differentiableAt.1 (hsymm.comp (ν z)
        ((L.contMDiff_plane.mdifferentiableAt (by simp)).comp (ν z)
          (((hQ.contDiffAt (Q.open_source.mem_nhds hs)).differentiableAt
            (by simp)).mdifferentiableAt)))
    have hne : (e.symm (k (Q (ν z)))).1 ≠ 0 := by
      rw [hk, e.left_inv (he.box_subset hb), ← norm_pos_iff, hn]
      exact hρ
    have hℓd : DifferentiableAt ℝ ℓ (ν z) :=
      (Complex.ofRealCLM.differentiableAt.comp (ν z) ((h1.fst.norm ℝ hne).sub_const 1)).add
        ((Complex.ofRealCLM.differentiableAt.comp (ν z)
          (show DifferentiableAt ℝ (fun w => (e.symm (k (Q w))).2 / c) (ν z) from
            by simpa [div_eq_mul_inv] using h1.snd.mul_const c⁻¹)).mul_const Complex.I)
    have hcomp := (hℓd.hasFDerivAt.comp z ((hν.contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt).congr_of_eventuallyEq
        (f₁ := id) (by filter_upwards [hU.mem_nhds hz] with y hy; exact (hℓ y hy).symm)
    have hi : Injective (fderiv ℝ ν z) := fun a b hab => by
      have h2 := congrArg (fderiv ℝ ℓ (ν z)) hab
      rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        hcomp.unique (hasFDerivAt_id z)] at h2
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ ν z : ℂ →ₗ[ℝ] ℂ))).1 hi⟩
  have him : ∀ z ∈ U, (0 < (ν z).im ↔ 0 < z.im) ∧ ((ν z).im = 0 ↔ z.im = 0) := fun z hz => by
    obtain ⟨hs, hk, hb, -, -⟩ := hkν z hz
    rw [← (hQB _ hs).1, ← (hQB _ hs).2]
    simp only [B, comp_apply, hk]
    rw [he.isLevelChart.pos_iff _ (he.box_subset hb),
      he.isLevelChart.eq_zero_iff _ (he.box_subset hb)]
    exact ⟨mul_pos_iff_of_pos_left hc0, mul_eq_zero.trans (or_iff_right hc0.ne')⟩
  have hre : ∀ z ∈ U, 0 ≤ z.im →
      (0 < (ν z).re ↔ 0 < z.re) ∧ ((ν z).re = 0 ↔ z.re = 0) := fun z hz h0 => by
    obtain ⟨hs, hk, hb, hn, -⟩ := hkν z hz
    have h0' : 0 ≤ (ν z).im := by
      rcases h0.lt_or_eq with h | h
      exacts [((him z hz).1.2 h).le, ((him z hz).2.2 h.symm).ge]
    rw [← (hQA _ hs h0').1, ← (hQA _ hs h0').2]
    simp only [A, comp_apply, hk]
    obtain ⟨h1, h2⟩ := he.core_iff _ hb (mul_nonneg hc0.le h0)
    rw [← not_le, h1, h2, hn, not_le]
    exact ⟨by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith⟩
  have hsegU : ∀ X ∈ Icc (0 : ℝ) 1, (X : ℂ) * Complex.I ∈ U := fun X hX => by
    have hcX : c * X ∈ Icc (0 : ℝ) c :=
      ⟨mul_nonneg hc0.le hX.1, mul_le_of_le_one_right hc0.le hX.2⟩
    have hgX : g ((X : ℂ) * Complex.I) = (1, c * X) := by simp [g]
    refine ⟨show (g _, (0 : ℝ)) ∈ V by rw [hgX]; exact hrV _ hcX, show κ (g _) ∈ Q.target from ?_⟩
    rw [hgX]
    refine hΔt _ (L.mem_iff.1 (hκ _ hcX).2.2.1) fun heq => ?_
    have hx0 : c * X = 0 := (hκ _ hcX).2.2.2.2.1 (heq ▸ hccB)
    rw [hx0] at heq
    exact hcne heq.symm
  -- the arc
  set S : Set ℂ := {w ∈ Δ | φ (k w) = 1}
  have hSc : IsClosed S := hΔc.isClosed.inter
    (isClosed_singleton.preimage (hφ.contMDiff.continuous.comp L.contMDiff_plane.continuous))
  have hsheet : ∀ x ∈ S, A x = 0 → ∃ p ∈ fingerBox, e p = k x ∧ ‖p.1‖ = 1 ∧ p.2 ∈ Lv ∧
      0 < p.2 ∧ p.2 < 1 / 2 := fun x hx hx0 => by
    obtain ⟨hpos, hp1⟩ := hx
    obtain ⟨p, hp, hpe⟩ := he.sections_subset _ hpos.2 (show F.core i (k x) = 0 from hx0).ge hp1
    have hp2 : 0 ≤ p.2 := by
      by_contra! hlt
      have h2 := hpos.2
      simp only [B, comp_apply, ← hpe] at h2
      rcases h2.lt_or_eq with h | h
      · exact hlt.not_gt ((he.isLevelChart.pos_iff p (he.box_subset hp)).1 h)
      · exact hlt.ne ((he.isLevelChart.eq_zero_iff p (he.box_subset hp)).1 h.symm)
    have hL := (he.sheet_iff p hp hp2).1 (hpe ▸ hp1)
    exact ⟨p, hp, hpe, (he.core_iff p hp hp2).2.1 (hpe ▸ hx0), hL, he.levels hL⟩
  have hTcI : T ∈ Icc (0 : ℝ) c := ⟨hT0.le, hTc.le⟩
  have hTbox : (v, T) ∈ fingerBox :=
    ⟨hv1.trans_le (by norm_num : (1 : ℝ) ≤ 4), abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hx₀ : κ (1, T) ∈ S := ⟨L.mem_iff.1 (hκ T hTcI).2.2.1, by
    rw [(hκ T hTcI).1]
    exact (he.sheet_iff _ hTbox hT0.le).2 hT⟩
  set A₀ := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e ((2 : ℂ) * v, T))
  have hA₀D : A₀ ⊆ D := hD ▸ connectedComponentIn_mono _ inter_subset_left
  have hcompA : k '' connectedComponentIn S (κ (1, T)) = A₀ := by
    rw [hcomp S (fun w hw => hw.1) _ hx₀, (hκ T hTcI).1,
      show k '' S = {y ∈ D | φ y = 1} from hsub (p := fun y => φ y = 1)]
    have hseg : e (v, T) ∈ A₀ := by
      have hb2 : ∀ ρ ∈ Icc (1 : ℝ) 2, ((ρ : ℂ) * v, T) ∈ fingerBox := fun ρ hρ =>
        (hbox ρ T ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
          (abs_le.2 ⟨by linarith, by linarith⟩)).1
      refine (isPreconnected_Icc.image (fun ρ : ℝ => e ((ρ : ℂ) * v, T))
        (e.continuousOn.comp (by fun_prop) fun ρ hρ => he.box_subset (hb2 ρ hρ))
          ).subset_connectedComponentIn ⟨2, ⟨by norm_num, le_rfl⟩, by simp⟩ ?_
        ⟨1, ⟨le_rfl, by norm_num⟩, by simp⟩
      rintro _ ⟨ρ, hρ, rfl⟩
      exact ⟨hDs (hray ρ ⟨hρ.1, by linarith [hρ.2]⟩ T hTI),
        (he.sheet_iff _ (hb2 ρ hρ) hT0.le).2 hT⟩
    refine Subset.antisymm ?_ ?_
    · show connectedComponentIn {y ∈ D | φ y = 1} (e (v, T)) ⊆ A₀
      rw [show A₀ = _ from connectedComponentIn_eq hseg]
      exact connectedComponentIn_mono _ fun y hy => ⟨hDs hy.1, hy.2⟩
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hseg
        fun y hy => ⟨hA₀D hy, (connectedComponentIn_subset _ _ hy).2⟩
  have hiso : ∀ x ∈ S, ∀ᶠ z in 𝓝 x, A z ≤ 0 ∧ 0 ≤ B z → (u z = 0 ↔ z ∈ S) := fun x hx => by
    filter_upwards [(Complex.continuous_re.comp (hφ.contMDiff.continuous.comp
      L.contMDiff_plane.continuous)).continuousAt.eventually_const_lt
        (show (0 : ℝ) < (φ (k x)).re by rw [hx.2]; exact one_pos)] with z hz hzΔ
    exact ⟨fun h => ⟨hzΔ, hφ.eq_one_of_im_eq_zero hzΔ.2 h hz.le⟩, fun h => by simp [u, h.2]⟩
  have hsA : ∀ x ∈ S, A x = 0 → Surjective (fderiv ℝ (fun z => (u z, A z)) x) := fun x hx hx0 => by
    obtain ⟨p, hp, hpe, hp1, hpL, hp0, hp2⟩ := hsheet x hx hx0
    exact L.surjective_climb hφ he hDs (L.mem_iff.2 hx.1) hx0 hp hpe hp1 hpL hp0 hp2
  have hsB : ∀ x ∈ S, B x = 0 → Surjective (fderiv ℝ (fun z => (u z, B z)) x) := fun x hx hx0 =>
    L.transverse_sheet x (L.mem_iff.2 hx.1) hx.2 hx0
  have hcorner : ∀ x ∈ S, ¬(A x = 0 ∧ B x = 0) := fun x hx ⟨h1, h2⟩ => by
    obtain ⟨p, hp, hpe, -, -, hp0, -⟩ := hsheet x hx h1
    have h : P.height (k x) = 0 := h2
    rw [← hpe] at h
    exact hp0.ne' ((he.isLevelChart.eq_zero_iff p (he.box_subset hp)).1 h)
  obtain ⟨Γ, hΓ, hΓi, hΓd, hΓ0, hΓB, hΓdB, hΓin, hΓim⟩ :=
    PlaneCurves.exists_cornerRegion_arc hA hB hu hΔc hSc (fun w hw => hw.1) hiso
      (fun x hx => L.regular_sheet x (L.mem_iff.2 hx.1) hx.2) hsA hsB hcorner hx₀
      (hκ T hTcI).2.1 (by
        obtain ⟨y, hy, hy0⟩ := hedge
        obtain ⟨w, hw, rfl⟩ := hcompA.symm.subset hy
        exact ⟨w, hw, hy0⟩)
  have hΓS : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ S := fun s hs =>
    connectedComponentIn_subset _ _ (hΓim.subset (mem_image_of_mem Γ hs))
  have hΓt : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ Q.target := fun s hs =>
    hΔt _ (hΓS s hs).1 fun h => hcorner _ (hΓS s hs) ⟨h ▸ hccA, h ▸ hccB⟩
  -- read by the quadrant and cut off
  obtain ⟨χ, hχ, hχ1, -, hχs⟩ := exists_contDiff_bump isCompact_Icc
    (hΓ.continuous.isOpen_preimage _ Q.open_target) hΓt
  set Γ' : ℝ → ℂ := fun s => χ s • Q.symm (Γ s)
  have hΓ' : ContDiff ℝ ∞ Γ' := contDiff_iff_contDiffAt.2 fun s => by
    by_cases hs : s ∈ tsupport χ
    · exact hχ.contDiffAt.smul
        ((hQ'.contDiffAt (Q.open_target.mem_nhds (hχs hs))).comp s hΓ.contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hs] with t ht
      simp [Γ', image_eq_zero_of_notMem_tsupport ht]
  have hΓ'eq : ∀ s ∈ Icc (0 : ℝ) 1, Γ' =ᶠ[𝓝 s] Q.symm ∘ Γ ∧ Γ' s = Q.symm (Γ s) ∧
      Q (Γ' s) = Γ s ∧ Γ' s ∈ Q.source := fun s hs => by
    have h1 : Γ' =ᶠ[𝓝 s] Q.symm ∘ Γ :=
      (hχ1.filter_mono (nhds_le_nhdsSet hs)).mono fun t ht => by simp [Γ', ht]
    have h2 : Γ' s = Q.symm (Γ s) := h1.self_of_nhds
    exact ⟨h1, h2, by rw [h2, Q.right_inv (hΓt s hs)], h2 ▸ Q.map_target (hΓt s hs)⟩
  have hΓ'd : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℝ Q (Γ' s) (deriv Γ' s) = deriv Γ s := fun s hs => by
    have h1 := ((hQ.contDiffAt (Q.open_source.mem_nhds (hΓ'eq s hs).2.2.2)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (hΓ'.differentiable (by simp) s).hasDerivAt
    refine (h1.congr_of_eventuallyEq ?_).unique (hΓ.differentiable (by simp) s).hasDerivAt
    filter_upwards [(hΓ'eq s hs).1,
      hΓ.continuous.continuousAt.preimage_mem_nhds (Q.open_target.mem_nhds (hΓt s hs))]
      with t ht htt
    exact ((congrArg Q ht).trans (Q.right_inv htt)).symm
  have hTc' : c * (T / c) = T := mul_div_cancel₀ _ hc0.ne'
  have hTcI' : T / c ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hT0 hc0, (div_lt_one hc0).2 hTc⟩
  have hgT : g ((T / c : ℝ) * Complex.I) = (1, T) := by
    simp only [g, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simp [hTc']
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΓ'0 : Γ' 0 = ν ((T / c : ℝ) * Complex.I) := by
    rw [(hΓ'eq 0 hI0).2.1, hΓ0]
    show _ = Q.symm (κ (g _))
    rw [hgT]
  have hΓ'T : ∀ᶠ s in 𝓝[≥] (0 : ℝ), Γ' s ∈ ν '' {z ∈ U | z.im = T / c} := by
    have hvT : (v, T) ∈ e.source := he.box_subset hTbox
    have hlim : Tendsto (fun s => k (Γ s)) (𝓝 (0 : ℝ)) (𝓝 (e (v, T))) := by
      have := (L.contMDiff_plane.continuous.comp hΓ.continuous).tendsto 0
      rwa [comp_apply, hΓ0, (hκ T hTcI).1] at this
    have hcp : Tendsto (fun s => e.symm (k (Γ s))) (𝓝 (0 : ℝ)) (𝓝 (v, T)) := by
      have h := (e.continuousAt_symm (e.map_source hvT)).tendsto
      rw [e.left_inv hvT] at h
      exact h.comp hlim
    have hv0 : v ≠ 0 := fun h => by simp [h] at hv1
    have hdir : Tendsto (fun p : ℂ × ℝ => p.1 / (‖p.1‖ : ℂ)) (𝓝 (v, T)) (𝓝 v) := by
      have : ContinuousAt (fun p : ℂ × ℝ => p.1 / (‖p.1‖ : ℂ)) (v, T) :=
        continuousAt_fst.div ((Complex.continuous_ofReal.comp continuous_fst.norm).continuousAt)
          (by simp [hv1])
      simpa [hv1] using this.tendsto
    have hUg : ∀ᶠ p : ℂ × ℝ in 𝓝 (v, T), ((‖p.1‖ - 1 : ℝ) : ℂ) + (T / c : ℝ) * Complex.I ∈ U := by
      refine (Continuous.tendsto (by fun_prop) _).eventually (hU.mem_nhds ?_)
      simpa [hv1] using hsegU (T / c) ⟨hTcI'.1.le, hTcI'.2.le⟩
    filter_upwards [nhdsWithin_le_nhds (hlim.eventually_mem (e.open_target.mem_nhds
        (e.map_source hvT))),
      nhdsWithin_le_nhds (hcp.eventually ((continuous_fst.norm.tendsto (v, T)).eventually
        (Iio_mem_nhds (show ‖v‖ < 4 by linarith)))),
      nhdsWithin_le_nhds (hcp.eventually ((continuous_snd.tendsto (v, T)).eventually
        (Ioo_mem_nhds hT0 (show T < 1 by linarith)))),
      nhdsWithin_le_nhds (hcp.eventually ((continuous_snd.tendsto (v, T)).eventually
        (((Lv.erase T).finite_toSet.isClosed.isOpen_compl).eventually_mem (by simp)))),
      nhdsWithin_le_nhds (hcp.eventually (hdir.eventually
        (((M.erase v).finite_toSet.isClosed.isOpen_compl).eventually_mem (by simp)))),
      nhdsWithin_le_nhds (hcp.eventually hUg), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one' ℝ))]
      with s ht h4 hx hxT hM hzU hs0 hs1
    set p := e.symm (k (Γ s))
    have hp : p ∈ fingerBox := ⟨le_of_lt h4, abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩⟩
    obtain ⟨hsΔ, hs1'⟩ := hΓS s ⟨hs0, hs1⟩
    have hep : e p = k (Γ s) := e.right_inv ht
    have hp2 : p.2 = T := by_contra fun hne => hxT (Finset.mem_coe.2 (Finset.mem_erase.2
      ⟨hne, (he.sheet_iff p hp hx.1.le).1 (hep.symm ▸ hs1')⟩))
    obtain ⟨hn1, hpM⟩ := (he.disc_iff p hp hx.1.le).1 (hep.symm ▸ hDs (L.mem_iff.2 hsΔ))
    have hpv : p.1 / (‖p.1‖ : ℂ) = v :=
      by_contra fun hne => hM (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hpM⟩))
    have hp1 : p.1 = (‖p.1‖ : ℂ) * v := by
      conv_rhs => rw [← hpv]
      exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le hn1).ne')).symm
    set z : ℂ := ((‖p.1‖ - 1 : ℝ) : ℂ) + (T / c : ℝ) * Complex.I
    have hgz : g z = (‖p.1‖, T) := by simp [g, z, hTc']
    refine ⟨z, ⟨hzU, by simp [z]⟩, ?_⟩
    rw [(hΓ'eq s ⟨hs0, hs1⟩).2.1]
    show Q.symm (κ (g z)) = _
    have hzV := hzU.1
    rw [mem_preimage, hgz] at hzV
    rw [hgz]
    congr 1
    refine L.injective_plane ((L.plane_reading hzV).2.trans ?_)
    rw [← hp1, ← hp2]
    exact hep
  have hΔA : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (Γ' s).im ∧
      (A (Γ s) < 0 ↔ 0 < (Γ' s).re) ∧ (0 < B (Γ s) ↔ 0 < (Γ' s).im) ∧
      (B (Γ s) = 0 ↔ (Γ' s).im = 0) := fun s hs => by
    obtain ⟨-, -, hQΓ, hsrc⟩ := hΓ'eq s hs
    have hb := hQB _ hsrc
    rw [hQΓ] at hb
    have h0 : 0 ≤ (Γ' s).im := by
      rcases (hΓS s hs).1.2.lt_or_eq with h | h
      exacts [(hb.1.1 h).le, (hb.2.1 h.symm).ge]
    have ha := hQA _ hsrc h0
    rw [hQΓ] at ha
    exact ⟨h0, ha.1, hb.1, hb.2⟩
  have hΓ'1 : (Γ' 1).im = 0 ∧ 0 < (Γ' 1).re ∧ (deriv Γ' 1).im ≠ 0 := by
    obtain ⟨-, h1, -, h3⟩ := hΔA 1 hI1
    refine ⟨h3.1 hΓB, h1.1 ((hΓS 1 hI1).1.1.lt_of_ne fun h => hcorner _ (hΓS 1 hI1) ⟨h, hΓB⟩),
      fun h0 => hΓdB ?_⟩
    obtain ⟨-, -, hQΓ, hsrc⟩ := hΓ'eq 1 hI1
    rw [← hΓ'd 1 hI1]
    have hd1 := (hB.differentiable (by simp) (Γ 1)).hasFDerivAt
    rw [← hQΓ] at hd1
    have hcomp := hd1.comp (Γ' 1)
      ((hQ.contDiffAt (Q.open_source.mem_nhds hsrc)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => Γ' 1 + t • deriv Γ' 1) (deriv Γ' 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv Γ' 1)).const_add (Γ' 1)
    have h2 := hcomp.comp_hasDerivAt_of_eq 0 hline (by simp)
    rw [hQΓ] at h2
    refine (h2.congr_of_eventuallyEq ?_).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    filter_upwards [hline.continuousAt.preimage_mem_nhds
      (Q.open_source.mem_nhds (by simpa using hsrc))] with t ht
    refine ((hQB _ ht).2.2 ?_).symm
    simp [h3.1 hΓB, h0]
  obtain ⟨H, a, c₁, η, r, hc₁, hη, hηr, hHν, hHim, hHre, ha, hanti, haL, har, hapos, haneg,
      hgraph⟩ :=
    PlaneCurves.exists_quadrant_straightening hU hsegU hν
      (fun z hz y hy h => by rw [← hℓ z hz, h, hℓ y hy]) hd' him hre hTcI' hΓ'
      (fun s hs t ht h => hΓi hs ht (by
        rw [← (hΓ'eq s hs).2.2.1, h, (hΓ'eq t ht).2.2.1]))
      (fun s hs h => hΓd s hs (by rw [← hΓ'd s hs, h, map_zero]))
      hΓ'0 hΓ'T hΓ'1 fun s hs => by
        obtain ⟨-, h1, h2, -⟩ := hΔA s (Ioo_subset_Icc_self hs)
        exact ⟨h1.1 (hΓin s hs).1, h2.1 (hΓin s hs).2⟩
  set R := H.toHomeomorph.toOpenPartialHomeomorph.trans Q
  have hR : ∀ z, R z = Q (H z) := fun z => rfl
  have hRs : ∀ z, z ∈ R.source ↔ H z ∈ Q.source := fun z =>
    ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  have hquad : ∀ z, H z ∈ {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} ↔ z ∈ {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} :=
    fun z => by
    have h1 : 0 ≤ (H z).im ↔ 0 ≤ z.im := by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hHim z).1, eq_comm, (hHim z).2, eq_comm]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨?_, h1.1 hy⟩
      rcases hx.lt_or_eq with h | h
      exacts [((hHre z (h1.1 hy)).1.1 h).le, ((hHre z (h1.1 hy)).2.1 h.symm).ge]
    · rintro ⟨hx, hy⟩
      refine ⟨?_, h1.2 hy⟩
      rcases hx.lt_or_eq with h | h
      exacts [((hHre z hy).1.2 h).le, ((hHre z hy).2.2 h.symm).ge]
  have hRim : R '' {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} = {w | k w ∈ D} \ {cc} := by
    rw [show {w | k w ∈ D} = Δ from Set.ext fun w => L.mem_iff, ← hQim]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨H z, (hquad z).2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨H.symm z, (hquad _).1 (by rwa [H.apply_symm_apply]), by
        rw [hR, H.apply_symm_apply]⟩
  refine ⟨R, a, c₁, η, r, cc, ⟨hc₁, hη, hηr⟩, ⟨ha, hanti, haL, har, hapos, haneg⟩,
    ⟨hQ.comp H.contMDiff.contDiff.contDiffOn fun z hz => (hRs z).1 hz,
      H.symm.contMDiff.contDiff.comp_contDiffOn (hQ'.mono inter_subset_left),
      fun z hz => (hRs z).2 (hQs ((hquad z).2 hz))⟩,
    ⟨hccB, hRim⟩, fun z hz => ?_, fun z hz h0 => ?_, fun z hz hz' => ?_, ?_⟩
  · exact ⟨((hQB _ ((hRs z).1 hz)).1).trans (hHim z).1, ((hQB _ ((hRs z).1 hz)).2).trans (hHim z).2⟩
  · have h0' : 0 ≤ (H z).im := by
      rcases h0.lt_or_eq with h | h
      exacts [((hHim z).1.2 h).le, ((hHim z).2.2 h.symm).ge]
    exact ⟨((hQA _ ((hRs z).1 hz) h0').1).trans (hHre z h0).1,
      ((hQA _ ((hRs z).1 hz) h0').2).trans (hHre z h0).2⟩
  · obtain ⟨hzU, hHz⟩ := hHν z hz hz'
    have hgz : g (((z.re / c₁ : ℝ) : ℂ) + z.im * Complex.I) = (1 + z.re / c₁, c * z.im) := by
      simp [g]
    have hzV := hzU.1
    rw [mem_preimage, hgz] at hzV
    refine ⟨hzV, (hRs z).2 (hHz ▸ Q.map_target hzU.2), ?_⟩
    rw [hR, hHz]
    exact (Q.right_inv hzU.2).trans (congrArg κ hgz)
  · rw [← hcompA, ← hΓim]
    congr 1
    have h1 : R '' ((fun Y : ℝ => (Y : ℂ) + a Y * Complex.I) '' Icc 0 r) =
        Q '' (Γ' '' Icc 0 1) := by
      rw [← hgraph]
      simp [image_image, hR]
    rw [h1, image_image]
    exact image_congr fun s hs => (hΓ'eq s hs).2.2.1

end Frame.IsSquareLevel

end Canon.Sutured

end
