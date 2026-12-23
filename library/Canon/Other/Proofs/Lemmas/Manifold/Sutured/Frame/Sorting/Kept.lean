import Canon.Other.Proofs.Lemmas.Manifold.Surface.PointComplementFree
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldOver
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Sorting.Part
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.StageFree

/-!
# A kept collared part

Off the sheet a kept part has one component at the body. The others are pushed into the band and
retracted into the edge of the body less a point, so they are free of stages; on the one at the
body the push and the retraction stay in the component, so its classes come from the piece.

## Main results

* `Canon.Sutured.Piece.IsCollaredPart.isStageFree_of_isKeptPart`
* `Canon.Sutured.Piece.IsCollaredPart.exists_class_of_isKeptPart`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {ψ φ : N → ℂ} {g k : N → ℝ} {δ : ℝ}

omit [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A track in a set stays in the component it starts in. -/
private theorem track_mem_component {U : Set N} {τ : ℝ → N}
    (hτ : ContinuousOn τ (Icc (0 : ℝ) 1)) (hU : MapsTo τ (Icc (0 : ℝ) 1) U) {x : N}
    (h0 : τ 0 ∈ connectedComponentIn U x) :
    MapsTo τ (Icc (0 : ℝ) 1) (connectedComponentIn U x) := by
  rw [connectedComponentIn_eq h0]
  exact mapsTo_iff_image_subset.2 <| (isPreconnected_Icc.image τ hτ).subset_connectedComponentIn
    ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ hU.image_subset

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Two deformations of a compact set, one after the other. -/
private theorem exists_concat {K : Set N} (hK : IsCompact K) {H₁ H₂ : ℝ × N → N}
    {B S : Set N} (h₁ : Continuous H₁) (h₂ : ContinuousOn H₂ (Icc (0 : ℝ) 1 ×ˢ B))
    (hm₁ : MapsTo H₁ (Icc (0 : ℝ) 1 ×ˢ K) S) (hm₂ : MapsTo H₂ (Icc (0 : ℝ) 1 ×ˢ B) S)
    (hB : ∀ x ∈ K, H₁ (1, x) ∈ B) (h20 : ∀ x ∈ B, H₂ (0, x) = x) :
    ∃ H : ℝ × N → N, ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ K) ∧ MapsTo H (Icc (0 : ℝ) 1 ×ˢ K) S ∧
      ∀ x ∈ K, H (0, x) = H₁ (0, x) ∧ H (1, x) = H₂ (1, H₁ (1, x)) := by
  classical
  let H : ℝ × N → N := fun p =>
    if p.1 ≤ 1 / 2 then H₁ (2 * p.1, p.2) else H₂ (2 * p.1 - 1, H₁ (1, p.2))
  have hl : EqOn H (fun p => H₁ (2 * p.1, p.2)) (Icc (0 : ℝ) (1 / 2) ×ˢ K) := fun p hp =>
    if_pos hp.1.2
  have hr : EqOn H (fun p => H₂ (2 * p.1 - 1, H₁ (1, p.2))) (Icc (1 / 2 : ℝ) 1 ×ˢ K) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp only [H, le_refl, if_true]
      norm_num
      exact (h20 _ (hB x hx)).symm
    · exact if_neg hlt.not_ge
  have htl : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 2 * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htr : ∀ t ∈ Icc (1 / 2 : ℝ) 1, 2 * t - 1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hunion : Icc (0 : ℝ) 1 ×ˢ K = Icc (0 : ℝ) (1 / 2) ×ˢ K ∪ Icc (1 / 2 : ℝ) 1 ×ˢ K := by
    rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hcl : ∀ a b : ℝ, IsClosed (Icc a b ×ˢ K) := fun a b => isClosed_Icc.prod hK.isClosed
  refine ⟨H, ?_, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · rw [hunion]
    refine .union_of_isClosed (ContinuousOn.congr (h₁.comp (by fun_prop)).continuousOn hl)
      (ContinuousOn.congr ?_ hr) (hcl _ _) (hcl _ _)
    exact h₂.comp (by fun_prop) fun p hp => ⟨htr _ hp.1, hB _ hp.2⟩
  · rw [hunion]
    rintro p (hp | hp)
    · rw [hl hp]; exact hm₁ ⟨htl _ hp.1, hp.2⟩
    · rw [hr hp]; exact hm₂ ⟨htr _ hp.1, hB _ hp.2⟩
  · rw [hl (show ((0 : ℝ), x) ∈ _ from ⟨⟨le_rfl, by norm_num⟩, hx⟩)]
    norm_num
  · rw [hr (show ((1 : ℝ), x) ∈ _ from ⟨⟨by norm_num, le_rfl⟩, hx⟩)]
    norm_num

namespace Piece.IsCollaredPart

omit [T2Space N] in
/-- The band lies in the part. -/
private theorem band_subset (h : P.IsCollaredPart ψ φ g k δ) {x : N} (hx : -(δ / 2) ≤ k x) :
    0 < P.height x ∧ 0 < g x :=
  (h.band_eq.le hx).1

omit [T2Space N] in
/-- The body lies in one component of the part off the sheet. -/
private theorem body_subset (h : P.IsCollaredPart ψ φ g k δ) (hmiss : ∀ x, 0 ≤ k x → φ x ≠ 1)
    {x₀ : N} (hx₀ : 0 ≤ k x₀) :
    {x | 0 ≤ k x} ⊆ connectedComponentIn {y | (0 < P.height y ∧ 0 < g y) ∧ φ y ≠ 1} x₀ :=
  h.isBody.isConnected.isPreconnected.subset_connectedComponentIn hx₀ fun x (hx : 0 ≤ k x) =>
    ⟨h.band_subset (by linarith [h.pos]), hmiss x hx⟩

/-- Off the component of the body a kept part is free of stages. -/
theorem isStageFree_of_isKeptPart [IsManifold (𝓡 3) ∞ N] (h : P.IsCollaredPart ψ φ g k δ)
    (hψ : P.IsDiscSystem ψ) (hkept : IsKeptPart φ k (δ / 2)) {x₀ x : N} (hx₀ : 0 ≤ k x₀)
    (hx : (0 < P.height x ∧ 0 < g x) ∧ φ x ≠ 1)
    (hout : x ∉ connectedComponentIn {y | (0 < P.height y ∧ 0 < g y) ∧ φ y ≠ 1} x₀) :
    P.IsStageFree (connectedComponentIn {y | (0 < P.height y ∧ 0 < g y) ∧ φ y ≠ 1} x) := by
  obtain ⟨hmiss, R, y, hy, hR, hcomp⟩ := hkept
  set U : Set N := {y | (0 < P.height y ∧ 0 < g y) ∧ φ y ≠ 1}
  have hbody := h.body_subset hmiss hx₀
  have hband : connectedComponentIn {z | -(δ / 2) ≤ k z ∧ φ z ≠ 1} y ⊆
      connectedComponentIn U x₀ := by
    rw [connectedComponentIn_eq (hbody (show 0 ≤ k y from hy.ge))]
    exact connectedComponentIn_mono y fun z hz => ⟨h.band_subset hz.1, hz.2⟩
  have hdisj : ∀ z ∈ connectedComponentIn U x, z ∉ connectedComponentIn U x₀ := fun z hz hz₀ =>
    hout (by
      rw [connectedComponentIn_eq hz₀, ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hx)
  have hs := h.isBody.isCompactSide
  refine Piece.isStageFree_of_deformation (S := {z | k z = 0} \ {y})
    (fun z hz => show 0 ≤ P.height z from (h.isBody.subset (show 0 ≤ k z from hz.1.ge)).le)
    (fun z => isFreeGroup_diff_point hs.isCompact_zeros h.isBody.isConnected_edge
      (Chartwise.isTopologicalManifoldWithBoundary_zeros hs.contMDiff hs.regular
        hs.isCompact_zeros)
      (Chartwise.manifoldBoundary_zeros_eq_empty hs.contMDiff hs.regular) hy z)
    fun K hK hKc => ?_
  obtain ⟨H₁, hH₁, hpush⟩ := h.exists_pushToBand hψ hKc
    fun z hz => (connectedComponentIn_subset U x (hK hz)).1
  obtain ⟨H, hH, hHm, hH01⟩ := exists_concat (H₂ := R) hKc (B := {z | -(δ / 2) ≤ k z})
    (S := P.side) hH₁ hR.continuousOn
    (fun p hp => ((hpush p.2 hp.2).2.2.2.2 p.1 hp.1).1.1.le)
    (fun p hp => (h.band_subset (hR.mapsTo hp)).1.le) (fun z hz => (hpush z hz).2.1) hR.zero
  refine ⟨H, hH, hHm, fun z hz => ⟨(hH01 z hz).1.trans (hpush z hz).1, ?_⟩⟩
  obtain ⟨h0, h1, hle, -, htrack⟩ := hpush z hz
  have hzU := connectedComponentIn_subset U x (hK hz)
  have hmem : H₁ (1, z) ∈ connectedComponentIn U x :=
    track_mem_component (U := U) (τ := fun t => H₁ (t, z)) (by fun_prop)
      (fun t ht => ⟨(htrack t ht).1, fun he => hzU.2 ((htrack t ht).2.1 he)⟩)
      (by simpa only [h0] using hK hz) (right_mem_Icc.2 zero_le_one)
  have hk : k (H₁ (1, z)) ≤ 0 :=
    hle (not_le.1 fun hkz : 0 ≤ k z => hdisj z (hK hz) (hbody hkz)).le
  rw [(hH01 z hz).2]
  exact ⟨hR.eq_zero _ h1 hk, (hcomp _ h1 (connectedComponentIn_subset U x hmem).2).2
    fun hE => hdisj _ hmem (hband hE)⟩

/-- On the component of the body all classes come from the piece. -/
theorem exists_class_of_isKeptPart (h : P.IsCollaredPart ψ φ g k δ)
    (hψ : P.IsDiscSystem ψ) (hφ : Continuous φ) (hkept : IsKeptPart φ k (δ / 2))
    {x₀ : N} (hx₀ : 0 ≤ k x₀) {X : Set N} (hX : IsCompact X)
    (hXE : X ⊆ connectedComponentIn {y | (0 < P.height y ∧ 0 < g y) ∧ φ y ≠ 1} x₀) :
    ∃ T, IsCompact T ∧ X ⊆ T ∧
      T ⊆ connectedComponentIn {y | (0 < P.height y ∧ 0 < g y) ∧ φ y ≠ 1} x₀ ∧
      ∀ c : N → Circle, ContinuousOn c T →
        ∃ G : N → Circle, ContinuousOn G P.side ∧
          HasLiftOn (fun y => G y / c y) X := by
  obtain ⟨hmiss, R, y, hy, hR, hcomp⟩ := hkept
  set U : Set N := {y | (0 < P.height y ∧ 0 < g y) ∧ φ y ≠ 1}
  set E : Set N := connectedComponentIn U x₀
  have hbody := h.body_subset hmiss hx₀
  have hEU : E ⊆ U := connectedComponentIn_subset U x₀
  obtain ⟨H₁, hH₁, hpush⟩ := h.exists_pushToBand hψ hX fun z hz => (hEU (hXE hz)).1
  have htrack : MapsTo H₁ (Icc (0 : ℝ) 1 ×ˢ X) E := fun p hp =>
    track_mem_component (U := U) (τ := fun t => H₁ (t, p.2)) (by fun_prop)
      (fun t ht => ⟨((hpush _ hp.2).2.2.2.2 t ht).1,
        fun he => (hEU (hXE hp.2)).2 (((hpush _ hp.2).2.2.2.2 t ht).2.1 he)⟩)
      (by simpa only [(hpush _ hp.2).1] using hXE hp.2) hp.1
  set Z : Set N := (fun z => H₁ (1, z)) '' X
  have hZ : IsCompact Z := hX.image (by fun_prop)
  have hZb : Z ⊆ {z | -(δ / 2) ≤ k z} := image_subset_iff.2 fun z hz => (hpush z hz).2.1
  have hZE : Z ⊆ E :=
    image_subset_iff.2 fun z hz =>
      htrack (x := (1, z)) (mk_mem_prod (right_mem_Icc.2 zero_le_one) hz)
  have hyband : -(δ / 2) ≤ k y := by linarith [h.pos, hy.ge]
  have hretract : MapsTo R (Icc (0 : ℝ) 1 ×ˢ Z) E := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have hzy : z ∈ connectedComponentIn U y :=
      (connectedComponentIn_eq (hbody (show 0 ≤ k y from hy.ge))).le (hZE hz)
    have hzE := h.mem_component_band hψ hφ hyband (hmiss y hy.ge) (hZb hz) hzy
    have hoff := (hcomp z (hZb hz) (hEU (hZE hz)).2).1 hzE
    exact track_mem_component (U := U) (τ := fun t => R (t, z))
      (hR.continuousOn.comp (f := fun s : ℝ => (s, z)) (by fun_prop)
        fun s hs => mk_mem_prod hs (hZb hz))
      (fun s hs => ⟨h.band_subset (hR.mapsTo ⟨hs, hZb hz⟩), hoff s hs⟩)
      (by rw [hR.zero z (hZb hz)]; exact hZE hz) ht
  have hRZ := hR.continuousOn.mono (prod_mono Subset.rfl hZb)
  set T : Set N := H₁ '' (Icc (0 : ℝ) 1 ×ˢ X) ∪ R '' (Icc (0 : ℝ) 1 ×ˢ Z) ∪ {z | 0 ≤ k z}
  have hTE : T ⊆ E := union_subset (union_subset htrack.image_subset hretract.image_subset) hbody
  refine ⟨T,
    (((isCompact_Icc.prod hX).image hH₁).union
      ((isCompact_Icc.prod hZ).image_of_continuousOn hRZ)).union
        h.isBody.isCompactSide.isCompact,
    fun z hz => .inl (.inl ⟨(0, z), ⟨left_mem_Icc.2 zero_le_one, hz⟩, (hpush z hz).1⟩),
    hTE, fun c hc => ?_⟩
  obtain ⟨G, hG, hl⟩ := h.exists_class c (hc.mono subset_union_right)
  refine ⟨G, hG, ?_⟩
  have hT : T ⊆ P.side := fun z hz => (hEU (hTE hz)).1.1.le
  have hf : ContinuousOn (fun z => G z / c z) T := (hG.mono hT).div' hc
  have d₁ := hasLiftOn_div_of_homotopy hf hH₁.continuousOn
    (fun p hp => Or.inl (Or.inl (mem_image_of_mem _ hp))) fun z hz => (hpush z hz).1
  have d₂ := (hasLiftOn_div_of_homotopy hf hRZ
    (fun p hp => Or.inl (Or.inr (mem_image_of_mem _ hp)))
      fun z hz => hR.zero z (hZb hz)).comp_mapsTo
    (e := fun z => H₁ (1, z)) (A := X) (by fun_prop) (mapsTo_image _ _)
  have d₃ := hl.comp_mapsTo (e := fun z => R (1, H₁ (1, z))) (A := X)
    (hRZ.comp (by fun_prop) fun z hz => ⟨right_mem_Icc.2 zero_le_one, mem_image_of_mem _ hz⟩)
    fun z hz => hR.nonneg _ (hpush z hz).2.1
  refine ((d₃.mul (d₂.zpow (-1))).mul (d₁.zpow (-1))).congr fun z hz => ?_
  simp only [zpow_neg, zpow_one, inv_div, mul_div_cancel]

end Piece.IsCollaredPart

end Canon.Sutured

end
