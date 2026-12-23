import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.Knot.GenusRank.Carrier
import Canon.Other.Proofs.Lemmas.Knot.KnotCurve

/-!
# A Seifert surface from charts of a compact set

A compact set with the charts of a surface bounded by a knot is locally connected, so the
component of the knot in it is open and closed in it, and that component is a Seifert surface.

## Main results

* `SeifertSurface.exists_of_charts`: the surface and the closedness of the rest.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Topology Matrix
open Set Filter

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {J : Knot} {S : Set E3} {N : E3 → E3}

/-- In a set with the charts of a bounded surface every point has small connected neighbourhoods. -/
lemma locallyConnectedSpace_of_charts
    (hchart : ∀ x ∈ S, x ∉ J.1.image → ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧ ∃ f : E3 → ℝ,
      ContDiffOn ℝ ∞ f U ∧ S ∩ U = {y ∈ U | f y = 0} ∧
      0 < fderiv ℝ f x (N x) ∧ ∀ v, ⟪N x, v⟫ = 0 → fderiv ℝ f x v = 0)
    (hbdry : ∀ t, ∃ U : Set E3, IsOpen U ∧ J.curve t ∈ U ∧ ∃ f h : E3 → ℝ,
      ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ h U ∧
      S ∩ U = {y ∈ U | f y = 0 ∧ 0 ≤ h y} ∧ h (J.curve t) = 0 ∧
      0 < fderiv ℝ f (J.curve t) (N (J.curve t)) ∧
      (∀ v, ⟪N (J.curve t), v⟫ = 0 → fderiv ℝ f (J.curve t) v = 0) ∧
      0 < fderiv ℝ h (J.curve t)
        (WithLp.toLp 2 (WithLp.ofLp (N (J.curve t)) ⨯₃ WithLp.ofLp (deriv J.curve t)))) :
    LocallyConnectedSpace S := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun x O hO => ?_
  suffices h : ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U by
    obtain ⟨U, hUO, hU, hxU, hsc⟩ := h
    exact ⟨U, hU.mem_nhds hxU, hsc.isPathConnected.isConnected.isPreconnected, hUO⟩
  by_cases hx : (x : E3) ∈ J.1.image
  · rw [Knot.image_eq_range] at hx
    obtain ⟨t, ht⟩ := hx
    obtain ⟨V, hV, hxV, f, h, hf, hh, hS, -, hfn, hk, hdh⟩ := hbdry t
    rw [ht] at hxV hfn hk hdh
    set w : E3 := WithLp.toLp 2 (WithLp.ofLp (N x) ⨯₃ WithLp.ofLp (deriv J.curve t))
    have hw : fderiv ℝ f x w = 0 := hk w (by
      rw [PiLp.inner_apply]
      simp [w, crossProduct, Fin.sum_univ_three]
      ring)
    refine GenusRank.exists_isSimplyConnected_of_submersion (G := fun y => (f y, h y))
      (C := {q : ℝ × ℝ | q.1 = 0 ∧ 0 ≤ q.2}) hV hxV
      (((hf.contDiffAt (hV.mem_nhds hxV)).hasStrictFDerivAt (by simp)).prodMk
        ((hh.contDiffAt (hV.mem_nhds hxV)).hasStrictFDerivAt (by simp))) ?_ ?_
      (by rw [hS]; rfl) hO
    · refine LinearMap.range_eq_top.2 fun q => ⟨(q.1 / fderiv ℝ f x (N x)) • N x +
        ((q.2 - q.1 / fderiv ℝ f x (N x) * fderiv ℝ h x (N x)) / fderiv ℝ h x w) • w, ?_⟩
      simp [hw, hfn.ne', hdh.ne']
    · exact ((convex_singleton (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
        ((convex_Ici (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  · obtain ⟨V, hV, hxV, f, hf, hS, hfn, -⟩ := hchart x x.2 hx
    refine GenusRank.exists_isSimplyConnected_of_submersion (G := f) (C := {0}) hV hxV
      ((hf.contDiffAt (hV.mem_nhds hxV)).hasStrictFDerivAt (by simp)) ?_ (convex_singleton 0)
      (by rw [hS]; rfl) hO
    exact LinearMap.range_eq_top.2 fun q => ⟨(q / fderiv ℝ f x (N x)) • N x, by simp [hfn.ne']⟩

/-- The component of a knot in a compact set with the charts of a surface bounded by the knot is
a Seifert surface, and the rest of the set is closed. -/
theorem SeifertSurface.exists_of_charts (hS : IsCompact S) (hJ : J.1.image ⊆ S)
    (hN : ContinuousOn N S) (hN1 : ∀ x ∈ S, ‖N x‖ = 1)
    (hchart : ∀ x ∈ S, x ∉ J.1.image → ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧ ∃ f : E3 → ℝ,
      ContDiffOn ℝ ∞ f U ∧ S ∩ U = {y ∈ U | f y = 0} ∧
      0 < fderiv ℝ f x (N x) ∧ ∀ v, ⟪N x, v⟫ = 0 → fderiv ℝ f x v = 0)
    (hbdry : ∀ t, ∃ U : Set E3, IsOpen U ∧ J.curve t ∈ U ∧ ∃ f h : E3 → ℝ,
      ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ h U ∧
      S ∩ U = {y ∈ U | f y = 0 ∧ 0 ≤ h y} ∧ h (J.curve t) = 0 ∧
      0 < fderiv ℝ f (J.curve t) (N (J.curve t)) ∧
      (∀ v, ⟪N (J.curve t), v⟫ = 0 → fderiv ℝ f (J.curve t) v = 0) ∧
      0 < fderiv ℝ h (J.curve t)
        (WithLp.toLp 2 (WithLp.ofLp (N (J.curve t)) ⨯₃ WithLp.ofLp (deriv J.curve t))))
    (t₀ : ℝ) :
    ∃ F : SeifertSurface J.1, F.carrier = connectedComponentIn S (J.curve t₀) ∧
      IsClosed (S \ F.carrier) := by
  have := locallyConnectedSpace_of_charts hchart hbdry
  have hrange : ∀ t, J.curve t ∈ J.1.image := fun t => by
    rw [Knot.image_eq_range]; exact ⟨t, rfl⟩
  have hx₀ : J.curve t₀ ∈ S := hJ (hrange t₀)
  set T := connectedComponentIn S (J.curve t₀)
  have hTS : T ⊆ S := connectedComponentIn_subset _ _
  have hT : T = Subtype.val '' connectedComponent (⟨J.curve t₀, hx₀⟩ : S) :=
    connectedComponentIn_eq_image hx₀
  have hTc : IsCompact T := hT ▸ (have := isCompact_iff_compactSpace.1 hS
    isClosed_connectedComponent.isCompact.image continuous_subtype_val)
  have hrest : IsClosed (S \ T) := by
    have h : S \ T = Subtype.val '' (connectedComponent (⟨J.curve t₀, hx₀⟩ : S))ᶜ := by
      rw [hT, image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]
    rw [h]
    exact hS.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
      isOpen_connectedComponent.isClosed_compl
  have hJT : J.1.image ⊆ T := by
    rw [Knot.image_eq_range]
    exact (isPreconnected_range J.contDiff_curve.continuous).subset_connectedComponentIn ⟨t₀, rfl⟩
      (Knot.image_eq_range J ▸ hJ)
  have hcut : ∀ {U : Set E3}, IsOpen U → (T ∩ (U ∩ (S \ T)ᶜ)) = S ∩ (U ∩ (S \ T)ᶜ) := fun _ => by
    ext y
    exact ⟨fun h => ⟨hTS h.1, h.2⟩, fun h => ⟨by_contra fun hy => h.2.2 ⟨h.1, hy⟩, h.2⟩⟩
  have hsub : ∀ i : Fin J.1.numComponents, J.1.curve i = J.curve := fun i => by
    have : Subsingleton (Fin J.1.numComponents) := by
      rw [show J.1.numComponents = 1 from J.2]; infer_instance
    rw [Knot.curve_apply]
  refine ⟨{
    carrier := T
    normal := N
    numComponents_pos := by rw [show J.1.numComponents = 1 from J.2]; exact one_pos
    isCompact := hTc
    isConnected := isConnected_connectedComponentIn_iff.2 hx₀
    image_subset := hJT
    continuousOn_normal := hN.mono hTS
    norm_normal := fun x hx => hN1 x (hTS hx)
    exists_chart := fun x hx hxJ => ?_
    exists_boundary_chart := fun i t => ?_ }, rfl, hrest⟩
  · obtain ⟨U, hU, hxU, f, hf, he, hd⟩ := hchart x (hTS hx) hxJ
    refine ⟨U ∩ (S \ T)ᶜ, hU.inter hrest.isOpen_compl, ⟨hxU, fun h => h.2 hx⟩, f,
      hf.mono inter_subset_left, ?_, hd⟩
    rw [hcut hU, ← inter_assoc, he]
    ext y
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  · obtain ⟨U, hU, hxU, f, h, hf, hh, he, hd⟩ := hbdry t
    rw [hsub i]
    refine ⟨U ∩ (S \ T)ᶜ, hU.inter hrest.isOpen_compl,
      ⟨hxU, fun h' => h'.2 (hJT (hrange t))⟩, f, h, hf.mono inter_subset_left,
      hh.mono inter_subset_left, ?_, hd⟩
    rw [hcut hU, ← inter_assoc, he]
    ext y
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

end Canon
