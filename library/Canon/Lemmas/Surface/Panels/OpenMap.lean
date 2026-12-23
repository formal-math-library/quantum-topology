/-
Maps of glued panels which are affine on the panels.
-/
import Canon.Lemmas.Surface.Panels.Foliation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Affine maps of glued panels

A continuous map with finite fibres which is affine on the panels with one injective linear map
is open: near a natural point it is an affine bijection of coordinates, and the image of a small
disc round any other point is open and closed in a small punctured disc round the image point.
If there is also a dense set of points with one preimage at most it is a bijection.

These are auxiliary results for the proof of the classification of mapping classes.

* `Surface.Panels.exists_coord`: every point has a chart.
* `Surface.Panels.isOpenMap_of_affineAt`, `Surface.Panels.injective_of_affineAt`.
-/

noncomputable section

open Set Filter Complex Metric
open scoped Topology Real

namespace Surface

namespace Panels

variable {D : Type} [TopologicalSpace D] [Finite D] [DiscreteTopology D] {P : Panels D}

variable (P) in
/-- Every point has a chart. -/
theorem exists_coord (x : P.Space) :
    ∃ e : OpenPartialHomeomorph P.Space ℂ, x ∈ e.source := by
  by_cases hn : P.IsNatural x
  · obtain ⟨e, he, -⟩ := hn
    exact ⟨e, he⟩
  · obtain ⟨u, rfl⟩ := P.exists_spot_of_not_isNatural hn
    obtain ⟨η, hη⟩ := P.exists_isRadius u
    obtain ⟨k, -, hsrc⟩ := P.exists_chart hη (half_pos hη.pos) (half_lt_self hη.pos)
    exact ⟨k, hsrc ▸ (hη.mono (half_pos hη.pos) (half_le_self hη.pos.le)).mem_star⟩

/-- A punctured disc is connected. -/
theorem isPreconnected_ball_sdiff_center (c : ℂ) (ε : ℝ) :
    IsPreconnected (ball c ε \ {c}) := by
  have h : ball c ε \ {c} =
      (fun p : ℝ × ℝ => c + p.1 * exp (p.2 * I)) '' (Ioo 0 ε ×ˢ univ) := by
    ext z
    simp only [Set.mem_sdiff, mem_ball, mem_singleton_iff, mem_image, mem_prod, mem_univ, and_true,
      Prod.exists, dist_eq]
    constructor
    · rintro ⟨hz, hne⟩
      refine ⟨‖z - c‖, arg (z - c), ⟨norm_pos_iff.2 (sub_ne_zero.2 hne), hz⟩, ?_⟩
      rw [norm_mul_exp_arg_mul_I, add_sub_cancel]
    · rintro ⟨r, θ, ⟨h0, h1⟩, rfl⟩
      simp [abs_of_pos h0, h1, h0.ne']
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- Near a natural point over a natural point the map is open. -/
theorem image_mem_nhds_of_isNatural {Φ : P.Space → P.Space} (hΦ : Continuous Φ)
    {A : ℂ →ₗ[ℝ] ℂ} (hA : Function.Injective A)
    (haff : ∀ (e : P.Space → ℂ) x, P.AffineAt e (Φ x) LinearMap.id → P.AffineAt (e ∘ Φ) x A)
    {b : P.Space} (hb : P.IsNatural b) (hz : P.IsNatural (Φ b)) {V : Set P.Space}
    (hV : V ∈ 𝓝 b) : Φ '' V ∈ 𝓝 (Φ b) := by
  obtain ⟨f, hbf, hf⟩ := hb
  obtain ⟨e, hze, he⟩ := hz
  obtain ⟨σ, c, hev⟩ :=
    AffineAt.exists_eventually_eq hA (hf b hbf) (haff e b (he _ hze))
  set L : ℂ ≃ₜ ℂ :=
    (LinearEquiv.ofInjectiveEndo A hA).toContinuousLinearEquiv.toHomeomorph.trans
      ((Homeomorph.mulLeft₀ (((σ : ℤ) : ℂ)) (by simp)).trans (Homeomorph.addRight c))
  have hL : ∀ z, L z = ((σ : ℤ) : ℂ) * A z + c := fun z => rfl
  set h := (f.trans L.toOpenPartialHomeomorph).trans e.symm
  have hLb : L (f b) = e (Φ b) := (hL _).trans hev.self_of_nhds.symm
  have hbh : b ∈ h.source := ⟨⟨hbf, mem_univ _⟩, by
    change L (f b) ∈ e.target
    rw [hLb]
    exact e.map_source hze⟩
  have heq : ∀ᶠ y in 𝓝 b, Φ y = h y := by
    filter_upwards [hev, hΦ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hze),
      h.open_source.mem_nhds hbh] with y hy hye hyh
    change Φ y = e.symm (L (f y))
    rw [hL, ← hy]
    exact (e.left_inv hye).symm
  have hin : V ∩ {y | Φ y = h y} ∈ 𝓝 b := inter_mem hV heq
  have hmap := h.map_nhds_eq hbh
  have h1 : h '' (V ∩ {y | Φ y = h y}) ∈ 𝓝 (h b) := hmap ▸ image_mem_map hin
  rw [← heq.self_of_nhds] at h1
  refine mem_of_superset h1 ?_
  rintro _ ⟨y, ⟨hy, hye⟩, rfl⟩
  exact ⟨y, hy, hye⟩

/-- An affine map with finite fibres is open. -/
theorem isOpenMap_of_affineAt {Φ : P.Space → P.Space} (hΦ : Continuous Φ)
    {A : ℂ →ₗ[ℝ] ℂ} (hA : Function.Injective A)
    (haff : ∀ (e : P.Space → ℂ) x, P.AffineAt e (Φ x) LinearMap.id → P.AffineAt (e ∘ Φ) x A)
    (hfin : ∀ y, (Φ ⁻¹' {y}).Finite) : IsOpenMap Φ := by
  refine isOpenMap_iff_nhds_le.2 fun a => ?_
  intro s hs
  rw [mem_map] at hs
  set y := Φ a
  set N := {z : P.Space | ¬ P.IsNatural z}
  have hN : N.Finite := P.finite_not_isNatural
  obtain ⟨h, hah⟩ := P.exists_coord a
  -- a small closed disc round `a`
  obtain ⟨ε, hε, hεs, hεN, hεy⟩ : ∃ ε > 0, closedBall (h a) ε ⊆ h.target ∧
      (∀ w ∈ closedBall (h a) ε, w ≠ h a → P.IsNatural (h.symm w) ∧ Φ (h.symm w) ≠ y) ∧
      ∀ w ∈ closedBall (h a) ε, h.symm w ∈ Φ ⁻¹' s := by
    have hbad : ((N ∪ Φ ⁻¹' {y}) \ {a}).Finite := (hN.union (hfin y)).sdiff
    have h0 : {w | w ∈ h.target ∧ h.symm w ∈ Φ ⁻¹' s ∧
        h.symm w ∉ (N ∪ Φ ⁻¹' {y}) \ {a}} ∈ 𝓝 (h a) := by
      have hc : ContinuousAt h.symm (h a) := h.continuousAt_symm (h.map_source hah)
      have e : h.symm (h a) = a := h.left_inv hah
      have e1 : Φ ⁻¹' s ∈ 𝓝 (h.symm (h a)) := by
        rw [e]
        exact hs
      have e2 : ((N ∪ Φ ⁻¹' {y}) \ {a})ᶜ ∈ 𝓝 (h.symm (h a)) := by
        rw [e]
        exact hbad.isClosed.isOpen_compl.mem_nhds fun ha => ha.2 rfl
      filter_upwards [h.open_target.mem_nhds (h.map_source hah), hc.preimage_mem_nhds e1,
        hc.preimage_mem_nhds e2] with w h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 h0
    refine ⟨ε, hε, fun w hw => (hsub hw).1, fun w hw hne => ?_, fun w hw => (hsub hw).2.1⟩
    have hbad := (hsub hw).2.2
    have hne' : h.symm w ≠ a := fun e => hne (by rw [← e, h.right_inv (hsub hw).1])
    refine ⟨by_contra fun hn => hbad ⟨Or.inl hn, hne'⟩, fun e => hbad ⟨Or.inr e, hne'⟩⟩
  have hcont : ContinuousOn (Φ ∘ h.symm) h.target :=
    hΦ.comp_continuousOn h.continuousOn_symm
  set I' := (Φ ∘ h.symm) '' ball (h a) ε
  have hIs : I' ⊆ s := by
    rintro _ ⟨w, hw, rfl⟩
    exact hεy w (ball_subset_closedBall hw)
  have hsph : y ∉ (Φ ∘ h.symm) '' sphere (h a) ε := by
    rintro ⟨w, hw, e⟩
    exact (hεN w (sphere_subset_closedBall hw) (ne_of_mem_sphere hw hε.ne')).2 e
  have hsphc : IsClosed ((Φ ∘ h.symm) '' sphere (h a) ε) :=
    ((isCompact_sphere _ _).image_of_continuousOn
      (hcont.mono (sphere_subset_closedBall.trans hεs))).isClosed
  -- a punctured disc round the image point
  obtain ⟨k, hyk⟩ := P.exists_coord y
  obtain ⟨δ, hδ, hδt, hδs⟩ : ∃ δ > 0, ball (k y) δ ⊆ k.target ∧
      ∀ w ∈ ball (k y) δ, k.symm w ∉ (Φ ∘ h.symm) '' sphere (h a) ε ∪ N \ {y} := by
    have hcl : IsClosed ((Φ ∘ h.symm) '' sphere (h a) ε ∪ N \ {y}) :=
      hsphc.union hN.sdiff.isClosed
    have hc : ContinuousAt k.symm (k y) := k.continuousAt_symm (k.map_source hyk)
    have h0 : {w | w ∈ k.target ∧
        k.symm w ∉ (Φ ∘ h.symm) '' sphere (h a) ε ∪ N \ {y}} ∈ 𝓝 (k y) := by
      have e1 : ((Φ ∘ h.symm) '' sphere (h a) ε ∪ N \ {y})ᶜ ∈ 𝓝 (k.symm (k y)) := by
        rw [k.left_inv hyk]
        exact hcl.isOpen_compl.mem_nhds fun e => e.elim hsph fun e => e.2 rfl
      filter_upwards [k.open_target.mem_nhds (k.map_source hyk), hc.preimage_mem_nhds e1]
        with w h1 h2 using ⟨h1, h2⟩
    obtain ⟨δ, hδ, hsub⟩ := nhds_basis_ball.mem_iff.1 h0
    exact ⟨δ, hδ, fun w hw => (hsub hw).1, fun w hw => (hsub hw).2⟩
  set O := k.symm '' ball (k y) δ
  set O' := k.symm '' (ball (k y) δ \ {k y})
  have hO : O ∈ 𝓝 y := by
    have := k.symm.map_nhds_eq (k.map_source hyk)
    rw [k.left_inv hyk] at this
    exact this ▸ image_mem_map (ball_mem_nhds _ hδ)
  have hO' : IsPreconnected O' := (isPreconnected_ball_sdiff_center _ _).image _
    (k.continuousOn_symm.mono (sdiff_subset.trans hδt))
  have hne_y : ∀ z ∈ O', z ≠ y := by
    rintro _ ⟨w, ⟨hw, hwne⟩, rfl⟩ e
    exact hwne (by rw [mem_singleton_iff, ← e, k.right_inv (hδt hw)])
  -- the image is open and closed in it
  have hopen : ∀ z ∈ O' ∩ I', I' ∈ 𝓝 z := by
    rintro z ⟨hz, w, hw, rfl⟩
    have hwne : w ≠ h a := fun e => hne_y _ hz (by simp [e, h.left_inv hah, y])
    obtain ⟨hnat, -⟩ := hεN w (ball_subset_closedBall hw) hwne
    have hznat : P.IsNatural (Φ (h.symm w)) := by
      obtain ⟨v, ⟨hv, hv'⟩, e⟩ := hz
      exact by_contra fun hn =>
        hδs v hv (Or.inr ⟨by rw [e]; exact hn, by rw [e]; exact hne_y _ ⟨v, ⟨hv, hv'⟩, e⟩⟩)
    have hwt := hεs (ball_subset_closedBall hw)
    refine mem_of_superset (image_mem_nhds_of_isNatural hΦ hA haff hnat hznat
      (h.symm.map_nhds_eq hwt ▸ image_mem_map (isOpen_ball.mem_nhds hw))) ?_
    rw [← image_comp]
  have hclosed : ∀ z ∈ O', z ∈ closure I' → z ∈ I' := by
    intro z hz hzc
    have hK : IsClosed ((Φ ∘ h.symm) '' closedBall (h a) ε) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (hcont.mono hεs)).isClosed
    obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hK hzc
    rcases (mem_closedBall.1 hw).lt_or_eq with hlt | heq
    · exact ⟨w, mem_ball.2 hlt, rfl⟩
    · obtain ⟨v, ⟨hv, -⟩, e⟩ := hz
      exact absurd (Or.inl ⟨w, mem_sphere.2 heq, e.symm⟩) (hδs v hv)
  have hnonempty : (O' ∩ I').Nonempty := by
    have hc : ContinuousAt (Φ ∘ h.symm) (h a) :=
      hcont.continuousAt (h.open_target.mem_nhds (h.map_source hah))
    have hea : (Φ ∘ h.symm) (h a) = y := by simp [h.left_inv hah, y]
    obtain ⟨w, ⟨hwO, hwb⟩, hwne⟩ := ((((hc.eventually (hea.symm ▸ hO)).and
      (ball_mem_nhds (h a) hε)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {h a}ᶜ))).exists
    have hne := (hεN w (ball_subset_closedBall hwb) hwne).2
    obtain ⟨v, hv, e⟩ := hwO
    exact ⟨_, ⟨v, ⟨hv, fun ev => hne (e.symm.trans (by rw [ev, k.left_inv hyk]))⟩, e⟩,
      w, hwb, rfl⟩
  have hsub : O' ⊆ I' := by
    have hint : O' ⊆ interior I' ∪ (closure I')ᶜ := by
      intro z hz
      by_cases hzc : z ∈ closure I'
      · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen z ⟨hz, hclosed z hz hzc⟩))
      · exact Or.inr hzc
    obtain ⟨z, hz, hzI⟩ := hnonempty
    exact (hO'.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) hint
      ⟨z, hz, mem_interior_iff_mem_nhds.2 (hopen z ⟨hz, hzI⟩)⟩).trans interior_subset
  refine mem_of_superset hO ?_
  rintro _ ⟨w, hw, rfl⟩
  refine hIs ?_
  by_cases e : w = k y
  · exact ⟨h a, mem_ball_self hε, by simp [e, h.left_inv hah, k.left_inv hyk, y]⟩
  · exact hsub ⟨w, ⟨hw, e⟩, rfl⟩

/-- An affine map with finite fibres and a dense set of points with one preimage at most is
injective. -/
theorem injective_of_affineAt {Φ : P.Space → P.Space} (hΦ : Continuous Φ)
    {A : ℂ →ₗ[ℝ] ℂ} (hA : Function.Injective A)
    (haff : ∀ (e : P.Space → ℂ) x, P.AffineAt e (Φ x) LinearMap.id → P.AffineAt (e ∘ Φ) x A)
    (hfin : ∀ y, (Φ ⁻¹' {y}).Finite) (hone : Dense {y | (Φ ⁻¹' {y}).Subsingleton}) :
    Function.Injective Φ := by
  intro a b hab
  by_contra hne
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hne
  have hopen := isOpenMap_of_affineAt hΦ hA haff hfin
  obtain ⟨z, ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩, hz⟩ := hone.inter_open_nonempty _
    ((hopen U hU).inter (hopen V hV)) ⟨Φ a, ⟨a, haU, rfl⟩, ⟨b, hbV, hab.symm⟩⟩
  exact disjoint_left.1 hUV hu (hz (hvu : v ∈ Φ ⁻¹' {Φ u}) rfl ▸ hv)

end Panels

end Surface

end
