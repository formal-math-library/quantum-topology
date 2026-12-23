/-
Parity of intersections and of the number of ends of curve diagrams of the closed unit disc.
-/
import Canon.Lemmas.MarkedSurface.PlanarLocal
import Canon.Lemmas.MarkedSurface.PlanarParity
import Canon.Lemmas.MarkedSurface.PlaneSubspace
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.Lemmas.Jordan.Eilenberg

/-!
# Parity on the closed unit disc

The closed unit disc of `ℂ` with marked points on its boundary circle is a marked surface with
boundary.  Two global facts about its curve diagrams come from the parity of the number of ends
of a planar graph (`MarkedSurface.even_card_of_planarAt_halfLine`).

* `MarkedSurface.exists_chart_image_val`: a planar chart of a subspace of the plane is a chart
  of the plane, for all subsets of the subspace at once.
* `MarkedSurface.even_ncard_inter_disc`: a curve diagram of the disc without marked points and
  any curve diagram of the disc that meet transversally have an even number of common points.
* `MarkedSurface.not_halfPlanarAt_ray_of_inter_eq_singleton`: on a subspace of the plane no
  curve diagram has a single marked point at which a single strand ends.
-/

open Set Topology Metric

namespace MarkedSurface

/-! ### Charts of a subspace of the plane -/

/-- A planar chart `e` of a subspace `X` of the plane at the point `p` gives a chart of the
plane at `p` with the same value at `p`, which carries the image in the plane of each subset of
`X` onto the set that `e` carries this subset onto. -/
theorem exists_chart_image_val {X : Set ℂ} (e : OpenPartialHomeomorph X ℂ) {p : X}
    (hp : p ∈ e.source) :
    ∃ e' : OpenPartialHomeomorph ℂ ℂ, (p : ℂ) ∈ e'.source ∧ e' p = e p ∧
      ∀ (K : Set X) (A : Set ℂ), e '' (K ∩ e.source) = A ∩ e.target →
        e' '' (Subtype.val '' K ∩ e'.source) = A ∩ e'.target := by
  have hV := isOpen_image_val_source e
  have hVX : Subtype.val '' e.source ⊆ X := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hsymm : ∀ x : X, (x : ℂ) ∈ Subtype.val '' e.source →
      (subtypeChart X hV hVX p).symm (x : ℂ) = x := fun x hx =>
    (subtypeChart X hV hVX p).left_inv hx
  have hsource : ∀ z : ℂ, z ∈ ((subtypeChart X hV hVX p).symm.trans e).source →
      ∃ x : X, x ∈ e.source ∧ (x : ℂ) = z := by
    rintro z ⟨⟨x, hx, rfl⟩, -⟩
    exact ⟨x, hx, rfl⟩
  refine ⟨(subtypeChart X hV hVX p).symm.trans e, ?_, ?_, fun K A hKe => ?_⟩
  · refine ⟨⟨p, hp, rfl⟩, ?_⟩
    change (subtypeChart X hV hVX p).symm (p : ℂ) ∈ e.source
    rwa [hsymm p ⟨p, hp, rfl⟩]
  · change e ((subtypeChart X hV hVX p).symm (p : ℂ)) = e p
    rw [hsymm p ⟨p, hp, rfl⟩]
  · rw [image_inter_source_eq_iff] at hKe ⊢
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hsource z hz
    change (x : ℂ) ∈ Subtype.val '' K ↔ e ((subtypeChart X hV hVX p).symm (x : ℂ)) ∈ A
    rw [hsymm x ⟨x, hx, rfl⟩, ← hKe x hx]
    exact ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy, fun hxK => ⟨x, hxK, rfl⟩⟩

/-! ### The closed unit disc -/

section disc

variable {M : Set (closedBall (0 : ℂ) 1)}

/-- An unmarked point of a curve diagram of the closed unit disc lies in the open unit disc: the
diagram has a planar chart at the point, and the disc has none at a point of the unit circle. -/
theorem IsCurveDiagram.norm_lt_one_of_notMem {K : Set (closedBall (0 : ℂ) 1)}
    (hK : IsCurveDiagram M K) {p : closedBall (0 : ℂ) 1} (hp : p ∈ K) (hpM : p ∉ M) :
    ‖(p : ℂ)‖ < 1 := by
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2) fun h =>
    not_exists_chart_closedBall_of_norm_eq_one h ?_
  rcases hK.unmarked p hp hpM with ⟨e, he, -⟩ | ⟨e, he, -⟩ <;> exact ⟨e, he⟩

/-- **Parity of intersections in the disc.**  In the closed unit disc with marked points on the
unit circle, a curve diagram through no marked point and an arbitrary curve diagram that meet
transversally have an even number of common points. -/
theorem even_ncard_inter_disc (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    {K₁ K₂ : Set (closedBall (0 : ℂ) 1)} (h₁ : IsCurveDiagram M K₁) (h₂ : IsCurveDiagram M K₂)
    (h : Transverse M K₁ K₂) (h₁M : K₁ ∩ M = ∅) : Even (K₁ ∩ K₂).ncard := by
  have hnM : ∀ p ∈ K₁, p ∉ M := fun p hp hpM =>
    Set.eq_empty_iff_forall_notMem.1 h₁M p ⟨hp, hpM⟩
  have hL₁ : IsCompact (Subtype.val '' K₁) := h₁.isCompact.image continuous_subtype_val
  have hL₂ : IsCompact (Subtype.val '' K₂) := h₂.isCompact.image continuous_subtype_val
  -- `K₁` lies in a closed disc of radius less than `1`
  obtain ⟨r, hr1, hr⟩ : ∃ r < (1 : ℝ), ∀ p ∈ K₁, ‖(p : ℂ)‖ ≤ r := by
    rcases K₁.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, zero_lt_one, fun p hp => absurd hp (Set.notMem_empty p)⟩
    · obtain ⟨p₀, hp₀, hmax⟩ := h₁.isCompact.exists_isMaxOn hne
        (continuous_norm.comp continuous_subtype_val).continuousOn
      exact ⟨‖(p₀ : ℂ)‖, h₁.norm_lt_one_of_notMem hp₀ (hnM p₀ hp₀),
        fun p hp => isMaxOn_iff.1 hmax p hp⟩
  have hinter : Subtype.val '' K₁ ∩ Subtype.val '' K₂ = Subtype.val '' (K₁ ∩ K₂) :=
    (Set.image_inter Subtype.val_injective).symm
  have key := even_ncard_inter_of_forall_chart_off hL₁ hL₂ (E := (closedBall (0 : ℂ) r)ᶜ)
    ?_ ?_ ?_ ?_
  · rw [hinter, Set.ncard_image_of_injective _ Subtype.val_injective] at key
    exact key.2
  · rintro _ ⟨p, hp, rfl⟩
    exact (h₁.unmarked p hp (hnM p hp)).imp PlanarAt.image_val PlanarAt.image_val
  · -- the complement of the smaller disc is connected and reaches the far left
    intro z hz
    refine ⟨(closedBall (0 : ℂ) r)ᶜ, Jordan.isPreconnected_compl_closedBall 0 r, hz, ?_,
      fun N => ⟨((-(max N r + 1) : ℝ) : ℂ), ?_, ?_⟩⟩
    · rintro w hw ⟨p, hp, rfl⟩
      exact hw (mem_closedBall_zero_iff.2 (hr p hp))
    · rw [Set.mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, not_le]
      exact lt_of_lt_of_le (by linarith [le_max_right N r]) (le_abs_self _)
    · rw [Complex.ofReal_re]
      linarith [le_max_left N r]
  · rintro _ ⟨p, hp, rfl⟩ hpE
    have hpr : ‖(p : ℂ)‖ ≤ r := by
      rw [Set.mem_compl_iff, not_not, mem_closedBall_zero_iff] at hpE
      exact hpE
    have hpM : p ∉ M := fun hpM => by
      have := hM p hpM
      linarith
    exact (h₂.unmarked p hp hpM).imp PlanarAt.image_val PlanarAt.image_val
  · rintro _ ⟨⟨p, hp₁, rfl⟩, ⟨p', hp₂, hpp'⟩⟩
    have hp₂' : p ∈ K₂ := Subtype.ext hpp' ▸ hp₂
    obtain ⟨e, hpe, he0, hK₁e, hK₂e⟩ := h.1 p ⟨hp₁, hp₂'⟩ (hnM p hp₁)
    obtain ⟨e', hpe', he'p, he'⟩ := exists_chart_image_val e hpe
    exact ⟨e', hpe', he'p.trans he0, he' K₁ _ hK₁e, he' K₂ _ hK₂e⟩

end disc

/-! ### The number of ends -/

/-- **No diagram with a single end.**  On a subspace `X` of the plane, such as the closed unit
disc, a curve diagram through exactly one marked point is not a single ray in a half-planar
chart at that point.  Otherwise the diagram without the part of the ray in a small half-disc of
the chart would be a compact subset of the plane that is a line or a cross near each of its
points, except at the cut point, where it is a closed half-line: a planar graph with a single
end. -/
theorem not_halfPlanarAt_ray_of_inter_eq_singleton {X : Set ℂ} {M K : Set X}
    (hK : IsCurveDiagram M K) {p : X} (hp : K ∩ M = {p}) {u : ℂ} (hu : 0 < u.im) :
    ¬ HalfPlanarAt K p (star {u}) := by
  rintro ⟨e, hpe, hp0, hKe⟩
  rw [image_inter_source_eq_iff] at hKe
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hstar : ∀ z : ℂ, z ∈ star {u} ↔ ∃ t : ℝ, 0 ≤ t ∧ z = t * u := fun z => by
    simp [star]
  -- a half-disc in the image of the chart
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e p) (e.map_source hpe)
  have htarget : ∀ w : halfPlane, ‖(w : ℂ)‖ < r → w ∈ e.target := fun w hw => hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, hp0, dist_zero_right]
    exact hw)
  set ρ : ℝ := r / (2 * ‖u‖) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ * ‖u‖ < r := by
    have h1 : ρ * ‖u‖ = r / 2 := by
      rw [hρ]
      field_simp
    linarith
  -- the point of the ray at which the diagram is cut
  let q : halfPlane := ⟨ρ * u, by
    change 0 ≤ ((ρ : ℂ) * u).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    positivity⟩
  have hqn : ‖(q : ℂ)‖ = ρ * ‖u‖ := by
    change ‖(ρ : ℂ) * u‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have hqt : q ∈ e.target := htarget q (by rw [hqn]; exact hρr)
  set c : X := e.symm q with hc
  have hce : c ∈ e.source := e.map_target hqt
  have hec : e c = q := e.right_inv hqt
  -- the part of the diagram over the open half-disc is removed
  set G : Set X := e.source ∩ e ⁻¹' {w : halfPlane | ‖(w : ℂ)‖ < ρ * ‖u‖} with hG
  have hGo : IsOpen G := e.isOpen_inter_preimage
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  have hpG : p ∈ G := ⟨hpe, by
    change ‖(e p : ℂ)‖ < _
    rw [hp0, norm_zero]
    positivity⟩
  have hK'c : IsCompact (K \ G) := hK.isCompact.diff hGo
  -- the preimage of the closed half-disc is closed
  set Cl : Set X := e.symm '' {w : halfPlane | ‖(w : ℂ)‖ ≤ ρ * ‖u‖} with hCl
  have hClc : IsClosed Cl := by
    have hcl : IsClosed (halfPlane : Set ℂ) := isClosed_le continuous_const Complex.continuous_im
    have hcomp : IsCompact {w : halfPlane | ‖(w : ℂ)‖ ≤ ρ * ‖u‖} := by
      have h1 := hcl.isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_closedBall (0 : ℂ) (ρ * ‖u‖))
      convert h1 using 1
      ext w
      simp
    exact (hcomp.image_of_continuousOn (e.continuousOn_symm.mono fun w hw =>
      htarget w (lt_of_le_of_lt hw hρr))).isClosed
  have hGCl : G ⊆ Cl := fun x hx =>
    ⟨e x, (le_of_lt hx.2 : ‖((e x : halfPlane) : ℂ)‖ ≤ ρ * ‖u‖), e.left_inv hx.1⟩
  -- the cut point is the only point of the rest over the closed half-disc
  have hKCl : ∀ x ∈ K \ G, x ∈ Cl → x = c := by
    rintro x ⟨hxK, hxG⟩ ⟨w, hw, rfl⟩
    have hwt : w ∈ e.target := htarget w (lt_of_le_of_lt hw hρr)
    have hxs : e.symm w ∈ e.source := e.map_target hwt
    have hwn : ‖(w : ℂ)‖ = ρ * ‖u‖ := by
      refine le_antisymm hw (not_lt.1 fun hlt => hxG ⟨hxs, ?_⟩)
      change ‖(e (e.symm w) : ℂ)‖ < _
      rwa [e.right_inv hwt]
    obtain ⟨t, ht, hwt''⟩ := (hstar _).1 ((hKe _ hxs).1 hxK)
    rw [e.right_inv hwt] at hwt''
    have hwt' : (w : ℂ) = t * u := hwt''
    have htρ : t = ρ := by
      rw [hwt', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at hwn
      exact mul_right_cancel₀ hun.ne' hwn
    rw [hc]
    congr 1
    apply Subtype.ext
    rw [hwt', htρ]
  -- at the cut point the rest is a closed half-line
  have hcK' : PlanarAt (K \ G) c {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
    let φ : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-((ρ : ℂ) * u))).trans
      (Homeomorph.mulLeft₀ u⁻¹ (inv_ne_zero hu0))
    have hφ : ∀ z : ℂ, φ z = u⁻¹ * (z + -((ρ : ℂ) * u)) := fun z => rfl
    have hcs : c ∈ (e.trans upperChart).source := ⟨hce, by
      change 0 < ((e c : halfPlane) : ℂ).im
      rw [hec]
      change 0 < ((ρ : ℂ) * u).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      positivity⟩
    obtain ⟨e₁, h1, h2, h3⟩ := exists_chart_of_forall (e.trans upperChart) (p := c) hcs
      isOpen_univ (mem_univ _) φ (K := K \ G) (A := {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}) (by
        intro x hx _
        have hxs : x ∈ e.source := hx.1
        change x ∈ K \ G ↔ φ ((e x : halfPlane) : ℂ) ∈ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}
        rw [hφ]
        constructor
        · rintro ⟨hxK, hxG⟩
          obtain ⟨t, ht, hxt⟩ := (hstar _).1 ((hKe x hxs).1 hxK)
          have hxt' : ((e x : halfPlane) : ℂ) = t * u := hxt
          have hρt : ρ ≤ t := by
            by_contra hlt
            refine hxG ⟨hxs, ?_⟩
            change ‖((e x : halfPlane) : ℂ)‖ < _
            rw [hxt', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
            exact mul_lt_mul_of_pos_right (not_le.1 hlt) hun
          have hval : u⁻¹ * (((e x : halfPlane) : ℂ) + -((ρ : ℂ) * u)) = ((t - ρ : ℝ) : ℂ) := by
            rw [hxt']
            push_cast
            field_simp
            ring
          rw [hval]
          exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; linarith⟩
        · rintro ⟨him, hre⟩
          set w : ℂ := u⁻¹ * (((e x : halfPlane) : ℂ) + -((ρ : ℂ) * u)) with hw
          have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
          have hxt : ((e x : halfPlane) : ℂ) = ((w.re + ρ : ℝ) : ℂ) * u := by
            have h4 : u * w = ((e x : halfPlane) : ℂ) + -((ρ : ℂ) * u) := by
              rw [hw]
              field_simp
            have h5 : ((e x : halfPlane) : ℂ) = u * w + (ρ : ℂ) * u := by
              rw [h4]
              ring
            rw [h5, hwr]
            push_cast
            simp only [Complex.ofReal_re]
            ring
          have hxK : x ∈ K := (hKe x hxs).2 ((hstar _).2 ⟨w.re + ρ, by linarith, hxt⟩)
          refine ⟨hxK, fun hxG => ?_⟩
          have h6 : ‖((e x : halfPlane) : ℂ)‖ < ρ * ‖u‖ := hxG.2
          rw [hxt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ w.re + ρ)] at h6
          have h7 := lt_of_mul_lt_mul_right h6 hun.le
          linarith)
    refine ⟨e₁, h1, ?_, h3⟩
    rw [h2]
    change φ ((e c : halfPlane) : ℂ) = 0
    rw [hec, hφ]
    change u⁻¹ * ((ρ : ℂ) * u + -((ρ : ℂ) * u)) = 0
    rw [add_neg_cancel, mul_zero]
  -- elsewhere the rest is the diagram, which has no marked point there
  have heven : ∀ a ∈ Subtype.val '' (K \ G), a ∉ ({(c : ℂ)} : Finset ℂ) →
      PlanarAt (Subtype.val '' (K \ G)) a {z | z.im = 0} ∨
        PlanarAt (Subtype.val '' (K \ G)) a cross := by
    rintro _ ⟨x, hx, rfl⟩ hxc
    have hxc' : x ≠ c := fun h => hxc (by rw [h, Finset.mem_singleton])
    have hxM : x ∉ M := fun hxM => by
      have h1 : x ∈ K ∩ M := ⟨hx.1, hxM⟩
      rw [hp, Set.mem_singleton_iff] at h1
      exact hx.2 (h1 ▸ hpG)
    have hxCl : x ∉ Cl := fun h => hxc' (hKCl x hx h)
    have hloc : ∀ L : Set ℂ, PlanarAt K x L → PlanarAt (Subtype.val '' (K \ G)) (x : ℂ) L :=
      fun L hL => (hL.of_inter_eq hClc.isOpen_compl hxCl
        (show K ∩ Clᶜ = K \ G ∩ Clᶜ from Set.ext fun y =>
          ⟨fun hy => ⟨⟨hy.1, fun hyG => hy.2 (hGCl hyG)⟩, hy.2⟩,
            fun hy => ⟨hy.1.1, hy.2⟩⟩)).image_val
    exact (hK.unmarked x hx.1 hxM).imp (hloc _) (hloc _)
  have h := even_card_of_planarAt_halfLine (hK'c.image continuous_subtype_val) {(c : ℂ)}
    (fun o ho => by
      rw [Finset.mem_singleton] at ho
      rw [ho]
      exact hcK'.image_val) heven
  rw [Finset.card_singleton] at h
  exact Nat.not_even_one h

end MarkedSurface
