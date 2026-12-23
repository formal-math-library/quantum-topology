/-
Surfaces stretched far leave every fixed surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.ShortCircle
import Canon.Lemmas.StableMappingClass.Recon.Connected.SmallFibre
import Canon.Lemmas.StableMappingClass.Recon.Connected.Stretched
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Long bands

An almost conformal map of a fixed compact surface onto a surface stretched far enough carries
some fibre of the band into small sets, as test functions hardly vary on some segment across.
The map to the circle would then have a logarithm, so there are no such maps.

## Main results

* `StableMappingClass.Recon.Band.exists_isEmpty_dilatation`: no almost conformal homeomorphism.
-/

open Bruschlinsky Set Function Metric Filter Topology StableMappingClass.Moduli
open scoped Manifold ContDiff NNReal Complex

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A point of a union of small sets along a walk of overlaps is near the first. -/
theorem dist_le_of_walk {Y : Type*} [PseudoMetricSpace Y] {ι : Type*} {A : ι → Set Y} {d : ℝ}
    (hd : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ d) {G : SimpleGraph ι}
    (hG : ∀ i j, G.Adj i j → (A i ∩ A j).Nonempty) {i j : ι} (p : G.Walk i j) :
    ∀ x ∈ A i, ∀ y ∈ A j, dist x y ≤ (p.length + 1) * d := by
  induction p with
  | nil => intro x hx y hy; simpa using hd _ x hx y hy
  | @cons a b c hab p ih =>
    intro x hx y hy
    obtain ⟨z, hza, hzb⟩ := hG a b hab
    refine (dist_triangle x z y).trans ?_
    rw [SimpleGraph.Walk.length_cons, Nat.cast_succ]
    linarith [hd a x hx z hza, ih z hzb y hy]

namespace Band

variable (B : Band X)

/-- **Long bands**: no almost conformal homeomorphism of a given compact surface onto a surface
stretched far. -/
theorem exists_isEmpty_dilatation (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [CompactSpace Y] :
    ∃ S : ℝ, ∀ s : ℝ≥0, S ≤ s → ∀ h : Y ≃ₜ B.Stretched s,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h → ¬ HasDilatationLE h univ (1 / 2) := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ Y
  let := TopologicalSpace.metrizableSpaceMetric Y
  -- small sets lie in discs
  choose e R hR he het hes hU K₀ hK₀ hK₀P heK using fun y : Y =>
    exists_disc_off (finite_empty (α := Y)) (notMem_empty y) univ_mem
  obtain ⟨η₀, hη₀, hcov⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (c := fun y : Y => (e y).source ∩ e y ⁻¹' ball (e y y) (R y / 2))
    (fun y => (e y).isOpen_inter_preimage isOpen_ball)
    (fun y _ => mem_iUnion.2 ⟨y, hes y, mem_ball_self (half_pos (hR y))⟩)
  set η₁ := η₀ / (4 * (B.card + 2)) with hη₁
  have hη₁pos : 0 < η₁ := by positivity
  obtain ⟨k, φ, f, η, K, hη, hK, hKP, hφ, hsep⟩ := exists_tests (finite_empty (α := Y))
    isCompact_univ (disjoint_empty _) (N := fun y => ball y η₁)
    fun y _ => ball_mem_nhds y hη₁pos
  obtain ⟨M, hM⟩ := exists_strip_oscillation_le (κ := Fin B.card) φ f
    (fun j => ⟨(hφ j).1, (hφ j).2.1, (hφ j).2.2.1, (hφ j).2.2.2.1⟩) hη
  have hr : 0 < B.radius := by linarith [B.width_pos, B.width_le]
  set a := B.radius / (4 * Real.pi) with ha
  have hapos : 0 < a := div_pos hr (mul_pos four_pos Real.pi_pos)
  have ha2 : a * (2 * Real.pi) = B.radius / 2 := by
    rw [ha]; field_simp; norm_num
  refine ⟨max M 0 * a, fun s hs h hhC hhd => ?_⟩
  -- the strips
  let Aff : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (a : ℂ) (by exact_mod_cast hapos.ne')).trans
    (Homeomorph.addRight (-((B.radius / 4 : ℝ) * Complex.I)))
  have hAff : Aff.toOpenPartialHomeomorph.symm.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := by
    refine ⟨fun z _ => ?_, fun z _ => ?_⟩
    · refine (DifferentiableAt.mdifferentiableAt ?_).mdifferentiableWithinAt
      exact (differentiableAt_id.add_const _).const_mul _
    · refine (DifferentiableAt.mdifferentiableAt ?_).mdifferentiableWithinAt
      exact (differentiableAt_id.const_mul _).add_const _
  let Γ : Fin B.card → OpenPartialHomeomorph (B.Stretched s) ℂ := fun i =>
    (B.stretchedCoord s i).trans Aff.toOpenPartialHomeomorph.symm
  have hΓ : ∀ i, (Γ i).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := fun i =>
    (mdifferentiable_of_mem_atlas (Or.inl (mem_range_self i))).trans hAff
  have hstrict : StrictMono (B.stretch s) := fun u v huv => by
    rw [B.stretch_apply, B.stretch_apply]
    exact add_lt_add_of_lt_of_le huv (mul_le_mul_of_nonneg_left (B.monotone_step huv.le) s.2)
  set t₂ := (s : ℝ) / a
  have hτ : ∀ t ∈ Icc 0 t₂, (B.stretch s).symm (a * t) ∈ Icc (-B.width) B.width := fun t ht => by
    have h0 : 0 ≤ a * t := mul_nonneg hapos.le ht.1
    have h1 : a * t ≤ s := by
      rw [mul_comm]; exact (le_div_iff₀ hapos).1 ht.2
    have hw := B.width_pos
    constructor
    · rw [← hstrict.le_iff_le, (B.stretch s).apply_symm_apply, B.stretch_apply,
        B.step_of_le (by linarith)]
      linarith
    · rw [← hstrict.le_iff_le, (B.stretch s).apply_symm_apply, B.stretch_apply,
        B.step_of_ge (by linarith)]
      linarith
  have hAffre : ∀ w : ℂ, (Aff w).re = a * w.re ∧ (Aff w).im = a * w.im - B.radius / 4 :=
    fun w => by constructor <;> simp [Aff, sub_eq_add_neg]
  have hstrip : ∀ i, Icc 0 t₂ ×ℂ Icc 0 (2 * Real.pi) ⊆ (Γ i).target := fun i w hw => by
    refine ⟨trivial, trivial, ?_⟩
    change (B.stretchPlane s).symm (Aff w) ∈ (B.coord i).target
    rw [B.target_eq, mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 := hτ w.re hw.1
    have h2 : |a * w.im - B.radius / 4| ≤ B.radius / 4 := by
      rw [abs_le]
      constructor
      · linarith [mul_nonneg hapos.le hw.2.1]
      · linarith [mul_le_mul_of_nonneg_left hw.2.2 hapos.le]
    have h3 : ((B.stretchPlane s).symm (Aff w)).re = (B.stretch s).symm (a * w.re) := by
      simp [stretchPlane, (hAffre w).1]
    have h4 : ((B.stretchPlane s).symm (Aff w)).im = a * w.im - B.radius / 4 := by
      simp [stretchPlane, (hAffre w).2]
    rw [h3, h4]
    linarith [abs_le.2 h1, B.width_le]
  obtain ⟨t, ht, hosc⟩ := hM h univ isOpen_univ (fun j => subset_univ _) hhC.contMDiffOn
    h.injective.injOn hhd 0 t₂
    (by
      rw [sub_zero, le_div_iff₀ hapos]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hapos.le).trans hs)
    (fun i => (Γ i).symm) (fun i => (Γ i).target) fun i => ⟨(Γ i).open_target, hstrip i,
      (contMDiffOn_real_of_mdifferentiableOn (Γ i).open_target (hΓ i).2).of_le
        (by exact_mod_cast le_top),
      (Γ i).symm.injOn.mono fun w hw => hstrip i ⟨hw.1, hw.2.1, hw.2.2.le⟩,
      (hasDilatationLE_zero_of_bijective (f := (Γ i).symm)
        (fun u hu => (hΓ i).mdifferentiableAt_symm hu)
        (fun u hu => (hΓ i).symm.mfderiv_bijective hu)).mono Subset.rfl (by norm_num)⟩
  -- the segments in the fixed surface
  let seg : Fin B.card → Set Y := fun i =>
    h.symm '' ((Γ i).symm '' ((fun θ : ℝ => (t : ℂ) + θ * Complex.I) '' Icc 0 (2 * Real.pi)))
  have hline : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (t : ℂ) + θ * Complex.I ∈ Icc 0 t₂ ×ℂ Icc 0 (2 * Real.pi) := fun θ hθ =>
    ⟨by simpa using ht, by simpa using hθ⟩
  have hclosed : ∀ i, IsClosed (seg i) := fun i =>
    (((isCompact_Icc.image (by fun_prop)).image_of_continuousOn
      ((Γ i).continuousOn_symm.mono (by
        rintro _ ⟨θ, hθ, rfl⟩
        exact hstrip i (hline θ hθ)))).image h.symm.continuous).isClosed
  have hne : ∀ i, (seg i).Nonempty := fun i =>
    ((nonempty_Icc.2 Real.two_pi_pos.le).image _ |>.image _).image _
  have hsmall : ∀ i, ∀ x ∈ seg i, ∀ y ∈ seg i, dist x y ≤ 2 * η₁ := fun i => by
    rcases hsep h h.injective.injOn
        ((Γ i).symm '' ((fun θ : ℝ => (t : ℂ) + θ * Complex.I) '' Icc 0 (2 * Real.pi)))
        (fun j => by
          rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ _ ⟨_, ⟨θ', hθ', rfl⟩, rfl⟩
          exact hosc i j θ hθ θ' hθ')
      with hdis | ⟨p, -, hp⟩
    · exfalso
      obtain ⟨_, x, hx, rfl⟩ := hne i
      exact disjoint_left.1 hdis hx ⟨h.symm x, trivial, h.apply_symm_apply x⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨u, ⟨hu, -⟩, rfl⟩ := hp hx
      obtain ⟨v, ⟨hv, -⟩, rfl⟩ := hp hy
      rw [h.symm_apply_apply, h.symm_apply_apply]
      exact (dist_triangle_right u v p).trans (by linarith [mem_ball.1 hu, mem_ball.1 hv])
  -- chains of segments
  let G : SimpleGraph (Fin B.card) := SimpleGraph.fromRel fun i j => (seg i ∩ seg j).Nonempty
  let piece : G.ConnectedComponent → Set Y := fun c =>
    ⋃ i ∈ {i | G.connectedComponentMk i = c}, seg i
  let u : C(Y, Circle) := B.toMap.comp
    ⟨fun y => (B.toStretched s).symm (h y), (B.toStretched s).symm.continuous.comp h.continuous⟩
  have hu : ¬ IsNull u := fun hn => B.not_isNull (by
    have := hn.comp (⟨fun x => h.symm (B.toStretched s x),
      h.symm.continuous.comp (B.toStretched s).continuous⟩ : C(X, Y))
    rwa [show u.comp _ = B.toMap by ext x; simp [u]] at this)
  refine hu (isNull_of_fibre_subset u ((B.stretch s).symm (a * t)) piece
    (fun c => (Set.toFinite _).isClosed_biUnion fun i _ => hclosed i) ?_ ?_ fun c => ?_)
  · intro c c' hcc
    refine disjoint_left.2 fun y hy hy' => hcc ?_
    obtain ⟨i, rfl, hi⟩ := mem_iUnion₂.1 hy
    obtain ⟨j, rfl, hj⟩ := mem_iUnion₂.1 hy'
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, Or.inl ⟨y, hi, hj⟩⟩)
  · intro y hy
    set τ := (B.stretch s).symm (a * t)
    set x : X := (B.toStretched s).symm (h y)
    have hx : B.toMap x = Circle.exp τ := hy
    obtain ⟨i, hi, him⟩ := B.exists_mem_source x τ (hτ t ht) hx
    have hb : ‖B.coord i x‖ < 1 :=
      (mem_ball_zero_iff.1 (B.target_eq i ▸ (B.coord i).map_source hi)).trans B.radius_lt
    have hwid : B.width ≤ 1 := by linarith [B.width_le, B.radius_lt]
    have hre : (B.coord i x).re = τ := by
      refine Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith [Real.pi_gt_three])
        (abs_le.1 ((Complex.abs_re_le_norm _).trans hb.le))
        ⟨by linarith [(hτ t ht).1], by linarith [(hτ t ht).2]⟩ ?_
      rw [← B.map_eq i x hi, hx]
    set θ := ((B.coord i x).im + B.radius / 4) / a
    have hθ : θ ∈ Icc 0 (2 * Real.pi) := by
      have := abs_le.1 him
      constructor
      · exact div_nonneg (by linarith) hapos.le
      · rw [div_le_iff₀ hapos, mul_comm]; linarith
    refine mem_iUnion.2 ⟨G.connectedComponentMk i,
      mem_iUnion₂.2 ⟨i, rfl, h y, ⟨_, ⟨θ, hθ, rfl⟩, ?_⟩, h.symm_apply_apply y⟩⟩
    have hsrc : h y ∈ (Γ i).source := ⟨⟨hi, trivial⟩, trivial⟩
    have happ : Γ i (h y) = (t : ℂ) + θ * Complex.I := by
      change Aff.symm (B.stretchPlane s (B.coord i x)) = _
      rw [Aff.symm_apply_eq]
      refine Complex.ext ?_ ?_
      · rw [(hAffre _).1, B.stretchPlane_re, hre, (B.stretch s).apply_symm_apply]
        simp
      · rw [(hAffre _).2, B.stretchPlane_im]
        simp [θ, mul_div_cancel₀ _ hapos.ne']
    change (Γ i).symm ((t : ℂ) + θ * Complex.I) = h y
    rw [← happ, (Γ i).left_inv hsrc]
  · obtain ⟨i, rfl⟩ := c.exists_rep
    obtain ⟨y₀, hy₀⟩ := hne i
    obtain ⟨p, hp⟩ := hcov y₀ (mem_univ _)
    refine ⟨e p, e p p, R p / 2, R p, half_lt_self (hR p), het p, fun y hy => ?_⟩
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
    obtain ⟨w, hw⟩ := (SimpleGraph.ConnectedComponent.exact (Eq.symm hj)).exists_isPath
    have hd := dist_le_of_walk hsmall (fun a b hab => by
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h' | h'
      exacts [h', inter_comm (seg b) (seg a) ▸ h']) w y₀ hy₀ y hyj
    have hlen : (w.length : ℝ) + 1 ≤ B.card + 2 := by
      have := hw.length_lt
      rw [Fintype.card_fin] at this
      have h' : (w.length : ℝ) ≤ B.card := by exact_mod_cast this.le
      linarith
    have hlt : dist y₀ y < η₀ := by
      refine (hd.trans (mul_le_mul_of_nonneg_right hlen (by positivity))).trans_lt ?_
      have hpos : (0 : ℝ) < B.card + 2 := by positivity
      rw [hη₁, show ((B.card : ℝ) + 2) * (2 * (η₀ / (4 * (B.card + 2)))) = η₀ / 2 by
        field_simp; ring]
      linarith
    obtain ⟨h1, h2⟩ := hp (show y ∈ ball y₀ η₀ by rwa [mem_ball, dist_comm])
    exact ⟨h1, ball_subset_closedBall h2⟩

end Band

end StableMappingClass.Recon
