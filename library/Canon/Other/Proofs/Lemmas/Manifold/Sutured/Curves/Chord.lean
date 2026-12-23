import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.DiscChords
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.FlatZero
import Canon.Other.Proofs.Lemmas.Topology.Plane.OutermostLeaves

/-!
# Chords of a curve system in a disc of the edge

A curve system that meets the rim of a disc of the edge, at a point where the rim runs in a system
that it crosses, enters the disc there and leaves it at another point, along a chord. A chord and
either arc of the rim between its ends bound a disc inside.

## Main results

* `Canon.Sutured.Piece.IsCurve.hasArcs`
* `Canon.Sutured.Piece.IsCurve.exists_chord`
* `Canon.Sutured.exists_isBigon_of_chord`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured

/-- A chord of a disc and an arc of the rim between its ends bound a bigon inside the disc. -/
theorem exists_isBigon_of_chord {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℂ → X}
    (hg : IsDiscMap g) {e : ℝ → ℂ} (he : IsDiscArc e) {α β : ℝ} (hαβ : α < β)
    (hβα : β < α + 2 * π) (hα : (Circle.exp α : ℂ) = e 0) (hβ : (Circle.exp β : ℂ) = e 1) :
    ∃ g', IsBigon ((g ∘ e) '' Icc 0 1) ((fun s => g (Circle.exp s)) '' Icc α β) g' ∧
      g' '' closedBall 0 1 ⊆ g '' closedBall 0 1 ∧ g' 1 = g (e 0) ∧ g' (-1) = g (e 1) ∧
      g' '' ball 0 1 ⊆ g '' (ball 0 1 \ e '' Icc 0 1) := by
  obtain ⟨P₁, P₂, ⟨hc, hi, hS⟩, -, hcl, -, hball, -⟩ := exists_sides he hαβ hβα hα hβ
  have h₁ : e 1 = circularArc β α 0 := by simp [circularArc, hβ]
  have h₂ : circularArc β α 1 = e 0 := by simp [circularArc, hα]
  have hmaps : MapsTo P₁ (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    hcl.subset (.inl (mem_image_of_mem P₁ hz))
  have hsphere : P₁ '' sphere 0 1 = e '' Icc 0 1 ∪ circularArc β α '' Icc 0 1 := by
    rw [← range_joinCurve h₁ h₂]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hS ⟨z, hz⟩).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, hS u⟩
  set b : ℝ → X := fun s => g (Circle.exp (α + s * (β - α)))
  have harc : ∀ s : ℝ, (Circle.exp (α + s * (β - α)) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  have hbc : ContinuousOn b (Icc 0 1) :=
    hg.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun s _ => harc s
  have hbi : InjOn b (Icc 0 1) := fun s hs t ht h => by
    have h1 := eq_of_exp_eq_exp (a := α + s * (β - α)) (b := α + t * (β - α)) (by
      rw [show α + s * (β - α) - (α + t * (β - α)) = (s - t) * (β - α) by ring, abs_mul,
        abs_of_pos (sub_pos.2 hαβ)]
      have : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      nlinarith) (Subtype.ext (hg.injOn (harc s) (harc t) h))
    exact mul_right_cancel₀ (sub_ne_zero.2 hαβ.ne') (add_left_cancel h1)
  have hem : MapsTo e (Icc 0 1) (closedBall 0 1) := fun t ht => by
    rcases eq_or_ne t 0 with rfl | h0
    · exact mem_closedBall_zero_iff.2 he.norm_zero.le
    rcases eq_or_ne t 1 with rfl | h1
    · exact mem_closedBall_zero_iff.2 he.norm_one.le
    exact ball_subset_closedBall
      (he.mapsTo ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩)
  have hei : InjOn (g ∘ e) (Icc 0 1) := fun s hs t ht h =>
    he.injOn hs ht (hg.injOn (hem hs) (hem ht) h)
  have hec : ContinuousOn (g ∘ e) (Icc 0 1) := hg.continuousOn.comp he.continuousOn hem
  have hrev : (g ∘ circularArc β α) '' Icc 0 1 = b '' Icc 0 1 := by
    rw [image_comp g, ← image_reverse_Icc (circularArc β α), ← image_comp]
    refine image_congr fun s _ => ?_
    show g (Circle.exp (β + (1 - s) * (α - β))) = g (Circle.exp (α + s * (β - α)))
    rw [show β + (1 - s) * (α - β) = α + s * (β - α) by ring]
  obtain ⟨g', hg', him, himb, h1', h2'⟩ := exists_isBigon_of_arcs
    (hg.comp ⟨hc, hi⟩ hmaps) hec hbc hei hbi (by simp [b, hα]) (by
      show g (e 1) = g (Circle.exp (α + 1 * (β - α)))
      rw [one_mul, add_sub_cancel, hβ])
    (fun t ht ⟨s, hs, h⟩ => by
      have h' := hg.injOn (harc s) (ball_subset_closedBall (he.mapsTo ht)) h
      have := mem_ball_zero_iff.1 (he.mapsTo ht)
      rw [← h', Circle.norm_coe] at this
      exact lt_irrefl _ this)
    (by rw [image_comp g P₁, hsphere, image_union, ← image_comp, ← image_comp, hrev])
  refine ⟨g', hg'.mono subset_rfl ?_, ?_, h1', h2', ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨α + s * (β - α), ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩
  · rw [him, image_comp]
    exact image_mono (image_subset_iff.2 hmaps)
  · rw [himb, image_comp]
    refine image_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hball hz, fun hze => ?_⟩
    obtain ⟨v, hv, hvz⟩ := hsphere.ge (.inl hze)
    rw [hi (sphere_subset_closedBall hv) (ball_subset_closedBall hz) hvz,
      mem_sphere_zero_iff_norm] at hv
    exact (mem_ball_zero_iff.1 hz).ne hv

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
variable {P : Piece N} {A B : Set N}

/-- A curve system has arcs. -/
theorem IsCurve.hasArcs (hA : P.IsCurve A) : HasArcs A := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have := hι.isManifold
  set z : {y : N // P.height y = 0} := ⟨x, hA.subset_edge hx⟩
  obtain ⟨e, -, hze, -, -, he⟩ :=
    hA.exists_chart_axis hι (fun w => w.2) (z := z) hx isOpen_univ (mem_univ _)
  set q : {y : N // P.height y = 0} → ℝ := fun w => if w ∈ e.source then e w 1 else 1
  have hqs : ∀ w, q w = 0 → w ∈ e.source := fun w hw => by
    by_contra h
    simp [q, h] at hw
  have hflat : IsFlatZero q := fun w hw => by
    refine ⟨e.transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, hqs w hw,
      fun y hy => ?_⟩
    simp [q, show y ∈ e.source from hy, Complex.orthonormalBasisOneI_repr_symm_apply]
  have hmem : ∀ w : q ⁻¹' {0}, w.1.1 ∈ A := fun w => by
    have h : q w.1 = 0 := w.2
    simp only [q, if_pos (hqs _ h)] at h
    exact (he _ (hqs _ w.2)).2 h
  obtain ⟨G, hG, t₀, ht₀⟩ := hflat.hasArcs ⟨z, by
    show q z = 0
    simp only [q, if_pos hze]
    exact (he z hze).1 hx⟩
  set m : q ⁻¹' {0} → A := fun w => ⟨w.1.1, hmem w⟩
  have hm : IsOpenEmbedding m := by
    have hvv : IsEmbedding fun w : q ⁻¹' {0} => w.1.1 :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    refine ⟨IsEmbedding.of_comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val hvv, ?_⟩
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 e.open_source
    convert hO.preimage (continuous_subtype_val (p := fun y => y ∈ A)) using 1
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨w, hw⟩
      have h : w.1.1 = y := congrArg Subtype.val hw
      show y ∈ O
      rw [← h]
      exact hOe.ge (hqs _ w.2)
    · intro hyO
      have hs : (⟨y, hA.subset_edge hy⟩ : {y : N // P.height y = 0}) ∈ e.source := hOe.le hyO
      exact ⟨⟨⟨y, hA.subset_edge hy⟩, by
        show q _ = 0
        simp only [q, if_pos hs]
        exact (he _ hs).1 hy⟩, rfl⟩
  exact ⟨m ∘ G, hm.comp hG, t₀, by rw [comp_apply, ht₀]⟩

variable [T2Space N]

/-- A curve system crossing another that holds the rim of a disc near one of its points enters the
disc there and leaves it at another point. -/
theorem IsCurve.exists_chord (hA : P.IsCurve A) (hAB : P.Crosses A B) {g : ℂ → N}
    (hg : IsDiscMap g) (hgE : MapsTo g (closedBall 0 1) P.edge) {w : ℂ} (hw : ‖w‖ = 1)
    (hwA : g w ∈ A) (hwB : ∀ᶠ v in 𝓝[sphere 0 1] w, g v ∈ B) :
    ∃ e : ℝ → ℂ, IsDiscArc e ∧ e 0 = w ∧ MapsTo (g ∘ e) (Icc 0 1) A := by
  classical
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have := hι.isManifold
  have hZ : HasPlaneCharts {y : N // P.height y = 0} := hasPlaneCharts_of_chartedSpace_euclidean
  have hwc : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
  set gZ : ℂ → {y : N // P.height y = 0} := fun v =>
    if h : v ∈ closedBall (0 : ℂ) 1 then ⟨g v, hgE h⟩ else ⟨g w, hgE hwc⟩
  have hgv : ∀ v ∈ closedBall (0 : ℂ) 1, (gZ v : N) = g v := fun v hv => by
    simp only [gZ, dif_pos hv]
  have hgZ : IsDiscMap gZ :=
    ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hg.continuousOn.congr hgv),
      fun v hv u hu h => hg.injOn hv hu (by rw [← hgv v hv, ← hgv u hu, h])⟩
  have hwB' : g w ∈ B := hwB.self_of_nhdsWithin (mem_sphere_zero_iff_norm.2 hw)
  obtain ⟨c, -, hzc, -, hc0, hc⟩ := hAB.exists_chart_axes hι (fun u => u.2) (z := gZ w)
    (by rwa [hgv w hwc]) (by rwa [hgv w hwc]) isOpen_univ (mem_univ _)
  have hAc : IsCompact (Subtype.val ⁻¹' A : Set {y : N // P.height y = 0}) :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (P.isCompact_edge.of_isClosed_subset hA.isClosed hA.subset_edge)
      fun y hy => ⟨⟨y, hA.subset_edge hy⟩, rfl⟩
  have hAa : HasArcs (Subtype.val ⁻¹' A : Set {y : N // P.height y = 0}) :=
    hA.hasArcs.of_homeomorph
      { toFun := fun y => ⟨⟨y.1, hA.subset_edge y.2⟩, y.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨e, he, he0, heA⟩ := exists_chord_of_axes hZ hgZ hAc hAa hw hzc hc0
    (fun u hu => (hc u hu).1) (by
      filter_upwards [hwB, self_mem_nhdsWithin] with v hv hvs hvc
      refine (hc _ hvc).2.1 ?_
      rwa [hgv v (sphere_subset_closedBall hvs)])
  refine ⟨e, he, he0, fun t ht => ?_⟩
  have h := heA ht
  have hmem : e t ∈ closedBall (0 : ℂ) 1 := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    exacts [mem_closedBall_zero_iff.2 he.norm_zero.le, mem_closedBall_zero_iff.2 he.norm_one.le,
      ball_subset_closedBall (he.mapsTo ht')]
  rwa [mem_preimage, comp_apply, hgv _ hmem] at h

end Piece

end Canon.Sutured
