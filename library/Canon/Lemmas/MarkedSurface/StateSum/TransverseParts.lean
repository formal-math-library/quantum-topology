/-
Parts of transverse unions of curve diagrams.
-/
import Canon.MarkedSurface.Skein
import Canon.Lemmas.MarkedSurface.Naturality
import Canon.Lemmas.MarkedSurface.StarRigidity
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.Lemmas.MarkedSurface.EndCount

/-!
# Parts of transverse unions of curve diagrams

The product of the skein algebra of a marked surface is the union of diagrams in transverse
position.  This file shows that transversality and the property of being a curve diagram pass
to the parts of such unions that the state sum uses.

A subset `X` of a set `A` which is a star at a point `p` in a chart (a line, or finitely many
rays at a marked point), where `X` itself is near `p` a finite union of arcs from `p`, is near
`p` the star on some of the rays, in the same chart: each arc without its origin is connected
and misses `p`, so it stays on one ray, and it covers an initial piece of that ray by the
intermediate value theorem.  With the count of the rays of a star
(`MarkedSurface.card_eq_of_charts`) this gives: a diagram inside a set that is a line at `p`
is that line near `p`.

## Main results

* `MarkedSurface.transverse_comm`, `MarkedSurface.Transverse.image_of_forall_eq`: transversality
  is symmetric, and invariant under homeomorphisms that fix the marked points.
* `MarkedSurface.Transverse.of_isLoopRemoval`,
  `MarkedSurface.IsCurveDiagram.union_of_isLoopRemoval`: removing a loop that bounds a disc from
  the second of two transverse diagrams.
* `MarkedSurface.IsStarChart.exists_subset_of_hasArcs`: a union of arcs inside a star is a star
  on some of the rays.
* `MarkedSurface.exists_pos_forall_mem_iff_im_eq_zero`: a line or a crossing inside a line is
  that line.
* `MarkedSurface.Transverse.union_assoc`: three diagrams in transverse position, regrouped.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Charts for two sets at once -/

section charts

variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']

/-- Building a chart for two sets from a given one: restrict the chart `e₀` to an open set `U`
and follow it by a homeomorphism `φ`.  If on `U` membership in `K₁` and in `K₂` is membership of
the image point in `A₁` and in `A₂`, the new chart carries `K₁` onto `A₁` and `K₂` onto `A₂`. -/
theorem exists_chart_of_forall_of_isOpen (e₀ : OpenPartialHomeomorph S T) {p : S}
    (hp : p ∈ e₀.source) {U : Set S} (hU : IsOpen U) (hpU : p ∈ U) (φ : T ≃ₜ T')
    {K₁ K₂ : Set S} {A₁ A₂ : Set T'}
    (h₁ : ∀ x ∈ e₀.source, x ∈ U → (x ∈ K₁ ↔ φ (e₀ x) ∈ A₁))
    (h₂ : ∀ x ∈ e₀.source, x ∈ U → (x ∈ K₂ ↔ φ (e₀ x) ∈ A₂)) :
    ∃ e : OpenPartialHomeomorph S T', p ∈ e.source ∧ e p = φ (e₀ p) ∧
      e '' (K₁ ∩ e.source) = A₁ ∩ e.target ∧ e '' (K₂ ∩ e.source) = A₂ ∩ e.target := by
  refine ⟨(e₀.restrOpen U hU).transHomeomorph φ, ⟨hp, hpU⟩, rfl, ?_, ?_⟩
  · rw [image_inter_source_eq_iff]
    exact fun x hx => h₁ x hx.1 hx.2
  · rw [image_inter_source_eq_iff]
    exact fun x hx => h₂ x hx.1 hx.2

end charts

/-! ### Symmetry and images -/

/-- Transversality is symmetric: a rotation of the chart by a quarter turn exchanges the two
axes. -/
theorem transverse_comm {K L : Set S} : Transverse M K L ↔ Transverse M L K := by
  have key : ∀ {K L : Set S}, Transverse M K L → Transverse M L K := by
    intro K L h
    refine ⟨fun p hp hpM => ?_, fun p hp hpM => ?_⟩
    · obtain ⟨e, hpe, hp0, hK, hL⟩ := h.1 p ⟨hp.2, hp.1⟩ hpM
      rw [image_inter_source_eq_iff] at hK hL
      obtain ⟨e', hpe', hp0', hL', hK'⟩ := exists_chart_of_forall_of_isOpen e hpe isOpen_univ
        (mem_univ p) (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)
        (K₁ := L) (K₂ := K) (A₁ := {z | z.im = 0}) (A₂ := {z | z.re = 0})
        (fun x hx _ => (hL x hx).trans (by simp))
        (fun x hx _ => (hK x hx).trans (by simp))
      exact ⟨e', hpe', by rw [hp0', hp0]; simp, hL', hK'⟩
    · obtain ⟨U, hU, hKL⟩ := h.2 p ⟨hp.2, hp.1⟩ hpM
      exact ⟨U, hU, by rwa [inter_comm L K]⟩
  exact ⟨key, key⟩

/-- A homeomorphism of the surface that fixes the marked points carries subsets that meet
transversally to subsets that meet transversally. -/
theorem Transverse.image_of_forall_eq {K L : Set S} (h : Transverse M K L) (g : S ≃ₜ S)
    (hg : ∀ x ∈ M, g x = x) : Transverse M (g '' K) (g '' L) := by
  have hM : g '' M = M := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (hg y hy).symm ▸ hy, fun hx => ⟨x, hx, hg x hx⟩⟩
  have h' := Transverse.image g h
  rwa [hM] at h'

/-! ### Removing a loop -/

section loop

variable [T2Space S]

/-- A closed disc of a Hausdorff space is a closed set. -/
theorem IsDisk.isClosed_disc {B C : Set S} (hD : IsDisk B C) : IsClosed B := by
  obtain ⟨f, hf, rfl, -⟩ := hD
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact (isCompact_range hf.continuous).isClosed

/-- A diagram that meets `L` transversally meets transversally what is left of `L` when a loop
bounding a disc is removed. -/
theorem Transverse.of_isLoopRemoval {K L L' Q : Set S} (h : Transverse M K L)
    (hL : IsLoopRemoval M L L' Q) : Transverse M K L' := by
  obtain ⟨B, C, hD, rfl, hBL', -, -⟩ := hL
  have hBc : IsClosed B := hD.isClosed_disc
  have hCB : C ⊆ B := by
    obtain ⟨f, -, rfl, rfl⟩ := hD
    exact image_subset_range _ _
  refine ⟨fun p hp hpM => ?_, fun p hp hpM => ?_⟩
  · obtain ⟨e, hpe, hp0, hK, hL⟩ := h.1 p ⟨hp.1, Or.inl hp.2⟩ hpM
    rw [image_inter_source_eq_iff] at hK hL
    have hpB : p ∈ Bᶜ := fun hpB => (Set.eq_empty_iff_forall_notMem.1 hBL') p ⟨hpB, hp.2⟩
    obtain ⟨e', hpe', hp0', hK', hL''⟩ := exists_chart_of_forall_of_isOpen e hpe
      hBc.isOpen_compl hpB (Homeomorph.refl ℂ)
      (K₁ := K) (K₂ := L') (A₁ := {z | z.im = 0}) (A₂ := {z | z.re = 0})
      (fun x hx _ => hK x hx)
      (fun x hx hxB => ⟨fun hx' => (hL x hx).1 (Or.inl hx'), fun hx' =>
        ((hL x hx).2 hx').resolve_right fun hxC => hxB (hCB hxC)⟩)
    exact ⟨e', hpe', hp0'.trans hp0, hK', hL''⟩
  · obtain ⟨U, hU, hKL⟩ := h.2 p ⟨hp.1, Or.inl hp.2⟩ hpM
    refine ⟨U, hU, Subset.antisymm (fun x hx => ?_) fun x hx => ?_⟩
    · exact hKL ▸ ⟨⟨hx.1.1, Or.inl hx.1.2⟩, hx.2⟩
    · rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨hp, mem_of_mem_nhds hU⟩

/-- The union of a diagram with what is left of a second diagram when a loop bounding a disc is
removed is a diagram, if the union of the two diagrams is one. -/
theorem IsCurveDiagram.union_of_isLoopRemoval {K L L' Q : Set S}
    (hu : IsCurveDiagram M (K ∪ L)) (hK : IsCurveDiagram M K) (hL' : IsCurveDiagram M L')
    (h : IsLoopRemoval M L L' Q) : IsCurveDiagram M (K ∪ L') := by
  obtain ⟨B, C, hD, rfl, hBL', -, -⟩ := h
  have hBc : IsClosed B := hD.isClosed_disc
  have hCB : C ⊆ B := by
    obtain ⟨f, -, rfl, rfl⟩ := hD
    exact image_subset_range _ _
  have hL'c : IsClosed L' := hL'.isCompact.isClosed
  -- off the disc the two unions agree; on the disc the new union is `K`
  have h₁ : (K ∪ (L' ∪ C)) ∩ Bᶜ = (K ∪ L') ∩ Bᶜ := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    exact ⟨fun ⟨hx, hxB⟩ => ⟨hx.imp_right fun hx' => hx'.resolve_right fun hxC =>
      hxB (hCB hxC), hxB⟩, fun ⟨hx, hxB⟩ => ⟨hx.imp_right Or.inl, hxB⟩⟩
  have h₂ : K ∩ L'ᶜ = (K ∪ L') ∩ L'ᶜ := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    exact ⟨fun ⟨hx, hxL⟩ => ⟨Or.inl hx, hxL⟩, fun ⟨hx, hxL⟩ => ⟨hx.resolve_right hxL, hxL⟩⟩
  have hmem : ∀ p ∈ K ∪ L', p ∈ B → p ∈ K ∧ p ∈ L'ᶜ := fun p hp hpB =>
    have hpL : p ∉ L' := fun hpL => (Set.eq_empty_iff_forall_notMem.1 hBL') p ⟨hpB, hpL⟩
    ⟨hp.resolve_right hpL, hpL⟩
  refine ⟨hK.isCompact.union hL'.isCompact, fun p hp hpM => ?_, fun p hp hpM => ?_,
    hu.finite_marked.subset fun x hx => ⟨hx.1.imp_right Or.inl, hx.2⟩⟩
  · by_cases hpB : p ∈ B
    · obtain ⟨hpK, hpL⟩ := hmem p hp hpB
      exact (hK.unmarked p hpK hpM).imp (PlanarAt.of_inter_eq · hL'c.isOpen_compl hpL h₂)
        (PlanarAt.of_inter_eq · hL'c.isOpen_compl hpL h₂)
    · exact (hu.unmarked p (hp.imp_right Or.inl) hpM).imp
        (PlanarAt.of_inter_eq · hBc.isOpen_compl hpB h₁)
        (PlanarAt.of_inter_eq · hBc.isOpen_compl hpB h₁)
  · by_cases hpB : p ∈ B
    · obtain ⟨hpK, hpL⟩ := hmem p hp hpB
      obtain ⟨dirs, hne, hnorm, hch⟩ := hK.marked p hpK hpM
      exact ⟨dirs, hne, hnorm, hch.imp (PlanarAt.of_inter_eq · hL'c.isOpen_compl hpL h₂)
        fun h => ⟨h.1, HalfPlanarAt.of_inter_eq h.2 hL'c.isOpen_compl hpL h₂⟩⟩
    · obtain ⟨dirs, hne, hnorm, hch⟩ := hu.marked p (hp.imp_right Or.inl) hpM
      exact ⟨dirs, hne, hnorm, hch.imp (PlanarAt.of_inter_eq · hBc.isOpen_compl hpB h₁)
        fun h => ⟨h.1, HalfPlanarAt.of_inter_eq h.2 hBc.isOpen_compl hpB h₁⟩⟩

end loop

/-! ### Stars inside stars

A set that is a finite union of arcs from a point `p` and lies in a set that is a star at `p`
in a chart is, near `p`, the union of some of the rays of that star in the same chart. -/

section star

variable {A X : Set S} {p : S} {D : Finset ℂ}

/-- In a chart at `p` with values in a metric space, every neighbourhood of `p` contains the
preimage of a ball about the image of `p`. -/
theorem exists_pos_forall_dist_lt {T : Type*} [PseudoMetricSpace T]
    (e : OpenPartialHomeomorph S T) (hpe : p ∈ e.source) {W : Set S} (hW : W ∈ 𝓝 p) :
    ∃ ρ > 0, ∀ z : T, dist z (e p) < ρ →
      z ∈ e.target ∧ e.symm z ∈ W ∧ e.symm z ∈ e.source ∧ e (e.symm z) = z := by
  have hopen : IsOpen (e '' (interior W ∩ e.source)) :=
    e.isOpen_image_of_subset_source (isOpen_interior.inter e.open_source) inter_subset_right
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen (e p)
    (mem_image_of_mem e ⟨mem_interior_iff_mem_nhds.2 hW, hpe⟩)
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hball (Metric.mem_ball.2 hz)
  rw [e.left_inv hw.2]
  exact ⟨e.map_source hw.2, interior_subset hw.1, hw.2, rfl⟩

/-- The map `f` is a chart on the open set `U` in which the set `A` is, at the point `p`, the
star with directions `D`: `f` is continuous and injective on `U` with `f p = 0`, the points of
`U` near `p` are those with small image, and a point of `U` lies in `A` exactly if its image
lies on the star. -/
structure IsStarChart (A : Set S) (p : S) (D : Finset ℂ) (U : Set S) (f : S → ℂ) : Prop where
  isOpen : IsOpen U
  mem : p ∈ U
  continuousOn : ContinuousOn f U
  injOn : InjOn f U
  apply_self : f p = 0
  mem_iff : ∀ x ∈ U, (x ∈ A ↔ f x ∈ star D)
  exists_pos : ∀ W ∈ 𝓝 p, ∃ δ > 0, ∀ x ∈ U, ‖f x‖ < δ → x ∈ W

/-- A chart with values in a metric space that embeds isometrically in the plane, in which `A`
is a star at `p`, is a star chart of `A` at `p`. -/
theorem isStarChart_of_isometry {T : Type*} [MetricSpace T] {c : T → ℂ} (hc : Isometry c)
    (e : OpenPartialHomeomorph S T) (hpe : p ∈ e.source) (hp0 : c (e p) = 0)
    (hA : ∀ x ∈ e.source, (x ∈ A ↔ c (e x) ∈ star D)) :
    IsStarChart A p D e.source fun x => c (e x) where
  isOpen := e.open_source
  mem := hpe
  continuousOn := hc.continuous.comp_continuousOn e.continuousOn
  injOn := hc.injective.comp_injOn e.injOn
  apply_self := hp0
  mem_iff := hA
  exists_pos W hW := by
    obtain ⟨ρ, hρ, h⟩ := exists_pos_forall_dist_lt e hpe hW
    refine ⟨ρ, hρ, fun x hx hxρ => ?_⟩
    have h' := (h (e x) (by rwa [← hc.dist_eq, hp0, dist_zero_right])).2.1
    rwa [e.left_inv hx] at h'

/-- Near `p` the set `X` is a union of arcs from `p`, one for each element of the finite set
`I`, which can be chosen inside any neighbourhood of `p`. -/
def HasArcs {ι : Type*} (X : Set S) (p : S) (I : Finset ι) : Prop :=
  ∀ V ∈ 𝓝 p, ∃ γ : ι → ℝ → S, (∀ i ∈ I, ContinuousOn (γ i) (Icc 0 1)) ∧ (∀ i ∈ I, γ i 0 = p) ∧
    (∀ i ∈ I, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ p) ∧ (∀ i ∈ I, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ X ∩ V) ∧
    ∃ W ∈ 𝓝 p, X ∩ W ⊆ ⋃ i ∈ I, γ i '' Icc 0 1

/-- A set that is a star at `p`, in a chart with values in a metric space that embeds
isometrically in the plane and contains the rays of the star, is near `p` a union of arcs from
`p`, one for each ray. -/
theorem hasArcs_of_isometry {T : Type*} [MetricSpace T] {c : T → ℂ} (hc : Isometry c)
    {ℓ : ℂ → T} (hℓ : Continuous ℓ) (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hcℓ : ∀ u ∈ D, ∀ s : ℝ, 0 ≤ s → c (ℓ (s * u)) = s * u)
    (e : OpenPartialHomeomorph S T) (hpe : p ∈ e.source) (hp0 : c (e p) = 0)
    (hX : ∀ x ∈ e.source, (x ∈ X ↔ c (e x) ∈ star D)) : HasArcs X p D := by
  intro V hV
  obtain ⟨ρ, hρ, hsymm⟩ := exists_pos_forall_dist_lt e hpe hV
  have hρ2 : 0 < ρ / 2 := by positivity
  have hnorm : ∀ u ∈ D, ∀ s : ℝ, 0 ≤ s → ‖(s : ℂ) * u‖ = s := fun u hu s hs => by
    rw [norm_mul, hD u hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
  -- the points of the rays at distance at most `ρ / 2` from the origin
  have hray : ∀ u ∈ D, ∀ s : ℝ, 0 ≤ s → s ≤ ρ / 2 → dist (ℓ (s * u)) (e p) < ρ := by
    intro u hu s hs hsρ
    rw [← hc.dist_eq, hp0, dist_zero_right, hcℓ u hu s hs, hnorm u hu s hs]
    linarith
  have hpar : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * (ρ / 2) ∧ t * (ρ / 2) ≤ ρ / 2 := fun t ht =>
    ⟨mul_nonneg ht.1 hρ2.le, mul_le_of_le_one_left hρ2.le ht.2⟩
  refine ⟨fun u t => e.symm (ℓ ((t * (ρ / 2) : ℝ) * u)), fun u hu => ?_, fun u hu => ?_,
    fun u hu t ht => ?_, fun u hu t ht => ?_, e.source ∩ e ⁻¹' Metric.ball (e p) (ρ / 2), ?_, ?_⟩
  · refine e.continuousOn_symm.comp (hℓ.comp (by fun_prop)).continuousOn fun t ht => ?_
    exact (hsymm _ (hray u hu _ (hpar t ht).1 (hpar t ht).2)).1
  · have h0 : ℓ (((0 * (ρ / 2) : ℝ) : ℂ) * u) = e p :=
      hc.injective (by rw [hcℓ u hu _ (by simp), hp0]; simp)
    change e.symm (ℓ (((0 * (ρ / 2) : ℝ) : ℂ) * u)) = p
    rw [h0, e.left_inv hpe]
  · intro hp
    have ht' := hpar t (Ioc_subset_Icc_self ht)
    have hs : 0 < t * (ρ / 2) := mul_pos ht.1 hρ2
    obtain ⟨-, -, -, hee⟩ := hsymm _ (hray u hu _ ht'.1 ht'.2)
    have h0 : c (ℓ (((t * (ρ / 2) : ℝ) : ℂ) * u)) = 0 := by
      rw [← hee]
      rw [show e.symm (ℓ (((t * (ρ / 2) : ℝ) : ℂ) * u)) = p from hp, hp0]
    rw [hcℓ u hu _ ht'.1] at h0
    have h1 := hnorm u hu _ ht'.1
    rw [h0, norm_zero] at h1
    exact hs.ne h1
  · have ht' := hpar t ht
    obtain ⟨-, hV', hsrc, hee⟩ := hsymm _ (hray u hu _ ht'.1 ht'.2)
    refine ⟨(hX _ hsrc).2 ?_, hV'⟩
    rw [hee, hcℓ u hu _ ht'.1]
    exact ⟨u, hu, _, ht'.1, rfl⟩
  · exact (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hpe, Metric.mem_ball_self hρ2⟩
  · rintro x ⟨hxX, hxs, hxb⟩
    obtain ⟨u, hu, s, hs, heq⟩ := (hX x hxs).1 hxX
    have hsρ : s < ρ / 2 := by
      have h1 : dist (e x) (e p) < ρ / 2 := hxb
      rwa [← hc.dist_eq, hp0, dist_zero_right, heq, hnorm u hu s hs] at h1
    refine mem_iUnion₂.2 ⟨u, hu, s / (ρ / 2), ⟨div_nonneg hs hρ2.le,
      (div_le_one hρ2).2 hsρ.le⟩, ?_⟩
    change e.symm (ℓ (((s / (ρ / 2) * (ρ / 2) : ℝ) : ℂ) * u)) = x
    rw [div_mul_cancel₀ s hρ2.ne']
    have h1 : ℓ ((s : ℂ) * u) = e x := hc.injective (by rw [hcℓ u hu s hs, heq])
    rw [h1, e.left_inv hxs]

/-- A set `X` that is near `p` a union of arcs from `p` and lies in a set `A` that is a star at
`p` in a chart is, near `p` and in the same chart, the star on some of the directions. -/
theorem IsStarChart.exists_subset_of_hasArcs {ι : Type*} {I : Finset ι} {U : Set S} {f : S → ℂ}
    (hA : IsStarChart A p D U f) (hD : ∀ u ∈ D, ‖u‖ = 1) (hXA : X ⊆ A) (hX : HasArcs X p I) :
    ∃ D' ⊆ D, (I.Nonempty → D'.Nonempty) ∧
      ∃ δ > 0, ∀ x ∈ U, ‖f x‖ < δ → (x ∈ X ↔ f x ∈ star D') := by
  classical
  obtain ⟨γ, hγc, hγ0, hγne, hγX, W, hW, hcover⟩ := hX U (hA.isOpen.mem_nhds hA.mem)
  have hγU : ∀ i ∈ I, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ U := fun i hi t ht => (hγX i hi t ht).2
  have hfγ : ∀ i ∈ I, ContinuousOn (fun t => f (γ i t)) (Icc 0 1) := fun i hi =>
    hA.continuousOn.comp (hγc i hi) (hγU i hi)
  have hne : ∀ i ∈ I, ∀ t ∈ Ioc (0 : ℝ) 1, f (γ i t) ≠ 0 := fun i hi t ht h0 =>
    hγne i hi t ht (hA.injOn (hγU i hi t (Ioc_subset_Icc_self ht)) hA.mem
      (h0.trans hA.apply_self.symm))
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := right_mem_Ioc.2 zero_lt_one
  -- each arc lies on one ray of the star
  have key : ∀ i ∈ I, ∃ v ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, f (γ i t) = (‖f (γ i t)‖ : ℂ) * v := by
    intro i hi
    have hdir : MapsTo (fun t => f (γ i t) / (‖f (γ i t)‖ : ℂ)) (Ioc 0 1) (D : Set ℂ) := by
      intro t ht
      obtain ⟨u, hu, s, hs, heq⟩ := (hA.mem_iff _ (hγU i hi t (Ioc_subset_Icc_self ht))).1
        (hXA (hγX i hi t (Ioc_subset_Icc_self ht)).1)
      have hs' : 0 < s := lt_of_le_of_ne hs fun h => hne i hi t ht (by rw [heq, ← h]; simp)
      change f (γ i t) / (‖f (γ i t)‖ : ℂ) ∈ (D : Set ℂ)
      rw [heq, div_norm_of_pos_mul (hD u hu) hs']
      exact hu
    have hcont : ContinuousOn (fun t => f (γ i t) / (‖f (γ i t)‖ : ℂ)) (Ioc 0 1) := by
      refine ((hfγ i hi).mono Ioc_subset_Icc_self).div
        (Complex.continuous_ofReal.comp_continuousOn
          ((hfγ i hi).mono Ioc_subset_Icc_self).norm) fun t ht => ?_
      exact_mod_cast (norm_pos_iff.2 (hne i hi t ht)).ne'
    refine ⟨f (γ i 1) / (‖f (γ i 1)‖ : ℂ), hdir h1, fun t ht => ?_⟩
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, hγ0 i hi, hA.apply_self]
      simp
    · have hconst := isPreconnected_Ioc.constant_of_mapsTo D.finite_toSet.isDiscrete hcont hdir
        (x := t) (y := 1) ⟨h0, ht.2⟩ h1
      have hnz : (‖f (γ i t)‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_pos_iff.2 (hne i hi t ⟨h0, ht.2⟩)).ne'
      rw [← hconst, mul_comm, div_mul_cancel₀ _ hnz]
  choose! v hvD hv using key
  -- a radius below the ends of the arcs
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ : ∃ δ₁ > 0, ∀ i ∈ I, δ₁ ≤ ‖f (γ i 1)‖ := by
    rcases I.eq_empty_or_nonempty with rfl | hI
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨i₀, hi₀, hmin⟩ := I.exists_min_image (fun i => ‖f (γ i 1)‖) hI
      exact ⟨_, norm_pos_iff.2 (hne i₀ hi₀ 1 h1), hmin⟩
  obtain ⟨δ₂, hδ₂, hδ₂W⟩ := hA.exists_pos W hW
  refine ⟨I.image v, Finset.image_subset_iff.2 hvD, fun h => h.image v, min δ₁ δ₂,
    lt_min hδ₁ hδ₂, fun x hxU hx => ⟨fun hxX => ?_, ?_⟩⟩
  · obtain ⟨i, hi, t, ht, rfl⟩ := mem_iUnion₂.1
      (hcover ⟨hxX, hδ₂W x hxU (hx.trans_le (min_le_right _ _))⟩)
    exact ⟨v i, Finset.mem_image_of_mem v hi, ‖f (γ i t)‖, norm_nonneg _, hv i hi t ht⟩
  · rintro ⟨u, hu, s, hs, hfx⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    have hs' : ‖f x‖ = s := by
      rw [hfx, norm_mul, hD _ (hvD i hi), mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
    have hmem : s ∈ Icc (‖f (γ i 0)‖) (‖f (γ i 1)‖) := by
      rw [hγ0 i hi, hA.apply_self, norm_zero]
      exact ⟨hs, (hs' ▸ hx.le).trans ((min_le_left _ _).trans (hδ₁le i hi))⟩
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc zero_le_one (hfγ i hi).norm hmem
    have hts' : ‖f (γ i t)‖ = s := hts
    have heq : f (γ i t) = f x := by rw [hv i hi t ht, hfx, hts']
    rw [← hA.injOn (hγU i hi t ht) hxU heq]
    exact (hγX i hi t ht).1

/-- The star on a union of two sets of directions is the union of the two stars. -/
theorem star_union [DecidableEq ℂ] (D₁ D₂ : Finset ℂ) : star (D₁ ∪ D₂) = star D₁ ∪ star D₂ := by
  ext z
  constructor
  · rintro ⟨u, hu, h⟩
    rcases Finset.mem_union.1 hu with hu | hu
    · exact Or.inl ⟨u, hu, h⟩
    · exact Or.inr ⟨u, hu, h⟩
  · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
    · exact ⟨u, Finset.mem_union_left _ hu, h⟩
    · exact ⟨u, Finset.mem_union_right _ hu, h⟩

/-- Two sets that are near `p` unions of arcs from `p` and lie in a set `A` that is a star at
`p` in a chart: their union is, near `p` and in the same chart, the star on some of the
directions. -/
theorem IsStarChart.exists_subset_union_of_hasArcs {ι₁ ι₂ : Type*} {I₁ : Finset ι₁}
    {I₂ : Finset ι₂} {U : Set S} {f : S → ℂ} {X₁ X₂ : Set S} (hA : IsStarChart A p D U f)
    (hD : ∀ u ∈ D, ‖u‖ = 1) (h₁A : X₁ ⊆ A) (h₂A : X₂ ⊆ A) (h₁ : HasArcs X₁ p I₁)
    (h₂ : HasArcs X₂ p I₂) (hI₁ : I₁.Nonempty) :
    ∃ D' ⊆ D, D'.Nonempty ∧ ∃ δ > 0, ∀ x ∈ U, ‖f x‖ < δ → (x ∈ X₁ ∪ X₂ ↔ f x ∈ star D') := by
  classical
  obtain ⟨D₁, hD₁, hne₁, δ₁, hδ₁, hiff₁⟩ := hA.exists_subset_of_hasArcs hD h₁A h₁
  obtain ⟨D₂, hD₂, -, δ₂, hδ₂, hiff₂⟩ := hA.exists_subset_of_hasArcs hD h₂A h₂
  refine ⟨D₁ ∪ D₂, Finset.union_subset hD₁ hD₂, (hne₁ hI₁).mono Finset.subset_union_left,
    min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hxδ => ?_⟩
  rw [star_union, mem_union, mem_union,
    hiff₁ x hx (hxδ.trans_le (min_le_left _ _)), hiff₂ x hx (hxδ.trans_le (min_le_right _ _))]

end star

/-! ### Arcs of a diagram at its points -/

section arcs

variable {X : Set S} {p : S} {D : Finset ℂ}

/-- A set that is a star at `p` in a planar chart is near `p` a union of arcs from `p`, one for
each ray. -/
theorem PlanarAt.hasArcs (h : PlanarAt X p (star D)) (hD : ∀ u ∈ D, ‖u‖ = 1) :
    HasArcs X p D := by
  obtain ⟨e, hpe, hp0, hXe⟩ := h
  rw [image_inter_source_eq_iff] at hXe
  exact hasArcs_of_isometry isometry_id continuous_id hD (fun _ _ _ _ => rfl) e hpe hp0 hXe

/-- The point `re z + |im z| i` of the closed upper half-plane. -/
noncomputable def halfPlaneFold (z : ℂ) : halfPlane :=
  ⟨(z.re : ℂ) + (|z.im| : ℝ) * Complex.I, by
    change 0 ≤ ((z.re : ℂ) + (|z.im| : ℝ) * Complex.I).im
    simp⟩

theorem continuous_halfPlaneFold : Continuous halfPlaneFold :=
  Continuous.subtype_mk (by fun_prop) _

theorem coe_halfPlaneFold {z : ℂ} (hz : 0 ≤ z.im) : (halfPlaneFold z : ℂ) = z := by
  apply Complex.ext <;> simp [halfPlaneFold, abs_of_nonneg hz]

/-- A set that is a star at `p` in a half-planar chart, with rays in the half-plane, is near
`p` a union of arcs from `p`, one for each ray. -/
theorem HalfPlanarAt.hasArcs (h : HalfPlanarAt X p (star D)) (hD : ∀ u ∈ D, ‖u‖ = 1)
    (him : ∀ u ∈ D, 0 ≤ u.im) : HasArcs X p D := by
  obtain ⟨e, hpe, hp0, hXe⟩ := h
  rw [image_inter_source_eq_iff] at hXe
  refine hasArcs_of_isometry isometry_subtype_coe continuous_halfPlaneFold hD
    (fun u hu s hs => coe_halfPlaneFold ?_) e hpe hp0 hXe
  rw [Complex.im_ofReal_mul]
  exact mul_nonneg hs (him u hu)

/-- At a marked point a curve diagram is a union of arcs from the point, at least one. -/
theorem IsCurveDiagram.exists_hasArcs_of_mem {K : Set S} (hK : IsCurveDiagram M K) (hp : p ∈ K)
    (hpM : p ∈ M) : ∃ I : Finset ℂ, I.Nonempty ∧ HasArcs K p I := by
  obtain ⟨dirs, hne, hnorm, h | ⟨him, h⟩⟩ := hK.marked p hp hpM
  · exact ⟨dirs, hne, h.hasArcs hnorm⟩
  · exact ⟨dirs, hne, h.hasArcs hnorm fun u hu => (him u hu).le⟩

/-- Let `A` be a line at `p` in the planar chart `e`, and let `X` be a subset of `A` that is a
line or two crossing lines at `p` in some planar chart.  Then `X` is the same line near `p` in
the chart `e`. -/
theorem exists_pos_forall_mem_iff_im_eq_zero {A : Set S} (e : OpenPartialHomeomorph S ℂ)
    (hpe : p ∈ e.source) (hp0 : e p = 0) (hA : ∀ x ∈ e.source, (x ∈ A ↔ (e x).im = 0))
    (hXA : X ⊆ A) (hX : PlanarAt X p {z | z.im = 0} ∨ PlanarAt X p cross) :
    ∃ δ > 0, ∀ x ∈ e.source, ‖e x‖ < δ → (x ∈ X ↔ (e x).im = 0) := by
  classical
  have h2 : ({1, -1} : Finset ℂ).card = 2 := Finset.card_pair (by norm_num [Complex.ext_iff])
  have hline : ∀ z : ℂ, z ∈ star {1, -1} ↔ z.im = 0 := fun z =>
    (Set.ext_iff.1 line_eq_rays z).symm
  -- `X` is a star with at least two rays at `p`
  obtain ⟨I, hI1, hIcard, hXI⟩ : ∃ I : Finset ℂ, (∀ u ∈ I, ‖u‖ = 1) ∧ 2 ≤ I.card ∧
      PlanarAt X p (star I) := by
    rcases hX with h | h
    · refine ⟨{1, -1}, by simp, h2.ge, ?_⟩
      rw [line_eq_rays] at h
      exact h
    · refine ⟨{1, Complex.I, -1, -Complex.I}, by simp, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
          norm_num [Complex.ext_iff]
      · rw [cross, cross_eq_rays] at h
        exact h
  have hchart : IsStarChart A p {1, -1} e.source fun x => id (e x) :=
    isStarChart_of_isometry isometry_id e hpe hp0 fun x hx => (hA x hx).trans (hline _).symm
  obtain ⟨D', hD'sub, -, δ, hδ, hiff⟩ :=
    hchart.exists_subset_of_hasArcs (by simp) hXA (hXI.hasArcs hI1)
  -- in the chart `e`, near `p`, the set `X` is the star on `D'`: count the rays
  obtain ⟨e', hpe', hp0', hXe', -⟩ := exists_chart_of_forall_of_isOpen e hpe
    (e.isOpen_inter_preimage Metric.isOpen_ball)
    (⟨hpe, by rw [mem_preimage, hp0]; exact Metric.mem_ball_self hδ⟩ :
      p ∈ e.source ∩ e ⁻¹' Metric.ball 0 δ) (Homeomorph.refl ℂ)
    (K₁ := X) (K₂ := X) (A₁ := star D') (A₂ := star D')
    (fun x hx hxU => hiff x hx (by simpa using hxU.2))
    (fun x hx hxU => hiff x hx (by simpa using hxU.2))
  obtain ⟨eX, hpeX, hp0X, hXe⟩ := hXI
  have hD'1 : ∀ u ∈ D', ‖u‖ = 1 := fun u hu => by
    rcases Finset.mem_insert.1 (hD'sub hu) with rfl | h
    · simp
    · rw [Finset.mem_singleton.1 h]
      simp
  have hcard : D'.card = I.card :=
    card_eq_of_charts hD'1 hI1 e' eX hpe' (hp0'.trans hp0) hXe' hpeX hp0X hXe
  have hD' : D' = {1, -1} :=
    Finset.eq_of_subset_of_card_le hD'sub (by rw [hcard, h2]; exact hIcard)
  subst hD'
  exact ⟨δ, hδ, fun x hx hxδ => (hiff x hx hxδ).trans (hline _)⟩

end arcs

/-! ### Three diagrams in transverse position -/

/-- Three diagrams in transverse position, regrouped: if `K` and `L` are transverse, `K ∪ L`
and `J` are transverse and `K ∪ L ∪ J` is a diagram, then `L` and `J` are transverse, `L ∪ J` is
a diagram, and `K` and `L ∪ J` are transverse. -/
theorem Transverse.union_assoc [T2Space S] {K L J : Set S} (hK : IsCurveDiagram M K)
    (hL : IsCurveDiagram M L) (hJ : IsCurveDiagram M J) (hKL : Transverse M K L)
    (hJ' : Transverse M (K ∪ L) J) (hu : IsCurveDiagram M (K ∪ L ∪ J)) :
    Transverse M L J ∧ IsCurveDiagram M (L ∪ J) ∧ Transverse M K (L ∪ J) := by
  have hLc : IsClosed L := hL.isCompact.isClosed
  have hJc : IsClosed J := hJ.isCompact.isClosed
  have hball : ∀ (e : OpenPartialHomeomorph S ℂ) {p : S}, p ∈ e.source → e p = 0 →
      ∀ {δ : ℝ}, 0 < δ → p ∈ e.source ∩ e ⁻¹' Metric.ball 0 δ := fun e p hpe hp0 δ hδ =>
    ⟨hpe, by rw [mem_preimage, hp0]; exact Metric.mem_ball_self hδ⟩
  -- `L` and `J` are transverse
  have hLJ : Transverse M L J := by
    refine ⟨fun p hp hpM => ?_, fun p hp hpM => ?_⟩
    · obtain ⟨e, hpe, hp0, hKLe, hJe⟩ := hJ'.1 p ⟨Or.inr hp.1, hp.2⟩ hpM
      rw [image_inter_source_eq_iff] at hKLe hJe
      obtain ⟨δ, hδ, hiff⟩ := exists_pos_forall_mem_iff_im_eq_zero e hpe hp0 hKLe
        subset_union_right (hL.unmarked p hp.1 hpM)
      obtain ⟨e', hpe', hp0', h₁, h₂⟩ := exists_chart_of_forall_of_isOpen e hpe
        (e.isOpen_inter_preimage Metric.isOpen_ball) (hball e hpe hp0 hδ) (Homeomorph.refl ℂ)
        (K₁ := L) (K₂ := J) (A₁ := {z | z.im = 0}) (A₂ := {z | z.re = 0})
        (fun x hx hxU => hiff x hx (by simpa using hxU.2)) (fun x hx _ => hJe x hx)
      exact ⟨e', hpe', hp0'.trans hp0, h₁, h₂⟩
    · obtain ⟨U, hU, hU'⟩ := hJ'.2 p ⟨Or.inr hp.1, hp.2⟩ hpM
      refine ⟨U, hU, Subset.antisymm (fun x hx => hU' ▸ ⟨⟨Or.inr hx.1.1, hx.1.2⟩, hx.2⟩)
        fun x hx => ?_⟩
      rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨hp, mem_of_mem_nhds hU⟩
  -- an unmarked common point of `K` and `J` is not on `L`
  have hKJL : ∀ p ∈ K ∩ J, p ∉ M → p ∉ L := by
    intro p hp hpM hpL
    obtain ⟨e, hpe, hp0, hKLe, -⟩ := hJ'.1 p ⟨Or.inl hp.1, hp.2⟩ hpM
    obtain ⟨e₁, hpe₁, hp0₁, hKe₁, hLe₁⟩ := hKL.1 p ⟨hp.1, hpL⟩ hpM
    refine not_line_and_cross (K := K ∪ L) e e₁ hpe hp0 hKLe hpe₁ hp0₁ ?_
    rw [image_inter_source_eq_iff] at hKe₁ hLe₁ ⊢
    exact fun x hx => (or_congr (hKe₁ x hx) (hLe₁ x hx)).trans or_comm
  refine ⟨hLJ, ?_, ?_⟩
  · have h₁ : L ∩ Jᶜ = (L ∪ J) ∩ Jᶜ := by
      ext x
      simp only [mem_inter_iff, mem_union, mem_compl_iff]
      exact ⟨fun ⟨hx, hxJ⟩ => ⟨Or.inl hx, hxJ⟩, fun ⟨hx, hxJ⟩ => ⟨hx.resolve_right hxJ, hxJ⟩⟩
    have h₂ : J ∩ Lᶜ = (L ∪ J) ∩ Lᶜ := by
      ext x
      simp only [mem_inter_iff, mem_union, mem_compl_iff]
      exact ⟨fun ⟨hx, hxL⟩ => ⟨Or.inr hx, hxL⟩, fun ⟨hx, hxL⟩ => ⟨hx.resolve_left hxL, hxL⟩⟩
    have hLsub : L ⊆ K ∪ L ∪ J := fun x hx => Or.inl (Or.inr hx)
    have hJsub : J ⊆ K ∪ L ∪ J := fun x hx => Or.inr hx
    refine ⟨hL.isCompact.union hJ.isCompact, fun p hp hpM => ?_, fun p hp hpM => ?_,
      hu.finite_marked.subset fun x hx => ⟨hx.1.elim (fun h => hLsub h) fun h => hJsub h, hx.2⟩⟩
    · by_cases hpL : p ∈ L
      · by_cases hpJ : p ∈ J
        · obtain ⟨e, hpe, hp0, hLe, hJe⟩ := hLJ.1 p ⟨hpL, hpJ⟩ hpM
          refine Or.inr ⟨e, hpe, hp0, ?_⟩
          rw [image_inter_source_eq_iff] at hLe hJe ⊢
          exact fun x hx => (or_congr (hLe x hx) (hJe x hx)).trans or_comm
        · exact (hL.unmarked p hpL hpM).imp (PlanarAt.of_inter_eq · hJc.isOpen_compl hpJ h₁)
            (PlanarAt.of_inter_eq · hJc.isOpen_compl hpJ h₁)
      · have hpJ : p ∈ J := hp.resolve_left hpL
        exact (hJ.unmarked p hpJ hpM).imp (PlanarAt.of_inter_eq · hLc.isOpen_compl hpL h₂)
          (PlanarAt.of_inter_eq · hLc.isOpen_compl hpL h₂)
    · by_cases hpL : p ∈ L
      · by_cases hpJ : p ∈ J
        · obtain ⟨I₁, hI₁, harcs₁⟩ := hL.exists_hasArcs_of_mem hpL hpM
          obtain ⟨I₂, -, harcs₂⟩ := hJ.exists_hasArcs_of_mem hpJ hpM
          obtain ⟨D, -, hD1, ⟨e, hpe, hp0, hKe⟩ | ⟨him, e, hpe, hp0, hKe⟩⟩ :=
            hu.marked p (hLsub hpL) hpM
          · rw [image_inter_source_eq_iff] at hKe
            obtain ⟨D', hD'D, hD'ne, δ, hδ, hiff⟩ :=
              (isStarChart_of_isometry isometry_id e hpe hp0 hKe).exists_subset_union_of_hasArcs
                hD1 hLsub hJsub harcs₁ harcs₂ hI₁
            obtain ⟨e', hpe', hp0', h', -⟩ := exists_chart_of_forall_of_isOpen e hpe
              (e.isOpen_inter_preimage Metric.isOpen_ball) (hball e hpe hp0 hδ)
              (Homeomorph.refl ℂ) (K₁ := L ∪ J) (K₂ := L ∪ J) (A₁ := star D') (A₂ := star D')
              (fun x hx hxU => hiff x hx (by simpa using hxU.2))
              (fun x hx hxU => hiff x hx (by simpa using hxU.2))
            exact ⟨D', hD'ne, fun u hu => hD1 u (hD'D hu),
              Or.inl ⟨e', hpe', hp0'.trans hp0, h'⟩⟩
          · rw [image_inter_source_eq_iff] at hKe
            obtain ⟨D', hD'D, hD'ne, δ, hδ, hiff⟩ :=
              (isStarChart_of_isometry isometry_subtype_coe e hpe hp0
                hKe).exists_subset_union_of_hasArcs hD1 hLsub hJsub harcs₁ harcs₂ hI₁
            have hopen : IsOpen {z : halfPlane | ‖(z : ℂ)‖ < δ} :=
              isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
            obtain ⟨e', hpe', hp0', h', -⟩ := exists_chart_of_forall_of_isOpen e hpe
              (e.isOpen_inter_preimage hopen)
              (⟨hpe, by change ‖(e p : ℂ)‖ < δ; rw [hp0, norm_zero]; exact hδ⟩ :
                p ∈ e.source ∩ e ⁻¹' {z : halfPlane | ‖(z : ℂ)‖ < δ})
              (Homeomorph.refl halfPlane) (K₁ := L ∪ J) (K₂ := L ∪ J)
              (A₁ := (fun z : halfPlane => (z : ℂ)) ⁻¹' star D')
              (A₂ := (fun z : halfPlane => (z : ℂ)) ⁻¹' star D')
              (fun x hx hxU => hiff x hx hxU.2) (fun x hx hxU => hiff x hx hxU.2)
            exact ⟨D', hD'ne, fun u hu => hD1 u (hD'D hu), Or.inr ⟨fun u hu => him u (hD'D hu),
              e', hpe', (congrArg Subtype.val hp0').trans hp0, h'⟩⟩
        · obtain ⟨dirs, hne, hnorm, hch⟩ := hL.marked p hpL hpM
          exact ⟨dirs, hne, hnorm, hch.imp (PlanarAt.of_inter_eq · hJc.isOpen_compl hpJ h₁)
            fun h => ⟨h.1, HalfPlanarAt.of_inter_eq h.2 hJc.isOpen_compl hpJ h₁⟩⟩
      · have hpJ : p ∈ J := hp.resolve_left hpL
        obtain ⟨dirs, hne, hnorm, hch⟩ := hJ.marked p hpJ hpM
        exact ⟨dirs, hne, hnorm, hch.imp (PlanarAt.of_inter_eq · hLc.isOpen_compl hpL h₂)
          fun h => ⟨h.1, HalfPlanarAt.of_inter_eq h.2 hLc.isOpen_compl hpL h₂⟩⟩
  · refine ⟨fun p hp hpM => ?_, fun p hp hpM => ?_⟩
    · by_cases hpJ : p ∈ J
      · have hpL : p ∉ L := hKJL p ⟨hp.1, hpJ⟩ hpM
        obtain ⟨e, hpe, hp0, hKLe, hJe⟩ := hJ'.1 p ⟨Or.inl hp.1, hpJ⟩ hpM
        rw [image_inter_source_eq_iff] at hKLe hJe
        obtain ⟨δ, hδ, hiff⟩ := exists_pos_forall_mem_iff_im_eq_zero e hpe hp0 hKLe
          subset_union_left (hK.unmarked p hp.1 hpM)
        obtain ⟨e', hpe', hp0', h₁, h₂⟩ := exists_chart_of_forall_of_isOpen e hpe
          ((e.isOpen_inter_preimage Metric.isOpen_ball).inter hLc.isOpen_compl)
          (⟨hball e hpe hp0 hδ, hpL⟩ : p ∈ e.source ∩ e ⁻¹' Metric.ball 0 δ ∩ Lᶜ)
          (Homeomorph.refl ℂ) (K₁ := K) (K₂ := L ∪ J) (A₁ := {z | z.im = 0})
          (A₂ := {z | z.re = 0}) (fun x hx hxU => hiff x hx (by simpa using hxU.1.2))
          (fun x hx hxU => ⟨fun h => (hJe x hx).1 (h.resolve_left hxU.2),
            fun h => Or.inr ((hJe x hx).2 h)⟩)
        exact ⟨e', hpe', hp0'.trans hp0, h₁, h₂⟩
      · have hpL : p ∈ L := hp.2.resolve_right hpJ
        obtain ⟨e, hpe, hp0, hKe, hLe⟩ := hKL.1 p ⟨hp.1, hpL⟩ hpM
        rw [image_inter_source_eq_iff] at hKe hLe
        obtain ⟨e', hpe', hp0', h₁, h₂⟩ := exists_chart_of_forall_of_isOpen e hpe
          hJc.isOpen_compl hpJ (Homeomorph.refl ℂ) (K₁ := K) (K₂ := L ∪ J)
          (A₁ := {z | z.im = 0}) (A₂ := {z | z.re = 0}) (fun x hx _ => hKe x hx)
          (fun x hx hxU => ⟨fun h => (hLe x hx).1 (h.resolve_right hxU),
            fun h => Or.inl ((hLe x hx).2 h)⟩)
        exact ⟨e', hpe', hp0'.trans hp0, h₁, h₂⟩
    · obtain ⟨U₁, hU₁, h₁⟩ : ∃ U ∈ 𝓝 p, K ∩ L ∩ U ⊆ {p} := by
        by_cases hpL : p ∈ L
        · obtain ⟨U, hU, h⟩ := hKL.2 p ⟨hp.1, hpL⟩ hpM
          exact ⟨U, hU, h.subset⟩
        · exact ⟨Lᶜ, hLc.isOpen_compl.mem_nhds hpL, fun x hx => absurd hx.1.2 hx.2⟩
      obtain ⟨U₂, hU₂, h₂⟩ : ∃ U ∈ 𝓝 p, K ∩ J ∩ U ⊆ {p} := by
        by_cases hpJ : p ∈ J
        · obtain ⟨U, hU, h⟩ := hJ'.2 p ⟨Or.inl hp.1, hpJ⟩ hpM
          exact ⟨U, hU, fun x hx => h ▸ ⟨⟨Or.inl hx.1.1, hx.1.2⟩, hx.2⟩⟩
        · exact ⟨Jᶜ, hJc.isOpen_compl.mem_nhds hpJ, fun x hx => absurd hx.1.2 hx.2⟩
      refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, Subset.antisymm ?_ fun x hx => ?_⟩
      · rintro x ⟨⟨hxK, hxL | hxJ⟩, hx₁, hx₂⟩
        · exact h₁ ⟨⟨hxK, hxL⟩, hx₁⟩
        · exact h₂ ⟨⟨hxK, hxJ⟩, hx₂⟩
      · rw [mem_singleton_iff] at hx
        subst hx
        exact ⟨hp, mem_of_mem_nhds hU₁, mem_of_mem_nhds hU₂⟩

end MarkedSurface
