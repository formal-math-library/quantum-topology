import Canon.Lemmas.Checks.SurfaceCurves.ModTwoDegree
import Canon.Lemmas.Links3.Proofs.Surface.SmoothCurve
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurveTransparency
import Canon.Lemmas.Skein.ChebyshevFrobenius.LevelTransverseFinite
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing
import Canon.Surface.EvenSimpleDiagram

/-!
# Even simple diagrams

`Canon.SimpleDiagram.IsEven` counts the common points of a smooth simple diagram with the smooth
simple closed curves transverse to it; `Surface.IsEvenSimpleDiagram` asks that the geometric
intersection number with every simple closed curve, a minimum over isotopic copies, be even.  On an
oriented surface without boundary the two notions agree.

Both numbers have the parity of a degree: collapsing a collar of the diagram gives a map of the
surface to the circle whose fibre over `1` is the diagram, and the number of transverse crossings
of the diagram with a circle has the parity of the degree of this map along the circle.  A simple
closed curve which is only continuous runs, up to homotopy, along a smooth one next to it.

## Main statement

* `Published3.Links.isEven_iff_isEvenSimpleDiagram`
-/

open Set Topology Skein.KCF
open scoped Manifold ContDiff

namespace Published3.Links

namespace SmoothDiagram

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [T2Space F] [IsManifold I ∞ F]

/-- Around a transverse common point of two smooth simple closed curves of a surface there is a
chart in which the curves are the two axes. -/
theorem exists_chart_axes (hE : Module.finrank ℝ E = 2) {γ c : ℝ → F} (hγ : IsLoop I γ)
    (hc : IsLoop I c) {t₀ t₁ : ℝ} (h : γ t₀ = c t₁) (htr : IsTransverseAt I γ c t₀ t₁) :
    ∃ e : OpenPartialHomeomorph F ℂ, γ t₀ ∈ e.source ∧ e (γ t₀) = 0 ∧
      ∀ x ∈ e.source, (x ∈ range γ ↔ (e x).im = 0) ∧ (x ∈ range c ↔ (e x).re = 0) := by
  obtain ⟨ψ, a₀, ha₀, hψ, hd, hinj, hint, hl, hr⟩ :=
    exists_chart_of_isTransverseAt hE hγ.contMDiff hc.contMDiff h (hγ.isInteriorPoint _) htr
  obtain ⟨a, hch⟩ := exists_isCrossingChart hγ hc ha₀ hψ hd hinj hint hl hr
  have hopen : IsOpenEmbedding ψ := .of_continuous_injective_isOpenMap hψ.continuous hinj
    (IsLocalDiffeomorph.isOpenMap fun p => isLocalDiffeomorphAt_of_injective_mfderiv hE hψ (hd p))
  have hsq : IsOpen (ψ '' (Ioo (-a) a ×ˢ Ioo (-a) a)) :=
    hopen.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  let e := ((hopen.toOpenPartialHomeomorph ψ).symm.restrOpen _ hsq).transHomeomorph
    Complex.equivRealProdCLM.symm.toHomeomorph
  have hs : e.source = ψ '' (Ioo (-a) a ×ˢ Ioo (-a) a) := by
    refine (OpenPartialHomeomorph.restrOpen_source _ _ hsq).trans (inter_eq_right.2 ?_)
    rintro _ ⟨p, -, rfl⟩
    simp
  have he : ∀ p, e (ψ p) = ⟨p.1, p.2⟩ := fun p =>
    congrArg (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) (hopen.toOpenPartialHomeomorph_left_inv ψ)
  have h0 : ψ (0, 0) = γ t₀ := by simpa using hch.map_left 0 (by simpa using hch.pos.le)
  refine ⟨e, ?_, ?_, fun x hx => ?_⟩
  · rw [hs]
    exact ⟨(0, 0), ⟨⟨neg_lt_zero.2 hch.pos, hch.pos⟩, neg_lt_zero.2 hch.pos, hch.pos⟩, h0⟩
  · rw [← h0, he]
    rfl
  rw [hs] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [he]
  have hp1 : |p.1| ≤ a := abs_le.2 ⟨hp.1.1.le, hp.1.2.le⟩
  have hp2 : |p.2| ≤ a := abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩
  have hmem : ψ p ∈ ψ '' (Icc (-a) a ×ˢ Icc (-a) a) :=
    mem_image_of_mem ψ ⟨abs_le.1 hp1, abs_le.1 hp2⟩
  refine ⟨⟨?_, fun h => ?_⟩, ?_, fun h => ?_⟩
  · rintro ⟨t, ht⟩
    obtain ⟨k, hk⟩ := hch.left_mem t (ht ▸ hmem)
    have h1 := hch.map_left _ hk
    rw [← hγ.apply_add_intCast _ k, show t₀ + (t - t₀ - k) + k = t by ring, ht] at h1
    exact (congrArg Prod.snd (hinj h1)).symm
  · have h1 := hch.map_left _ hp1
    rw [show ((p.1, 0) : ℝ × ℝ) = p from Prod.ext rfl h.symm] at h1
    exact ⟨_, h1.symm⟩
  · rintro ⟨t, ht⟩
    obtain ⟨k, hk⟩ := hch.right_mem t (ht ▸ hmem)
    have h1 := hch.map_right _ hk
    rw [← hc.apply_add_intCast _ k, show t₁ + (t - t₁ - k) + k = t by ring, ht] at h1
    exact (congrArg Prod.fst (hinj h1)).symm
  · have h1 := hch.map_right _ hp2
    rw [show ((0, p.2) : ℝ × ℝ) = p from Prod.ext h.symm rfl] at h1
    exact ⟨_, h1.symm⟩

end Chart

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A smooth simple closed curve of a surface without boundary, as a loop. -/
theorem isLoop [BoundarylessManifold I F] (γ : Canon.SimpleClosedCurve I F) : IsLoop I γ where
  contMDiff := γ.contMDiff_toFun
  periodic := γ.periodic
  mfderiv_ne_zero t h := γ.immersion t (by rw [h]; rfl)
  eq_add_int := γ.injective_mod
  isInteriorPoint _ := BoundarylessManifold.isInteriorPoint

/-- Every smooth loop is a smooth simple closed curve. -/
theorem exists_curve_of_isLoop {γ : ℝ → F} (hγ : IsLoop I γ) :
    ∃ c : Canon.SimpleClosedCurve I F, c.toFun = γ :=
  ⟨⟨γ, hγ.contMDiff, hγ.periodic, hγ.eq_add_int, fun t h => hγ.mfderiv_ne_zero t
    (ContinuousLinearMap.ext_ring h)⟩, rfl⟩

/-- Two smooth simple closed curves of a surface are transverse when their velocities at the common
points are linearly independent. -/
theorem isTransverse_iff {γ δ : Canon.SimpleClosedCurve I F} :
    γ.IsTransverse δ ↔ ∀ s t, γ s = δ t → IsTransverseAt I γ δ s t := by
  refine forall₃_congr fun s t _ => ?_
  rw [IsTransverseAt, ← LinearIndependent.pair_iff, ← Matrix.range_cons_cons_empty _ _ ![]]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  exact ⟨fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge hcard,
    fun h => h.span_eq_top_of_card_eq_finrank' hcard⟩

variable [T2Space F] [IsManifold I ∞ F] [BoundarylessManifold I F]

/-- The number of common points of a simple diagram with a transverse embedded circle has the parity
of the degree, along the circle, of a map to the circle whose fibre over `1` is the diagram. -/
theorem even_ncard_add_degree (D : Canon.SimpleDiagram I F) {f : C(F, Circle)}
    (hf : D.support = f ⁻¹' {1})
    (hs : ∀ p ∈ D.support, ∀ U ∈ 𝓝 p,
      (∃ x ∈ U, 0 < ((f x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((f x : Circle) : ℂ).im < 0)
    {c : Canon.SimpleClosedCurve I F} (hc : ∀ i, (D.component i).IsTransverse c)
    {δ : C(Circle, F)} (hδ : Function.Injective δ) (hδc : range δ = c.range) :
    Even (((D.support ∩ c.range).ncard : ℤ) + Circle.degree (f.comp δ)) := by
  have hcpt : ∀ i, IsCompact (D.component i).range := fun i => (isLoop _).isCompact_range
  rw [← hδc]
  refine Checks.even_ncard_inter_add_degree (isCompact_iUnion hcpt) hf hs hδ ?_
  rintro x ⟨hx, hxc⟩
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨t, ht⟩ := hδc ▸ hxc
  obtain ⟨e, hxe, hx0, hax⟩ := exists_chart_axes (by simp) (isLoop (D.component i)) (isLoop c)
    ht.symm (isTransverse_iff.1 (hc i) _ _ ht.symm)
  have hL : IsClosed (⋃ j ∈ {j | j ≠ i}, (D.component j).range) :=
    (toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => (hcpt j).isClosed
  have hsrc := e.restrOpen_source _ hL.isOpen_compl
  refine ⟨e.restrOpen _ hL.isOpen_compl, ?_, hx0, ?_, ?_⟩
  · rw [hsrc]
    refine ⟨hxe, fun hmem => ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hmem
    exact disjoint_left.1 (D.disjoint hj) hxj (mem_range_self s)
  · rw [MarkedSurface.image_inter_source_eq_iff]
    intro y hy
    rw [hsrc] at hy
    refine Iff.trans ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, h⟩⟩ (hax y hy.1).1
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact (hy.2 (mem_iUnion₂.2 ⟨j, hji, hj⟩)).elim
  · rw [MarkedSurface.image_inter_source_eq_iff, hδc]
    intro y hy
    rw [hsrc] at hy
    exact (hax y hy.1).2

/-- The geometric intersection number of a simple diagram with an embedded circle has the parity of
the degree along the circle. -/
theorem exists_geometricIntersection_eq_and_even (D : Canon.SimpleDiagram I F) {f : C(F, Circle)}
    (hf : D.support = f ⁻¹' {1})
    (hs : ∀ p ∈ D.support, ∀ U ∈ 𝓝 p,
      (∃ x ∈ U, 0 < ((f x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((f x : Circle) : ℂ).im < 0)
    {δ : C(Circle, F)} (hδ : IsEmbedding δ) :
    ∃ m : ℕ, Surface.geometricIntersection D.support (range δ) = m ∧
      Even ((m : ℤ) + Circle.degree (f.comp δ)) := by
  have hX : ∀ x : F, ∃ e : OpenPartialHomeomorph F ℂ, x ∈ e.source := fun x =>
    ⟨Manifold.planarChart I x, Manifold.mem_planarChart_source.2
      ⟨mem_chart_source H x, BoundarylessManifold.isInteriorPoint⟩⟩
  have hα : IsCompact D.support :=
    isCompact_iUnion fun i => (isLoop (D.component i)).isCompact_range
  obtain ⟨β, hiso, hcard, htr⟩ := Checks.exists_isotopic_transverse_encard_eq hα
    (fun p hp => (isMulticurve_support D).planarAt hX hp) (isCompact_range δ.continuous)
    fun p hp => Surface.IsSimpleClosedCurve.planarAt hX ⟨δ, hδ, rfl⟩ hp
  obtain ⟨h, hc, h0, -, rfl⟩ := hiso
  have hr : range (((h 1 : F ≃ₜ F) : C(F, F)).comp δ) = h 1 '' range δ := range_comp (h 1) δ
  have hfin := Surface.finite_inter_of_forall_exists_chart hα
    ((isCompact_range δ.continuous).image (h 1).continuous).isClosed htr
  refine ⟨(D.support ∩ h 1 '' range δ).ncard, by rw [hfin.cast_ncard_eq, hcard], ?_⟩
  rw [Surface.degree_comp_eq_of_isotopy f δ h hc h0, ← hr]
  exact Checks.even_ncard_inter_add_degree hα hf hs ((h 1).injective.comp hδ.injective)
    fun x hx => by rw [hr] at hx ⊢; exact htr x hx

/-- Next to an embedded circle of an oriented surface there is a smooth simple closed curve which is
transverse to a given simple diagram.  Up to homotopy the circle runs along it. -/
theorem exists_isTransverse_and_degree_dvd (o : Manifold.Orientation I F)
    (D : Canon.SimpleDiagram I F) {δ : C(Circle, F)} (hδ : IsEmbedding δ) :
    ∃ (c : Canon.SimpleClosedCurve I F) (ε : C(Circle, F)), Function.Injective ε ∧
      range ε = c.range ∧ (∀ i, (D.component i).IsTransverse c) ∧
      ∀ f : C(F, Circle), Circle.degree (f.comp ε) ∣ Circle.degree (f.comp δ) := by
  obtain ⟨b, hb, hb0⟩ := Surface.FiniteOrderSimple.exists_collar o hδ
  obtain ⟨U, Ψ, e, he⟩ := Surface.FiniteOrderSimple.exists_smooth_annulus_of_isOpenEmbedding o hb
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  -- the smooth annulus as a band
  let τ : ℝ × ℝ → F := fun p => (Ψ (Circle.exp (2 * Real.pi * p.1), p.2) : F)
  have hτ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ τ := by
    have h1 := (Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) hπ).prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at *
    exact fun p => IsLocalDiffeomorphAt.comp I F (IsLocalDiffeomorphAt.comp I U (h1 p)
      (Ψ.isLocalDiffeomorph _)) (Manifold.isLocalDiffeomorph_subtype_val U _)
  have hinj : ∀ s t s' t', τ (s, t) = τ (s', t') → t = t' ∧ ∃ k : ℤ, s' = s + k := by
    intro s t s' t' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Ψ.injective (Subtype.ext h))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨h2, -m, mul_left_cancel₀ hπ ?_⟩
    push_cast
    linear_combination -hm
  have hband : Skein.IsBandFamily I fun _ : Fin 1 => τ := by
    refine ⟨fun _ p => (hτ p).contMDiffAt, fun _ s t => ?_, fun _ s t _ =>
      ((hτ (s, t)).mfderivToContinuousLinearEquiv (by simp)).injective,
      fun i j s t s' t' _ _ h => ⟨Subsingleton.elim i j, hinj s t s' t' h⟩,
      fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
    show (Ψ (Circle.exp (2 * Real.pi * (s + 1)), t) : F) = Ψ (Circle.exp (2 * Real.pi * s), t)
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨v, hv, htr⟩ := exists_level_forall_isTransverseAt (by simp) hband
    fun i => isLoop (D.component i)
  obtain ⟨c, hc⟩ := exists_curve_of_isLoop (isLoop_level hband hv.le)
  let ε : C(Circle, F) := ⟨fun z => (Ψ (z, v) : F),
    continuous_subtype_val.comp (Ψ.continuous.comp (by fun_prop))⟩
  refine ⟨c, ε, fun z w h => (Prod.ext_iff.1 (Ψ.injective (Subtype.ext h))).1, ?_, fun i => ?_,
    fun f => ?_⟩
  · rw [Canon.SimpleClosedCurve.range, hc]
    refine Subset.antisymm ?_ (range_subset_iff.2 fun t => mem_range_self _)
    rintro _ ⟨z, rfl⟩
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    show (Ψ (Circle.exp (2 * Real.pi * (Complex.arg z / (2 * Real.pi))), v) : F) = Ψ (z, v)
    rw [mul_div_cancel₀ _ hπ, Circle.exp_arg]
  · rw [isTransverse_iff, hc]
    exact fun s t hst x y h => (htr i t s hst.symm y x ((add_comm _ _).trans h)).symm
  · let E : C(Circle, Circle) := ⟨fun z => (e (z, 0)).1, by fun_prop⟩
    refine ⟨Circle.degree E, ?_⟩
    rw [← Circle.degree_comp]
    refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun q => f (Ψ ((e (q.2, 0)).1,
      (1 - (q.1 : ℝ)) * (e (q.2, 0)).2 + q.1 * v)), ?_⟩, fun z => ?_, fun z => ?_⟩⟩
    · exact f.continuous.comp (continuous_subtype_val.comp (Ψ.continuous.comp (by fun_prop)))
    · simp [he, hb0]
    · simp [ε, E]

end SmoothDiagram

open SmoothDiagram

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F] [IsManifold I ∞ F]
  [BoundarylessManifold I F]

/-- **Even simple diagrams.**  On an oriented surface without boundary, a smooth simple diagram
meets every transverse smooth simple closed curve in an even number of points if and only if its
set of points is an even simple diagram: its geometric intersection number with every simple closed
curve, smooth or not, is even. -/
theorem isEven_iff_isEvenSimpleDiagram (o : Manifold.Orientation I F)
    (D : Canon.SimpleDiagram I F) : D.IsEven ↔ Surface.IsEvenSimpleDiagram D.support := by
  obtain ⟨f, hf, hs⟩ := exists_collapse_of_isLoop (by simp) o
    (fun i => isLoop (D.component i)) D.disjoint
  constructor
  · refine fun hD => ⟨isMulticurve_support D, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    lift δ to C(Circle, F) using hδ.continuous
    obtain ⟨c, ε, hε, hεc, hc, hdvd⟩ := exists_isTransverse_and_degree_dvd o D hδ
    obtain ⟨m, hm, hpar⟩ := exists_geometricIntersection_eq_and_even D hf hs hδ
    have h1 := (Int.even_add.1 (even_ncard_add_degree D hf hs hc hε hεc)).1
      ((Int.even_coe_nat _).2 (hD c hc))
    exact ⟨m, hm, (ZMod.natCast_eq_zero_iff_even).2 ((Int.even_coe_nat m).1
      ((Int.even_add.1 hpar).2 (h1.trans_dvd (hdvd f))))⟩
  · intro hD c hc
    obtain ⟨δ, hδ, -, hδc⟩ := exists_isEmbedding_circle c
    obtain ⟨m, hm, hpar⟩ := exists_geometricIntersection_eq_and_even D hf hs hδ
    obtain ⟨n, hn, heven⟩ := hD.2 _ ⟨δ, hδ, rfl⟩
    obtain rfl : m = n := by exact_mod_cast hm.symm.trans hn
    exact (Int.even_coe_nat _).1 ((Int.even_add.1 (even_ncard_add_degree D hf hs hc hδ.injective
      hδc)).2 ((Int.even_add.1 hpar).1 ((Int.even_coe_nat m).2
        (ZMod.natCast_eq_zero_iff_even.1 heven))))

end Published3.Links
