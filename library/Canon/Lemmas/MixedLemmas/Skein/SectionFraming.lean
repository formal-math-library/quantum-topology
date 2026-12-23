/-
Flat framings in the zero section of a bundle of intervals over a surface.
-/
import Canon.Lemmas.Skein.RelFibred.Straighten
import Canon.Lemmas.Skein.Relative.Transport
import Canon.Lemmas.SurfaceDiagram.SmoothRelMulticurve
import Canon.Lemmas.MixedLemmas.Skein.FlatFraming

/-!
# Flat framings in the zero section

Let framed points be in standard position with respect to half-plane charts of an oriented surface
`F` and the zero section of a bundle of intervals over `F`.  Every smooth relative multicurve of
`F` with its end points at the centres of the framed points is the core of a framed link inside the
zero section: an isotopy makes the multicurve the axis of each chart near the boundary
(`Skein.RelFibred.exists_isSectionIsotopy_straighten`), and curves with straight ends have flat
framings (`MixedLemmas.Skein.IsStraightSystem.exists_isRelFramingOf`).

## Main results

* `exists_isStraightSystem_section`: an isotopy straightens the ends of a smooth relative
  multicurve.
* `exists_isCollared_section`: flat bands along an isotopic multicurve, which near their ends are
  the collars of the charts.
* `exists_isRelFramingOf_section`: the flat framing of a smooth relative multicurve.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein Skein.SurfaceDiagram Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type u} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

omit [IsManifold I ∞ W] [T2Space W] [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A section of a map which sends interior points to interior points sends boundary points to
boundary points. -/
theorem isBoundaryPoint_section (hps : Fibred.IsSectioned I (𝓡∂ 2) p s) {y : F}
    (hy : (𝓡∂ 2).IsBoundaryPoint y) : I.IsBoundaryPoint (s y) := by
  refine (I.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi => ?_
  have h1 := hps.isInteriorPoint_proj hi
  rw [hps.proj_section] at h1
  exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hy h1

/-- A section carries bands in the surface to bands. -/
theorem isRelLinkParam_section (hps : Fibred.IsSectioned I (𝓡∂ 2) p s) {ζ : Fin k → ℝ → F}
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, s (ζ i t) = ξ i t) {n m : ℕ} {b : Fin n → ℝ × ℝ → F}
    {a : Fin m → ℝ × ℝ → F} (hp : IsRelLinkParam (𝓡∂ 2) univ ζ b a) :
    IsRelLinkParam I univ ξ (fun i q => s (b i q)) (fun j q => s (a j q)) := by
  refine hp.comp_left hps.contMDiff_section
    (Function.LeftInverse.injective hps.proj_section).injOn
    (fun x _ => injective_mfderiv_of_leftInverse
      (hps.contMDiff_section.mdifferentiableAt (by simp))
      (hps.contMDiff_proj.mdifferentiableAt (by simp)) hps.proj_section)
    (fun x _ hx => ⟨mem_univ _, ?_⟩) (fun x _ hx => ⟨mem_univ _, ?_⟩) fun i t ht _ _ => hξ i t ht
  · rw [regionBoundary_univ_eq_boundary] at hx ⊢
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hps.isInteriorPoint_section
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hx))
  · rw [regionBoundary_univ_eq_boundary] at hx ⊢
    exact isBoundaryPoint_section hps hx

/-- A section carries framings in the surface to framings. -/
theorem isRelFramingOf_image_section (hps : Fibred.IsSectioned I (𝓡∂ 2) p s) {ζ : Fin k → ℝ → F}
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, s (ζ i t) = ξ i t) {L C : Set F}
    (h : Directed.IsRelFramingOf (𝓡∂ 2) univ ζ L C) :
    Directed.IsRelFramingOf I univ ξ (s '' L) (s '' C) := by
  obtain ⟨-, n, m, b, a, hp, rfl, rfl⟩ := h
  have hp' := isRelLinkParam_section hps hξ hp
  refine ⟨⟨n, m, _, _, hp', by rw [image_union, bandSet_comp, arcSet_map]⟩,
    n, m, _, _, hp', by rw [image_union, bandSet_comp, arcSet_map], ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, s, rfl⟩
    · exact Or.inr ⟨j, s, hs0, hs1, rfl⟩
  · rintro (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, s, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, s, hs0, hs1, rfl⟩, rfl⟩

/-- A smooth relative multicurve which near one of its end points lies on the axis of a half-plane
chart about that point contains the axis up to some depth. -/
theorem exists_axis_subset {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {P C : Set F}
    (hC : Surface.IsSmoothRelMulticurve P C) (hP : e.symm (halfPoint 0 0) ∈ P)
    (h0 : halfPoint 0 0 ∈ e.target)
    (hloc : ∀ᶠ y in 𝓝 (e.symm (halfPoint 0 0)), y ∈ C → y ∈ e.source ∧ (e y).1 1 = 0) :
    ∃ ε > 0, ∀ x ∈ Icc (0 : ℝ) ε, e.symm (halfPoint x 0) ∈ C := by
  obtain ⟨n, m, c, γ, -, hγ, -, -, -, hcov, hend⟩ := hC
  -- a curve which runs from the end point into the surface
  obtain ⟨g, hg, hg0, hgC, hgi⟩ : ∃ g : ℝ → F, ContinuousOn g (Icc 0 1) ∧
      g 0 = e.symm (halfPoint 0 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, g t ∈ C) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, g t ∉ (𝓡∂ 2).boundary F := by
    have hγC : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ j t ∈ C := fun j t ht => by
      rw [hcov]
      exact Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩)
    have hγb : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, γ j t ∉ (𝓡∂ 2).boundary F := fun j t ht hb => by
      rcases ((hγ j).2.2.2.1 t (Ioo_subset_Icc_self ht)).1 hb with h | h
      exacts [ht.1.ne' h, ht.2.ne h]
    rw [hend] at hP
    obtain ⟨j, hj | hj⟩ := hP
    · exact ⟨γ j, (hγ j).1.continuousOn, hj, hγC j, hγb j⟩
    · refine ⟨fun t => γ j (1 - t), (hγ j).1.continuousOn.comp (by fun_prop) fun t ht =>
        ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩, by simpa using hj, fun t ht =>
        hγC j _ ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩, fun t ht =>
        hγb j _ ⟨sub_pos.2 ht.2, by linarith [ht.1]⟩⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), g t ∈ e.source ∧ (e (g t)).1 1 = 0 := by
    have h1 := (hg 0 h01).eventually (hg0 ▸ hloc)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht'
    exact ht (hgC t ht')
  rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one, Filter.Eventually, mem_nhdsGE_iff_exists_Icc_subset]
    at hev
  obtain ⟨u, hu, hev⟩ := hev
  have hu' : 0 < min u (1 / 2) := lt_min hu one_half_pos
  have hsub : Icc 0 (min u (1 / 2)) ⊆ Icc 0 1 :=
    Icc_subset_Icc_right ((min_le_right _ _).trans one_half_lt_one.le)
  have hev' : ∀ t ∈ Icc 0 (min u (1 / 2)), g t ∈ e.source ∧ (e (g t)).1 1 = 0 := fun t ht =>
    hev ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  -- its depth takes all the values up to a positive one
  have hcont : ContinuousOn (fun t => (e (g t)).1 0) (Icc 0 (min u (1 / 2))) := by
    have h1 : ContinuousOn (fun t => e (g t)) (Icc 0 (min u (1 / 2))) :=
      e.continuousOn.comp (hg.mono hsub) fun t ht => (hev' t ht).1
    have h2 : Continuous fun z : EuclideanHalfSpace 2 => z.1 0 := by fun_prop
    exact h2.comp_continuousOn h1
  have hφ0 : (e (g 0)).1 0 = 0 := by
    rw [hg0, e.right_inv h0, halfPoint_val_zero, max_self]
  have hmem : min u (1 / 2) ∈ Icc 0 (min u (1 / 2)) := ⟨hu'.le, le_rfl⟩
  refine ⟨(e (g (min u (1 / 2)))).1 0, lt_of_le_of_ne (e (g _)).2 fun h => ?_, fun x hx => ?_⟩
  · exact hgi _ ⟨hu', (min_le_right _ _).trans_lt one_half_lt_one⟩
      ((Brouwer.isBoundaryPoint_halfSpace_iff e (hev' _ hmem).1).2 h.symm)
  · obtain ⟨t, ht, htx⟩ := intermediate_value_Icc hu'.le hcont
      (show x ∈ Icc _ _ from ⟨hφ0.le.trans hx.1, hx.2⟩)
    have h1 : halfPoint x 0 = e (g t) :=
      (congrArg₂ halfPoint htx.symm (hev' t ht).2.symm).trans (halfPoint_eta _)
    rw [h1, e.left_inv (hev' t ht).1]
    exact hgC t (hsub ht)

omit [IsManifold I ∞ W] in
/-- **Straight ends.**  A smooth relative multicurve whose end points are the centres of framed
points in standard position is moved by an isotopy of the zero section to a system of curves which
near its ends runs along the axes of the charts. -/
theorem exists_isStraightSystem_section (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {C : Set F}
    (hC : Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C) :
    ∃ (Ξ : ℝ → W ≃ₘ⟮I, I⟯ W) (δ : ℝ), IsSectionIsotopy I p s Ξ ∧
      IsStraightSystem ((fun y => p (Ξ 1 (s y))) '' C) χ δ ∧
      ∀ i x y, 0 ≤ x → x ≤ δ → |y| ≤ 1 → halfPoint x y ∈ (χ i).target ∧
        ((χ i).symm (halfPoint x y) ∈ (fun y => p (Ξ 1 (s y))) '' C → y = 0) := by
  obtain ⟨Ξ, hΞ, hloc⟩ := exists_isSectionIsotopy_straighten hE hst hC
  have hC' := (hΞ.smoothIsotopicRelBoundary hE C).isSmoothRelMulticurve hC
  set C' : Set F := (fun y => p (Ξ 1 (s y))) '' C with hC'def
  have hz : ∀ i, s ((χ i).symm (halfPoint 0 0)) = ξ i 0 := fun i =>
    (hst.apply_eq i 0 ⟨by norm_num, by norm_num⟩).symm
  have hzt : ∀ i, halfPoint 0 0 ∈ (χ i).target := fun i =>
    hst.halfPoint_mem_target_of_le i zero_le_one (by norm_num)
  have hend : ∀ y ∈ C', (𝓡∂ 2).IsBoundaryPoint y → ∃ i, y = (χ i).symm (halfPoint 0 0) := by
    intro y hy hyb
    have hyP : y ∈ {x : F | ∃ i, s x = ξ i 0} := by
      rw [← hC'.inter_boundary_eq]
      exact ⟨hy, hyb⟩
    obtain ⟨j, hj⟩ := hyP
    have h2 := congrArg p (hj.trans (hz j).symm)
    rw [hE.proj_section, hE.proj_section] at h2
    exact ⟨j, h2⟩
  -- the multicurve is the axis of each chart up to some depth
  have hax : ∀ i, ∃ δ > 0, ∀ x y, 0 ≤ x → x ≤ δ → |y| ≤ 1 →
      halfPoint x y ∈ (χ i).target ∧ ((χ i).symm (halfPoint x y) ∈ C' ↔ y = 0) := by
    intro i
    obtain ⟨δ₁, hδ₁, h1⟩ := exists_pos_forall_coord_eq_zero (hst.ball_subset i)
      hC'.isCompact.isClosed (fun y hy hysrc h0 => by
        obtain ⟨j, rfl⟩ := hend y hy ((Brouwer.isBoundaryPoint_halfSpace_iff (χ i) hysrc).2 h0)
        by_cases hij : i = j
        · rw [hij]
        · exact absurd ((χ j).map_target (hzt j)) (Set.disjoint_left.1 (hst.disjoint hij) hysrc))
      ((hloc i).mono fun y hy hyC => (hy hyC).2)
    obtain ⟨δ₂, hδ₂, h2⟩ := exists_axis_subset hC' ⟨i, hz i⟩ (hzt i) (hloc i)
    refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, fun x y hx hxδ hy => ?_⟩
    have ht : halfPoint x y ∈ (χ i).target :=
      hst.halfPoint_mem_target_of_le i (hxδ.trans (min_le_right _ _)) (by linarith)
    have hxδ' := hxδ.trans (min_le_left _ _)
    refine ⟨ht, fun hC'x => ?_, ?_⟩
    · have h3 := h1 _ hC'x ((χ i).map_target ht)
      rw [(χ i).right_inv ht, halfPoint_val_zero, halfPoint_val_one, max_eq_left hx] at h3
      exact h3 (hxδ'.trans (min_le_left _ _)) hy
    · rintro rfl
      exact h2 x ⟨hx, hxδ'.trans (min_le_right _ _)⟩
  choose δ hδ hax using hax
  obtain ⟨δ₀, hδ₀, hδ₀1, hle⟩ : ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∀ i, δ₀ ≤ δ i := by
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d ≤ δ i :=
      Filter.eventually_all.2 fun i =>
        Filter.eventually_of_mem (Ioc_mem_nhdsGT (hδ i)) fun d hd => hd.2
    obtain ⟨d, ⟨hd, hd1⟩, hd0⟩ :=
      ((h1.and (Ioc_mem_nhdsGT one_pos : Ioc (0 : ℝ) 1 ∈ 𝓝[>] 0)).and self_mem_nhdsWithin).exists
    exact ⟨d, hd0, hd1.2, hd⟩
  refine ⟨Ξ, δ₀, hΞ, ⟨hC'.isCompact, hst.isSmoothChart, hst.disjoint, hδ₀, fun i x y hx hy =>
    hst.halfPoint_mem_target_of_le i (hx.trans hδ₀1) (by linarith), fun i x y hx hxδ hy =>
    (hax i x y hx (hxδ.trans (hle i)) (hy.trans hδ₀1)).2, fun y hy hne => ?_⟩,
    fun i x y hx hxδ hy => (hax i x y hx (hxδ.trans (hle i)) hy).imp_right Iff.mp⟩
  obtain ⟨D, hD, hD0⟩ := exists_carrier_eq_of_isSmoothRelMulticurve hC'
  change IsArcAt C' y
  rw [← hC'def, ← hD] at hy
  rw [← hD]
  rcases D.local_model y hy with h | h | h
  · exact h
  · exact absurd (show y ∈ D.crossings from h) (hD0 ▸ notMem_empty y)
  · obtain ⟨i, hi⟩ := hend y (hD ▸ hy) (isBoundaryPoint_of_isEndAt h)
    exact absurd hi (hne i)

omit [IsManifold I ∞ W] in
/-- **Flat collared bands.**  Over an oriented surface, every smooth relative multicurve whose end
points are the centres of framed points in standard position is isotopic to the centre lines of
disjoint bands in the surface which near their ends are the collars of the charts. -/
theorem exists_isCollared_section (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {o : Manifold.Orientation (𝓡∂ 2) F}
    (hor : ∀ i, ∀ x ∈ (χ i).source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (χ i) x)
    {C : Set F} (hC : Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C) :
    ∃ (ε : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → F) (a : Fin m → ℝ × ℝ → F),
      Surface.SmoothIsotopicRelBoundary C (relCoreSet b a) ∧
      IsRelLinkParam (𝓡∂ 2) univ (fun i t => (χ i).symm (halfPoint 0 t)) b a ∧
      IsCollared id χ ε a := by
  obtain ⟨Ξ, δ, hΞ, hsys, hwide⟩ := exists_isStraightSystem_section hE hst hC
  obtain ⟨ε, n, m, b, a, hp, hcol, hC'⟩ := hsys.exists_isCollared hwide hor
  exact ⟨ε, n, m, b, a, hC' ▸ hΞ.smoothIsotopicRelBoundary hE C, hp, hcol⟩

/-- **Flat framings in the zero section.**  Over an oriented surface, a smooth relative multicurve
whose end points are the centres of framed points in standard position, laid into the zero section
of a bundle of intervals, is the core of a framed link inside the zero section with these framed
points. -/
theorem exists_isRelFramingOf_section (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {o : Manifold.Orientation (𝓡∂ 2) F}
    (hor : ∀ i, ∀ x ∈ (χ i).source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (χ i) x)
    {C : Set F} (hC : Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C) :
    ∃ K ⊆ range s, Directed.IsRelFramingOf I univ ξ K (s '' C) := by
  obtain ⟨Ξ, δ, hΞ, hsys, hwide⟩ := exists_isStraightSystem_section hE hst hC
  set C' : Set F := (fun y => p (Ξ 1 (s y))) '' C with hC'def
  obtain ⟨L, hL⟩ := hsys.exists_isRelFramingOf hwide hor
  have hL' : Directed.IsRelFramingOf I univ ξ (s '' L) (s '' C') :=
    isRelFramingOf_image_section hE.isSectioned (fun i t ht => (hst.apply_eq i t ht).symm) hL
  -- back to the given multicurve
  refine ⟨(Ξ 1).symm '' (s '' L), ?_, ?_⟩
  · rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
    exact ⟨_, hΞ.section_symm_apply 1 y⟩
  · have h1 : (Ξ 1).symm '' (s '' C') = s '' C := by
      rw [hC'def, ← hΞ.image_section_image 1 C, ← image_comp]
      exact (image_congr fun x _ => (Ξ 1).symm_apply_apply x).trans (image_id _)
    rw [← h1]
    refine hL'.image_diffeomorph (Ξ 1).symm fun i t ht => ?_
    have h2 : I.IsBoundaryPoint (ξ i t) := by
      rw [hst.apply_eq i t ht]
      exact isBoundaryPoint_section hE.isSectioned
        ((hst.isBoundaryPoint_symm_halfPoint_iff i zero_le_one (abs_le.2 ht)).2 le_rfl)
    have h3 := (Ξ 1).symm_apply_apply (ξ i t)
    rwa [hΞ.apply_boundary 1 _ h2] at h3

end MixedLemmas.Skein
