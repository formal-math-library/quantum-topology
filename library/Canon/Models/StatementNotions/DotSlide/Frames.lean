/-
The orientation of a dotted diagram from its points.
-/
import Canon.Lemmas.Lasagna.SurfaceOrientation
import Canon.Models.StatementNotions.DotSlide.Cut
import Mathlib.Topology.Separation.Regular

/-!
# Dotted diagrams recognised by their points

If every component of the surface of `E₀` has boundary points, then so has, on the old boundary,
every component of what a dot leaves of it, as the flat disc is connected to the rest along one
circle only.  Crossings fix the orientation at these points, so a diagram with the balls, points
and framing of a dotted one has its orientation too.

## Main results

* `Lasagna.Diagram.frames_eq_of_components`, `Lasagna.Diagram.isDottedOn_of_components`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric

noncomputable section

namespace Lasagna

namespace DotSlide

/-- In a compact set a component which misses a closed set is in a part, relatively open and
closed, which misses it. -/
theorem exists_partition_of_component {C B : Set Space} (hC : IsCompact C) (hB : IsClosed B)
    {x : Space} (hx : x ∈ C) (h : connectedComponentIn C x ∩ B = ∅) :
    ∃ A A' : Set Space, IsClosed A ∧ IsClosed A' ∧ A ∪ A' = C ∧ Disjoint A A' ∧ x ∈ A ∧
      A ∩ B = ∅ := by
  classical
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  set x' : C := ⟨x, hx⟩
  have hK : (connectedComponent x') ∩ (Subtype.val ⁻¹' B) = ∅ := by
    rw [← subset_empty_iff]
    rintro y ⟨hy, hyB⟩
    have : (y : Space) ∈ connectedComponentIn C x ∩ B :=
      ⟨by rw [connectedComponentIn_eq_image hx]; exact mem_image_of_mem _ hy, hyB⟩
    rw [h] at this
    exact this
  rw [connectedComponent_eq_iInter_isClopen, inter_comm] at hK
  obtain ⟨u, hu⟩ := ((hB.preimage continuous_subtype_val).isCompact).elim_finite_subfamily_closed
    (fun s : { s : Set C // IsClopen s ∧ x' ∈ s } => (s : Set C)) (fun s => s.2.1.1) hK
  set Z : Set C := ⋂ s ∈ u, (s : Set C)
  have hZ : IsClopen Z := isClopen_biInter_finset fun s _ => s.2.1
  refine ⟨Subtype.val '' Z, Subtype.val '' Zᶜ, (hZ.1.isCompact.image continuous_subtype_val).isClosed,
    (hZ.compl.1.isCompact.image continuous_subtype_val).isClosed, ?_,
    disjoint_image_of_injective Subtype.val_injective disjoint_compl_right, ⟨x', ?_, rfl⟩, ?_⟩
  · rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
  · exact mem_iInter₂.2 fun s _ => s.2.2
  · rw [← subset_empty_iff]
    rintro _ ⟨⟨y, hy, rfl⟩, hyB⟩
    exact hu.subset ⟨hyB, hy⟩

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {E₀ : Diagram L T}
  {D : Diagram (fun b : Option ι => b.elim roundUnknot L) T}

/-- Off the dot every component of the surface reaches the boundary of the one below. -/
theorem component_meets_compl
    (hb : ∀ i, EqOn (D.ball (some i)).toFun (E₀.ball i).toFun (closedBall 0 1))
    (hinter : (D.ball none).toFun '' closedBall 0 1 ∩ E₀.surface.carrier =
      (D.ball none).toFun '' flatDisc)
    (hcar : D.surface.carrier = E₀.surface.carrier \ (D.ball none).toFun '' ball 0 1)
    (hcomp : ∀ x ∈ E₀.surface.carrier,
      (connectedComponentIn E₀.surface.carrier x ∩ E₀.surface.boundary).Nonempty)
    {x : Space} (hx : x ∈ D.surface.carrier) :
    (connectedComponentIn D.surface.carrier x ∩ (freeRegion E₀)ᶜ).Nonempty := by
  set φ := (D.ball none).toFun
  set C := D.surface.carrier
  set S := E₀.surface.carrier
  have hcont : ContinuousOn φ (closedBall 0 1) := fun p hp =>
    ((D.ball none).mdifferentiableAt_toFun hp).continuousAt.continuousWithinAt
  have hC : IsCompact C := by
    obtain ⟨X, _, _, _, _, _, oX, j, μ, hj, -, -, -, -, -, hc, -, -, -⟩ :=
      D.surface.exists_parametrization'
    rw [show C = range j from hc]
    exact isCompact_range hj.continuous
  rw [nonempty_iff_ne_empty]
  intro hne
  obtain ⟨A, A', hA, hA', hAA', hdisj, hxA, hAB⟩ :=
    exists_partition_of_component hC (isOpen_freeRegion E₀).isClosed_compl hx hne
  set γ := φ '' (sphere 0 1 ∩ (flatPlane : Set Space))
  set Δ := φ '' flatDisc
  have hγc : IsPreconnected γ := by
    have e : sphere (0 : Space) 1 ∩ (flatPlane : Set Space) = range circlePoint := by
      ext z
      exact ⟨fun h => exists_circlePoint_eq h.1 h.2, fun ⟨t, e⟩ => e ▸ circlePoint_mem t⟩
    show IsPreconnected (φ '' _)
    rw [e]
    refine (isPreconnected_range (by unfold circlePoint; fun_prop)).image φ (hcont.mono ?_)
    rintro _ ⟨t, rfl⟩
    exact sphere_subset_closedBall (circlePoint_mem t).1
  have hflat : (flatDisc : Set Space) = closedBall 0 1 ∩ (flatPlane : Set Space) :=
    Set.ext fun z => mem_flatDisc_iff
  have hΔ : IsClosed Δ := by
    show IsClosed (φ '' flatDisc)
    rw [hflat]
    exact (((isCompact_closedBall 0 1).inter_right
      (Submodule.closed_of_finiteDimensional flatPlane)).image_of_continuousOn
      (hcont.mono inter_subset_left)).isClosed
  obtain ⟨U, -, hUb, -, hinj, -, -⟩ := (D.ball none).exists_open'
  have hΔC : Δ ∩ C ⊆ γ := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzC⟩
    obtain ⟨hzc, hzP⟩ := mem_flatDisc_iff.1 hz
    refine ⟨z, ⟨mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hzc).eq_of_not_lt
      fun hlt => ?_), hzP⟩, rfl⟩
    exact (hcar.subset hzC).2 (mem_image_of_mem φ (mem_ball_zero_iff.2 hlt))
  have hγC : γ ⊆ C := by
    rintro _ ⟨z, ⟨hz, hzP⟩, rfl⟩
    refine hcar.superset ⟨(dot_mem_iff hinter (sphere_subset_closedBall hz)).2 hzP, ?_⟩
    rintro ⟨w, hw, e⟩
    rw [hinj (hUb (ball_subset_closedBall hw)) (hUb (sphere_subset_closedBall hz)) e,
      mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz] at hw
    exact lt_irrefl _ hw
  have hSC : S = C ∪ Δ := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · by_cases h : y ∈ φ '' ball 0 1
      · exact Or.inr (hinter.subset ⟨image_mono ball_subset_closedBall h, hy⟩)
      · exact Or.inl (hcar.superset ⟨hy, h⟩)
    · rintro (hy | hy)
      · exact (hcar.subset hy).1
      · exact (hinter.superset hy).2
  have hΔF : Δ ⊆ freeRegion E₀ :=
    (image_mono fun z hz => (mem_flatDisc_iff.1 hz).1).trans (dot_image_subset_freeRegion hb)
  obtain ⟨y, hy, hyb⟩ := hcomp x (hcar.subset hx).1
  have hyS := connectedComponentIn_subset _ _ hy
  -- the disc goes to the side of its circle
  obtain ⟨P, P', hP, hP', hcov, hPP', hxP, hPy⟩ : ∃ P P' : Set Space, IsClosed P ∧ IsClosed P' ∧
      S ⊆ P ∪ P' ∧ P ∩ P' = ∅ ∧ x ∈ P ∧ y ∉ P := by
    have hyF : y ∉ freeRegion E₀ := fun h => notMem_boundary h hyb
    have hyA : y ∉ A := fun h => hAB.subset ⟨h, hyF⟩
    have hAA : A ∩ A' = ∅ := disjoint_iff_inter_eq_empty.1 hdisj
    have hγ : γ ⊆ A ∨ γ ⊆ A' := by
      by_contra hh
      push Not at hh
      obtain ⟨⟨a, ha, haA⟩, b, hb', hbA'⟩ :=
        (⟨Set.not_subset.1 hh.1, Set.not_subset.1 hh.2⟩ :
          (∃ a ∈ γ, a ∉ A) ∧ ∃ b ∈ γ, b ∉ A')
      obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 hγc A A' hA hA' (hAA'.symm ▸ hγC)
        ⟨b, hb', ((hAA'.symm ▸ hγC : γ ⊆ A ∪ A') hb').resolve_right hbA'⟩
        ⟨a, ha, ((hAA'.symm ▸ hγC : γ ⊆ A ∪ A') ha).resolve_left haA⟩
      exact hAA.subset hz
    rcases hγ with hγA | hγA'
    · refine ⟨A ∪ Δ, A', hA.union hΔ, hA', ?_, ?_, Or.inl hxA, ?_⟩
      · rw [hSC, ← hAA']
        rintro z ((hz | hz) | hz)
        exacts [Or.inl (Or.inl hz), Or.inr hz, Or.inl (Or.inr hz)]
      · rw [← subset_empty_iff]
        rintro z ⟨hz | hz, hz'⟩
        · exact hAA.subset ⟨hz, hz'⟩
        · exact hAA.subset ⟨hγA (hΔC ⟨hz, hAA'.subset (Or.inr hz')⟩), hz'⟩
      · rintro (h | h)
        exacts [hyA h, hyF (hΔF h)]
    · refine ⟨A, A' ∪ Δ, hA, hA'.union hΔ, ?_, ?_, hxA, hyA⟩
      · rw [hSC, ← hAA', union_assoc]
      · rw [← subset_empty_iff]
        rintro z ⟨hz, hz' | hz'⟩
        · exact hAA.subset ⟨hz, hz'⟩
        · exact hAA.subset ⟨hz, hγA' (hΔC ⟨hz', hAA'.subset (Or.inl hz)⟩)⟩
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn P P' hP hP'
    ((connectedComponentIn_subset _ _).trans hcov) ⟨x, mem_connectedComponentIn (hcar.subset hx).1, hxP⟩
    ⟨y, hy, (hcov hyS).resolve_left hPy⟩
  exact hPP'.subset hz

end DotSlide

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

open DotSlide in
/-- **Positive bases off a dot.**  When every component of the surface of `E₀` has boundary
points, a diagram with the balls and the points of a diagram dotted on `E₀` has its positive
bases. -/
theorem Diagram.frames_eq_of_components {E₀ : Diagram L T}
    {D : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
    (hb : ∀ i, EqOn (D.ball (some i)).toFun (E₀.ball i).toFun (closedBall 0 1))
    (hinter : (D.ball none).toFun '' closedBall 0 1 ∩ E₀.surface.carrier =
      (D.ball none).toFun '' flatDisc)
    (hcar : D.surface.carrier = E₀.surface.carrier \ (D.ball none).toFun '' Metric.ball 0 1)
    (hcomp : ∀ x ∈ E₀.surface.carrier,
      (connectedComponentIn E₀.surface.carrier x ∩ E₀.surface.boundary).Nonempty) :
    D.surface.frames =
      {q ∈ E₀.surface.frames | q.1.proj ∉ (D.ball none).toFun '' Metric.ball 0 1} := by
  obtain ⟨U, hU, hUb, hsm, hinj, hpres, -⟩ := (D.ball none).exists_open'
  obtain ⟨S', hc, -, hfr, -⟩ := exists_dotCut hU hUb (contMDiffOn_iff_contDiffOn.1 hsm) hinj
    (fun x hx => Manifold.Orientation.det_pos_of_preservesAt_euclidean (hpres x hx))
    (dot_image_subset_freeRegion hb) fun x hx => dot_mem_iff hinter hx
  rw [← hfr]
  refine Surface.frames_eq_of_side (hcar.trans hc.symm) fun x hx => ?_
  obtain ⟨y, hy, hyF⟩ := component_meets_compl hb hinter hcar hcomp hx
  refine ⟨_, connectedComponentIn_subset _ x, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn hx, ?_⟩
  have hyC := connectedComponentIn_subset _ _ hy
  have hyS := hcar.subset hyC
  have hybd : y ∈ E₀.surface.boundary := by
    by_contra h
    exact hyF (mem_freeRegion hyS.1 h)
  rw [E₀.boundary_eq'] at hybd
  obtain ⟨K, φ, φ', hφ, hcr, hcr', p, hp, rfl⟩ :
      ∃ (K : SphereLink) (φ φ' : Ball (Manifold.Orientation.euclidean 4)),
        EqOn φ'.toFun φ.toFun (closedBall 0 1) ∧ E₀.surface.Crosses φ K ∧
        D.surface.Crosses φ' K ∧ ∃ p ∈ K.carrier, φ.sphereMap p = y := by
    rcases hybd with ⟨p, hp, rfl⟩ | h
    · exact ⟨T, _, _, fun _ _ => rfl, E₀.crosses_standard', D.crosses_standard', p, hp, rfl⟩
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      exact ⟨L i, _, _, hb i, E₀.crosses' i, D.crosses' (some i), p, hp, rfl⟩
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨a, ha, hq⟩ := hcr.2.1 v hv
  obtain ⟨a', ha', hq'⟩ := hcr'.2.1 v hv
  set z : Space := (v.proj : Space)
  have hzc : z ∈ closedBall (0 : Space) 1 := sphere_subset_closedBall v.proj.2
  have hD : fderiv ℝ φ'.toFun z = fderiv ℝ φ.toFun z := fderiv_eq_of_eqOn_closedBall hzc
    (mdifferentiableAt_iff_differentiableAt.1 (φ'.mdifferentiableAt_toFun hzc))
    (mdifferentiableAt_iff_differentiableAt.1 (φ.mdifferentiableAt_toFun hzc)) hφ
  have hsm' : φ'.sphereMap = φ.sphereMap := funext fun q => hφ (sphere_subset_closedBall q.2)
  rw [hsm'] at hq'
  refine ⟨_, hq', _, hfr.superset ⟨hq, hyS.2⟩, rfl, hy, ?_⟩
  obtain ⟨U', -, hU'b, -, -, hpres', -⟩ := φ.exists_open'
  have hdet := Manifold.Orientation.det_pos_of_preservesAt_euclidean (hpres' z (hU'b hzc))
  set e := LinearMap.equivOfDetNeZero (fderiv ℝ φ.toFun z : Space →ₗ[ℝ] Space) hdet.ne'
  refine ⟨(innerₗ Space z).comp (e.symm : Space →ₗ[ℝ] Space), ?_, ?_, ?_⟩
  · have : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    rw [show tangentMap (𝓡 3) (𝓡 4) φ.sphereMap v = tangentMap (𝓡 4) (𝓡 4) φ.toFun
        (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space) v) from
      tangentMap_comp_at v (φ.mdifferentiableAt_toFun hzc)
        (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _), tangentMap_space]
    set w : Space := (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space) v).2
    show inner ℝ z (e.symm (e w)) = 0
    rw [e.symm_apply_apply]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
      (range_mvfderiv_subtypeVal (n := 3) v.proj ▸ ⟨v.2, rfl⟩)
  · simp only [mfderiv_eq_fderiv]
    rw [hD]
    show 0 < inner ℝ z (e.symm (e a'))
    rwa [e.symm_apply_apply, real_inner_comm]
  · simp only [mfderiv_eq_fderiv]
    show 0 < inner ℝ z (e.symm (e a))
    rwa [e.symm_apply_apply, real_inner_comm]

/-- **Recognising dotted diagrams.**  When every component of the surface of `E₀` has boundary
points, a diagram with the balls, the points and the framing of a diagram dotted on `E₀` is
dotted on it: its positive bases are determined. -/
theorem Diagram.isDottedOn_of_components {E₀ : Diagram L T}
    {D : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
    (hb : ∀ i, EqOn (D.ball (some i)).toFun (E₀.ball i).toFun (closedBall 0 1))
    (hinter : (D.ball none).toFun '' closedBall 0 1 ∩ E₀.surface.carrier =
      (D.ball none).toFun '' flatDisc)
    (hcar : D.surface.carrier = E₀.surface.carrier \ (D.ball none).toFun '' Metric.ball 0 1)
    (hnor : D.surface.normal =
      {x ∈ E₀.surface.normal | x.proj ∉ (D.ball none).toFun '' Metric.ball 0 1})
    (hcomp : ∀ x ∈ E₀.surface.carrier,
      (connectedComponentIn E₀.surface.carrier x ∩ E₀.surface.boundary).Nonempty) :
    E₀.IsDottedOn D :=
  ⟨hb, hinter, hcar, frames_eq_of_components hb hinter hcar hcomp, hnor⟩

end Lasagna

end
