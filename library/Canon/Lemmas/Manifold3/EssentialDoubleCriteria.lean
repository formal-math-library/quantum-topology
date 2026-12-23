/-
Criteria for the double of a surface to be incompressible and boundary-incompressible.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.TubularBoundarySheets
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Lemmas.Surface.PlaneCoveredCurves
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Incompressible doubles

Criteria that hold for every boundary `D` of a tubular neighbourhood of a surface `S`.

## Main results

* `Manifold3.TubularBoundary.isIncompressible_of_covering`: if `S` is injective on fundamental
  groups and is covered by a noncompact convex set of the plane, `D` is incompressible.
* `Manifold3.TubularBoundary.component_of_simplyConnectedSpace`: over a simply connected surface
  the components of `D` are copies of the surface, isotopic into the boundary when it is.
* `Manifold3.TubularBoundary.isIncompressible_of_disc`: if `S` is a disc that is not isotopic into
  the boundary, `D` is incompressible.
* `Manifold3.TubularBoundary.exists_disc_of_disc`: over a disc, arcs of `D` cut off discs.
* `Manifold3.exists_disc_of_disc_components`: on a surface made of discs every arc with ends on
  the boundary cuts off a disc.
-/

open Set Metric Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S D : Set M}

/-- A point of the unit circle on the real axis is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_im_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (him : z.im = 0) :
    z = 1 ∨ z = -1 := by
  rcases (abs_eq zero_le_one).1 (((Complex.abs_re_eq_norm).2 him).trans hz) with h | h
  · exact Or.inl (Complex.ext (by simp [h]) (by simp [him]))
  · exact Or.inr (Complex.ext (by simp [h]) (by simp [him]))

/-- **Arcs on discs cut off discs.**  Let every component of `D` be an embedded closed disc that
meets `B` exactly in its boundary circle.  Then an arc of `D` with its ends, and only them, on `B`
has the same ends as an arc of that circle, and with it bounds a disc in `D`. -/
theorem exists_disc_of_disc_components [T2Space M] {B : Set M}
    (hD : ∀ x ∈ D, ∃ j : closedBall (0 : ℂ) 1 → M, IsEmbedding j ∧
      range j = connectedComponentIn D x ∧ ∀ z, j z ∈ B ↔ ‖(z : ℂ)‖ = 1)
    {e : closedBall (0 : ℂ) 1 → M} (he : IsEmbedding e)
    (hS : e ⁻¹' D = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im})
    (hB : e ⁻¹' B = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0}) :
    ∃ d : closedBall (0 : ℂ) 1 → M, IsEmbedding d ∧ range d ⊆ D ∧
      d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} =
        e '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} ∧
      d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ B := by
  set U : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im}
  let toBall : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have htc : Continuous toBall := continuous_subtype_val.subtype_mk _
  -- the arc lies on one component
  let P : Icc (0 : ℝ) Real.pi → closedBall (0 : ℂ) 1 := fun t => toBall (Circle.exp t)
  have hU : U = range P := by
    ext z
    constructor
    · rintro ⟨hn, hi⟩
      refine ⟨⟨Complex.arg z, Complex.arg_nonneg_iff.2 hi, Complex.arg_le_pi _⟩, Subtype.ext ?_⟩
      show (Circle.exp (Complex.arg (z : ℂ)) : ℂ) = z
      rw [Circle.coe_exp]
      simpa [hn] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    · rintro ⟨t, rfl⟩
      refine ⟨Circle.norm_coe _, ?_⟩
      show 0 ≤ (Circle.exp (t : ℝ) : ℂ).im
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi t.2.1 t.2.2
  have hone : (⟨1, by simp⟩ : closedBall (0 : ℂ) 1) ∈ U := by simp [U]
  have hpre : IsPreconnected (e '' U) := by
    have : PreconnectedSpace (Icc (0 : ℝ) Real.pi) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    rw [hU, ← range_comp]
    exact isPreconnected_range (he.continuous.comp (htc.comp (by fun_prop)))
  have heD : e '' U ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact hS.ge hz
  obtain ⟨j, hj, hjr, hjB⟩ := hD _ (heD (mem_image_of_mem e hone))
  have hcomp : e '' U ⊆ range j :=
    hjr ▸ hpre.subset_connectedComponentIn (mem_image_of_mem e hone) heD
  classical
  let a : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    if hz : z ∈ U then Classical.choose (hcomp (mem_image_of_mem e hz)) else z
  have ha : ∀ z ∈ U, j (a z) = e z := fun z hz => by
    simp only [a, dif_pos hz]
    exact Classical.choose_spec (hcomp (mem_image_of_mem e hz))
  have hac : ContinuousOn a U := by
    rw [hj.isInducing.continuousOn_iff]
    exact he.continuous.continuousOn.congr ha
  have hai : InjOn a U := fun z hz w hw h => he.injective (by rw [← ha z hz, ← ha w hw, h])
  -- only its ends are on the circle
  have hend : ∀ z ∈ U, ‖(a z : ℂ)‖ = 1 ↔ (z : ℂ).im = 0 := fun z hz => by
    rw [← hjB, ha z hz, ← mem_preimage, hB]
    exact ⟨fun h => le_antisymm h.2 hz.2, fun h => ⟨hz.1, h.le⟩⟩
  let p : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  let m : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  have hpU : p ∈ U := hone
  have hmU : m ∈ U := by simp [U, m]
  set θ := Complex.arg (a p : ℂ)
  set θ' := Complex.arg (a m : ℂ)
  have hexp : ∀ z ∈ U, (z : ℂ).im = 0 → (Circle.exp (Complex.arg (a z : ℂ)) : ℂ) = a z := by
    intro z hz him
    rw [Circle.coe_exp]
    simpa [(hend z hz).2 him] using Complex.norm_mul_exp_arg_mul_I (a z : ℂ)
  have hne : θ ≠ θ' := fun h => by
    have h1 : a p = a m := Subtype.ext
      ((hexp p hpU (by simp [p])).symm.trans ((congrArg (fun t => (Circle.exp t : ℂ)) h).trans
        (hexp m hmU (by simp [m]))))
    have := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) (hai hpU hmU h1)
    norm_num [p, m] at this
  have hlt : |θ - θ'| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;>
      linarith [Complex.neg_pi_lt_arg (a p : ℂ), Complex.arg_le_pi (a p : ℂ),
        Complex.neg_pi_lt_arg (a m : ℂ), Complex.arg_le_pi (a m : ℂ)]
  -- the arc and an arc of the circle: a Jordan curve of the disc
  let L : Circle → ℂ := fun u =>
    Circle.exp ((1 + (u : ℂ).re) / 2 * θ + (1 - (u : ℂ).re) / 2 * θ')
  let γ : Circle → ℂ := fun u => if 0 ≤ (u : ℂ).im then (a (toBall u) : ℂ) else L u
  have hagree : ∀ u : Circle, (u : ℂ).im = 0 → (a (toBall u) : ℂ) = L u := fun u hu => by
    rcases eq_one_or_neg_one_of_im_eq_zero (Circle.norm_coe u) hu with h | h
    · rw [show toBall u = p from Subtype.ext h, ← hexp p hpU (by simp [p])]
      simp [L, h, θ]
    · rw [show toBall u = m from Subtype.ext h, ← hexp m hmU (by simp [m])]
      simp [L, h, θ']
  have hγc : Continuous γ := by
    refine continuous_if_le continuous_const (by fun_prop) ?_ (by fun_prop) fun u hu =>
      hagree u hu.symm
    exact continuous_subtype_val.comp_continuousOn
      (hac.comp htc.continuousOn fun u hu => ⟨Circle.norm_coe u, hu⟩)
  have hLi : ∀ u v : Circle, (u : ℂ).im ≤ 0 → (v : ℂ).im ≤ 0 → L u = L v → u = v := by
    intro u v hu hv h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.ext h)
    have hd : ((u : ℂ).re - (v : ℂ).re) / 2 * (θ - θ') = k * (2 * Real.pi) := by linarith
    have hu' := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans (Circle.norm_coe u).le)
    have hv' := abs_le.1 ((Complex.abs_re_le_norm (v : ℂ)).trans (Circle.norm_coe v).le)
    have hb : |((u : ℂ).re - (v : ℂ).re) / 2 * (θ - θ')| < 2 * Real.pi := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.2 ⟨by linarith, by linarith⟩)) hlt
    have hk0 : k = 0 := by
      by_contra hk0
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [hd, abs_mul, abs_of_pos Real.two_pi_pos] at hb
      nlinarith [Real.two_pi_pos]
    rw [hk0, Int.cast_zero, zero_mul, mul_eq_zero] at hd
    have hre : (u : ℂ).re = (v : ℂ).re := by
      rcases hd with hd | hd
      · linarith
      · exact absurd (sub_eq_zero.1 hd) hne
    have hn : ∀ w : Circle, (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := fun w => by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    refine Circle.ext (Complex.ext hre ?_)
    have := hn u
    have := hn v
    rcases mul_self_eq_mul_self_iff.1 (show (u : ℂ).im * (u : ℂ).im = (v : ℂ).im * (v : ℂ).im by
      rw [hre] at *; linarith) with h | h
    · exact h
    · linarith
  have hmix : ∀ u v : Circle, 0 ≤ (u : ℂ).im → (v : ℂ).im < 0 → (a (toBall u) : ℂ) ≠ L v := by
    intro u v hu hv h
    have hu0 : (u : ℂ).im = 0 :=
      (hend (toBall u) ⟨Circle.norm_coe u, hu⟩).1 (by rw [h]; exact Circle.norm_coe _)
    obtain rfl : u = v := hLi u v hu0.le hv.le ((hagree u hu0).symm.trans h)
    linarith
  have hγi : Function.Injective γ := by
    intro u v h
    by_cases hu : 0 ≤ (u : ℂ).im <;> by_cases hv : 0 ≤ (v : ℂ).im <;>
      simp only [γ, hu, hv, if_true, if_false] at h
    · exact Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ))
        (hai (x₁ := toBall u) ⟨Circle.norm_coe u, hu⟩ (x₂ := toBall v) ⟨Circle.norm_coe v, hv⟩
          (Subtype.ext h)))
    · exact (hmix u v hu (not_le.1 hv) h).elim
    · exact (hmix v u hv (not_le.1 hu) h.symm).elim
    · exact hLi u v (not_le.1 hu).le (not_le.1 hv).le h
  obtain ⟨H, hHc, hHinj, hHimg, hHγ⟩ := Jordan.schoenflies (γ := fun ζ : Circle => (ζ : ℂ))
    (γ' := γ) continuous_subtype_val Circle.coe_injective hγc hγi
  have hcell : Jordan.cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [Jordan.range_coe_circle, Jordan.cell, Jordan.inside_sphere one_pos, ball_union_sphere]
  rw [hcell] at hHc hHinj hHimg
  have hsub : range γ ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨u, rfl⟩
    simp only [γ]
    split_ifs
    · exact (a (toBall u)).2
    · exact mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  have hmem : ∀ z : closedBall (0 : ℂ) 1, H z ∈ closedBall (0 : ℂ) 1 := fun z => by
    have hz : H z ∈ Jordan.cell (range γ) := hHimg ▸ mem_image_of_mem H z.2
    exact hz.elim (fun h => Jordan.inside_subset_closedBall hsub h) fun h => hsub h
  let H' : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z => ⟨H z, hmem z⟩
  have hup : ∀ z ∈ U, H' z = a z := fun z hz => Subtype.ext <| by
    refine (hHγ ⟨z, mem_sphere_zero_iff_norm.2 hz.1⟩).trans ?_
    exact (if_pos hz.2).trans rfl
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨fun z => j (H' z), ?_, ?_, ?_, ?_⟩
  · have hH'c : Continuous H' :=
      (continuousOn_iff_continuous_domRestrict.1 hHc).subtype_mk hmem
    exact hj.comp (hH'c.isClosedEmbedding
      fun z w h => Subtype.ext (hHinj z.2 w.2 (congrArg Subtype.val h))).isEmbedding
  · rintro _ ⟨z, rfl⟩
    exact connectedComponentIn_subset _ _ (hjr ▸ mem_range_self (H' z))
  · exact image_congr fun z hz => by rw [hup z hz, ha z hz]
  · rintro _ ⟨z, hz, rfl⟩
    refine (hjB _).2 ?_
    rcases le_or_gt 0 (z : ℂ).im with h | h
    · rw [hup z ⟨hz.1, h⟩]
      exact (hend z ⟨hz.1, h⟩).2 (le_antisymm hz.2 h)
    · show ‖H z‖ = 1
      rw [hHγ ⟨z, mem_sphere_zero_iff_norm.2 hz.1⟩]
      exact (congrArg norm (if_neg (not_le.2 h))).trans (Circle.norm_coe _)

namespace TubularBoundary

/-- If the surface is injective on fundamental groups and is covered by a noncompact convex set
of the plane, every boundary of a tubular neighbourhood of it is incompressible. -/
theorem isIncompressible_of_covering (hM : TopManifold.IsTopologicalManifold 3 M)
    (hD : TopManifold.IsProperSubmanifold 3 2 D) (hSD : IsTubularBoundary S D)
    (hπ : IsPi1Injective S) {P : Set ℂ} (hP : Convex ℝ P) (hPc : ¬ IsCompact P) {q : P → S}
    (hq : IsCoveringMap q) (hqs : Function.Surjective q) : IsIncompressible D := by
  have := hM.2.1
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS, hrest⟩ := id hSD
  have hcov := isCoveringMap_proj_of_t2Space hτ hfix hh hcl hinj hS
  have := (hD.isTopologicalManifold hM).locallyPathConnectedSpace
  have hDne : D.Nonempty := by
    have hPne : P.Nonempty := nonempty_iff_ne_empty.2 fun he => hPc (he ▸ isCompact_empty)
    obtain ⟨x, -⟩ := surjective_proj (h := h) hS (q ⟨_, hPne.some_mem⟩)
    exact ⟨x, x.2⟩
  -- a component is the target of no local homeomorphism of a compact simply connected space
  have key : ∀ x ∈ D, ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [SimplyConnectedSpace Z]
      [LocallyPathConnectedSpace Z] (f : Z → connectedComponentIn D x),
      ¬ IsLocalHomeomorph f := by
    intro x hx Z _ _ _ _ f hf
    have hι : IsOpenEmbedding (inclusion (connectedComponentIn_subset D x)) := by
      refine ⟨IsEmbedding.inclusion _, ?_⟩
      rw [range_inclusion, connectedComponentIn_eq_image hx]
      convert isOpen_connectedComponent (x := (⟨x, hx⟩ : D)) using 1
      ext y
      simp
    exact Surface.not_isLocalHomeomorph_of_covering hP hPc hq hqs _
      (hcov.isLocalHomeomorph.comp (hι.isLocalHomeomorph.comp hf))
  refine ⟨hM, hD.isTopologicalManifold hM, fun s hs => (hD.mem_boundary_subtype_iff s).1 hs,
    hD.2.1, hDne, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    (isPi1Injective hSD hπ).isLoopContractible.isLoopIncompressible fun C hC =>
      hC.boundsDisk_of_covering hP hq hqs hcov⟩
  · rintro ⟨φ⟩
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    exact key x hx φ.symm φ.symm.isLocalHomeomorph
  · rintro ⟨qq, hqq, hfib⟩
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    have hq2 := Surface.isQuotientCoveringMap_of_antipodal hqq fun a b => by
      rw [hfib, eq_comm, eq_comm (a := a) (b := -b), neg_eq_iff_eq_neg]
    exact key x hx qq hq2.isCoveringMap.isLocalHomeomorph
  · rintro ⟨⟨φ⟩, -⟩
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have : ContractibleSpace (closedBall (0 : ℂ) 1) := Circle.contractibleSpace_closedBall
    have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
    exact key x hx φ.symm φ.symm.isLocalHomeomorph

/-- Over a simply connected surface each component of a tubular boundary is homeomorphic to the
surface, by a homeomorphism that keeps the boundary of the manifold, and it is isotopic into the
boundary exactly when the surface is. -/
theorem component_of_simplyConnectedSpace (hM : TopManifold.IsTopologicalManifold 3 M)
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hSD : IsTubularBoundary S D) [SimplyConnectedSpace S] {x : M} (hx : x ∈ D) :
    (∃ e : S ≃ₜ connectedComponentIn D x,
      ∀ s, (e s : M) ∈ TopManifold.boundary 3 M ↔ (s : M) ∈ TopManifold.boundary 3 M) ∧
      (IsIsotopicIntoBoundary (connectedComponentIn D x) ↔ IsIsotopicIntoBoundary S) := by
  have := hM.2.1
  have := (hSp.isTopologicalManifold hM).locallyPathConnectedSpace
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS, hfr, -⟩ := hSD
  obtain ⟨sc, -, hsec, hemb, hrange, hoff⟩ := exists_sheet hτ hfix hh hcl hinj hS ⟨x, hx⟩
  have hK : connectedComponentIn D x = Subtype.val '' range sc := by
    rw [connectedComponentIn_eq_image hx, hrange]
  rw [hK]
  refine ⟨?_, isIsotopicIntoBoundary_sheet_iff hSp hDp hτ hfix hh hcl h1 hinj hS hfr sc hsec hoff⟩
  let ι : S → (Subtype.val '' range sc : Set M) := fun s => ⟨sc s, _, mem_range_self s, rfl⟩
  have hιe : IsEmbedding ι :=
    IsEmbedding.of_comp ((continuous_subtype_val.comp sc.continuous).subtype_mk _)
      continuous_subtype_val (IsEmbedding.subtypeVal.comp hemb :)
  refine ⟨hιe.toHomeomorphOfSurjective ?_, fun s => ?_⟩
  · rintro ⟨_, _, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, rfl⟩
  · refine (coe_mem_boundary_iff hSp hDp hτ hfix hh hcl hinj hS (sc s)).trans ?_
    rw [← coe_proj hS, hsec]

/-- Over a simply connected surface in which every simple closed curve bounds a disc, every
boundary of a tubular neighbourhood satisfies the loop condition. -/
theorem isLoopIncompressible_of_simplyConnectedSpace (hM : TopManifold.IsTopologicalManifold 3 M)
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hSD : IsTubularBoundary S D) [SimplyConnectedSpace S]
    (hcurve : ∀ C : Set S, Surface.IsSimpleClosedCurve C → Surface.BoundsDisk C) :
    IsLoopIncompressible D := by
  have := hM.2.1
  refine (isPi1Injective hSD fun x a b _ => Subsingleton.elim a b).isLoopContractible
    |>.isLoopIncompressible fun C hC => ?_
  obtain ⟨γ, hγ, rfl, -⟩ := hC
  set x : M := (γ 1 : M)
  obtain ⟨⟨ψ, -⟩, -⟩ := component_of_simplyConnectedSpace hM hSp hDp hSD (γ 1).2
  have hγp : IsPreconnected (range fun u => (γ u : M)) :=
    isPreconnected_range (continuous_subtype_val.comp γ.continuous)
  have hmem : ∀ u, (γ u : M) ∈ connectedComponentIn D x := fun u =>
    hγp.subset_connectedComponentIn (mem_range_self 1) (range_subset_iff.2 fun v => (γ v).2)
      (mem_range_self u)
  let γ' : Circle → connectedComponentIn D x := fun u => ⟨γ u, hmem u⟩
  have hγ' : IsEmbedding γ' := IsEmbedding.of_comp
    ((continuous_subtype_val.comp γ.continuous).subtype_mk _) continuous_subtype_val
    (IsEmbedding.subtypeVal.comp hγ :)
  obtain ⟨f, hf, hfC⟩ := hcurve (range (ψ.symm ∘ γ')) ⟨_, ψ.symm.isEmbedding.comp hγ', rfl⟩
  let i : connectedComponentIn D x → D := inclusion (connectedComponentIn_subset D x)
  refine ⟨fun z => i (ψ (f z)),
    (((IsEmbedding.inclusion (connectedComponentIn_subset D x)).comp
      ψ.isEmbedding).comp hf :), ?_⟩
  rw [show (fun z => i (ψ (f z))) = (i ∘ ψ) ∘ f from rfl, image_comp, hfC, ← range_comp]
  exact congrArg range (funext fun u => Subtype.ext (by simp [i, γ']))

/-- Every boundary of a tubular neighbourhood of a disc that is not isotopic into the boundary is
incompressible. -/
theorem isIncompressible_of_disc (hM : TopManifold.IsTopologicalManifold 3 M)
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hSD : IsTubularBoundary S D) (φ : S ≃ₜ closedBall (0 : ℂ) 1)
    (hnp : ¬ IsIsotopicIntoBoundary S) : IsIncompressible D := by
  have := hM.2.1
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := Circle.contractibleSpace_closedBall
  have : ContractibleSpace S := φ.toHomotopyEquiv.contractibleSpace
  have := (hDp.isTopologicalManifold hM).locallyPathConnectedSpace
  have hcomp : ∀ x ∈ D, Nonempty (connectedComponentIn D x ≃ₜ closedBall (0 : ℂ) 1) := fun x hx =>
    let ⟨⟨e, _⟩, _⟩ := component_of_simplyConnectedSpace hM hSp hDp hSD hx
    ⟨e.symm.trans φ⟩
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS, hrest⟩ := id hSD
  refine ⟨hM, hDp.isTopologicalManifold hM, fun s hs => (hDp.mem_boundary_subtype_iff s).1 hs,
    hDp.2.1, ?_, fun x hx => not_nonempty_homeomorph_sphere_of_homeomorph_closedBall (hcomp x hx),
    fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨x, -⟩ := surjective_proj (h := h) hS (φ.symm ⟨0, by simp⟩)
    exact ⟨x, x.2⟩
  · rintro ⟨qq, hqq, hfib⟩
    obtain ⟨e'⟩ := hcomp x hx
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have := e'.toHomotopyEquiv.contractibleSpace
    exact Surface.not_simplyConnectedSpace_of_antipodal hqq (fun a b => by
      rw [hfib, eq_comm, eq_comm (a := a) (b := -b), neg_eq_iff_eq_neg]) inferInstance
  · rintro ⟨-, hiso⟩
    exact hnp ((component_of_simplyConnectedSpace hM hSp hDp hSD hx).2.1 hiso)
  · refine isLoopIncompressible_of_simplyConnectedSpace hM hSp hDp hSD fun C hC => ?_
    obtain ⟨γ, hγ, rfl⟩ := hC
    obtain ⟨f, hf, hfC⟩ := Surface.IsSimpleClosedCurve.boundsDisk_closedBall
      (C := range (φ ∘ γ)) ⟨_, φ.isEmbedding.comp hγ, rfl⟩
    exact ⟨φ.symm ∘ f, φ.symm.isEmbedding.comp hf, by
      rw [image_comp, hfC, ← range_comp]; exact congrArg range (funext fun u => by simp)⟩

/-- Over a disc every arc of a tubular boundary with its ends, and only them, on the boundary of
the manifold cuts off a disc. -/
theorem exists_disc_of_disc (hM : TopManifold.IsTopologicalManifold 3 M)
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hSD : IsTubularBoundary S D) (φ : S ≃ₜ closedBall (0 : ℂ) 1)
    {e : closedBall (0 : ℂ) 1 → M} (he : IsEmbedding e)
    (hS : e ⁻¹' D = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im})
    (hB : e ⁻¹' TopManifold.boundary 3 M =
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0}) :
    ∃ d : closedBall (0 : ℂ) 1 → M, IsEmbedding d ∧ range d ⊆ D ∧
      d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} =
        e '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} ∧
      d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆
        TopManifold.boundary 3 M := by
  have := hM.2.1
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := Circle.contractibleSpace_closedBall
  have : ContractibleSpace S := φ.toHomotopyEquiv.contractibleSpace
  refine exists_disc_of_disc_components (fun x hx => ?_) he hS hB
  obtain ⟨⟨ψ, hψ⟩, -⟩ := component_of_simplyConnectedSpace hM hSp hDp hSD hx
  refine ⟨fun z => (ψ (φ.symm z) : M),
    IsEmbedding.subtypeVal.comp (ψ.isEmbedding.comp φ.symm.isEmbedding), ?_, fun z => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun z => (ψ (φ.symm z)).2) fun y hy =>
      ⟨φ (ψ.symm ⟨y, hy⟩), by simp⟩
  · rw [hψ, ← hSp.mem_boundary_subtype_iff, ← TopManifold.preimage_boundary φ, mem_preimage,
      φ.apply_symm_apply, TopManifold.boundary_complexClosedBall]
    rfl

end TubularBoundary

end Manifold3
