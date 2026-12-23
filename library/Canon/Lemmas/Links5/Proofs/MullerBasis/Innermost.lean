/-
A diagram none of whose components can be moved into the boundary past nothing else has no
component that cuts off a half-disc.
-/
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Arc
import Canon.Lemmas.SingularHomology.PathChain
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.StripGraph.CellArcs
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.SkeinStructure.Guts.BoundaryDomain
import Canon.Skein.SimpleTangleDiagram

/-!
# Innermost trivial arcs

There are two ways to say that a diagram without double points has no trivial arc: no component
cuts off a half-disc (`Skein.IsSimpleDiagram`), or no component can be moved into the boundary past
nothing else of the diagram (`Skein.IsSimpleTangleDiagram`). The second implies the first: among the
components that cut off a half-disc an innermost one can be moved into the boundary past nothing
else.

* `Links5.exists_inner_halfDisc`: an arc inside a half-disc cuts off a half-disc there.
* `Links5.isSimpleDiagram_of_isSimpleTangleDiagram`: the implication.
-/

noncomputable section

open Set Topology Skein
open Skein.HalfPlaneBoundary (bpt bpt_val_zero bpt_val_one eq_bpt)
open scoped Manifold ContDiff unitInterval

namespace Links5

/-- The part of the half-plane between the standard curve and the boundary line. -/
def underCurve : Set (EuclideanHalfSpace 2) := {x | 4 * x.1 0 < 1 - x.1 1 ^ 2}

theorem continuous_coord (k : Fin 2) : Continuous fun x : EuclideanHalfSpace 2 => x.1 k :=
  (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val

theorem isOpen_underCurve : IsOpen underCurve :=
  isOpen_lt (continuous_const.mul (continuous_coord 0))
    (continuous_const.sub ((continuous_coord 1).pow 2))

/-- The standard curve and the part of the half-plane under it lie in the half-disc. -/
theorem mem_standardHalfDisc {x : EuclideanHalfSpace 2} (hx : 4 * x.1 0 ≤ 1 - x.1 1 ^ 2) :
    x ∈ standardHalfDisc := by
  have h0 : 0 ≤ x.1 0 := x.2
  intro k
  fin_cases k <;> exact abs_le.2 ⟨by simp; nlinarith, by simp; nlinarith⟩

theorem underCurve_subset : underCurve ⊆ {x | 4 * x.1 0 ≤ 1 - x.1 1 ^ 2} := fun _ =>
  le_of_lt (α := ℝ)

/-- A point moved towards the boundary line. -/
def flatten (s : I) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨!₂[(1 - s) * x.1 0, x.1 1], mul_nonneg (sub_nonneg.2 s.2.2) x.2⟩

theorem flatten_zero (x : EuclideanHalfSpace 2) : flatten 0 x = x := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k <;> simp [flatten]

theorem flatten_one (x : EuclideanHalfSpace 2) : flatten 1 x = bpt (x.1 1) := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k <;> simp [flatten, bpt_val_zero, bpt_val_one]

theorem flatten_of_eq_zero (s : I) {x : EuclideanHalfSpace 2} (hx : x.1 0 = 0) :
    flatten s x = x := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k <;> simp [flatten, hx]

theorem flatten_val_zero_le (s : I) (x : EuclideanHalfSpace 2) : (flatten s x).1 0 ≤ x.1 0 :=
  mul_le_of_le_one_left x.2 (sub_le_self _ s.2.1)

theorem flatten_val_one (s : I) (x : EuclideanHalfSpace 2) : (flatten s x).1 1 = x.1 1 := rfl

theorem continuous_flatten : Continuous fun p : I × EuclideanHalfSpace 2 => flatten p.1 p.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
  fin_cases k
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_coord 0).comp continuous_snd)
  · exact (continuous_coord 1).comp continuous_snd

variable {F : Type*} [TopologicalSpace F] [T2Space F] {ψ : EuclideanHalfSpace 2 → F}

/-- A continuous family of points of the half-disc in the surface comes from the half-plane. -/
theorem exists_lift_halfDisc (hψ : Continuous ψ) (hinj : InjOn ψ standardHalfDisc) {X : Type*}
    [TopologicalSpace X] {g : X → F} (hg : Continuous g)
    (h : ∀ x, g x ∈ ψ '' standardHalfDisc) :
    ∃ q : C(X, EuclideanHalfSpace 2), ∀ x, q x ∈ standardHalfDisc ∧ ψ (q x) = g x := by
  have : CompactSpace standardHalfDisc :=
    isCompact_iff_compactSpace.1 TwoPunctures.isCompact_standardHalfDisc
  have hemb : IsClosedEmbedding (standardHalfDisc.domRestrict ψ) :=
    (hψ.comp continuous_subtype_val).isClosedEmbedding fun x y e =>
      Subtype.ext (hinj x.2 y.2 e)
  choose q hq hqg using h
  have hqc : Continuous fun x => (⟨q x, hq x⟩ : standardHalfDisc) :=
    hemb.isEmbedding.isInducing.continuous_iff.2 (hg.congr fun x => (hqg x).symm)
  exact ⟨⟨q, continuous_subtype_val.comp hqc⟩, fun x => ⟨hq x, hqg x⟩⟩

variable [ChartedSpace (EuclideanHalfSpace 2) F] [SecondCountableTopology F]

/-- The part under the curve is an open part of the surface. -/
theorem isOpenEmbedding_underCurve (hψ : Continuous ψ) (hinj : InjOn ψ standardHalfDisc)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary F ↔ x.1 0 = 0) :
    IsOpenEmbedding (underCurve.domRestrict ψ) := by
  have hU := isOpen_underCurve.isOpenEmbedding_subtypeVal
  refine SkeinStructure.Guts.isOpenEmbedding_of_mem_boundary_iff (n := 2)
    (TopManifold.isTopologicalManifold_halfSpace.of_isOpen isOpen_underCurve) .of_chartedSpace
    (hψ.comp continuous_subtype_val)
    (fun x y e => Subtype.ext (hinj (mem_standardHalfDisc (le_of_lt x.2))
      (mem_standardHalfDisc (le_of_lt y.2)) e)) fun x => ?_
  rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding hU, TopManifold.boundary_eq_modelBoundary,
    TopManifold.boundary_eq_modelBoundary, Surface.HalfSpace.mem_boundary_iff]
  exact hb x

/-- **Inner arcs.**  An arc under the standard curve of a half-disc cuts off a half-disc there. -/
theorem exists_inner_halfDisc (hψ : Continuous ψ) (hinj : InjOn ψ standardHalfDisc)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary F ↔ x.1 0 = 0) {g : I → F} (hg : IsEmbedding g)
    (hgb : ∀ t, g t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) (hgU : ∀ t, g t ∈ ψ '' underCurve) :
    ∃ ψ' : EuclideanHalfSpace 2 → F, Continuous ψ' ∧ InjOn ψ' standardHalfDisc ∧
      (∀ x, ψ' x ∈ (𝓡∂ 2).boundary F ↔ x.1 0 = 0) ∧ ψ' '' cornerCurve = range g ∧
      range ψ' ⊆ ψ '' underCurve := by
  have hemb := isOpenEmbedding_underCurve hψ hinj hb
  have hO : IsOpen (ψ '' underCurve) := by
    rw [← range_domRestrict]
    exact hemb.isOpen_range
  let U : TopologicalSpace.Opens F := ⟨ψ '' underCurve, hO⟩
  have hbU : ∀ z : U, z ∈ (𝓡∂ 2).boundary U ↔ (z : F) ∈ (𝓡∂ 2).boundary F := fun z => by
    rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary]
    exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding U.2.isOpenEmbedding_subtypeVal z).symm
  have hsub : underCurve ⊆ standardHalfDisc := fun x hx => mem_standardHalfDisc (le_of_lt hx)
  obtain ⟨q, hq⟩ := exists_lift_halfDisc hψ hinj hg.continuous fun t => image_mono hsub (hgU t)
  have hqU : ∀ t, q t ∈ underCurve := fun t => by
    obtain ⟨x, hx, e⟩ := hgU t
    exact hinj (hsub hx) (hq t).1 (e.trans (hq t).2.symm) ▸ hx
  have hflat : ∀ s t, flatten s (q t) ∈ underCurve := fun s t =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (flatten_val_zero_le s (q t)) zero_le_four) (hqU t)
  have hend : ∀ s t, t = 0 ∨ t = 1 → flatten s (q t) = q t := fun s t ht =>
    flatten_of_eq_zero s ((hb _).1 ((hq t).2 ▸ (hgb t).2 ht))
  have hHc : Continuous fun p : I × I => (⟨ψ (flatten p.1 (q p.2)), _, hflat _ _, rfl⟩ : U) :=
    (hψ.comp (continuous_flatten.comp
      (continuous_fst.prodMk (q.continuous.comp continuous_snd)))).subtype_mk _
  let γ : Path (⟨g 0, hgU 0⟩ : U) ⟨g 1, hgU 1⟩ :=
    { toFun := fun t => ⟨g t, hgU t⟩
      continuous_toFun := hg.continuous.subtype_mk _
      source' := rfl
      target' := rfl }
  have hval : ∀ s t, t = 0 ∨ t = 1 → ψ (flatten s (q t)) = g t := fun s t ht => by
    rw [hend s t ht, (hq t).2]
  let ρ : Path (⟨g 0, hgU 0⟩ : U) ⟨g 1, hgU 1⟩ :=
    { toFun := fun t => ⟨ψ (flatten 1 (q t)), _, hflat _ _, rfl⟩
      continuous_toFun := hHc.comp (continuous_const.prodMk continuous_id)
      source' := Subtype.ext (hval 1 0 (.inl rfl))
      target' := Subtype.ext (hval 1 1 (.inr rfl)) }
  have hhom : γ.Homotopic ρ := ⟨
    { toFun := fun p => ⟨ψ (flatten p.1 (q p.2)), _, hflat _ _, rfl⟩
      continuous_toFun := hHc
      map_zero_left := fun t => Subtype.ext (by
        show ψ (flatten 0 (q t)) = g t
        rw [flatten_zero, (hq t).2])
      map_one_left := fun t => rfl
      prop' := fun s t ht => Subtype.ext (hval s t (by simpa using ht)) }⟩
  -- the segment of the boundary line as a line
  let r : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univUnitBall
  have hr : range r = Metric.ball 0 1 := by
    rw [← image_univ]
    exact r.image_source_eq_target
  have hβ : IsEmbedding fun s => bpt (r s) :=
    (Function.LeftInverse.isEmbedding (f := fun x : EuclideanHalfSpace 2 => x.1 1) bpt_val_one
      (continuous_coord 1) HalfPlaneBoundary.continuous_bpt).comp
      (r.isOpenEmbedding rfl).isEmbedding
  have hβU : ∀ s, bpt (r s) ∈ underCurve := fun s => by
    have hs : r s ∈ Metric.ball 0 1 := hr ▸ mem_range_self s
    rw [mem_ball_zero_iff, Real.norm_eq_abs, ← sq_lt_one_iff_abs_lt_one] at hs
    show 4 * (bpt _).1 0 < 1 - (bpt _).1 1 ^ 2
    rw [bpt_val_zero, bpt_val_one]
    linarith
  have hβψ : IsEmbedding fun s => ψ (bpt (r s)) :=
    hemb.isEmbedding.comp (hβ.codRestrict underCurve hβU)
  obtain ⟨ψ', hψ', hinj', hb', him⟩ := isTrivialArc_of_homotopic_boundary (M := U) (γ := γ)
    (ρ := ρ) (β := fun s => ⟨ψ (bpt (r s)), _, hβU s, rfl⟩)
    (fun t t' e => hg.injective (congrArg Subtype.val e)) (fun t => (hbU _).trans (hgb t))
    (hβψ.codRestrict (ψ '' underCurve) fun s => ⟨_, hβU s, rfl⟩)
    (fun s => (hbU _).2 ((hb _).2 (bpt_val_zero _)))
    (by
      rintro _ ⟨t, rfl⟩
      have ht : (q t).1 1 ∈ range r := by
        rw [hr, mem_ball_zero_iff, Real.norm_eq_abs, ← sq_lt_one_iff_abs_lt_one]
        have h0 : 0 ≤ (q t).1 0 := (q t).2
        have := hqU t
        rw [underCurve, mem_ofPred_eq] at this
        linarith
      obtain ⟨s, hs⟩ := ht
      exact ⟨s, Subtype.ext (by
        show ψ (bpt (r s)) = ψ (flatten 1 (q t))
        rw [hs, flatten_one])⟩) hhom
  refine ⟨fun x => ψ' x, continuous_subtype_val.comp hψ',
    fun x hx y hy e => hinj' hx hy (Subtype.ext e), fun x => (hbU _).symm.trans (hb' x), ?_,
    range_subset_iff.2 fun x => (ψ' x).2⟩
  show (Subtype.val ∘ ψ') '' cornerCurve = range g
  rw [image_comp, him, ← range_comp]
  rfl

/-- A connected set that misses the standard curve of a half-disc and meets the part under it lies
in this part. -/
theorem subset_image_underCurve (hψ : Continuous ψ) (hinj : InjOn ψ standardHalfDisc)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary F ↔ x.1 0 = 0) {K : Set F} (hK : IsPreconnected K)
    (hd : Disjoint K (ψ '' cornerCurve))
    (hne : (K ∩ ψ '' {x | 4 * x.1 0 ≤ 1 - x.1 1 ^ 2}).Nonempty) : K ⊆ ψ '' underCurve := by
  have hO : IsOpen (ψ '' underCurve) := by
    rw [← range_domRestrict]
    exact (isOpenEmbedding_underCurve hψ hinj hb).isOpen_range
  have hR : IsClosed (ψ '' {x | 4 * x.1 0 ≤ 1 - x.1 1 ^ 2}) :=
    ((TwoPunctures.isCompact_standardHalfDisc.of_isClosed_subset
      (isClosed_le (continuous_const.mul (continuous_coord 0))
        (continuous_const.sub ((continuous_coord 1).pow 2)))
      fun x hx => mem_standardHalfDisc hx).image hψ).isClosed
  have hsub : ∀ z ∈ K, z ∈ ψ '' {x | 4 * x.1 0 ≤ 1 - x.1 1 ^ 2} → z ∈ ψ '' underCurve := by
    rintro _ hz ⟨x, hx, rfl⟩
    exact ⟨x, lt_of_le_of_ne hx fun e => disjoint_left.1 hd hz ⟨x, e, rfl⟩, rfl⟩
  refine hK.subset_left_of_subset_union hO hR.isOpen_compl
    (disjoint_left.2 fun z hz hz' => hz' (image_mono underCurve_subset hz))
    (fun z hz => (em _).imp_left (hsub z hz)) ?_
  obtain ⟨z, hz, hzR⟩ := hne
  exact ⟨z, hz, hsub z hz hzR⟩

/-- **Simple diagrams.**  A diagram none of whose components can be moved into the boundary, or
shrunk to a point, past nothing else has no trivial component. -/
theorem isSimpleDiagram_of_isSimpleTangleDiagram {D : Set F}
    (hD : IsSimpleTangleDiagram (𝓡∂ 2) D) : IsSimpleDiagram (𝓡∂ 2) D := by
  classical
  obtain ⟨n, m, c, γ, hc, hγ, hcc, hγγ, hcγ, rfl⟩ := hD
  set R : Set (EuclideanHalfSpace 2) := {x | 4 * x.1 0 ≤ 1 - x.1 1 ^ 2} with hR
  have hcorner : cornerCurve ⊆ R := fun x hx => le_of_eq hx
  -- no component cuts off a half-disc
  have key : ∀ (N : Finset (Fin m)) (ψ : EuclideanHalfSpace 2 → F) (j : Fin m), Continuous ψ →
      InjOn ψ standardHalfDisc → (∀ x, ψ x ∈ (𝓡∂ 2).boundary F ↔ x.1 0 = 0) →
      ψ '' cornerCurve = range (γ j) → (∀ k, k ∈ N ↔ (range (γ k) ∩ ψ '' R).Nonempty) →
      False := by
    intro N
    induction N using Finset.strongInduction with | H N ih => ?_
    intro ψ j hψ hinj hb him hN
    have hloop : ∀ i, ¬(c i ∩ ψ '' R).Nonempty := fun i hi => by
      obtain ⟨g, hg, hgr⟩ := (hc i).1
      have hsub := subset_image_underCurve hψ hinj hb (hgr ▸ isPreconnected_range hg.continuous)
        (him ▸ hcγ i j) hi
      obtain ⟨q, hq⟩ := exists_lift_halfDisc hψ hinj hg.continuous fun z =>
        image_mono (fun x hx => mem_standardHalfDisc (le_of_lt hx)) (hsub (hgr ▸ mem_range_self z))
      have : ContractibleSpace (EuclideanHalfSpace 2) :=
        (EuclideanHalfSpace.convex (n := 2)).contractibleSpace ⟨0, by simp⟩
      refine (hc i).2.2 (Surface.IsContractibleCurve.boundsDisk_halfSpace
        ⟨⟨g, hg.continuous⟩, hg, hgr, ?_⟩)
      have hn := ((id_nullhomotopic (EuclideanHalfSpace 2)).comp_left q).comp_right ⟨ψ, hψ⟩
      convert hn using 1
      ext z
      exact ((hq z).2).symm
    by_cases hk : ∃ k, k ≠ j ∧ (range (γ k) ∩ ψ '' R).Nonempty
    · obtain ⟨k, hkj, hk⟩ := hk
      have hsub := subset_image_underCurve hψ hinj hb (isPreconnected_range (hγ k).1.continuous)
        (him ▸ hγγ hkj) hk
      obtain ⟨ψ', hψ', hinj', hb', him', hr⟩ := exists_inner_halfDisc hψ hinj hb (hγ k).1
        (hγ k).2.1 fun t => hsub (mem_range_self t)
      refine ih (Finset.univ.filter fun l => (range (γ l) ∩ ψ' '' R).Nonempty) ?_ ψ' k hψ' hinj'
        hb' him' (by simp)
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun l hl => ?_, fun e => ?_⟩
      · rw [Finset.mem_filter] at hl
        obtain ⟨z, hz, hz'⟩ := hl.2
        exact (hN l).2 ⟨z, hz, image_mono underCurve_subset (hr (image_subset_range _ _ hz'))⟩
      · have hj : j ∈ N := (hN j).2 ⟨γ j 0, mem_range_self 0,
          image_mono hcorner (him ▸ mem_range_self 0)⟩
        rw [← e, Finset.mem_filter] at hj
        obtain ⟨z, hz, hz'⟩ := hj.2
        rw [← him] at hz
        obtain ⟨x, hx, rfl⟩ := hz
        obtain ⟨y, hy, e'⟩ := hr (image_subset_range _ _ hz')
        obtain rfl := hinj (mem_standardHalfDisc (le_of_lt hy))
          (mem_standardHalfDisc (le_of_eq hx)) e'
        exact (ne_of_lt hy) hx
    · push Not at hk
      have hmem : ∀ t, γ j t ∈ ψ '' cornerCurve := fun t => him ▸ mem_range_self t
      obtain ⟨q, hq⟩ := exists_lift_halfDisc hψ hinj (hγ j).1.continuous fun t =>
        image_mono (fun x hx => mem_standardHalfDisc (le_of_eq hx)) (hmem t)
      have hqc : ∀ t, q t ∈ cornerCurve := fun t => by
        obtain ⟨x, hx, e⟩ := hmem t
        exact hinj (mem_standardHalfDisc (le_of_eq hx)) (hq t).1 (e.trans (hq t).2.symm) ▸ hx
      have hc' : Continuous fun p : I × I => ψ (flatten p.1 (q p.2)) :=
        hψ.comp (continuous_flatten.comp
          (continuous_fst.prodMk (q.continuous.comp continuous_snd)))
      have hend : ∀ s t, t = 0 ∨ t = 1 → ψ (flatten s (q t)) = γ j t := fun s t ht => by
        rw [flatten_of_eq_zero s ((hb _).1 ((hq t).2 ▸ ((hγ j).2.1 t).2 ht)), (hq t).2]
      refine (hγ j).2.2 ⟨fun p => ψ (flatten p.1 (q p.2)), hc', fun t => ?_,
        fun s => ⟨hend s 0 (.inl rfl), hend s 1 (.inr rfl)⟩, fun p hp => ?_, γ j 0, fun t => ?_⟩
      · show ψ (flatten 0 (q t)) = γ j t
        rw [flatten_zero, (hq t).2]
      · have hpR : ψ (flatten p.1 (q p.2)) ∈ ψ '' R := ⟨_, (mul_le_mul_of_nonneg_left
          (flatten_val_zero_le p.1 (q p.2)) zero_le_four).trans (le_of_eq (hqc p.2)), rfl⟩
        rcases hp with hp | hp
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
          exact (hloop i ⟨_, hi, hpR⟩).elim
        · obtain ⟨k, hk'⟩ := mem_iUnion.1 hp
          by_cases e : k = j
          · exact e ▸ hk'
          · exact ((hk k e).subset ⟨hk', hpR⟩).elim
      · refine (isPreconnected_range (hc'.comp (continuous_const.prodMk continuous_id))
          ).subset_connectedComponentIn ⟨0, hend 1 0 (.inl rfl)⟩ ?_ (mem_range_self t)
        rintro _ ⟨t', rfl⟩
        show ψ (flatten 1 (q t')) ∈ _
        rw [flatten_one]
        exact (hb _).2 (bpt_val_zero _)
  refine ⟨⟨n, m, c, γ, fun i => ⟨(hc i).1, (hc i).2.2, (hc i).2.1⟩,
    fun j => ⟨(hγ j).1, (hγ j).2.1⟩, hcc, hγγ, hcγ, rfl, ?_⟩, fun x hx => ?_⟩
  · ext z
    constructor
    · rintro ⟨hz | hz, hzb⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        exact absurd hzb (disjoint_left.1 (hc i).2.1 hi)
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hz
        exact ⟨j, (((hγ j).2.1 t).1 hzb).imp (fun e => congrArg _ e.symm)
          fun e => congrArg _ e.symm⟩
    · rintro ⟨j, rfl | rfl⟩
      · exact ⟨.inr (mem_iUnion.2 ⟨j, mem_range_self 0⟩), ((hγ j).2.1 0).2 (.inl rfl)⟩
      · exact ⟨.inr (mem_iUnion.2 ⟨j, mem_range_self 1⟩), ((hγ j).2.1 1).2 (.inr rfl)⟩
  · obtain ⟨ψ, hψ, hinj, hb, him⟩ := hx
    let A : Fin n ⊕ Fin m → Set F := Sum.elim c fun j => range (γ j)
    have hA : (⋃ i, c i) ∪ ⋃ j, range (γ j) = ⋃ κ, A κ := (iUnion_sum (s := A)).symm
    have hpt : ψ (bpt 1) ∈ ψ '' cornerCurve := ⟨_, by
      show 4 * (bpt 1).1 0 = 1 - (bpt 1).1 1 ^ 2
      rw [bpt_val_zero, bpt_val_one]
      norm_num, rfl⟩
    have hx : x ∈ ⋃ κ, A κ := by
      rw [← hA]
      by_contra hx
      rw [connectedComponentIn_eq_empty hx] at him
      exact him.subset hpt
    obtain ⟨κ, hκ⟩ := mem_iUnion.1 hx
    have hcirc : ∀ i, IsCompact (c i) ∧ IsPreconnected (c i) := fun i => by
      obtain ⟨g, hg, hgr⟩ := (hc i).1
      exact hgr ▸ ⟨isCompact_range hg.continuous, isPreconnected_range hg.continuous⟩
    rw [hA, connectedComponentIn_iUnion_eq (A := A) ?_ ?_ ?_ hκ] at him
    · rcases κ with i | j
      · exact disjoint_left.1 (hc i).2.1 (him.subset hpt) ((hb _).2 (bpt_val_zero 1))
      · exact key (Finset.univ.filter fun k => (range (γ k) ∩ ψ '' R).Nonempty) ψ j hψ hinj hb him
          (by simp)
    · rintro (i | j)
      exacts [(hcirc i).1.isClosed, (isCompact_range (hγ j).1.continuous).isClosed]
    · rintro (i | j)
      exacts [(hcirc i).2, isPreconnected_range (hγ j).1.continuous]
    · rintro (i | j) (i' | j')
      · rcases eq_or_ne i i' with rfl | h
        exacts [.inl rfl, .inr (hcc h)]
      · exact .inr (hcγ i j')
      · exact .inr (hcγ i' j).symm
      · rcases eq_or_ne j j' with rfl | h
        exacts [.inl rfl, .inr (hγγ h)]

end Links5
