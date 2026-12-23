/-
Isotopies of the faces of a truncated tetrahedron.
-/
import Canon.Lemmas.NormalSurface.Skeleton.FaceFamily
import Canon.Lemmas.SpineCalculus.Carried.CellwiseIsotopy
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Isotopies of a truncated tetrahedron

A homeomorphism that keeps every face of a truncated tetrahedron is isotopic to the identity
through such homeomorphisms.  The isotopy is built face by face: along straight lines on the edges,
and on the polygons and inside by the Alexander trick.  So isotopies that are already chosen on the
polygons extend over the tetrahedron.

## Main definitions

* `ComparisonTheorems.NormalEfficiency.facet`: the truncated faces and the truncation triangles.
* `ComparisonTheorems.NormalEfficiency.IsFacetIsotopy`: the isotopies of these polygons.

## Main results

* `ComparisonTheorems.NormalEfficiency.exists_homeomorph_closedBall_of_inequalities`: polytopes are
  balls.
* `ComparisonTheorems.NormalEfficiency.exists_isFacetIsotopy`: the isotopies exist.
* `ComparisonTheorems.NormalEfficiency.exists_truncatedSimplex_isotopy`: they extend.
-/

open Set Metric Topology NormalSurface

namespace ComparisonTheorems.NormalEfficiency

/-- **A polytope is a ball**: a bounded set given by finitely many affine inequalities, all strict
at one of its points, is a ball whose boundary sphere consists of the points with an equality. -/
theorem exists_homeomorph_closedBall_of_inequalities {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Finite ι] (f : ι → V →ᵃ[ℝ] ℝ)
    (hb : Bornology.IsBounded {v | ∀ i, 0 ≤ f i v}) {p : V} (hp : ∀ i, 0 < f i p) :
    ∃ Θ : {v | ∀ i, 0 ≤ f i v} ≃ₜ closedBall (0 : V) 1, ∀ v, ‖(Θ v : V)‖ = 1 ↔ ∃ i, f i v = 0 := by
  have hf : ∀ i, Continuous (f i) := fun i => (f i).continuous_of_finiteDimensional
  set C := {v | ∀ i, 0 ≤ f i v}
  have hconv : Convex ℝ C := by
    rw [show C = ⋂ i, f i ⁻¹' Ici 0 by ext; simp [C]]
    exact convex_iInter fun i => (convex_Ici 0).affine_preimage (f i)
  have hclosed : IsClosed C := by
    rw [show C = ⋂ i, f i ⁻¹' Ici 0 by ext; simp [C]]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (hf i)
  have hint : interior C = {v | ∀ i, 0 < f i v} := by
    refine Subset.antisymm (fun v hv i => ?_) (interior_maximal (fun v hv i => (hv i).le) ?_)
    · refine lt_of_le_of_ne (interior_subset hv i) fun h0 => ?_
      have hc : Continuous fun t : ℝ => AffineMap.lineMap v p t := AffineMap.lineMap_continuous
      have hev := hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ)) (t := C)
        (by simpa using mem_interior_iff_mem_nhds.1 hv)
      obtain ⟨t, ht, hneg⟩ := Filter.nonempty_of_mem
        (Filter.inter_mem (nhdsWithin_le_nhds (s := Iio (0 : ℝ)) hev) self_mem_nhdsWithin)
      have h1 : 0 ≤ f i (AffineMap.lineMap v p t) := ht i
      rw [AffineMap.apply_lineMap, ← h0, AffineMap.lineMap_apply_module] at h1
      have := hp i
      have hneg' : t < 0 := hneg
      simp at h1
      nlinarith
    · rw [show {v | ∀ i, 0 < f i v} = ⋂ i, f i ⁻¹' Ioi 0 by ext; simp]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (hf i)
  obtain ⟨e, -, he, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    ⟨p, by rw [hint]; exact hp⟩ hb
  rw [hclosed.closure_eq] at he
  refine ⟨(e.image C).trans (Homeomorph.setCongr he), fun v => ?_⟩
  have h1 : ‖e v‖ = 1 ↔ (v : V) ∈ frontier C := by
    rw [← e.injective.mem_set_image, hfr, mem_sphere_zero_iff_norm]
  refine h1.trans ?_
  rw [hclosed.frontier_eq, hint]
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => ⟨v.2, fun h => (h i).ne' hi⟩⟩
  by_contra! hne
  exact h.2 fun i => lt_of_le_of_ne (v.2 i) (hne i).symm

/-- The directions of the plane sections of the tetrahedron in which the coordinates in `A` are
constant. -/
def sectionSpace (A : Finset (Fin 4)) : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {v | ∑ i, v i = 0 ∧ ∀ a ∈ A, v a = 0}
  add_mem' hv hw := ⟨by simp [Finset.sum_add_distrib, hv.1, hw.1],
    fun a ha => by simp [hv.2 a ha, hw.2 a ha]⟩
  zero_mem' := by simp
  smul_mem' c v hv := ⟨by simp [← Finset.mul_sum, hv.1], fun a ha => by simp [hv.2 a ha]⟩

/-- The points of the tetrahedron truncated at all its vertices that have the same coordinates in
`A` as the point `p`. -/
def truncatedSection (A : Finset (Fin 4)) (p : stdSimplex ℝ (Fin 4)) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | (∀ a ∈ A, (x : Fin 4 → ℝ) a = (p : Fin 4 → ℝ) a) ∧ ∀ b ∉ A, (x : Fin 4 → ℝ) b ≤ 2 / 3}

/-- **Sections of the truncated tetrahedron are balls.** -/
theorem exists_homeomorph_truncatedSection (A : Finset (Fin 4)) {p : stdSimplex ℝ (Fin 4)}
    (hp : ∀ b ∉ A, 0 < (p : Fin 4 → ℝ) b ∧ (p : Fin 4 → ℝ) b < 2 / 3) :
    ∃ Θ : truncatedSection A p ≃ₜ closedBall (0 : sectionSpace A) 1, ∀ x,
      ‖(Θ x : sectionSpace A)‖ = 1 ↔
        ∃ b ∉ A, ((x : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) b = 0 ∨
          ((x : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) b = 2 / 3 := by
  let ev (b : Fin 4) : sectionSpace A →ₗ[ℝ] ℝ := (LinearMap.proj b).comp (Submodule.subtype _)
  let f (i : {b // b ∉ A} × Bool) : sectionSpace A →ᵃ[ℝ] ℝ :=
    if i.2 then AffineMap.const ℝ _ (2 / 3 - (p : Fin 4 → ℝ) i.1) - (ev i.1).toAffineMap
    else AffineMap.const ℝ _ ((p : Fin 4 → ℝ) i.1) + (ev i.1).toAffineMap
  have hf1 : ∀ b v, f (b, true) v = 2 / 3 - ((p : Fin 4 → ℝ) b + (v : Fin 4 → ℝ) b) := fun b v => by
    simp only [f, if_true]
    show 2 / 3 - (p : Fin 4 → ℝ) b - (v : Fin 4 → ℝ) b = _
    ring
  have hf0 : ∀ b v, f (b, false) v = (p : Fin 4 → ℝ) b + (v : Fin 4 → ℝ) b := fun b v => rfl
  have hC : ∀ v, (∀ i, 0 ≤ f i v) ↔ ∀ b ∉ A, 0 ≤ (p : Fin 4 → ℝ) b + (v : Fin 4 → ℝ) b ∧
      (p : Fin 4 → ℝ) b + (v : Fin 4 → ℝ) b ≤ 2 / 3 := fun v => by
    rw [Prod.forall]
    refine (Subtype.forall).trans (forall₂_congr fun b hb => ?_)
    rw [Bool.forall_bool, hf0, hf1, sub_nonneg]
  have hb : Bornology.IsBounded {v | ∀ i, 0 ≤ f i v} := by
    refine (isBounded_closedBall (x := (0 : sectionSpace A)) (r := 1)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => ?_
    show ‖(v : Fin 4 → ℝ) b‖ ≤ 1
    by_cases hbA : b ∈ A
    · rw [v.2.2 b hbA]
      simp
    · have h1 := (hC v).1 hv b hbA
      have h2 := hp b hbA
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_closedBall_of_inequalities f hb (p := 0) (by
    rintro ⟨b, _ | _⟩
    · rw [hf0]
      simpa using (hp b b.2).1
    · rw [hf1]
      simpa using (hp b b.2).2)
  let e : truncatedSection A p ≃ₜ {v | ∀ i, 0 ≤ f i v} :=
    { toFun := fun x => ⟨⟨(x : stdSimplex ℝ (Fin 4)).1 - p.1,
          by simp [Finset.sum_sub_distrib, x.1.2.2, p.2.2],
          fun a ha => sub_eq_zero.2 (x.2.1 a ha)⟩, (hC _).2 fun b hb => by
            show 0 ≤ p.1 b + (x.1.1 b - p.1 b) ∧ p.1 b + (x.1.1 b - p.1 b) ≤ 2 / 3
            rw [add_sub_cancel]
            exact ⟨x.1.2.1 b, x.2.2 b hb⟩⟩
      invFun := fun v => ⟨⟨p.1 + v.1.1, fun b => by
            by_cases hb : b ∈ A
            · show 0 ≤ p.1 b + v.1.1 b
              rw [v.1.2.2 b hb, add_zero]
              exact p.2.1 b
            · exact ((hC _).1 v.2 b hb).1,
          by simp [Finset.sum_add_distrib, p.2.2, v.1.2.1]⟩,
        fun a ha => by
          show p.1 a + v.1.1 a = p.1 a
          rw [v.1.2.2 a ha, add_zero],
        fun b hb => ((hC _).1 v.2 b hb).2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (add_sub_cancel _ _))
      right_inv := fun v => Subtype.ext (Subtype.ext (add_sub_cancel_left _ _))
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (continuous_subtype_val.comp continuous_subtype_val).sub continuous_const
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_const.add (continuous_subtype_val.comp continuous_subtype_val) }
  refine ⟨e.trans Θ, fun x => (hΘ _).trans ?_⟩
  rw [Prod.exists]
  refine (Subtype.exists).trans (exists_congr fun b =>
    (exists_congr fun hb => ?_).trans exists_prop)
  rw [Bool.exists_bool, hf0, hf1]
  show p.1 b + (x.1.1 b - p.1 b) = 0 ∨ 2 / 3 - (p.1 b + (x.1.1 b - p.1 b)) = 0 ↔ _
  rw [add_sub_cancel, sub_eq_zero, eq_comm (a := (2 / 3 : ℝ))]
  exact Iff.rfl

/-- **The straight isotopy of a segment.**  An injective continuous map of a segment to itself that
fixes its ends is joined to the identity by the straight lines, through bijections. -/
theorem bijOn_segment_of_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : E}
    {h : E → E} (hc : ContinuousOn h (segment ℝ p q)) (hi : InjOn h (segment ℝ p q))
    (hm : MapsTo h (segment ℝ p q) (segment ℝ p q)) (hp : h p = p) (hq : h q = q) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    BijOn (fun x => AffineMap.lineMap x (h x) s) (segment ℝ p q) (segment ℝ p q) := by
  rcases eq_or_ne p q with rfl | hne
  · rw [segment_same]
    refine ⟨?_, injOn_singleton _ _, ?_⟩ <;> simp [SurjOn, hp]
  have hd : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  let φ : ℝ → E := AffineMap.lineMap p q
  have hφ : φ '' Icc 0 1 = segment ℝ p q := (segment_eq_image_lineMap ℝ p q).symm
  have hφi : Function.Injective φ := AffineMap.lineMap_injective ℝ hne
  have hφm : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ segment ℝ p q := fun t ht => hφ ▸ mem_image_of_mem φ ht
  let k : ℝ → ℝ := fun t => ‖h (φ t) - p‖ / ‖q - p‖
  have hk : ∀ t ∈ Icc (0 : ℝ) 1, k t ∈ Icc (0 : ℝ) 1 ∧ h (φ t) = φ (k t) := fun t ht => by
    obtain ⟨r, hr, hrt⟩ := hφ.superset (hm (hφm t ht))
    have hkr : k t = r := by
      simp only [k]
      rw [← hrt]
      show ‖AffineMap.lineMap p q r - p‖ / ‖q - p‖ = r
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, norm_smul,
        mul_div_assoc, div_self hd.ne', mul_one, Real.norm_of_nonneg hr.1]
    exact hkr.symm ▸ ⟨hr, hrt.symm⟩
  have hφ0 : φ 0 = p := AffineMap.lineMap_apply_zero p q
  have hφ1 : φ 1 = q := AffineMap.lineMap_apply_one p q
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hk0 : k 0 = 0 := hφi (by rw [← (hk 0 h0).2, hφ0, hp])
  have hk1 : k 1 = 1 := hφi (by rw [← (hk 1 h1).2, hφ1, hq])
  have hkc : ContinuousOn k (Icc 0 1) :=
    ((hc.comp AffineMap.lineMap_continuous.continuousOn hφm).sub
      continuousOn_const).norm.div_const _
  have hkm : StrictMonoOn k (Icc 0 1) := by
    refine hkc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hk0, hk1]; exact zero_le_one)
      fun t ht u hu htu => hφi (hi (hφm t ht) (hφm u hu) ?_)
    rw [(hk t ht).2, (hk u hu).2, htu]
  let m : ℝ → ℝ := fun t => (1 - s) * t + s * k t
  have hmm : StrictMonoOn m (Icc 0 1) := fun t ht u hu htu => by
    have := hkm ht hu htu
    rcases hs.1.eq_or_lt with rfl | h
    · simpa [m] using htu
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left htu.le (sub_nonneg.2 hs.2))
        (mul_lt_mul_of_pos_left this h)
  have hmc : ContinuousOn m (Icc 0 1) := by
    exact (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hkc)
  have hm0 : m 0 = 0 := by simp [m, hk0]
  have hm1 : m 1 = 1 := by simp [m, hk1]
  have hφm' : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (φ t) (h (φ t)) s = φ (m t) := fun t ht => by
    rw [(hk t ht).2]
    simp only [φ, m, AffineMap.lineMap_apply_module]
    module
  rw [← hφ]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨m t, ⟨?_, ?_⟩, (hφm' t ht).symm⟩
    · rw [← hm0]; exact hmm.monotoneOn h0 ht ht.1
    · rw [← hm1]; exact hmm.monotoneOn ht h1 ht.2
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ htu
    dsimp only at htu
    rw [hφm' t ht, hφm' u hu] at htu
    rw [hmm.injOn ht hu (hφi htu)]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hmc (by rwa [hm0, hm1])
    exact ⟨φ u, mem_image_of_mem φ hu, hφm' u hu⟩

/-- The coordinate that is constant on a facet of the truncated tetrahedron: `0` on a truncated face
and `2 / 3` on a truncation triangle. -/
noncomputable def facetLevel (v : Bool) : ℝ := if v then 2 / 3 else 0

/-- The eight facets of the tetrahedron truncated at all its vertices: the truncated faces
`(a, false)` and the truncation triangles `(a, true)`. -/
def facet (k : Fin 4 × Bool) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | (x : Fin 4 → ℝ) k.1 = facetLevel k.2 ∧ ∀ b, (x : Fin 4 → ℝ) b ≤ 2 / 3}

/-- The map that has gone the part `s` of the straight way from each point to its image. -/
noncomputable def glide (h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) (s : unitInterval)
    (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨AffineMap.lineMap x.1 (h x).1 (s : ℝ), (convex_stdSimplex ℝ (Fin 4)).lineMap_mem x.2 (h x).2 s.2⟩

/-- The coordinates of a point on its way. -/
theorem glide_apply (h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) (s : unitInterval)
    (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) : (glide h s x : Fin 4 → ℝ) i =
      (1 - s) * (x : Fin 4 → ℝ) i + s * (h x : Fin 4 → ℝ) i := by
  show AffineMap.lineMap x.1 (h x).1 (s : ℝ) i = _
  rw [AffineMap.lineMap_apply_module]
  rfl

/-- A fixed point of the map rests. -/
theorem glide_of_fixed {h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} {x : stdSimplex ℝ (Fin 4)}
    (hx : h x = x) (s : unitInterval) : glide h s x = x :=
  Subtype.ext (by
    show AffineMap.lineMap x.1 (h x).1 (s : ℝ) = x.1
    rw [hx, AffineMap.lineMap_same_apply])

/-- The straight isotopy of a segment in the tetrahedron. -/
theorem bijOn_glide_of_segment {h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    {e : Set (stdSimplex ℝ (Fin 4))} {p q : stdSimplex ℝ (Fin 4)}
    (he : Subtype.val '' e = segment ℝ p.1 q.1) (hc : ContinuousOn h e) (hi : InjOn h e)
    (hm : MapsTo h e e) (hp : h p = p) (hq : h q = q) (s : unitInterval) :
    BijOn (glide h s) e e := by
  classical
  let r : (Fin 4 → ℝ) → stdSimplex ℝ (Fin 4) := fun v =>
    if hv : v ∈ stdSimplex ℝ (Fin 4) then ⟨v, hv⟩ else p
  have hr : ∀ x : stdSimplex ℝ (Fin 4), r x.1 = x := fun x => dif_pos x.2
  have hrc : ContinuousOn r (stdSimplex ℝ (Fin 4)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_id.congr fun x => (hr x).symm
  have hsub : segment ℝ p.1 q.1 ⊆ stdSimplex ℝ (Fin 4) :=
    (convex_stdSimplex ℝ (Fin 4)).segment_subset p.2 q.2
  have hre : MapsTo r (segment ℝ p.1 q.1) e := by
    rw [← he]
    rintro _ ⟨x, hx, rfl⟩
    rwa [hr]
  have key := bijOn_segment_of_fixed (p := p.1) (q := q.1) (h := fun v => (h (r v)).1) (s := s)
    (continuous_subtype_val.comp_continuousOn (hc.comp (hrc.mono hsub) hre))
    (fun v hv w hw hvw => by
      have h1 := hi (hre hv) (hre hw) (Subtype.ext hvw)
      have h2 := congrArg Subtype.val h1
      simpa only [r, dif_pos (hsub hv), dif_pos (hsub hw)] using h2)
    (fun v hv => he ▸ mem_image_of_mem _ (hm (hre hv)))
    (by rw [hr, hp]) (by rw [hr, hq]) s.2
  have hval : ∀ x : stdSimplex ℝ (Fin 4),
      (glide h s x).1 = AffineMap.lineMap x.1 (h (r x.1)).1 (s : ℝ) := fun x => by rw [hr]; rfl
  rw [← he] at key
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := key.mapsTo (mem_image_of_mem _ hx)
    rw [← Subtype.ext (hxy.trans (hval x).symm)]
    exact hy
  · exact Subtype.ext (key.injOn (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      ((hval x).symm.trans ((congrArg Subtype.val hxy).trans (hval y))))
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := key.surjOn (mem_image_of_mem _ hy)
    exact ⟨x, hx, Subtype.ext ((hval x).trans hxy)⟩

/-- The sum over four indices that are all different. -/
theorem sum_four {a b c d : Fin 4} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a)
    (hdb : d ≠ b) (hdc : d ≠ c) (f : Fin 4 → ℝ) : ∑ i, f i = f a + f b + f c + f d := by
  have h : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
    revert a b c d
    decide
  rw [h, Finset.sum_insert (by simp [hab, hca.symm, hda.symm]),
    Finset.sum_insert (by simp [hcb.symm, hdb.symm]), Finset.sum_pair hdc.symm]
  ring

/-- **Edges of the truncated tetrahedron.**  Two facets meet in nothing or in a segment, whose ends
are the points in third facets. -/
theorem exists_segment_facet {k l : Fin 4 × Bool} (hkl : k ≠ l) :
    facet k ∩ facet l = ∅ ∨ ∃ p q : stdSimplex ℝ (Fin 4), ∃ m n,
      (Subtype.val '' (facet k ∩ facet l) = segment ℝ p.1 q.1) ∧
      (∀ x ∈ facet k ∩ facet l, x ∈ facet m ↔ x = p) ∧
      (∀ x ∈ facet k ∩ facet l, x ∈ facet n ↔ x = q) ∧
      ∀ x ∈ facet k ∩ facet l, ∀ m' ≠ k, m' ≠ l → x ∈ facet m' → x = p ∨ x = q := by
  obtain ⟨a, v⟩ := k
  obtain ⟨b, w⟩ := l
  rcases eq_or_ne a b with rfl | hab
  · refine .inl (eq_empty_of_forall_notMem fun x hx => ?_)
    have h : facetLevel v = facetLevel w := hx.1.1.symm.trans hx.2.1
    have hvw : v ≠ w := fun e => hkl (by rw [e])
    cases v <;> cases w <;> first | exact hvw rfl | norm_num [facetLevel] at h
  obtain ⟨c, d, hca, hcb, hda, hdb, hdc, hall⟩ := (by decide : ∀ a b : Fin 4, a ≠ b →
    ∃ c d, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) a b hab
  have hsum := fun x : stdSimplex ℝ (Fin 4) =>
    (sum_four hab hca hcb hda hdb hdc x.1).symm.trans x.2.2
  by_cases hvw : v = true ∧ w = true
  · refine .inl (eq_empty_of_forall_notMem fun x hx => ?_)
    have h1 := hx.1.1
    have h2 := hx.2.1
    have h3 := hsum x
    have h4 := x.2.1 c
    have h5 := x.2.1 d
    simp only [hvw.1, hvw.2, facetLevel, if_true] at h1 h2
    change x.1 a = _ at h1
    change x.1 b = _ at h2
    linarith
  obtain ⟨α, hα⟩ : ∃ α, α = facetLevel v := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = facetLevel w := ⟨_, rfl⟩
  obtain ⟨r, hr, hαβ⟩ : ∃ r : ℝ, (r = 0 ∨ r = 1 / 3) ∧ α + β + (r + (r + 1 / 3)) = 1 := by
    rw [hα, hβ]
    cases v <;> cases w
    · exact ⟨1 / 3, .inr rfl, by norm_num [facetLevel]⟩
    · exact ⟨0, .inl rfl, by norm_num [facetLevel]⟩
    · exact ⟨0, .inl rfl, by norm_num [facetLevel]⟩
    · exact absurd ⟨rfl, rfl⟩ hvw
  have hα0 : 0 ≤ α ∧ α ≤ 2 / 3 := by rw [hα]; cases v <;> norm_num [facetLevel]
  have hβ0 : 0 ≤ β ∧ β ≤ 2 / 3 := by rw [hβ]; cases w <;> norm_num [facetLevel]
  -- the points of the edge
  let pt (u : ℝ) : Fin 4 → ℝ := fun i =>
    if i = a then α else if i = b then β else if i = c then u else r + (r + 1 / 3) - u
  have pa : ∀ u, pt u a = α := fun u => if_pos rfl
  have pb : ∀ u, pt u b = β := fun u => by simp [pt, hab.symm]
  have pc : ∀ u, pt u c = u := fun u => by simp [pt, hca, hcb]
  have pd : ∀ u, pt u d = r + (r + 1 / 3) - u := fun u => by simp [pt, hda, hdb, hdc]
  have hpt : ∀ u ∈ Icc r (r + 1 / 3), pt u ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, pt u i ≤ 2 / 3 :=
    fun u hu => by
      have h1 := hu.1
      have h2 := hu.2
      refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
      · rcases hall i with rfl | rfl | rfl | rfl
        · rw [pa]; exact hα0.1
        · rw [pb]; exact hβ0.1
        · rw [pc]; rcases hr with rfl | rfl <;> linarith
        · rw [pd]; rcases hr with rfl | rfl <;> linarith
      · rw [sum_four hab hca hcb hda hdb hdc, pa, pb, pc, pd]
        linarith
      · rcases hall i with rfl | rfl | rfl | rfl
        · rw [pa]; exact hα0.2
        · rw [pb]; exact hβ0.2
        · rw [pc]; rcases hr with rfl | rfl <;> linarith
        · rw [pd]; rcases hr with rfl | rfl <;> linarith
  have hmem : ∀ x ∈ facet (a, v) ∩ facet (b, w), x.1 = pt (x.1 c) ∧ x.1 c ∈ Icc r (r + 1 / 3) :=
    fun x hx => by
      have h1 : x.1 a = α := hx.1.1.trans hα.symm
      have h2 : x.1 b = β := hx.2.1.trans hβ.symm
      have h3 := hsum x
      have h4 := x.2.1 c
      have h5 := x.2.1 d
      have h6 : x.1 c ≤ 2 / 3 := hx.1.2 c
      have h7 : x.1 d ≤ 2 / 3 := hx.1.2 d
      refine ⟨funext fun i => ?_, ?_, ?_⟩
      · rcases hall i with rfl | rfl | rfl | rfl
        · rw [pa, h1]
        · rw [pb, h2]
        · rw [pc]
        · rw [pd]; linarith
      · rcases hr with rfl | rfl <;> linarith
      · rcases hr with rfl | rfl <;> linarith
  have hr1 : r ∈ Icc r (r + 1 / 3) := ⟨le_rfl, by linarith⟩
  have hr2 : r + 1 / 3 ∈ Icc r (r + 1 / 3) := ⟨by linarith, le_rfl⟩
  let p : stdSimplex ℝ (Fin 4) := ⟨pt r, (hpt r hr1).1⟩
  let q : stdSimplex ℝ (Fin 4) := ⟨pt (r + 1 / 3), (hpt _ hr2).1⟩
  have hp : ∀ x ∈ facet (a, v) ∩ facet (b, w), x.1 c = r → x = p := fun x hx h =>
    Subtype.ext (by rw [(hmem x hx).1, h])
  have hq : ∀ x ∈ facet (a, v) ∩ facet (b, w), x.1 c = r + 1 / 3 → x = q := fun x hx h =>
    Subtype.ext (by rw [(hmem x hx).1, h])
  have hpe : ∀ u ∈ Icc r (r + 1 / 3), ∀ hu : pt u ∈ stdSimplex ℝ (Fin 4),
      (⟨pt u, hu⟩ : stdSimplex ℝ (Fin 4)) ∈ facet (a, v) ∩ facet (b, w) := fun u hu _ =>
    ⟨⟨(pa u).trans hα, (hpt u hu).2⟩, (pb u).trans hβ, (hpt u hu).2⟩
  have hthird : ∀ x ∈ facet (a, v) ∩ facet (b, w), ∀ m ≠ (a, v), m ≠ (b, w) → x ∈ facet m →
      x = p ∨ x = q := fun x hx ⟨i, z⟩ h1 h2 h3 => by
    have hz : x.1 i = facetLevel z := h3.1
    have hx' := hmem x hx
    have hinj : ∀ z z', facetLevel z = facetLevel z' → z = z' := fun z z' h => by
      cases z <;> cases z' <;> first | rfl | norm_num [facetLevel] at h
    rcases hall i with rfl | rfl | rfl | rfl
    · exact absurd (congrArg (Prod.mk i) (hinj _ _ (hz.symm.trans hx.1.1))) h1
    · exact absurd (congrArg (Prod.mk i) (hinj _ _ (hz.symm.trans hx.2.1))) h2
    · have := hx'.2.1
      have := hx'.2.2
      cases z <;> simp only [facetLevel, if_true, Bool.false_eq_true, if_false] at hz <;>
        rcases hr with rfl | rfl
      · exact .inl (hp x hx hz)
      · linarith
      · linarith
      · exact .inr (hq x hx (by rw [hz]; norm_num))
    · have h4 := hx'.2.1
      have h5 := hx'.2.2
      rw [hx'.1, pd] at hz
      cases z <;> simp only [facetLevel, if_true, Bool.false_eq_true, if_false] at hz <;>
        rcases hr with rfl | rfl
      · exact .inr (hq x hx (by linarith))
      · linarith
      · linarith
      · exact .inl (hp x hx (by linarith))
  have hseg : Subtype.val '' (facet (a, v) ∩ facet (b, w)) = segment ℝ p.1 q.1 := by
    have hline (t : ℝ) : AffineMap.lineMap (pt r) (pt (r + 1 / 3)) t = pt (r + t / 3) := by
      rw [AffineMap.lineMap_apply_module]
      funext i
      show (1 - t) * pt r i + t * pt (r + 1 / 3) i = _
      rcases hall i with rfl | rfl | rfl | rfl
      · simp only [pa]; ring
      · simp only [pb]; ring
      · simp only [pc]; ring
      · simp only [pd]; ring
    rw [segment_eq_image_lineMap]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := hmem x hx
      refine ⟨3 * (x.1 c - r), ⟨by linarith [h2.1], by linarith [h2.2]⟩, ?_⟩
      rw [hline, h1, pc]
      congr 1
      ring
    · rintro ⟨t, ht, rfl⟩
      have h1 : r + t / 3 ∈ Icc r (r + 1 / 3) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨⟨_, (hpt _ h1).1⟩, hpe _ h1 _, (hline t).symm⟩
  have hends : ∃ m n, (∀ x ∈ facet (a, v) ∩ facet (b, w), x ∈ facet m ↔ x = p) ∧
      ∀ x ∈ facet (a, v) ∩ facet (b, w), x ∈ facet n ↔ x = q := by
    have hf : facetLevel false = 0 := if_neg Bool.false_ne_true
    have ht : facetLevel true = 2 / 3 := if_pos rfl
    rcases hr with h0 | h0
    · refine ⟨(c, false), (d, false), fun x hx => ⟨fun h => hp x hx ?_, ?_⟩,
        fun x hx => ⟨fun h => hq x hx ?_, ?_⟩⟩
      · exact h.1.trans (hf.trans h0.symm)
      · rintro rfl
        exact ⟨(pc r).trans (h0.trans hf.symm), (hpt r hr1).2⟩
      · have h1 : x.1 d = 0 := h.1.trans hf
        rw [(hmem x hx).1, pd] at h1
        linarith
      · rintro rfl
        exact ⟨(pd _).trans (by rw [hf, h0]; ring), (hpt _ hr2).2⟩
    · refine ⟨(d, true), (c, true), fun x hx => ⟨fun h => hp x hx ?_, ?_⟩,
        fun x hx => ⟨fun h => hq x hx ?_, ?_⟩⟩
      · have h1 : x.1 d = 2 / 3 := h.1.trans ht
        rw [(hmem x hx).1, pd] at h1
        linarith
      · rintro rfl
        exact ⟨(pd _).trans (by rw [ht, h0]; ring), (hpt _ hr1).2⟩
      · exact h.1.trans (by rw [ht, h0]; norm_num)
      · rintro rfl
        exact ⟨(pc _).trans (by rw [ht, h0]; norm_num), (hpt _ hr2).2⟩
  obtain ⟨m, n, hm, hn⟩ := hends
  exact .inr ⟨p, q, m, n, hseg, hm, hn, hthird⟩

/-- **The straight isotopy of an edge.**  A map that keeps the facets is joined to the identity on
every edge of the truncated tetrahedron by straight lines, through bijections that keep the
facets. -/
theorem bijOn_glide_edge {h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} {k l : Fin 4 × Bool}
    (hkl : k ≠ l) (hc : ContinuousOn h (facet k ∩ facet l)) (hi : InjOn h (facet k ∩ facet l))
    (hm : ∀ x ∈ facet k ∩ facet l, ∀ m, h x ∈ facet m ↔ x ∈ facet m) (s : unitInterval) :
    BijOn (glide h s) (facet k ∩ facet l) (facet k ∩ facet l) ∧
      ∀ x ∈ facet k ∩ facet l, ∀ m, glide h s x ∈ facet m ↔ x ∈ facet m := by
  rcases exists_segment_facet hkl with he | ⟨p, q, m, n, he, hp, hq, hthird⟩
  · rw [he]
    exact ⟨bijOn_empty _, fun x hx => hx.elim⟩
  have hmaps : MapsTo h (facet k ∩ facet l) (facet k ∩ facet l) := fun x hx =>
    ⟨(hm x hx k).2 hx.1, (hm x hx l).2 hx.2⟩
  have hpe : p ∈ facet k ∩ facet l := by
    obtain ⟨x, hx, hxp⟩ := he.superset (left_mem_segment ℝ p.1 q.1)
    exact Subtype.ext hxp ▸ hx
  have hqe : q ∈ facet k ∩ facet l := by
    obtain ⟨x, hx, hxq⟩ := he.superset (right_mem_segment ℝ p.1 q.1)
    exact Subtype.ext hxq ▸ hx
  have hhp : h p = p := (hp _ (hmaps hpe)).1 ((hm p hpe m).2 ((hp p hpe).2 rfl))
  have hhq : h q = q := (hq _ (hmaps hqe)).1 ((hm q hqe n).2 ((hq q hqe).2 rfl))
  have hbij := bijOn_glide_of_segment he hc hi hmaps hhp hhq s
  refine ⟨hbij, fun x hx m' => ?_⟩
  by_cases hk : m' = k
  · rw [hk]
    exact iff_of_true (hbij.mapsTo hx).1 hx.1
  by_cases hl : m' = l
  · rw [hl]
    exact iff_of_true (hbij.mapsTo hx).2 hx.2
  constructor
  · intro h1
    rcases hthird _ (hbij.mapsTo hx) m' hk hl h1 with h2 | h2
    · rwa [hbij.injOn hx hpe (h2.trans (glide_of_fixed hhp s).symm), ← h2]
    · rwa [hbij.injOn hx hqe (h2.trans (glide_of_fixed hhq s).symm), ← h2]
  · intro h1
    rcases hthird x hx m' hk hl h1 with rfl | rfl
    · rwa [glide_of_fixed hhp]
    · rwa [glide_of_fixed hhq]

/-- Bijections of closed pieces that keep the pieces glue to a bijection of their union. -/
theorem bijOn_iUnion_of_keeps {X ι : Type*} {F : ι → Set X} {f : X → X}
    (hf : ∀ i, BijOn f (F i) (F i)) (hk : ∀ i, ∀ x ∈ F i, ∀ j, f x ∈ F j → x ∈ F j) :
    BijOn f (⋃ i, F i) (⋃ i, F i) := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, (hf i).mapsTo hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact (hf i).injOn hi (hk j y hj i (hxy ▸ (hf i).mapsTo hi)) hxy
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨x, hx, rfl⟩ := (hf i).surjOn hi
    exact ⟨x, mem_iUnion.2 ⟨i, hx⟩, rfl⟩

/-- **Isotopies of sections of the truncated tetrahedron** from the identity to a given
homeomorphism, with given values on the boundary. -/
theorem exists_section_isotopy (A : Finset (Fin 4)) {p : stdSimplex ℝ (Fin 4)}
    (hp : ∀ b ∉ A, 0 < (p : Fin 4 → ℝ) b ∧ (p : Fin 4 → ℝ) b < 2 / 3)
    {h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hc : ContinuousOn h (truncatedSection A p))
    (hh : BijOn h (truncatedSection A p) (truncatedSection A p))
    {R : Set (stdSimplex ℝ (Fin 4))} (hR : R = {x ∈ truncatedSection A p |
      ∃ b ∉ A, (x : Fin 4 → ℝ) b = 0 ∨ (x : Fin 4 → ℝ) b = 2 / 3})
    {β : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hβ : ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => β p.1 p.2) (univ ×ˢ R))
    (hβb : ∀ s, BijOn (β s) R R) (hβ0 : ∀ x ∈ R, β 0 x = x) (hβ1 : ∀ x ∈ R, β 1 x = h x) :
    ∃ Φ : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4),
      ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => Φ p.1 p.2)
        (univ ×ˢ truncatedSection A p) ∧
      (∀ s, BijOn (Φ s) (truncatedSection A p) (truncatedSection A p)) ∧
      (∀ x ∈ truncatedSection A p, Φ 0 x = x) ∧ (∀ x ∈ truncatedSection A p, Φ 1 x = h x) ∧
      ∀ s, ∀ x ∈ R, Φ s x = β s x := by
  classical
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_truncatedSection A hp
  generalize truncatedSection A p = Q at *
  have hRQ : R ⊆ Q := by rw [hR]; exact sep_subset _ _
  have hΘR : ∀ x : Q, ‖(Θ x : sectionSpace A)‖ = 1 ↔ (x : stdSimplex ℝ (Fin 4)) ∈ R := fun x => by
    rw [hΘ, hR]
    exact (and_iff_right x.2).symm
  have : CompactSpace Q := Θ.symm.compactSpace
  let φ : Q ≃ₜ Q := Continuous.homeoOfEquivCompactToT2 (f := hh.equiv h)
    (hc.mapsToRestrict hh.mapsTo)
  let b : unitInterval × Q → Q := fun p => if hb : β p.1 p.2 ∈ Q then ⟨_, hb⟩ else p.2
  have hb : ∀ s, ∀ x : Q, (x : stdSimplex ℝ (Fin 4)) ∈ R →
      (b (s, x) : stdSimplex ℝ (Fin 4)) = β s x := fun s x hx => by
    simp only [b, dif_pos (hRQ ((hβb s).mapsTo hx))]
  have hset : {x : Q | ‖(Θ x : sectionSpace A)‖ = 1} = Subtype.val ⁻¹' R := Set.ext hΘR
  obtain ⟨G, hG0, hG1, hGh, hGb⟩ := SpineCalculus.exists_isotopy_of_continuousOn_boundary Θ φ b
    (by
      rw [hset, Topology.IsEmbedding.subtypeVal.continuousOn_iff]
      refine ContinuousOn.congr (f := fun p : unitInterval × Q => β p.1 p.2) ?_
        fun p hp => hb p.1 p.2 hp.2
      exact hβ.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousOn fun p hp => ⟨trivial, hp.2⟩)
    (fun s => by
      rw [hset]
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
      · show (b (s, x) : stdSimplex ℝ (Fin 4)) ∈ R
        rw [hb s x hx]
        exact (hβb s).mapsTo hx
      · refine Subtype.ext ((hβb s).injOn hx hy ?_)
        rw [← hb s x hx, ← hb s y hy]
        exact congrArg Subtype.val hxy
      · obtain ⟨x, hx, hxy⟩ := (hβb s).surjOn hy
        exact ⟨⟨x, hRQ hx⟩, hx, Subtype.ext ((hb s ⟨x, hRQ hx⟩ hx).trans hxy)⟩)
    (fun x hx => Subtype.ext ((hb 0 x ((hΘR x).1 hx)).trans (hβ0 x ((hΘR x).1 hx))))
    (fun x hx => Subtype.ext ((hb 1 x ((hΘR x).1 hx)).trans (hβ1 x ((hΘR x).1 hx))))
  let Φ : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun s x =>
    if hx : x ∈ Q then G (s, ⟨x, hx⟩) else x
  have hΦ : ∀ s, ∀ x : Q, Φ s x = G (s, x) := fun s x => dif_pos x.2
  refine ⟨Φ, ?_, fun s => ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩, fun x hx => ?_,
    fun x hx => ?_, fun s x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (G.continuous.comp ((continuous_fst.comp
      continuous_subtype_val).prodMk ((continuous_snd.comp
        continuous_subtype_val).subtype_mk fun q => q.2.2)))).congr fun q => ?_
    exact (hΦ q.1.1 ⟨q.1.2, q.2.2⟩).symm
  · rw [hΦ s ⟨x, hx⟩]
    exact (G (s, ⟨x, hx⟩)).2
  · rw [hΦ s ⟨x, hx⟩, hΦ s ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val ((hGh s).injective (Subtype.ext hxy))
  · obtain ⟨x, hx⟩ := (hGh s).surjective ⟨y, hy⟩
    exact ⟨x, x.2, (hΦ s x).trans (congrArg Subtype.val hx)⟩
  · rw [hΦ 0 ⟨x, hx⟩, hG0]
  · rw [hΦ 1 ⟨x, hx⟩, hG1]
    rfl
  · rw [hΦ s ⟨x, hRQ hx⟩, hGb s _ ((hΘR _).2 hx), hb s _ hx]

/-- The centre of a facet. -/
noncomputable def facetCentre (k : Fin 4 × Bool) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => if i = k.1 then facetLevel k.2 else (1 - facetLevel k.2) / 3, fun i => by
    rcases k with ⟨a, _ | _⟩ <;> simp only [facetLevel] <;> split_ifs <;> norm_num, by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq' _ k.1,
      if_pos (Finset.mem_univ _), Finset.card_singleton, Finset.filter_ne' _ k.1,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    norm_num
    ring⟩

/-- The centre of a facet lies at its level. -/
theorem facetCentre_self (k : Fin 4 × Bool) :
    (facetCentre k : Fin 4 → ℝ) k.1 = facetLevel k.2 :=
  if_pos rfl

/-- The other coordinates of the centre of a facet are neither zero nor maximal. -/
theorem facetCentre_mem {k : Fin 4 × Bool} {b : Fin 4} (hb : b ≠ k.1) :
    0 < (facetCentre k : Fin 4 → ℝ) b ∧ (facetCentre k : Fin 4 → ℝ) b < 2 / 3 := by
  rw [show (facetCentre k : Fin 4 → ℝ) b = (1 - facetLevel k.2) / 3 from if_neg hb]
  rcases k with ⟨a, _ | _⟩ <;> norm_num [facetLevel]

/-- A facet is a section of the truncated tetrahedron. -/
theorem facet_eq_truncatedSection (k : Fin 4 × Bool) :
    facet k = truncatedSection {k.1} (facetCentre k) := by
  have hl : facetLevel k.2 ≤ 2 / 3 := by rcases k with ⟨a, _ | _⟩ <;> norm_num [facetLevel]
  ext x
  simp only [facet, truncatedSection, Finset.mem_singleton, forall_eq, facetCentre_self]
  refine and_congr_right fun h => ⟨fun h' b _ => h' b, fun h' b => ?_⟩
  by_cases hb : b = k.1
  · rw [hb]
    exact h.trans_le hl
  · exact h' b hb

/-- A point of the truncated tetrahedron lies on a facet for the index `b` if its coordinate there
is zero or maximal. -/
theorem exists_facet_iff {x : stdSimplex ℝ (Fin 4)} (hx : ∀ b, (x : Fin 4 → ℝ) b ≤ 2 / 3)
    (b : Fin 4) : (∃ v, x ∈ facet (b, v)) ↔ (x : Fin 4 → ℝ) b = 0 ∨ (x : Fin 4 → ℝ) b = 2 / 3 := by
  rw [Bool.exists_bool]
  exact or_congr ((and_iff_left hx).trans (by simp [facetLevel]))
    ((and_iff_left hx).trans (by simp [facetLevel]))

/-- An isotopy of a facet of the truncated tetrahedron from the identity to the map `h`, through
maps that keep the facets and are given by straight lines on the edges. -/
structure IsFacetIsotopy (k : Fin 4 × Bool) (h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4))
    (Φ : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => Φ p.1 p.2)
    (univ ×ˢ facet k)
  /-- It consists of bijections. -/
  bijOn : ∀ s, BijOn (Φ s) (facet k) (facet k)
  /-- They keep the facets. -/
  mem_iff : ∀ s, ∀ x ∈ facet k, ∀ m, Φ s x ∈ facet m ↔ x ∈ facet m
  /-- On the edges they are given by straight lines. -/
  eq_glide : ∀ s, ∀ x ∈ facet k, ∀ m ≠ k, x ∈ facet m → Φ s x = glide h s x
  /-- It starts at the identity. -/
  zero : ∀ x ∈ facet k, Φ 0 x = x
  /-- It ends at the given map. -/
  one : ∀ x ∈ facet k, Φ 1 x = h x

/-- At the start all points are in their places. -/
theorem glide_zero (h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) (x : stdSimplex ℝ (Fin 4)) :
    glide h 0 x = x :=
  Subtype.ext (AffineMap.lineMap_apply_zero _ _)

/-- At the end all points are at their images. -/
theorem glide_one (h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) (x : stdSimplex ℝ (Fin 4)) :
    glide h 1 x = h x :=
  Subtype.ext (AffineMap.lineMap_apply_one _ _)

/-- The way is continuous where the map is. -/
theorem continuousOn_glide {h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    {A : Set (stdSimplex ℝ (Fin 4))} (hc : ContinuousOn h A) :
    ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => glide h p.1 p.2) (univ ×ˢ A) := by
  rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
  have hh : ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => (h p.2).1) (univ ×ˢ A) :=
    continuous_subtype_val.comp_continuousOn (hc.comp continuous_snd.continuousOn fun p hp => hp.2)
  have hs : Continuous fun p : unitInterval × stdSimplex ℝ (Fin 4) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine ((((continuous_const (y := (1 : ℝ))).sub hs).smul (continuous_subtype_val.comp
    continuous_snd)).continuousOn.add (hs.continuousOn.smul hh)).congr fun p _ => ?_
  exact AffineMap.lineMap_apply_module _ _ _

/-- **A map that keeps the facets is isotopic to the identity on every facet.** -/
theorem exists_isFacetIsotopy {k : Fin 4 × Bool} {h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hc : ContinuousOn h (facet k)) (hh : BijOn h (facet k) (facet k))
    (hm : ∀ x ∈ facet k, ∀ m, h x ∈ facet m ↔ x ∈ facet m) : ∃ Φ, IsFacetIsotopy k h Φ := by
  let R := ⋃ l : {l // l ≠ k}, facet k ∩ facet l
  have hRk : R ⊆ facet k := iUnion_subset fun l => inter_subset_left
  have hR : R = {x ∈ truncatedSection {k.1} (facetCentre k) |
      ∃ b ∉ ({k.1} : Finset (Fin 4)), (x : Fin 4 → ℝ) b = 0 ∨ (x : Fin 4 → ℝ) b = 2 / 3} := by
    rw [← facet_eq_truncatedSection]
    ext x
    simp only [R, mem_iUnion, mem_inter_iff, exists_and_left, mem_sep_iff, Finset.mem_singleton]
    refine and_congr_right fun hx => ⟨fun ⟨⟨l, hl⟩, hxl⟩ => ⟨l.1, fun e => hl ?_, ?_⟩,
      fun ⟨b, hb, h⟩ => ?_⟩
    · have h1 : facetLevel l.2 = facetLevel k.2 := by
        rw [← hxl.1, ← hx.1, e]
      refine Prod.ext e ?_
      rcases l with ⟨a, _ | _⟩ <;> rcases k with ⟨b, _ | _⟩ <;>
        first | rfl | norm_num [facetLevel] at h1
    · exact (exists_facet_iff hx.2 l.1).1 ⟨l.2, hxl⟩
    · obtain ⟨v, hv⟩ := (exists_facet_iff hx.2 b).2 h
      exact ⟨⟨(b, v), fun e => hb (by rw [← e])⟩, hv⟩
  have hedge := fun (l : {l // l ≠ k}) (s : unitInterval) => bijOn_glide_edge l.2.symm
    (hc.mono inter_subset_left) (hh.injOn.mono inter_subset_left) (fun x hx => hm x hx.1) s
  have hglide (s : unitInterval) : BijOn (glide h s) R R :=
    bijOn_iUnion_of_keeps (fun l => (hedge l s).1)
      fun l x hx l' hx' => ⟨hx.1, ((hedge l s).2 x hx l').1 hx'.2⟩
  rw [facet_eq_truncatedSection] at hc hh
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := exists_section_isotopy {k.1} (p := facetCentre k)
    (fun b hb => facetCentre_mem (by simpa using hb)) hc hh hR
    (continuousOn_glide (hc.mono (by rw [← facet_eq_truncatedSection]; exact hRk)))
    hglide (fun x _ => glide_zero h x) fun x _ => glide_one h x
  rw [← facet_eq_truncatedSection] at h1 h2 h3 h4
  have hoff : ∀ s, ∀ x ∈ facet k, ∀ m ≠ k, x ∈ facet m → Φ s x = glide h s x :=
    fun s x hx m hmk hxm => h5 s x (mem_iUnion.2 ⟨⟨m, hmk⟩, hx, hxm⟩)
  refine ⟨Φ, h1, h2, fun s x hx m => ?_, hoff, h3, h4⟩
  by_cases hmk : m = k
  · rw [hmk]
    exact iff_of_true ((h2 s).mapsTo hx) hx
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · obtain ⟨y, hy, hyx⟩ := (hglide s).surjOn
      (mem_iUnion.2 ⟨⟨m, hmk⟩, (h2 s).mapsTo hx, h'⟩ : Φ s x ∈ R)
    have hxy : x = y := (h2 s).injOn hx (hRk hy) (hyx.symm.trans (h5 s y hy).symm)
    obtain ⟨l, hl⟩ := mem_iUnion.1 hy
    rw [← hxy] at hl hyx
    exact ((hedge l s).2 x hl m).1 (hyx ▸ h')
  · rw [hoff s x hx m hmk h']
    exact ((hedge ⟨m, hmk⟩ s).2 x ⟨hx, h'⟩ m).2 h'

/-- The tetrahedron truncated at all its vertices. -/
def truncatedSimplex : Set (stdSimplex ℝ (Fin 4)) := {x | ∀ b, (x : Fin 4 → ℝ) b ≤ 2 / 3}

/-- The facets are closed. -/
theorem isClosed_facet (k : Fin 4 × Bool) : IsClosed (facet k) := by
  have hc : ∀ b : Fin 4, Continuous fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) b :=
    fun b => (continuous_apply b).comp continuous_subtype_val
  refine (isClosed_eq (hc k.1) continuous_const).inter ?_
  show IsClosed {x : stdSimplex ℝ (Fin 4) | ∀ b, (x : Fin 4 → ℝ) b ≤ 2 / 3}
  simp only [ofPred_forall]
  exact isClosed_iInter fun b => isClosed_le (hc b) continuous_const

/-- **Isotopies of the facets glue and extend over the truncated tetrahedron.** -/
theorem exists_truncatedSimplex_isotopy {h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hc : ContinuousOn h truncatedSimplex) (hh : BijOn h truncatedSimplex truncatedSimplex)
    {Φ : Fin 4 × Bool → unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hΦ : ∀ k, IsFacetIsotopy k h (Φ k)) :
    ∃ K : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4),
      ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => K p.1 p.2)
        (univ ×ˢ truncatedSimplex) ∧
      (∀ s, BijOn (K s) truncatedSimplex truncatedSimplex) ∧
      (∀ s, ∀ x ∈ truncatedSimplex, ∀ m, K s x ∈ facet m ↔ x ∈ facet m) ∧
      (∀ x ∈ truncatedSimplex, K 0 x = x) ∧ (∀ x ∈ truncatedSimplex, K 1 x = h x) ∧
      ∀ s k, ∀ x ∈ facet k, K s x = Φ k s x := by
  classical
  let c : stdSimplex ℝ (Fin 4) := ⟨fun _ => 1 / 4, fun _ => by norm_num, by simp⟩
  have hP : truncatedSimplex = truncatedSection ∅ c := by
    ext x
    simp [truncatedSimplex, truncatedSection]
  let B : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun s x =>
    if hx : ∃ k, x ∈ facet k then Φ hx.choose s x else x
  have hB : ∀ s k, ∀ x ∈ facet k, B s x = Φ k s x := fun s k x hx => by
    have hex : ∃ k, x ∈ facet k := ⟨k, hx⟩
    simp only [B, dif_pos hex]
    by_cases hk : hex.choose = k
    · rw [hk]
    · rw [(hΦ _).eq_glide s x hex.choose_spec k (Ne.symm hk) hx,
        (hΦ k).eq_glide s x hx _ hk hex.choose_spec]
  let R := ⋃ k, facet k
  have hR : R = {x ∈ truncatedSection ∅ c |
      ∃ b ∉ (∅ : Finset (Fin 4)), (x : Fin 4 → ℝ) b = 0 ∨ (x : Fin 4 → ℝ) b = 2 / 3} := by
    rw [← hP]
    ext x
    simp only [R, mem_iUnion, Prod.exists, mem_sep_iff, Finset.notMem_empty, not_false_eq_true,
      true_and]
    refine ⟨fun ⟨b, v, hx⟩ => ⟨hx.2, b, (exists_facet_iff hx.2 b).1 ⟨v, hx⟩⟩, fun ⟨hx, b, h⟩ =>
      ⟨b, (exists_facet_iff hx b).2 h⟩⟩
  have hRP : R ⊆ truncatedSimplex := iUnion_subset fun k x hx => hx.2
  have hBb : ∀ s, BijOn (B s) R R := fun s => bijOn_iUnion_of_keeps
    (fun k => ((hΦ k).bijOn s).congr fun x hx => (hB s k x hx).symm)
    fun k x hx l hl => ((hΦ k).mem_iff s x hx l).1 (hB s k x hx ▸ hl)
  have hBc : ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => B p.1 p.2)
      (univ ×ˢ R) := by
    rw [prod_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun k => isClosed_univ.prod (isClosed_facet k))
      fun k => (hΦ k).continuousOn.congr fun p hp => hB p.1 k p.2 hp.2
  have hB0 : ∀ x ∈ R, B 0 x = x := fun x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    rw [hB 0 k x hk, (hΦ k).zero x hk]
  have hB1 : ∀ x ∈ R, B 1 x = h x := fun x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    rw [hB 1 k x hk, (hΦ k).one x hk]
  rw [hP] at hc hh
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := exists_section_isotopy ∅ (p := c)
    (fun b _ => by show (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 2 / 3; norm_num) hc hh hR hBc hBb hB0 hB1
  rw [← hP] at h1 h2 h3 h4
  have hK : ∀ s k, ∀ x ∈ facet k, K s x = Φ k s x := fun s k x hx => by
    rw [h5 s x (mem_iUnion.2 ⟨k, hx⟩), hB s k x hx]
  refine ⟨K, h1, h2, fun s x hx m => ⟨fun h' => ?_, fun h' => ?_⟩, h3, h4, hK⟩
  · obtain ⟨y, hy, hyx⟩ := ((hΦ m).bijOn s).surjOn h'
    rwa [(h2 s).injOn hx (hRP (mem_iUnion.2 ⟨m, hy⟩)) (hyx.symm.trans (hK s m y hy).symm)]
  · rw [hK s m x h']
    exact ((hΦ m).bijOn s).mapsTo h'

/-- A relabelling of the vertices carries facets to facets. -/
theorem permPoint_mem_facet_iff (σ : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4))
    (k : Fin 4 × Bool) : permPoint σ x ∈ facet (σ k.1, k.2) ↔ x ∈ facet k := by
  refine and_congr (iff_of_eq (congrArg (· = facetLevel k.2) (permPoint_apply σ x k.1))) ?_
  exact ⟨fun h b => (permPoint_apply σ x b).symm.trans_le (h (σ b)), fun h b => h (σ.symm b)⟩

/-- The ways of two maps that a permutation of the vertices carries to each other. -/
theorem glide_permPoint {h h' : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (σ : Equiv.Perm (Fin 4)) {x : stdSimplex ℝ (Fin 4)}
    (he : h' (permPoint σ x) = permPoint σ (h x)) (s : unitInterval) :
    glide h' s (permPoint σ x) = permPoint σ (glide h s x) := by
  refine DFunLike.ext _ _ fun i => ?_
  obtain ⟨j, rfl⟩ := σ.surjective i
  rw [permPoint_apply, glide_apply, glide_apply, he, permPoint_apply, permPoint_apply]

/-- An isotopy of a facet is carried to one of the relabelled facet. -/
theorem IsFacetIsotopy.transport {k : Fin 4 × Bool}
    {h h' : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    {Φ : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} (hΦ : IsFacetIsotopy k h Φ)
    (σ : Equiv.Perm (Fin 4)) (he : ∀ x ∈ facet k, h' (permPoint σ x) = permPoint σ (h x)) :
    IsFacetIsotopy (σ k.1, k.2) h' (transportFamily σ Φ) := by
  have hmem : ∀ y, (permPoint σ).symm y ∈ facet k ↔ y ∈ facet (σ k.1, k.2) := fun y => by
    rw [← permPoint_mem_facet_iff σ, Homeomorph.apply_symm_apply]
  have htr : ∀ s x, transportFamily σ Φ s (permPoint σ x) = permPoint σ (Φ s x) := fun s x => by
    rw [transportFamily, Homeomorph.symm_apply_apply]
  have hex : ∀ {y}, y ∈ facet (σ k.1, k.2) → ∃ x ∈ facet k, permPoint σ x = y := fun {y} hy =>
    ⟨_, (hmem y).2 hy, (permPoint σ).apply_symm_apply y⟩
  refine ⟨?_, fun s => ⟨fun y hy => ?_, fun y hy z hz hyz => ?_, fun y hy => ?_⟩,
    fun s y hy m => ?_, fun s y hy m hm hym => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact (permPoint σ).continuous.comp_continuousOn (hΦ.continuousOn.comp
      (continuous_fst.prodMk ((permPoint σ).symm.continuous.comp continuous_snd)).continuousOn
      fun p hp => ⟨mem_univ _, (hmem _).2 hp.2⟩)
  · obtain ⟨x, hx, rfl⟩ := hex hy
    rw [htr, permPoint_mem_facet_iff]
    exact (hΦ.bijOn s).mapsTo hx
  · obtain ⟨x, hx, rfl⟩ := hex hy
    obtain ⟨w, hw, rfl⟩ := hex hz
    rw [htr, htr] at hyz
    rw [(hΦ.bijOn s).injOn hx hw ((permPoint σ).injective hyz)]
  · obtain ⟨x, hx, rfl⟩ := hex hy
    obtain ⟨w, hw, rfl⟩ := (hΦ.bijOn s).surjOn hx
    exact ⟨permPoint σ w, (permPoint_mem_facet_iff σ w k).2 hw, htr s w⟩
  · obtain ⟨x, hx, rfl⟩ := hex hy
    obtain ⟨b, v⟩ := m
    obtain ⟨b, rfl⟩ := σ.surjective b
    rw [htr]
    exact (permPoint_mem_facet_iff σ _ (b, v)).trans
      ((hΦ.mem_iff s x hx (b, v)).trans (permPoint_mem_facet_iff σ x (b, v)).symm)
  · obtain ⟨x, hx, rfl⟩ := hex hy
    obtain ⟨b, v⟩ := m
    obtain ⟨b, rfl⟩ := σ.surjective b
    rw [htr, hΦ.eq_glide s x hx (b, v) (fun e => hm (by rw [← e]))
      ((permPoint_mem_facet_iff σ x (b, v)).1 hym), glide_permPoint σ (he x hx)]
  · obtain ⟨x, hx, rfl⟩ := hex hy
    rw [htr, hΦ.zero x hx]
  · obtain ⟨x, hx, rfl⟩ := hex hy
    rw [htr, hΦ.one x hx, he x hx]

/-- A face-preserving homeomorphism that keeps the truncation triangles keeps the corners. -/
theorem lt_two_thirds_of_keeps {h : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}
    (hf : IsFacePreserving h)
    (hcut : ∀ x a, (h x : Fin 4 → ℝ) a = 2 / 3 ↔ (x : Fin 4 → ℝ) a = 2 / 3)
    {x : stdSimplex ℝ (Fin 4)} {a : Fin 4} (hx : (x : Fin 4 → ℝ) a < 2 / 3) :
    (h x : Fin 4 → ℝ) a < 2 / 3 := by
  by_contra! hle
  let y := facetCentre (a, false)
  have hy : (y : Fin 4 → ℝ) a = 0 := (facetCentre_self (a, false)).trans (by simp [facetLevel])
  have hc : Continuous fun s : unitInterval => (h (glide (fun _ => y) s x) : Fin 4 → ℝ) a := by
    refine (continuous_apply a).comp (continuous_subtype_val.comp (h.continuous.comp ?_))
    have := continuousOn_glide (h := fun _ => y) (A := univ) continuousOn_const
    rw [univ_prod_univ, continuousOn_univ] at this
    exact this.comp (continuous_id.prodMk continuous_const)
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 2 / 3)
    ⟨1, by rw [glide_one, (hf y a).2 hy]; norm_num⟩ ⟨0, by rwa [glide_zero]⟩
  have h1 := (hcut _ a).1 hs
  rw [glide_apply, hy, mul_zero, add_zero] at h1
  have h2 := s.2.1
  have h3 := s.2.2
  have h4 := x.2.1 a
  have h5 : (x : Fin 4 → ℝ) a = x.1 a := rfl
  nlinarith

/-- A face-preserving homeomorphism that keeps the truncation triangles keeps the truncated
tetrahedron and its facets. -/
theorem keeps_truncatedSimplex {h : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}
    (hf : IsFacePreserving h)
    (hcut : ∀ x a, (h x : Fin 4 → ℝ) a = 2 / 3 ↔ (x : Fin 4 → ℝ) a = 2 / 3) :
    (∀ x, h x ∈ truncatedSimplex ↔ x ∈ truncatedSimplex) ∧
      ∀ x m, h x ∈ facet m ↔ x ∈ facet m := by
  have hle : ∀ x a, (h x : Fin 4 → ℝ) a ≤ 2 / 3 ↔ (x : Fin 4 → ℝ) a ≤ 2 / 3 := fun x a => by
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rcases h1.eq_or_lt with h1 | h1
      · exact ((hcut x a).1 h1).le
      · have := lt_two_thirds_of_keeps (h := h.symm)
          (fun y b => by rw [← hf, Homeomorph.apply_symm_apply])
          (fun y b => by rw [← hcut, Homeomorph.apply_symm_apply]) h1
        rw [Homeomorph.symm_apply_apply] at this
        exact this.le
    · rcases h1.eq_or_lt with h1 | h1
      · exact ((hcut x a).2 h1).le
      · exact (lt_two_thirds_of_keeps hf hcut h1).le
  refine ⟨fun x => forall_congr' fun a => hle x a, fun x ⟨a, v⟩ =>
    and_congr ?_ (forall_congr' fun b => hle x b)⟩
  cases v
  · exact (by simpa [facetLevel] using hf x a)
  · exact (by simpa [facetLevel] using hcut x a)

end ComparisonTheorems.NormalEfficiency
