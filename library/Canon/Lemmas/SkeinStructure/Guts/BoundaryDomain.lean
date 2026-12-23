/-
Invariance of domain for injective maps that keep boundary points.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.HalfSpaceChart

/-!
# Invariance of domain with boundary

A continuous injective map between manifolds of one dimension that sends exactly the boundary
points to boundary points is open: in half-space charts it extends by reflection to an injective
map of an open set of `ℝⁿ`.

## Main results

* `SkeinStructure.Guts.isOpenEmbedding_of_mem_boundary_iff`.
* `SkeinStructure.Guts.isOpenEmbedding_discProduct`: the case of a disc times the line.
-/

open Set Topology Metric TopManifold

noncomputable section

namespace SkeinStructure.Guts

variable {n : ℕ} [NeZero n]

/-- An injective map of open sets of the half-space that keeps the bounding hyperplane and sends
nothing else into it has open image. -/
theorem isOpen_image_halfSpace {O : Set (EuclideanHalfSpace n)} (hO : IsOpen O)
    {g : EuclideanHalfSpace n → EuclideanHalfSpace n} (hg : ContinuousOn g O) (hinj : InjOn g O)
    (h0 : ∀ z ∈ O, (g z).1 0 = 0 ↔ z.1 0 = 0) : IsOpen (g '' O) := by
  let fold : EuclideanSpace ℝ (Fin n) → EuclideanHalfSpace n := fun w =>
    ⟨setZeroth w |w 0|, by rw [setZeroth_apply_zero]; exact abs_nonneg _⟩
  have hfold : Continuous fold := Continuous.subtype_mk
    (continuous_setZeroth.comp (continuous_id.prodMk (by fun_prop))) _
  let flip : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w => setZeroth w (-(w 0))
  have hflip : Continuous flip :=
    continuous_setZeroth.comp (continuous_id.prodMk (by fun_prop))
  have hflip2 : ∀ w, flip (flip w) = w := fun w => by
    simp only [flip, setZeroth_apply_zero, setZeroth_setZeroth, neg_neg, setZeroth_self]
  have hfold_pos : ∀ w : EuclideanSpace ℝ (Fin n), 0 ≤ w 0 → (fold w).1 = w := fun w hw => by
    show setZeroth w |w 0| = w
    rw [abs_of_nonneg hw, setZeroth_self]
  have hfold_neg : ∀ w : EuclideanSpace ℝ (Fin n), w 0 ≤ 0 → (fold w).1 = flip w := fun w hw => by
    show setZeroth w |w 0| = flip w
    rw [abs_of_nonpos hw]
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w =>
    if 0 ≤ w 0 then (g (fold w)).1 else flip (g (fold w)).1
  set U : Set (EuclideanSpace ℝ (Fin n)) := fold ⁻¹' O
  have hU : IsOpen U := hO.preimage hfold
  have hgc : ContinuousOn (fun w => (g (fold w)).1) U :=
    continuous_subtype_val.comp_continuousOn (hg.comp hfold.continuousOn (mapsTo_preimage _ _))
  have hcoord : ∀ w ∈ U, ((g (fold w)).1 0 = 0 ↔ w 0 = 0) := fun w hw => by
    refine (h0 _ hw).trans ?_
    show setZeroth w |w 0| 0 = 0 ↔ _
    rw [setZeroth_apply_zero, abs_eq_zero]
  have hGc : ContinuousOn G U := by
    refine ContinuousOn.if ?_ (hgc.mono inter_subset_left)
      ((hflip.comp_continuousOn hgc).mono inter_subset_left)
    rintro w ⟨hw, hfr⟩
    have hw0 : w 0 = 0 := (frontier_le_subset_eq continuous_const (by fun_prop) hfr).symm
    show _ = flip (g (fold w)).1
    simp only [flip, (hcoord w hw).2 hw0, neg_zero]
    conv_lhs => rw [← setZeroth_self (g (fold w)).1, (hcoord w hw).2 hw0]
  have hGsign : ∀ w ∈ U, (0 ≤ w 0 → 0 ≤ G w 0) ∧ (w 0 < 0 → G w 0 < 0) := fun w hw => by
    refine ⟨fun h => by simp only [G, if_pos h]; exact (g (fold w)).2, fun h => ?_⟩
    simp only [G, if_neg h.not_ge, flip, setZeroth_apply_zero, neg_lt_zero]
    exact lt_of_le_of_ne (g (fold w)).2 fun e => h.ne ((hcoord w hw).1 e.symm)
  have hGi : InjOn G U := by
    intro a ha b hb hab
    by_cases ha0 : 0 ≤ a 0 <;> by_cases hb0 : 0 ≤ b 0
    · simp only [G, if_pos ha0, if_pos hb0] at hab
      have := congrArg Subtype.val (hinj ha hb (Subtype.ext hab))
      rwa [hfold_pos a ha0, hfold_pos b hb0] at this
    · have h1 := (hGsign a ha).1 ha0
      rw [hab] at h1
      exact absurd h1 ((hGsign b hb).2 (not_le.1 hb0)).not_ge
    · have h1 := (hGsign b hb).1 hb0
      rw [← hab] at h1
      exact absurd h1 ((hGsign a ha).2 (not_le.1 ha0)).not_ge
    · simp only [G, if_neg ha0, if_neg hb0] at hab
      have hab' := congrArg flip hab
      rw [hflip2, hflip2] at hab'
      have := congrArg Subtype.val (hinj ha hb (Subtype.ext hab'))
      rw [hfold_neg a (not_le.1 ha0).le, hfold_neg b (not_le.1 hb0).le] at this
      simpa only [hflip2] using congrArg flip this
  have himage : g '' O = Subtype.val ⁻¹' (G '' U) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hfx : fold x.1 = x := Subtype.ext (hfold_pos _ x.2)
      refine ⟨x.1, by rwa [mem_preimage, hfx], ?_⟩
      simp only [G, if_pos x.2, hfx]
    · rintro ⟨w, hw, hwz⟩
      by_cases hw0 : 0 ≤ w 0
      · simp only [G, if_pos hw0] at hwz
        exact ⟨fold w, hw, Subtype.ext hwz⟩
      · have h1 : G w 0 < 0 := (hGsign w hw).2 (not_le.1 hw0)
        rw [hwz] at h1
        exact absurd z.2 h1.not_ge
  rw [himage]
  exact (Brouwer.isOpen_image_of_injOn hU hGc hGi).preimage continuous_subtype_val

/-- A continuous injective map of manifolds of one dimension that sends exactly the boundary
points to boundary points is an open embedding. -/
theorem isOpenEmbedding_of_mem_boundary_iff {K N : Type*} [TopologicalSpace K] [TopologicalSpace N]
    (hK : IsTopologicalManifold n K) (hN : IsTopologicalManifold n N) {f : K → N}
    (hf : Continuous f) (hinj : Function.Injective f)
    (hbd : ∀ x, f x ∈ boundary n N ↔ x ∈ boundary n K) : IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf hinj fun W hW => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hΦ⟩ := hK.exists_halfSpace_chart x
  obtain ⟨Ψ, hΨ⟩ := hN.exists_halfSpace_chart (f x)
  set V : Set K := W ∩ Φ.source ∩ f ⁻¹' Ψ.source
  have hV : IsOpen V := (hW.inter Φ.open_source).inter (Ψ.open_source.preimage hf)
  have hVsub : V ⊆ Φ.source := fun v hv => hv.1.2
  have hback : ∀ z ∈ Φ '' V, Φ.symm z ∈ V ∧ Φ.source (Φ.symm z) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [Φ.left_inv (hVsub hv)]
    exact ⟨hv, hVsub hv⟩
  let g : EuclideanHalfSpace n → EuclideanHalfSpace n := fun z => Ψ (f (Φ.symm z))
  have htgt : Φ '' V ⊆ Φ.target := by
    rintro _ ⟨v, hv, rfl⟩
    exact Φ.map_source (hVsub hv)
  have hgc : ContinuousOn g (Φ '' V) :=
    Ψ.continuousOn.comp (hf.comp_continuousOn (Φ.continuousOn_symm.mono htgt))
      fun z hz => (hback z hz).1.2
  have hgi : InjOn g (Φ '' V) := fun a ha b hb h => by
    have := hinj (Ψ.injOn (hback a ha).1.2 (hback b hb).1.2 h)
    rw [← Φ.right_inv (htgt ha), this, Φ.right_inv (htgt hb)]
  have hg0 : ∀ z ∈ Φ '' V, (g z).1 0 = 0 ↔ z.1 0 = 0 := fun z hz => by
    rw [← mem_boundary_iff_of_mem_source Ψ (hback z hz).1.2, hbd,
      mem_boundary_iff_of_mem_source Φ (hback z hz).2, Φ.right_inv (htgt hz)]
  have hopen := isOpen_image_halfSpace (Φ.isOpen_image_of_subset_source hV hVsub) hgc hgi hg0
  have hsub : g '' (Φ '' V) ⊆ Ψ.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact Ψ.map_source (hback z hz).1.2
  refine Filter.mem_of_superset
    ((Ψ.isOpen_image_symm_of_subset_target hopen hsub).mem_nhds ?_) ?_
  · exact ⟨Ψ (f x), ⟨Φ x, ⟨x, ⟨⟨hx, hΦ⟩, hΨ⟩, rfl⟩, by simp only [g, Φ.left_inv hΦ]⟩,
      Ψ.left_inv hΨ⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨Φ.symm z, (hback z hz).1.1.1, (Ψ.left_inv (hback z hz).1.2).symm⟩

/-- A continuous injective map of the product of the disc and the line that sends exactly the
points over the rim to the boundary is an open embedding. -/
theorem isOpenEmbedding_discProduct {N : Type*} [TopologicalSpace N]
    (hN : IsTopologicalManifold 3 N) {f : closedBall (0 : ℂ) 1 × ℝ → N} (hf : Continuous f)
    (hinj : Function.Injective f) (hbd : ∀ p, f p ∈ boundary 3 N ↔ ‖(p.1 : ℂ)‖ = 1) :
    IsOpenEmbedding f := by
  refine isOpenEmbedding_of_mem_boundary_iff
    (isTopologicalManifold_complexClosedBall.prod_one isTopologicalManifold_real) hN hf hinj
    fun p => (hbd p).trans ?_
  rw [mem_boundary_prod_iff (k := 2) (m := 1)
    (isTopologicalManifold_complexClosedBall.exists_halfSpace_chart p.1)
    ⟨(((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).symm).toOpenPartialHomeomorph, trivial⟩,
    boundary_complexClosedBall]
  rfl

end SkeinStructure.Guts

end
