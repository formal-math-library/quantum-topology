/-
Annuli which meet the boundary in one of their boundary circles have acyclic complement.
-/
import Canon.Lemmas.SingularHomology.BoundaryArc
import Canon.Lemmas.TopManifold.FlatModels

/-!
# Annuli anchored at the boundary have acyclic complement

Let `X` be an acyclic Hausdorff space with a set `Bd` of *boundary points*, such that the
complement of every arc which starts on `Bd` and does not meet it again is acyclic
(`SingularHomology.isAcyclic_compl_range_of_mem_boundary` gives this for a manifold with
boundary).  This file proves that the complement of an embedded annulus which meets `Bd` in
exactly one of its two boundary circles is acyclic, and applies it to a disc with a hole.

## Main results

* `SingularHomology.isAcyclic_compl_range_cylinder`: for an injective continuous map `F` from
  `Circle × [0, 1]` with `F (ζ, s) ∈ Bd ↔ s = 0`, the complement of the image of `F` is acyclic.
  The annulus is cut into two halves along two of its arcs `s ↦ F (ζ, s)`; each half is a family
  of such arcs, so that the slab lemma applies to it.
* `SingularHomology.isAcyclic_compl_image_annulus`: for an injective continuous map
  `h` from the closed unit disc of the plane which carries exactly the unit circle into `Bd`, the
  complement of the image of the disc with a small open round disc removed is acyclic.
-/

universe w v t

open CategoryTheory Set Metric
open scoped unitInterval Topology

namespace SingularHomology

section Cylinder

variable {X : Type w} [TopologicalSpace X] [T2Space X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max w t} R) [Nontrivial M]

/-- **Annuli anchored at the boundary have acyclic complement.**  Let `X` be an acyclic Hausdorff
space with a set `Bd` of boundary points such that every injective path which starts on `Bd` and
does not meet it again has acyclic complement.  Let `F` be an injective continuous map from the
annulus `Circle × [0, 1]` to `X` which carries exactly the circle `Circle × {0}` into `Bd`.  Then
the complement of the image of `F` is acyclic, for coefficients in a non-zero module. -/
theorem isAcyclic_compl_range_cylinder (hX : IsAcyclic M (univ : Set X)) {Bd : Set X}
    (harc : ∀ g : C(I, X), Function.Injective g → g 0 ∈ Bd → (∀ t : I, t ≠ 0 → g t ∉ Bd) →
      IsAcyclic M (range g)ᶜ)
    (F : C(Circle × I, X)) (hF : Function.Injective F) (hBd : ∀ ζ s, F (ζ, s) ∈ Bd ↔ s = 0) :
    IsAcyclic M (range F)ᶜ := by
  have hne : (1 : Circle) ≠ -1 := by
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  -- the arc over a point of the circle
  let g : Circle → C(I, X) := fun ζ => F.comp ⟨fun s => (ζ, s), by fun_prop⟩
  have hg : ∀ ζ, IsAcyclic M (range (g ζ))ᶜ := fun ζ =>
    harc (g ζ) (hF.comp fun s s' h => (Prod.mk.inj h).2) ((hBd ζ 0).2 rfl)
      fun t ht h => ht ((hBd ζ t).1 h)
  have hgc : ∀ ζ, IsClosed (range (g ζ)) := fun ζ => (isCompact_range (g ζ).continuous).isClosed
  -- the part of the annulus over an arc of the circle
  have hslab : ∀ {a b : Circle} (p : Path a b), Function.Injective p →
      IsAcyclic M (F '' (range p ×ˢ (univ : Set I)))ᶜ := by
    intro a b p hp
    let H : C(I × I, X) := F.comp ⟨fun x => (p x.2, x.1), by fun_prop⟩
    have hH : Function.Injective H := hF.comp fun x y h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h2 (hp h1)
    have hr : range H = F '' (range p ×ˢ (univ : Set I)) := by
      ext x
      constructor
      · rintro ⟨⟨s, t⟩, rfl⟩
        exact ⟨(p t, s), ⟨⟨t, rfl⟩, mem_univ _⟩, rfl⟩
      · rintro ⟨⟨ζ, s⟩, ⟨⟨t, rfl⟩, -⟩, rfl⟩
        exact ⟨(s, t), rfl⟩
    have h := isAcyclic_slabCompl_univ M H hH fun t => by
      have hs : slabCompl H {t} = (range (g (p t)))ᶜ := by
        rw [slabCompl]
        congr 1
        ext x
        constructor
        · rintro ⟨⟨s, t'⟩, ht', rfl⟩
          rw [show t' = t from ht']
          exact ⟨s, rfl⟩
        · rintro ⟨s, rfl⟩
          exact ⟨(s, t), rfl, rfl⟩
      rw [hs]
      exact hg _
    rwa [slabCompl_univ, hr] at h
  have hclosed : ∀ {a b : Circle} (p : Path a b),
      IsClosed (F '' (range p ×ˢ (univ : Set I))) := fun p =>
    (((isCompact_range p.continuous).prod isCompact_univ).image F.continuous).isClosed
  -- the two halves of the annulus, their union and their intersection
  have hunion : F '' (range (Circle.path 1 (-1)) ×ˢ (univ : Set I)) ∪
      F '' (range (Circle.path (-1) 1) ×ˢ (univ : Set I)) = range F := by
    rw [← image_union, ← union_prod, Circle.range_path_union_range_path hne, univ_prod_univ,
      image_univ]
  have hinter : F '' (range (Circle.path 1 (-1)) ×ˢ (univ : Set I)) ∩
      F '' (range (Circle.path (-1) 1) ×ˢ (univ : Set I)) = range (g 1) ∪ range (g (-1)) := by
    rw [← image_inter hF, prod_inter_prod, Circle.range_path_inter_range_path hne, inter_self]
    ext x
    constructor
    · rintro ⟨⟨ζ, s⟩, ⟨hζ, -⟩, rfl⟩
      rcases hζ with rfl | hζ
      · exact Or.inl ⟨s, rfl⟩
      · rw [mem_singleton_iff] at hζ
        subst hζ
        exact Or.inr ⟨s, rfl⟩
    · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨(1, s), ⟨Or.inl rfl, mem_univ _⟩, rfl⟩
      · exact ⟨(-1, s), ⟨Or.inr rfl, mem_univ _⟩, rfl⟩
  -- the two arcs along which the halves meet are disjoint
  have hends : IsAcyclic M ((range (g 1))ᶜ ∩ (range (g (-1)))ᶜ) := by
    refine isAcyclic_inter M (hgc 1).isOpen_compl (hgc (-1)).isOpen_compl (hg 1) (hg (-1)) ?_
    have h : (range (g 1))ᶜ ∪ (range (g (-1)))ᶜ = univ := by
      rw [← compl_inter, compl_univ_iff, ← disjoint_iff_inter_eq_empty, disjoint_left]
      rintro x ⟨s, rfl⟩ ⟨s', hs'⟩
      exact hne (Prod.mk.inj (hF hs')).1.symm
    rw [h]
    exact hX
  have h := isAcyclic_inter M (hclosed (Circle.path 1 (-1))).isOpen_compl
    (hclosed (Circle.path (-1) 1)).isOpen_compl
    (hslab _ (Circle.path_injective_of_ne hne)) (hslab _ (Circle.path_injective_of_ne hne.symm))
    (by rw [← compl_inter, hinter, compl_union]; exact hends)
  rwa [← compl_union, hunion] at h

end Cylinder

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point at parameter `s` of the segment from the unit vector `v`, at `s = 0`, to the point
`q + ε • v`, at `s = 1`.  For `‖q‖ + ε < 1` these segments sweep out the closed unit ball with the
open ball of radius `ε` about `q` removed, and they are pairwise disjoint. -/
def anchoredSegment (q : E) (ε : ℝ) (v : E) (s : ℝ) : E :=
  s • q + (s * ε + (1 - s)) • v

variable {q v v' : E} {ε s s' : ℝ}

/-- The distance from the base point of the segment from a unit vector to its point at parameter
`s` is positive. -/
theorem anchoredSegment_coeff_pos (hε : 0 < ε) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < s * ε + (1 - s) := by
  rcases hs1.lt_or_eq with h | rfl
  · have := mul_nonneg hs0 hε.le
    linarith
  · simpa using hε

/-- The segment from a unit vector stays in the closed unit ball. -/
theorem norm_anchoredSegment_le (hε : 0 ≤ ε) (hv : ‖v‖ = 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖anchoredSegment q ε v s‖ ≤ 1 - s * (1 - ‖q‖ - ε) := by
  have hr : 0 ≤ s * ε + (1 - s) := add_nonneg (mul_nonneg hs0 hε) (sub_nonneg.2 hs1)
  calc ‖anchoredSegment q ε v s‖ ≤ ‖s • q‖ + ‖(s * ε + (1 - s)) • v‖ := norm_add_le _ _
    _ = 1 - s * (1 - ‖q‖ - ε) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg hr, hv]
      ring

/-- The segment from the unit vector `v` meets the unit sphere only at its starting point. -/
theorem norm_anchoredSegment_eq_one_iff (hε : 0 ≤ ε) (hq : ‖q‖ + ε < 1) (hv : ‖v‖ = 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ‖anchoredSegment q ε v s‖ = 1 ↔ s = 0 := by
  constructor
  · intro h
    have h1 := norm_anchoredSegment_le (q := q) hε hv hs0 hs1
    rw [h] at h1
    nlinarith
  · rintro rfl
    simp [anchoredSegment, hv]

/-- The segment from the unit vector `v` stays at distance at least `ε` from `q`. -/
theorem le_norm_anchoredSegment_sub (hε : 0 ≤ ε) (hq : ‖q‖ + ε < 1) (hv : ‖v‖ = 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ε ≤ ‖anchoredSegment q ε v s - q‖ := by
  have hr : 0 ≤ s * ε + (1 - s) := add_nonneg (mul_nonneg hs0 hε) (sub_nonneg.2 hs1)
  have h1 : anchoredSegment q ε v s - q = (s * ε + (1 - s)) • v - (1 - s) • q := by
    rw [anchoredSegment, sub_smul (1 : ℝ) s q, one_smul]
    abel
  have h2 := norm_sub_norm_le ((s * ε + (1 - s)) • v) ((1 - s) • q)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg (sub_nonneg.2 hs1), hv,
    mul_one, ← h1] at h2
  nlinarith [norm_nonneg q]

/-- Two of the segments from unit vectors meet only if they are the same segment, and then at the
same parameter. -/
theorem anchoredSegment_injective (hε : 0 < ε) (hq : ‖q‖ + ε < 1) (hv : ‖v‖ = 1)
    (hv' : ‖v'‖ = 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs0' : 0 ≤ s') (hs1' : s' ≤ 1)
    (h : anchoredSegment q ε v s = anchoredSegment q ε v' s') : v = v' ∧ s = s' := by
  have hr : 0 < s * ε + (1 - s) := anchoredSegment_coeff_pos hε hs0 hs1
  have hr' : 0 < s' * ε + (1 - s') := anchoredSegment_coeff_pos hε hs0' hs1'
  -- the parameters agree
  have h1 : (s - s') • q = (s' * ε + (1 - s')) • v' - (s * ε + (1 - s)) • v := by
    rw [anchoredSegment, anchoredSegment] at h
    rw [sub_smul, sub_eq_sub_iff_add_eq_add, h, add_comm]
  have h2 := abs_norm_sub_norm_le ((s' * ε + (1 - s')) • v') ((s * ε + (1 - s)) • v)
  rw [← h1, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg hr'.le, hv, hv', mul_one, mul_one, Real.norm_eq_abs] at h2
  have h3 : s' * ε + (1 - s') - (s * ε + (1 - s)) = (s - s') * (1 - ε) := by ring
  rw [h3, abs_mul, abs_of_pos (show 0 < 1 - ε by linarith [norm_nonneg q])] at h2
  have hss : s = s' := by
    by_contra hne
    have hpos : 0 < |s - s'| := abs_pos.2 (sub_ne_zero.2 hne)
    nlinarith
  refine ⟨?_, hss⟩
  subst hss
  rw [sub_self, zero_smul, eq_comm, sub_eq_zero] at h1
  exact (smul_right_injective E hr.ne' h1).symm

/-- Every point of the closed unit ball at distance at least `ε` from `q` lies on one of the
segments from unit vectors. -/
theorem exists_anchoredSegment_eq (hε : 0 < ε) {z : E} (hz : ‖z‖ ≤ 1) (hzq : ε ≤ ‖z - q‖) :
    ∃ v : E, ‖v‖ = 1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ anchoredSegment q ε v s = z := by
  -- the parameter, by the intermediate value theorem
  have hcont : ContinuousOn (fun s : ℝ => ‖z - s • q‖ - (s * ε + (1 - s))) (Icc 0 1) :=
    Continuous.continuousOn (by fun_prop)
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc zero_le_one hcont
    (show (0 : ℝ) ∈ Icc (‖z - (0 : ℝ) • q‖ - ((0 : ℝ) * ε + (1 - 0)))
        (‖z - (1 : ℝ) • q‖ - ((1 : ℝ) * ε + (1 - 1))) by
      rw [zero_smul, sub_zero, one_smul]
      constructor <;> linarith)
  have hs' : ‖z - s • q‖ = s * ε + (1 - s) := sub_eq_zero.1 hs
  have hr : 0 < s * ε + (1 - s) := anchoredSegment_coeff_pos hε hs0 hs1
  refine ⟨(s * ε + (1 - s))⁻¹ • (z - s • q), ?_, s, hs0, hs1, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, hs', inv_mul_cancel₀ hr.ne']
  · rw [anchoredSegment, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

end Segment

section Disc

variable {X : Type w} [TopologicalSpace X] [T2Space X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max w t} R) [Nontrivial M]

/-- **A disc with a hole, anchored at the boundary, has acyclic complement.**  Let `X` be an
acyclic Hausdorff space with a set `Bd` of boundary points such that every injective path which
starts on `Bd` and does not meet it again has acyclic complement.  Let `h` be an injective
continuous map from the closed unit disc of the plane to `X` which carries exactly the unit
circle into `Bd`, and let the closed disc of radius `ε > 0` about `q` lie in the open unit disc.
Then the complement of the image under `h` of the points at distance at least `ε` from `q` is
acyclic, for coefficients in a non-zero module. -/
theorem isAcyclic_compl_image_annulus (hX : IsAcyclic M (univ : Set X))
    {Bd : Set X}
    (harc : ∀ g : C(I, X), Function.Injective g → g 0 ∈ Bd → (∀ t : I, t ≠ 0 → g t ∉ Bd) →
      IsAcyclic M (range g)ᶜ)
    (h : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X)) (hh : Function.Injective h)
    (hbd : ∀ z, h z ∈ Bd ↔ ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (q : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) (hq : ‖q‖ + ε < 1) :
    IsAcyclic M (h '' {z | ε ≤ ‖(z : EuclideanSpace ℝ (Fin 2)) - q‖})ᶜ := by
  have hu : ∀ ζ : Circle, ‖(Circle.homeomorphEuclideanSphere ζ : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    fun ζ => mem_sphere_zero_iff_norm.1 (Circle.homeomorphEuclideanSphere ζ).2
  have hle : ∀ x : Circle × I, anchoredSegment q ε
      (Circle.homeomorphEuclideanSphere x.1 : EuclideanSpace ℝ (Fin 2)) (x.2 : ℝ) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x => by
    rw [mem_closedBall_zero_iff]
    have h1 := norm_anchoredSegment_le (q := q) hε.le (hu x.1) x.2.2.1 x.2.2.2
    nlinarith [x.2.2.1]
  -- the annulus
  let G : C(Circle × I, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun x => ⟨anchoredSegment q ε
      (Circle.homeomorphEuclideanSphere x.1 : EuclideanSpace ℝ (Fin 2)) (x.2 : ℝ), hle x⟩, by
      unfold anchoredSegment
      fun_prop⟩
  have hG : Function.Injective G := fun x y hxy => by
    obtain ⟨h1, h2⟩ := anchoredSegment_injective hε hq (hu x.1) (hu y.1) x.2.2.1 x.2.2.2
      y.2.2.1 y.2.2.2 (congrArg Subtype.val hxy)
    exact Prod.ext (Circle.homeomorphEuclideanSphere.injective (Subtype.ext h1)) (Subtype.ext h2)
  have h1 := isAcyclic_compl_range_cylinder M hX harc (h.comp G) (hh.comp hG) fun ζ s => by
    rw [ContinuousMap.comp_apply, hbd]
    refine (norm_anchoredSegment_eq_one_iff hε.le hq (hu ζ) s.2.1 s.2.2).trans ?_
    exact ⟨fun hs => Subtype.ext hs, fun hs => congrArg Subtype.val hs⟩
  have hr : range (h.comp G) = h '' {z | ε ≤ ‖(z : EuclideanSpace ℝ (Fin 2)) - q‖} := by
    rw [ContinuousMap.coe_comp, range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact le_norm_anchoredSegment_sub hε.le hq (hu x.1) x.2.2.1 x.2.2.2
    · intro hz
      obtain ⟨v, hv, s, hs0, hs1, hvs⟩ :=
        exists_anchoredSegment_eq hε (mem_closedBall_zero_iff.1 z.2) hz
      refine ⟨(Circle.homeomorphEuclideanSphere.symm ⟨v, mem_sphere_zero_iff_norm.2 hv⟩,
        ⟨s, hs0, hs1⟩), Subtype.ext ?_⟩
      change anchoredSegment q ε (Circle.homeomorphEuclideanSphere
        (Circle.homeomorphEuclideanSphere.symm ⟨v, mem_sphere_zero_iff_norm.2 hv⟩) :
          EuclideanSpace ℝ (Fin 2)) s = z
      rw [Homeomorph.apply_symm_apply]
      exact hvs
  rwa [hr] at h1

end Disc

end SingularHomology
