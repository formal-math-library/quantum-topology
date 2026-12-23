/-
The boundary circle of a closed disc without three of its points.
-/
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The boundary circle of a closed disc without three of its points

Let `D` be a smooth manifold that is diffeomorphic to the closed unit disc of the plane, and
take three different points of its boundary.  The boundary of `D` without these three points has
exactly three connected components, and each of them is homeomorphic to the real line.  This is
the fact behind the sides of an ideal triangle.

The diffeomorphism is given as a smooth map `Φ` from `D` to the plane whose image is the closed
unit disc, with an inverse `Ψ` that is smooth on the closed unit disc.  To read it as a
diffeomorphism of manifolds, the closed unit disc is made a manifold over itself: its model with
corners `Surface.DiscBoundary.discModel` is the inclusion into the plane, and its boundary is
the unit circle.  The boundary of `D` without one of the three points is then homeomorphic to
the real line, by `Φ` followed by the stereographic projection of the unit circle from the image
of that point.  The other two points give two real numbers `a < b`, and the components of the
line without `a` and `b` are the two rays and the interval that they bound.

## Main definitions and results

* `Surface.DiscBoundary.connectedComponentIn_compl_pair`: the components of the real line
  without two points.
* `Surface.DiscBoundary.discModel`: the closed unit disc of the plane as a model with corners,
  and `Surface.DiscBoundary.boundary_unitDisc`: its boundary is the unit circle.
* `Surface.DiscBoundary.image_boundary_eq`: a diffeomorphism onto the closed unit disc carries
  the boundary onto the unit circle.
* `Surface.DiscBoundary.exists_arcs`: the components of the boundary of a closed disc without
  three of its points are three sets, each homeomorphic to the real line.
* `Surface.DiscBoundary.stdVertex`: three points of the unit circle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.DiscBoundary

/-! ### Open intervals and rays of the real line -/

/-- A bounded open interval of the real line is homeomorphic to the line. -/
theorem nonempty_homeomorph_Ioo {a b : ℝ} (h : a < b) : Nonempty (Ioo a b ≃ₜ ℝ) := by
  have hr : 0 < (b - a) / 2 := by linarith
  let e : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univBall ((a + b) / 2) ((b - a) / 2)
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : e.target = Ioo a b := by
    rw [OpenPartialHomeomorph.univBall_target _ hr, Real.ball_eq_Ioo]
    congr 1 <;> ring
  exact ⟨((Homeomorph.setCongr ht).symm.trans e.toHomeomorphSourceTarget.symm).trans
    ((Homeomorph.setCongr hs).trans (Homeomorph.Set.univ ℝ))⟩

/-- An open ray to the right is homeomorphic to the real line. -/
theorem nonempty_homeomorph_Ioi (b : ℝ) : Nonempty (Ioi b ≃ₜ ℝ) := by
  have h : (Homeomorph.addRight b) '' Ioi (0 : ℝ) = Ioi b := by
    rw [Homeomorph.coe_addRight, image_add_const_Ioi, zero_add]
  exact ⟨((Real.expOrderIso.toHomeomorph.trans ((Homeomorph.addRight b).image (Ioi 0))).trans
    (Homeomorph.setCongr h)).symm⟩

/-- An open ray to the left is homeomorphic to the real line. -/
theorem nonempty_homeomorph_Iio (a : ℝ) : Nonempty (Iio a ≃ₜ ℝ) := by
  obtain ⟨e⟩ := nonempty_homeomorph_Ioi (-a)
  have h : (Homeomorph.neg ℝ) '' Ioi (-a) = Iio a := by
    rw [Homeomorph.coe_neg, image_neg_Ioi, neg_neg]
  exact ⟨((Homeomorph.setCongr h).symm.trans ((Homeomorph.neg ℝ).image (Ioi (-a))).symm).trans e⟩

/-- The connected components of the real line without two points `a < b` are the ray to the
left of `a`, the interval between `a` and `b` and the ray to the right of `b`: the component of
a point is the one of these three sets that contains it. -/
theorem connectedComponentIn_compl_pair {a b r : ℝ} (hab : a < b) {J : Set ℝ}
    (hJ : J = Iio a ∨ J = Ioo a b ∨ J = Ioi b) (hr : r ∈ J) :
    connectedComponentIn ({a, b}ᶜ : Set ℝ) r = J := by
  have hJc : IsPreconnected J := by
    rcases hJ with rfl | rfl | rfl
    exacts [isPreconnected_Iio, isPreconnected_Ioo, isPreconnected_Ioi]
  have hJs : J ⊆ ({a, b}ᶜ : Set ℝ) := by
    intro x hx hx'
    rcases hJ with rfl | rfl | rfl <;> rcases hx' with rfl | rfl
    · exact lt_irrefl _ (mem_Iio.1 hx)
    · exact lt_asymm hab hx
    · exact lt_irrefl _ hx.1
    · exact lt_irrefl _ hx.2
    · exact lt_asymm hab hx
    · exact lt_irrefl _ (mem_Ioi.1 hx)
  refine Subset.antisymm (fun y hy => ?_) (hJc.subset_connectedComponentIn hr hJs)
  have hpre : IsPreconnected (connectedComponentIn ({a, b}ᶜ : Set ℝ) r) :=
    isPreconnected_connectedComponentIn
  have hrm : r ∈ connectedComponentIn ({a, b}ᶜ : Set ℝ) r := mem_connectedComponentIn (hJs hr)
  have hsub := connectedComponentIn_subset ({a, b}ᶜ : Set ℝ) r
  have key : ∀ c : ℝ, c = a ∨ c = b → ¬ (min r y ≤ c ∧ c ≤ max r y) := by
    rintro c hc ⟨h1, h2⟩
    have hmem : c ∈ connectedComponentIn ({a, b}ᶜ : Set ℝ) r := by
      rcases le_total r y with hry | hry
      · exact hpre.Icc_subset hrm hy ⟨by simpa [hry] using h1, by simpa [hry] using h2⟩
      · exact hpre.Icc_subset hy hrm ⟨by simpa [hry] using h1, by simpa [hry] using h2⟩
    exact hsub hmem (by rcases hc with rfl | rfl <;> simp)
  have ha := key a (Or.inl rfl)
  have hb := key b (Or.inr rfl)
  have hya : y ≠ a := fun h => hsub hy (by simp [h])
  have hyb : y ≠ b := fun h => hsub hy (by simp [h])
  rcases hJ with rfl | rfl | rfl
  · simp only [mem_Iio] at hr ⊢
    by_contra hlt
    exact ha ⟨(min_le_left _ _).trans hr.le, (not_lt.1 hlt).trans (le_max_right _ _)⟩
  · simp only [mem_Ioo] at hr ⊢
    refine ⟨?_, ?_⟩
    · by_contra hlt
      exact ha ⟨(min_le_right _ _).trans (not_lt.1 hlt), hr.1.le.trans (le_max_left _ _)⟩
    · by_contra hlt
      exact hb ⟨(min_le_left _ _).trans hr.2.le, (not_lt.1 hlt).trans (le_max_right _ _)⟩
  · simp only [mem_Ioi] at hr ⊢
    by_contra hlt
    exact hb ⟨(min_le_right _ _).trans (not_lt.1 hlt), hr.le.trans (le_max_left _ _)⟩

/-! ### Components and embeddings -/

/-- An embedding carries the connected components of a set to those of its image. -/
theorem image_connectedComponentIn_of_isEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsEmbedding f) {s : Set X} {x : X}
    (hx : x ∈ s) : f '' connectedComponentIn s x = connectedComponentIn (f '' s) (f x) := by
  refine Subset.antisymm (hf.continuous.continuousOn.image_connectedComponentIn_subset hx) ?_
  set C := connectedComponentIn (f '' s) (f x) with hC
  have hCs : C ⊆ f '' s := connectedComponentIn_subset _ _
  have himg : f '' (f ⁻¹' C) = C :=
    image_preimage_eq_of_subset (hCs.trans (image_subset_range f s))
  have hpre : IsPreconnected (f ⁻¹' C) := by
    rw [← hf.isInducing.isPreconnected_image, himg]
    exact isPreconnected_connectedComponentIn
  have hsub : f ⁻¹' C ⊆ s := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hCs hy
    rwa [← hf.injective hzy]
  have hxm : x ∈ f ⁻¹' C := mem_connectedComponentIn (mem_image_of_mem f hx)
  rw [← himg]
  exact image_mono (hpre.subset_connectedComponentIn hxm hsub)

/-! ### A line without two points -/

/-- Let `B` be a subset of a topological space and `v 0`, `v 1`, `v 2` three different points of
`B` such that `B` without `v 0` is homeomorphic to the real line.  Then the connected
components of `B` without the three points are three different sets, each homeomorphic to the
real line. -/
theorem exists_arcs_of_homeomorph {X : Type*} [TopologicalSpace X] {B : Set X} {v : Fin 3 → X}
    (hv : Function.Injective v) (hB : ∀ k, v k ∈ B) (g : ℝ ≃ₜ ↥(B \ {v 0})) :
    ∃ A : Fin 3 → Set X, Function.Injective A ∧ (∀ i, Nonempty (A i ≃ₜ ℝ)) ∧
      {C | ∃ x ∈ B \ range v, C = connectedComponentIn (B \ range v) x} = range A := by
  have h10 : v 1 ≠ v 0 := hv.ne (by decide)
  have h20 : v 2 ≠ v 0 := hv.ne (by decide)
  have h12 : v 1 ≠ v 2 := hv.ne (by decide)
  set γ : ℝ → X := Subtype.val ∘ g with hγ
  have hγe : Topology.IsEmbedding γ := Topology.IsEmbedding.subtypeVal.comp g.isEmbedding
  have hγr : range γ = B \ {v 0} := by
    rw [hγ, range_comp, g.surjective.range_eq, image_univ, Subtype.range_coe]
  set s : ℝ := g.symm ⟨v 1, hB 1, h10⟩ with hs
  set t : ℝ := g.symm ⟨v 2, hB 2, h20⟩ with ht
  have hγs : γ s = v 1 := by simp [hγ, hs]
  have hγt : γ t = v 2 := by simp [hγ, ht]
  have hst : s ≠ t := fun h => h12 (by rw [← hγs, ← hγt, h])
  have hab : min s t < max s t := min_lt_max.2 hst
  have hpair : ({min s t, max s t} : Set ℝ) = {s, t} := by
    rcases le_total s t with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, pair_comm]
  -- the boundary without the three points is the image of the line without two points
  have hW : B \ range v = γ '' ({min s t, max s t}ᶜ : Set ℝ) := by
    rw [hpair]
    ext x
    constructor
    · rintro ⟨hxB, hxv⟩
      have hx0 : x ∈ range γ := by
        rw [hγr]
        exact ⟨hxB, fun h => hxv ⟨0, h.symm⟩⟩
      obtain ⟨r, rfl⟩ := hx0
      refine ⟨r, fun hr => ?_, rfl⟩
      rcases hr with rfl | rfl
      · exact hxv ⟨1, hγs.symm⟩
      · exact hxv ⟨2, hγt.symm⟩
    · rintro ⟨r, hr, rfl⟩
      have hr0 : γ r ∈ B \ {v 0} := hγr ▸ mem_range_self r
      refine ⟨hr0.1, ?_⟩
      rintro ⟨k, hk⟩
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · exact hr0.2 hk.symm
      · exact hr (Or.inl (hγe.injective (hk.symm.trans hγs.symm)))
      · exact hr (Or.inr (hγe.injective (hk.symm.trans hγt.symm)))
  set a := min s t
  set b := max s t
  -- the three intervals
  let J : Fin 3 → Set ℝ := fun i => if i = 0 then Iio a else if i = 1 then Ioo a b else Ioi b
  have hJ : ∀ i, J i = Iio a ∨ J i = Ioo a b ∨ J i = Ioi b := by
    intro i
    by_cases h0 : i = 0
    · exact Or.inl (if_pos h0)
    · by_cases h1 : i = 1
      · exact Or.inr (Or.inl ((if_neg h0).trans (if_pos h1)))
      · exact Or.inr (Or.inr ((if_neg h0).trans (if_neg h1)))
  have hJ0 : J 0 = Iio a := if_pos rfl
  have hJ1 : J 1 = Ioo a b := (if_neg (by decide)).trans (if_pos rfl)
  have hJ2 : J 2 = Ioi b := (if_neg (by decide)).trans (if_neg (by decide))
  have hcomp : ∀ i r, r ∈ J i →
      connectedComponentIn (B \ range v) (γ r) = γ '' J i ∧ γ r ∈ B \ range v := by
    intro i r hr
    have h1 := connectedComponentIn_compl_pair hab (hJ i) hr
    have hrm : r ∈ ({a, b}ᶜ : Set ℝ) := connectedComponentIn_subset _ r (h1.symm ▸ hr)
    rw [hW, ← image_connectedComponentIn_of_isEmbedding hγe hrm, h1]
    exact ⟨rfl, mem_image_of_mem γ hrm⟩
  have hcover : ∀ r ∈ ({a, b}ᶜ : Set ℝ), ∃ i, r ∈ J i := by
    intro r hr
    have hra : r ≠ a := fun h => hr (Or.inl h)
    have hrb : r ≠ b := fun h => hr (Or.inr h)
    rcases lt_or_gt_of_ne hra with h | h
    · exact ⟨0, hJ0 ▸ h⟩
    · rcases lt_or_gt_of_ne hrb with h' | h'
      · exact ⟨1, hJ1 ▸ ⟨h, h'⟩⟩
      · exact ⟨2, hJ2 ▸ h'⟩
  have hne : ∀ i, (J i).Nonempty := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact ⟨a - 1, hJ0 ▸ (by simp : a - 1 < a)⟩
    · exact ⟨(a + b) / 2, hJ1 ▸ ⟨by linarith, by linarith⟩⟩
    · exact ⟨b + 1, hJ2 ▸ (by simp : b < b + 1)⟩
  have hdisj : ∀ i j (r : ℝ), r ∈ J i → r ∈ J j → i = j := by
    intro i j r hi hj
    have h := (hcomp i r hi).1.symm.trans (hcomp j r hj).1
    have h' : J i = J j := (image_injective.2 hγe.injective) h
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso
         simp only [hJ0, hJ1, hJ2, mem_Iio, mem_Ioo, mem_Ioi] at hi hj
         first
         | linarith [hi.1, hi.2]
         | linarith [hj.1, hj.2]
         | linarith)
  refine ⟨fun i => γ '' J i, fun i j h => ?_, fun i => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hne i
    have h' : J i = J j := (image_injective.2 hγe.injective) h
    exact hdisj i j r hr (h' ▸ hr)
  · obtain ⟨e⟩ : Nonempty (J i ≃ₜ ℝ) := by
      rcases hJ i with h | h | h <;> rw [h]
      exacts [nonempty_homeomorph_Iio a, nonempty_homeomorph_Ioo hab, nonempty_homeomorph_Ioi b]
    exact ⟨(hγe.homeomorphImage (J i)).symm.trans e⟩
  · ext C
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hW] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      obtain ⟨i, hi⟩ := hcover r hr
      exact ⟨i, (hcomp i r hi).1.symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨r, hr⟩ := hne i
      exact ⟨γ r, (hcomp i r hr).2, (hcomp i r hr).1.symm⟩

/-! ### The unit circle without one point -/

/-- The unit circle of the plane without one of its points is homeomorphic to the real line, by
the stereographic projection from that point. -/
theorem nonempty_homeomorph_circle_diff_singleton {a : EuclideanSpace ℝ (Fin 2)} (ha : ‖a‖ = 1) :
    Nonempty (ℝ ≃ₜ ↥{x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1 ∧ x ≠ a}) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let a' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨a, mem_sphere_zero_iff_norm.2 ha⟩
  have h2 : (Subtype.val '' ({a'}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) =
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1 ∧ x ≠ a} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_sphere_zero_iff_norm.1 z.2, fun h => hz (Subtype.ext h)⟩
    · rintro ⟨hx, hxa⟩
      exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, fun h => hxa (congrArg Subtype.val h), rfl⟩
  let e5 := Topology.IsEmbedding.subtypeVal.homeomorphImage
    ({a'}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
  let e6 := Homeomorph.setCongr (stereographic'_source (n := 1) a').symm
  let e7 := (stereographic' 1 a').toHomeomorphSourceTarget
  let e8 := Homeomorph.setCongr (stereographic'_target (n := 1) a')
  let e9 := Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 1))
  let e10 : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  exact ⟨((((((Homeomorph.setCongr h2).symm.trans e5.symm).trans e6).trans e7).trans e8).trans
    e9 |>.trans e10).symm⟩

/-! ### The closed unit disc as a manifold over itself -/

/-- The closed unit disc of the plane, as a type. -/
abbrev UnitDisc : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The radial retraction of the plane onto the closed unit disc: it fixes the points of the
disc and sends a point `y` outside of it to `y / ‖y‖`. -/
def retraction (y : EuclideanSpace ℝ (Fin 2)) : UnitDisc :=
  ⟨(max 1 ‖y‖)⁻¹ • y, by
    have h1 : (0 : ℝ) < max 1 ‖y‖ := lt_max_of_lt_left zero_lt_one
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h1.le,
      inv_mul_le_iff₀ h1, mul_one]
    exact le_max_right _ _⟩

/-- The radial retraction fixes the points of the closed unit disc. -/
theorem retraction_of_norm_le {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    (retraction y : EuclideanSpace ℝ (Fin 2)) = y := by
  change (max 1 ‖y‖)⁻¹ • y = y
  rw [max_eq_left hy, inv_one, one_smul]

/-- The radial retraction of the plane onto the closed unit disc is continuous. -/
theorem continuous_retraction : Continuous retraction :=
  (((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_max_of_lt_left zero_lt_one).ne').smul continuous_id).subtype_mk _

/-- The closed unit disc as a model with corners: the inclusion of the disc into the plane.
The disc is then a smooth manifold over itself, with one chart, and its boundary is the unit
circle. -/
def discModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) UnitDisc :=
  ModelWithCorners.ofConvexRange
    { toFun := Subtype.val
      invFun := retraction
      source := univ
      target := Metric.closedBall 0 1
      map_source' := fun x _ => x.2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => Subtype.ext (retraction_of_norm_le (mem_closedBall_zero_iff.1 x.2))
      right_inv' := fun _ hy => retraction_of_norm_le (mem_closedBall_zero_iff.1 hy) }
    rfl (convex_closedBall 0 1) continuous_subtype_val continuous_retraction
    ⟨0, by rw [interior_closedBall _ one_ne_zero]; exact Metric.mem_ball_self zero_lt_one⟩

/-- The model with corners of the closed unit disc is the inclusion of the disc into the plane. -/
@[simp]
theorem discModel_apply (x : UnitDisc) : discModel x = (x : EuclideanSpace ℝ (Fin 2)) := rfl

/-- The range of the model with corners of the closed unit disc is the closed unit disc. -/
theorem range_discModel : range discModel = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Subtype.range_coe

/-- The boundary of the closed unit disc, as a manifold over itself, is the unit circle. -/
theorem boundary_unitDisc :
    discModel.boundary UnitDisc = {x : UnitDisc | ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
  ext x
  rw [ModelWithCorners.boundary, mem_ofPred_eq, mem_ofPred_eq,
    ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply, range_discModel,
    frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm, discModel_apply]

/-- The interior of the closed unit disc, as a manifold over itself, is the open unit disc. -/
theorem interior_unitDisc :
    discModel.interior UnitDisc = {x : UnitDisc | ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 1} := by
  rw [← ModelWithCorners.compl_boundary, boundary_unitDisc]
  ext x
  have hx : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  exact ⟨fun h => lt_of_le_of_ne hx h, fun h => h.ne⟩

/-- The closed unit disc, as a manifold over itself, is diffeomorphic to the closed unit disc
of the plane: the inclusion is smooth, and the radial retraction is an inverse that is smooth on
the disc. -/
theorem exists_contMDiff_unitDisc :
    ∃ (Φ : UnitDisc → EuclideanSpace ℝ (Fin 2)) (Ψ : EuclideanSpace ℝ (Fin 2) → UnitDisc),
      ContMDiff discModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Φ ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) discModel ∞ Ψ (Metric.closedBall 0 1) ∧
      range Φ = Metric.closedBall 0 1 ∧ ∀ x, Ψ (Φ x) = x :=
  ⟨discModel, discModel.symm, discModel.contMDiff,
    discModel.contMDiffOn_symm.mono range_discModel.superset, range_discModel,
    discModel.left_inv⟩

/-! ### Diffeomorphisms onto the closed unit disc -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {D : Type*} [TopologicalSpace D] [ChartedSpace H D]
  {Φ : D → EuclideanSpace ℝ (Fin 2)} {Ψ : EuclideanSpace ℝ (Fin 2) → D}

/-- A smooth map `Φ` from a manifold `D` to the plane whose image is the closed unit disc, with
an inverse `Ψ` that is smooth on the closed unit disc, is a diffeomorphism from `D` onto the
closed unit disc as a manifold over itself. -/
def diffeomorph (hΦ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Φ)
    (hΨ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ Ψ (Metric.closedBall 0 1))
    (hr : range Φ = Metric.closedBall 0 1) (hl : ∀ x, Ψ (Φ x) = x) :
    D ≃ₘ⟮I, discModel⟯ UnitDisc where
  toFun x := ⟨Φ x, hr.subset (mem_range_self x)⟩
  invFun y := Ψ y
  left_inv x := hl x
  right_inv y := by
    obtain ⟨x, hx⟩ : (y : EuclideanSpace ℝ (Fin 2)) ∈ range Φ := hr.superset y.2
    refine Subtype.ext ?_
    change Φ (Ψ y) = y
    rw [← hx, hl]
  contMDiff_toFun x := by
    rw [contMDiffAt_iff_target]
    exact ⟨(hΦ.continuous.subtype_mk _).continuousAt, hΦ x⟩
  contMDiff_invFun := hΨ.comp_contMDiff discModel.contMDiff fun y => y.2

/-- The diffeomorphism onto the closed unit disc given by `Φ` sends a point `x` to `Φ x`. -/
theorem diffeomorph_apply (hΦ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Φ)
    (hΨ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ Ψ (Metric.closedBall 0 1))
    (hr : range Φ = Metric.closedBall 0 1) (hl : ∀ x, Ψ (Φ x) = x) (x : D) :
    (diffeomorph hΦ hΨ hr hl x : EuclideanSpace ℝ (Fin 2)) = Φ x := rfl

/-- A diffeomorphism from a manifold onto the closed unit disc carries the boundary of the
manifold onto the unit circle. -/
theorem image_boundary_eq (hΦ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Φ)
    (hΨ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ Ψ (Metric.closedBall 0 1))
    (hr : range Φ = Metric.closedBall 0 1) (hl : ∀ x, Ψ (Φ x) = x) :
    Φ '' I.boundary D = Metric.sphere 0 1 := by
  have h := (diffeomorph hΦ hΨ hr hl).image_boundary (by simp)
  have hcomp : Φ = Subtype.val ∘ (diffeomorph hΦ hΨ hr hl) := rfl
  rw [hcomp, image_comp, h, boundary_unitDisc]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_sphere_zero_iff_norm.2 hx
  · intro hy
    have hy' : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    exact ⟨⟨y, mem_closedBall_zero_iff.2 hy'.le⟩, hy', rfl⟩

/-- A diffeomorphism from a manifold onto the closed unit disc is a topological embedding into
the plane. -/
theorem isEmbedding (hΦ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Φ)
    (hΨ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ Ψ (Metric.closedBall 0 1))
    (hr : range Φ = Metric.closedBall 0 1) (hl : ∀ x, Ψ (Φ x) = x) : Topology.IsEmbedding Φ :=
  Topology.IsEmbedding.subtypeVal.comp (diffeomorph hΦ hΨ hr hl).toHomeomorph.isEmbedding

/-- The boundary of a closed disc without one of its points is homeomorphic to the real line. -/
theorem nonempty_homeomorph_boundary_diff_singleton
    (hΦ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Φ)
    (hΨ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ Ψ (Metric.closedBall 0 1))
    (hr : range Φ = Metric.closedBall 0 1) (hl : ∀ x, Ψ (Φ x) = x) {v : D}
    (hv : v ∈ I.boundary D) : Nonempty (ℝ ≃ₜ ↥(I.boundary D \ {v})) := by
  have hb := image_boundary_eq hΦ hΨ hr hl
  have hnorm : ‖Φ v‖ = 1 := mem_sphere_zero_iff_norm.1 (hb ▸ mem_image_of_mem Φ hv)
  obtain ⟨e⟩ := nonempty_homeomorph_circle_diff_singleton hnorm
  have hemb := isEmbedding hΦ hΨ hr hl
  have h1 : Φ '' (I.boundary D \ {v}) = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1 ∧ x ≠ Φ v} := by
    rw [image_sdiff hemb.injective, hb, image_singleton]
    ext x
    simp only [mem_sdiff, mem_sphere_iff_norm, sub_zero, mem_singleton_iff, mem_ofPred_eq]
  exact ⟨e.trans ((Homeomorph.setCongr h1).symm.trans (hemb.homeomorphImage _).symm)⟩

/-- **The boundary circle of a closed disc without three of its points.**  Let `D` be a smooth
manifold that is diffeomorphic to the closed unit disc, and let `v 0`, `v 1`, `v 2` be three
different points of its boundary.  Then the connected components of the boundary without these
points are three different sets, each homeomorphic to the real line. -/
theorem exists_arcs (hΦ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Φ)
    (hΨ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ Ψ (Metric.closedBall 0 1))
    (hr : range Φ = Metric.closedBall 0 1) (hl : ∀ x, Ψ (Φ x) = x) {v : Fin 3 → D}
    (hv : Function.Injective v) (hB : ∀ k, v k ∈ I.boundary D) :
    ∃ A : Fin 3 → Set D, Function.Injective A ∧ (∀ i, Nonempty (A i ≃ₜ ℝ)) ∧
      {C | ∃ x ∈ I.boundary D \ range v,
        C = connectedComponentIn (I.boundary D \ range v) x} = range A := by
  obtain ⟨g⟩ := nonempty_homeomorph_boundary_diff_singleton hΦ hΨ hr hl (hB 0)
  exact exists_arcs_of_homeomorph hv hB g

/-! ### Three points of the unit circle -/

/-- The three points `(1, 0)`, `(-3/5, 4/5)` and `(-3/5, -4/5)` of the unit circle, as vectors of
the plane. -/
def stdPoint (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  !₂[![1, -(3 / 5), -(3 / 5)] k, ![0, 4 / 5, -(4 / 5)] k]

/-- The three points `stdPoint k` have norm `1`. -/
theorem norm_stdPoint (k : Fin 3) : ‖stdPoint k‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
  fin_cases k <;> simp [stdPoint] <;> norm_num

/-- The three points `stdPoint k` are distinct. -/
theorem stdPoint_injective : Function.Injective stdPoint := by
  intro i j h
  have h0 : stdPoint i 0 = stdPoint j 0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h
  have h1 : stdPoint i 1 = stdPoint j 1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; simp [stdPoint] at h0 h1 <;> linarith)

/-- The three points `(1, 0)`, `(-3/5, 4/5)` and `(-3/5, -4/5)` of the boundary circle of the
closed unit disc. -/
def stdVertex (k : Fin 3) : UnitDisc :=
  ⟨stdPoint k, mem_closedBall_zero_iff.2 (norm_stdPoint k).le⟩

/-- The point `stdVertex k` of the closed unit disc is the vector `stdPoint k` of the plane. -/
@[simp]
theorem stdVertex_val (k : Fin 3) : (stdVertex k : EuclideanSpace ℝ (Fin 2)) = stdPoint k := rfl

/-- The three points `stdVertex k` of the closed unit disc are distinct. -/
theorem stdVertex_injective : Function.Injective stdVertex := fun _ _ h =>
  stdPoint_injective (congrArg Subtype.val h)

/-- The three points `stdVertex k` lie on the boundary of the closed unit disc. -/
theorem stdVertex_mem_boundary (k : Fin 3) : stdVertex k ∈ discModel.boundary UnitDisc := by
  rw [boundary_unitDisc]
  exact norm_stdPoint k

/-! ### The half-plane -/

/-- The half-plane is not compact. -/
theorem not_compactSpace_euclideanHalfSpace : ¬ CompactSpace (EuclideanHalfSpace 2) := by
  intro h
  have hg : Continuous fun x : EuclideanHalfSpace 2 => x.1 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  obtain ⟨M, hM⟩ := (isCompact_univ.image hg).bddAbove
  have hmem : (⟨!₂[0, M + 1], by simp⟩ : EuclideanHalfSpace 2) ∈ (univ : Set _) := mem_univ _
  have := hM (mem_image_of_mem _ hmem)
  simp at this
  linarith

/-- The three points `(0, 0)`, `(0, 1)` and `(0, 2)` of the boundary line of the half-plane. -/
def halfPlaneVertex (k : Fin 3) : EuclideanHalfSpace 2 :=
  ⟨!₂[0, (k : ℝ)], by simp⟩

/-- The three points `halfPlaneVertex k` of the half-plane are distinct. -/
theorem halfPlaneVertex_injective : Function.Injective halfPlaneVertex := by
  intro i j h
  have h1 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
    simpa [halfPlaneVertex] using congrArg (fun y : EuclideanHalfSpace 2 => y.1 1) h
  exact Fin.ext (Nat.cast_injective h1)

/-- The three points `halfPlaneVertex k` lie on the boundary of the half-plane. -/
theorem halfPlaneVertex_mem_boundary (k : Fin 3) :
    halfPlaneVertex k ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    extChartAt_self_apply, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [halfPlaneVertex]

end Surface.DiscBoundary
