import Canon.Other.Proofs.Manifold.PL.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Sign.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen

/-!
# Cells of affineness of piecewise-affine maps

A continuous map which at each point of a convex set takes the value of one of finitely many affine
maps is affine on the closed cells cut out by the signs of finitely many affine functionals. In
particular a piecewise-affine map on a compact convex set is affine on the members of a finite
cover by convex polyhedral pieces.
-/

open Set Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The closed convex polyhedron cut out by finitely many affine inequalities `0 ≤ ℓ x`. -/
def halfSpaceInter (L : Finset (E →ᴬ[ℝ] ℝ)) : Set E :=
  {x | ∀ ℓ ∈ L, 0 ≤ ℓ x}

/-- A convex polyhedron is convex. -/
theorem convex_halfSpaceInter (L : Finset (E →ᴬ[ℝ] ℝ)) : Convex ℝ (halfSpaceInter L) := by
  intro x hx y hy a b ha hb hab ℓ hℓ
  have h := Convex.combo_affine_apply (f := (ℓ : E →ᵃ[ℝ] ℝ)) (x := x) (y := y) hab
  simp only [smul_eq_mul, ContinuousAffineMap.coe_toAffineMap] at h
  rw [h]
  exact add_nonneg (mul_nonneg ha (hx ℓ hℓ)) (mul_nonneg hb (hy ℓ hℓ))

/-- A convex polyhedron is closed. -/
theorem isClosed_halfSpaceInter (L : Finset (E →ᴬ[ℝ] ℝ)) : IsClosed (halfSpaceInter L) := by
  rw [show halfSpaceInter L = ⋂ ℓ ∈ L, {x | 0 ≤ ℓ x} by ext; simp [halfSpaceInter]]
  exact isClosed_biInter fun ℓ _ ↦ isClosed_le continuous_const ℓ.continuous

/-- Intersecting polyhedra collects their inequalities. -/
theorem halfSpaceInter_union [DecidableEq (E →ᴬ[ℝ] ℝ)] (L L' : Finset (E →ᴬ[ℝ] ℝ)) :
    halfSpaceInter (L ∪ L') = halfSpaceInter L ∩ halfSpaceInter L' := by
  ext x
  simp [halfSpaceInter, or_imp, forall_and]

/-- A piecewise-affine map on a compact set takes at each point the value of one of finitely many
affine maps. -/
theorem IsPiecewiseAffineOn.exists_finite_selection {f : E → F} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) (hs : IsCompact s) :
    ∃ A : Set (E →ᴬ[ℝ] F), A.Finite ∧ ∀ y ∈ s, ∃ g ∈ A, f y = g y := by
  choose U hU A hA hUA using hf.2
  obtain ⟨t, ht⟩ := hs.elim_nhdsWithin_subcover' U hU
  refine ⟨⋃ x ∈ t, A x.1 x.2, t.finite_toSet.biUnion fun x _ ↦ hA x.1 x.2, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
  obtain ⟨g, hg, hyg⟩ := hUA x.1 x.2 y hyx
  exact ⟨g, mem_iUnion₂.2 ⟨x, hx, hg⟩, hyg⟩

/-- On a preconnected space, a continuous selection of finitely many continuous functions which
are pairwise equal or nowhere equal is one of them. -/
theorem exists_eq_of_selection {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] {ι : Type*} [Finite ι] [Nonempty X] {f : X → Y}
    (hf : Continuous f) {g : ι → X → Y}
    (hg : ∀ i, Continuous (g i)) (h : ∀ y, ∃ i, f y = g i y)
    (hdich : ∀ i j, (∃ y, g i y = g j y) → g i = g j) : ∃ i, f = g i := by
  obtain ⟨i₀, hi₀⟩ := h (Classical.arbitrary X)
  refine ⟨i₀, funext ?_⟩
  have hopen : IsOpen {y | f y = g i₀ y} := by
    have : {y | f y = g i₀ y}ᶜ = ⋃ j ∈ {j | g j ≠ g i₀}, {y | f y = g j y} := by
      ext y
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
      refine ⟨fun hy ↦ ?_, ?_⟩
      · obtain ⟨j, hj⟩ := h y
        exact ⟨j, fun he ↦ hy (he ▸ hj), hj⟩
      · rintro ⟨j, hj, hy⟩ hy'
        exact hj (hdich j i₀ ⟨y, hy.symm.trans hy'⟩)
    rw [← isClosed_compl_iff, this]
    exact (Set.toFinite _).isClosed_biUnion fun j _ ↦ isClosed_eq hf (hg j)
  exact eq_univ_iff_forall.1
    (IsClopen.eq_univ ⟨isClosed_eq hf (hg i₀), hopen⟩ ⟨_, hi₀⟩)

/-- A continuous selection of finitely many affine maps on a convex set is affine on each of
finitely many polyhedral pieces of that set. -/
theorem exists_polyhedral_cover_of_selection [FiniteDimensional ℝ F] {f : E → F} {C : Set E}
    (hC : Convex ℝ C) (hf : ContinuousOn f C) {A : Set (E →ᴬ[ℝ] F)} (hA : A.Finite)
    (h : ∀ y ∈ C, ∃ g ∈ A, f y = g y) :
    ∃ P : Set (Finset (E →ᴬ[ℝ] ℝ)), P.Finite ∧ (∀ y ∈ C, ∃ L ∈ P, y ∈ halfSpaceInter L) ∧
      ∀ L ∈ P, ∃ g ∈ A, EqOn f g (C ∩ halfSpaceInter L) := by
  classical
  have := hA.to_subtype
  have := Fintype.ofFinite A
  let b := Module.finBasis ℝ F
  let c : Fin (Module.finrank ℝ F) → F →L[ℝ] ℝ := fun k ↦
    LinearMap.toContinuousLinearMap (b.coord k)
  let l : A × A × Fin (Module.finrank ℝ F) → E →ᴬ[ℝ] ℝ := fun i ↦
    (c i.2.2).toContinuousAffineMap.comp ((i.1 : E →ᴬ[ℝ] F) - i.2.1)
  have hl : ∀ (a a' : A) k (y : E),
      l (a, a', k) y = b.coord k ((a : E →ᴬ[ℝ] F) y) - b.coord k ((a' : E →ᴬ[ℝ] F) y) := by
    intro a a' k y
    simp [l, c]
  let σ : E → A × A × Fin (Module.finrank ℝ F) → SignType := fun y i ↦ SignType.sign (l i y)
  let ineq : (A × A × Fin (Module.finrank ℝ F) → SignType) → Finset (E →ᴬ[ℝ] ℝ) := fun s ↦
    ((Finset.univ.filter fun i ↦ s i ≠ -1).image l) ∪
      ((Finset.univ.filter fun i ↦ s i ≠ 1).image fun i ↦ -l i)
  have hself : ∀ y, y ∈ halfSpaceInter (ineq (σ y)) := fun y ℓ hℓ ↦ by
    simp only [ineq, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hℓ
    rcases hℓ with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact not_lt.1 fun hlt ↦ hi (sign_neg hlt)
    · simpa using not_lt.1 fun hlt ↦ hi (sign_pos (show 0 < l i y from hlt))
  refine ⟨(fun s ↦ ineq s) '' (σ '' C), (Set.toFinite _).image _,
    fun y hy ↦ ⟨_, ⟨σ y, ⟨y, hy, rfl⟩, rfl⟩, hself y⟩, ?_⟩
  rintro _ ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
  have hmem : ∀ y ∈ halfSpaceInter (ineq (σ y₀)), ∀ i,
      (σ y₀ i ≠ -1 → 0 ≤ l i y) ∧ (σ y₀ i ≠ 1 → l i y ≤ 0) := by
    intro y hy i
    refine ⟨fun hi ↦ hy _ (Finset.mem_union_left _ (Finset.mem_image_of_mem l (by simp [hi]))),
      fun hi ↦ ?_⟩
    have := hy (-l i) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, by simp [hi], rfl⟩))
    simpa using this
  -- the open cell of `y₀`
  let cell : Set E := {y | y ∈ C ∧ σ y = σ y₀}
  have hseg : ∀ y ∈ C ∩ halfSpaceInter (ineq (σ y₀)), openSegment ℝ y y₀ ⊆ cell := by
    rintro y ⟨hyC, hy⟩ z ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨hC hyC hy₀ hu.le hv.le huv, funext fun i ↦ ?_⟩
    have heq : l i (u • y + v • y₀) = u * l i y + v * l i y₀ := by
      simpa [smul_eq_mul] using
        Convex.combo_affine_apply (f := (l i : E →ᵃ[ℝ] ℝ)) (x := y) (y := y₀) huv
    change SignType.sign _ = SignType.sign _
    rw [heq]
    rcases lt_trichotomy (l i y₀) 0 with h₀ | h₀ | h₀
    · have hy' := (hmem y hy i).2 (by simp [σ, sign_neg h₀])
      rw [sign_neg h₀, sign_neg]
      nlinarith
    · have hy₁ := (hmem y hy i).1 (by simp [σ, h₀])
      have hy₂ := (hmem y hy i).2 (by simp [σ, h₀])
      simp [h₀, le_antisymm hy₂ hy₁]
    · have hy' := (hmem y hy i).1 (by simp [σ, sign_pos h₀])
      rw [sign_pos h₀, sign_pos]
      nlinarith
  have hy₀cell : y₀ ∈ cell := ⟨hy₀, rfl⟩
  have hsigmem : ∀ y ∈ cell, y ∈ halfSpaceInter (ineq (σ y₀)) := fun y hy ↦ hy.2 ▸ hself y
  have : PreconnectedSpace cell := Subtype.preconnectedSpace <| Convex.isPreconnected <|
    convex_iff_openSegment_subset.2 fun y hy z hz w hw ↦ by
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hw
      refine ⟨hC hy.1 hz.1 hu.le hv.le huv, funext fun i ↦ ?_⟩
      have heq : l i (u • y + v • z) = u * l i y + v * l i z := by
        simpa [smul_eq_mul] using
          Convex.combo_affine_apply (f := (l i : E →ᵃ[ℝ] ℝ)) (x := y) (y := z) huv
      have hy' := congrFun hy.2 i
      have hz' := congrFun hz.2 i
      simp only [σ] at hy' hz' ⊢
      rw [heq]
      rcases lt_trichotomy (l i y₀) 0 with h₀ | h₀ | h₀
      · rw [sign_neg h₀] at hy' hz' ⊢
        rw [sign_eq_neg_one_iff] at hy' hz' ⊢
        nlinarith
      · rw [h₀, sign_zero] at hy' hz' ⊢
        rw [sign_eq_zero_iff] at hy' hz' ⊢
        simp [hy', hz']
      · rw [sign_pos h₀] at hy' hz' ⊢
        rw [sign_eq_one_iff] at hy' hz' ⊢
        nlinarith
  have : Nonempty cell := ⟨⟨y₀, hy₀cell⟩⟩
  obtain ⟨⟨g, hg⟩, hfg⟩ := exists_eq_of_selection
    (f := fun y : cell ↦ f y) ((hf.mono fun y hy ↦ hy.1).domRestrict)
    (g := fun (a : A) (y : cell) ↦ (a : E →ᴬ[ℝ] F) y)
    (fun a ↦ (a : E →ᴬ[ℝ] F).continuous.comp continuous_subtype_val)
    (fun y ↦ by
      obtain ⟨a, ha, hya⟩ := h y y.2.1
      exact ⟨⟨a, ha⟩, hya⟩)
    (by
      rintro a a' ⟨y, hy⟩
      funext z
      refine b.ext_elem fun k ↦ sub_eq_zero.1 ?_
      have hz : σ z (a, a', k) = σ y (a, a', k) := by rw [z.2.2, y.2.2]
      have hy0 : l (a, a', k) y = 0 := by rw [hl, hy, sub_self]
      simp only [σ] at hz
      rw [hy0, sign_zero, sign_eq_zero_iff, hl] at hz
      exact hz)
  refine ⟨g, hg, fun y hy ↦ ?_⟩
  have hsub : openSegment ℝ y y₀ ⊆ C ∩ halfSpaceInter (ineq (σ y₀)) ∩ {z | f z = g z} :=
    fun z hz ↦
      have hzc := hseg y hy hz
      ⟨⟨hzc.1, hsigmem z hzc⟩, congrFun hfg ⟨z, hzc⟩⟩
  exact EqOn.of_subset_closure (t := segment ℝ y y₀)
    (fun z hz ↦ (hsub hz).2)
    ((hf.mono ((convex_iff_segment_subset.1 hC) hy.1 hy₀))) g.continuous.continuousOn
    (openSegment_subset_segment ℝ y y₀) (closure_openSegment (𝕜 := ℝ) y y₀).ge
    (left_mem_segment ℝ y y₀)

/-- A piecewise-affine map on a compact convex set is affine on each of finitely many polyhedral
pieces of that set. -/
theorem IsPiecewiseAffineOn.exists_polyhedral_cover [FiniteDimensional ℝ F] {f : E → F}
    {C : Set E} (hf : IsPiecewiseAffineOn f C) (hC : Convex ℝ C) (hC' : IsCompact C) :
    ∃ P : Set (Finset (E →ᴬ[ℝ] ℝ)), P.Finite ∧ (∀ y ∈ C, ∃ L ∈ P, y ∈ halfSpaceInter L) ∧
      ∀ L ∈ P, ∃ g : E →ᴬ[ℝ] F, EqOn f g (C ∩ halfSpaceInter L) := by
  obtain ⟨A, hA, h⟩ := hf.exists_finite_selection hC'
  obtain ⟨P, hP, hcov, hPg⟩ := exists_polyhedral_cover_of_selection hC hf.1 hA h
  exact ⟨P, hP, hcov, fun L hL ↦ (hPg L hL).imp fun _ hg ↦ hg.2⟩

end Canon
