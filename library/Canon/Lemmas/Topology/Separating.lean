/-
Connectedness of complements: separating and non-separating subsets.
-/
import Canon.Lemmas.Surface.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Separating and non-separating subsets

Elementary facts about the connectedness of complements, for tests on separating and
non-separating surfaces in `3`-manifolds and on spheres that bound balls.

* `not_isPreconnected_compl_setOf_eq_zero`: the zero set of a continuous real function that takes
  both signs separates.
* `Metric.not_isPreconnected_compl_sphere`: a round sphere separates a normed space.
* `Circle.isConnected_compl_univ_prod_singleton`, `Circle.isConnected_compl_singleton_prod_univ`:
  a slice `X × {u}` does not separate `X × S¹`, for a connected space `X`.
* `Metric.range_eq_univ_of_isPreconnected_compl_image_sphere`: if an embedded closed ball with
  open interior is bounded by a set with connected complement, the ball is the whole space.
* `Metric.isPreconnected_compl_sphere_prod_singleton`,
  `Metric.image_sphere_ne_sphere_prod_singleton`: the unit sphere of the hyperplane `E × {0}`
  neither separates `E × ℝ` nor bounds a ball in it.
* `Circle.image_sphere_ne_univ_prod_singleton`, `Circle.image_sphere_ne_singleton_prod_univ`: the
  slice `X × {u}` of `X × S¹`, and the slice `{u} × X` of `S¹ × X`, bound no ball.
* `Circle.exists_isOpenEmbedding_range_eq_singleton_prod`: the slice `{1} × X` of `S¹ × X` has a
  bicollar.
-/

open Set Metric Topology

/-- The zero set of a continuous real function which takes a negative and a positive value
separates: its complement is not preconnected. -/
theorem not_isPreconnected_compl_setOf_eq_zero {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {a b : X} (ha : f a < 0) (hb : 0 < f b) :
    ¬ IsPreconnected {x | f x = 0}ᶜ := by
  intro h
  have himg : IsPreconnected (f '' {x | f x = 0}ᶜ) := h.image f hf.continuousOn
  have h0 : (0 : ℝ) ∈ f '' {x | f x = 0}ᶜ :=
    himg.ordConnected.out ⟨a, by simpa using ha.ne, rfl⟩ ⟨b, by simpa using hb.ne', rfl⟩
      ⟨ha.le, hb.le⟩
  obtain ⟨x, hx, hx0⟩ := h0
  exact hx hx0

namespace Metric

/-- A round sphere of positive radius separates a nontrivial normed space: its complement is not
preconnected (the open ball and the exterior). -/
theorem not_isPreconnected_compl_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {r : ℝ} (hr : 0 < r) : ¬ IsPreconnected (sphere (0 : E) r)ᶜ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hcont : Continuous fun x : E => ‖x‖ - r := by fun_prop
  have hset : sphere (0 : E) r = {x | ‖x‖ - r = 0} := by
    ext x
    simp [sub_eq_zero]
  rw [hset]
  refine not_isPreconnected_compl_setOf_eq_zero hcont (a := 0) (b := ((2 * r) / ‖v‖) • v) ?_ ?_
  · simpa using hr
  · have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hv']
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith

/-- Let `f` embed the closed unit ball of a finite-dimensional normed space into a Hausdorff space
`M` so that the image of the open ball is open.  If the complement of the image of the unit sphere
is preconnected, then `f` is onto: `M` is the ball. -/
theorem range_eq_univ_of_isPreconnected_compl_image_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [T2Space M]
    {f : closedBall (0 : E) 1 → M} (hf : IsEmbedding f)
    (hopen : IsOpen (f '' {x | ‖(x : E)‖ < 1}))
    (hconn : IsPreconnected (f '' {x | ‖(x : E)‖ = 1})ᶜ) : range f = univ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompactSpace (closedBall (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  by_contra hne
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 hne
  have h0 : f ⟨0, by simp⟩ ∈ f '' {x | ‖(x : E)‖ < 1} := ⟨_, by simp, rfl⟩
  have hcover : (f '' {x | ‖(x : E)‖ = 1})ᶜ ⊆ f '' {x | ‖(x : E)‖ < 1} ∪ (range f)ᶜ := by
    intro z hz
    by_cases hzr : z ∈ range f
    · obtain ⟨x, rfl⟩ := hzr
      left
      refine ⟨x, ?_, rfl⟩
      have hx1 : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
      have hx2 : ‖(x : E)‖ ≠ 1 := fun h => hz ⟨x, h, rfl⟩
      exact lt_of_le_of_ne hx1 hx2
    · exact Or.inr hzr
  have hsub : f '' {x | ‖(x : E)‖ < 1} ⊆ (f '' {x | ‖(x : E)‖ = 1})ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    have := hf.injective h
    subst this
    have hx1 : ‖(x' : E)‖ < 1 := hx
    have hx2 : ‖(x' : E)‖ = 1 := hx'
    exact hx1.not_ge hx2.ge
  have hsub' : (range f)ᶜ ⊆ (f '' {x | ‖(x : E)‖ = 1})ᶜ := by
    intro z hz hz'
    exact hz (image_subset_range _ _ hz')
  obtain ⟨z, -, hz1, hz2⟩ := hconn _ _ hopen hclosed.isOpen_compl hcover
    ⟨_, hsub h0, h0⟩ ⟨y, hsub' hy, hy⟩
  exact hz2 (image_subset_range _ _ hz1)

/-- The unit sphere of the hyperplane `E × {0}` does not separate `E × ℝ`: its complement is
preconnected. -/
theorem isPreconnected_compl_sphere_prod_singleton (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : IsPreconnected ((sphere (0 : E) 1) ×ˢ ({0} : Set ℝ))ᶜ := by
  -- the two open half-spaces and the vertical line through the origin
  have hup : IsPreconnected ((univ : Set E) ×ˢ Ioi (0 : ℝ)) :=
    isPreconnected_univ.prod isPreconnected_Ioi
  have hdown : IsPreconnected ((univ : Set E) ×ˢ Iio (0 : ℝ)) :=
    isPreconnected_univ.prod isPreconnected_Iio
  have hline : ∀ v : E, IsPreconnected (({v} : Set E) ×ˢ (univ : Set ℝ)) := fun v =>
    isPreconnected_singleton.prod isPreconnected_univ
  have hup_sub : (univ : Set E) ×ˢ Ioi (0 : ℝ) ⊆ ((sphere (0 : E) 1) ×ˢ ({0} : Set ℝ))ᶜ := by
    rintro ⟨v, s⟩ ⟨-, hs⟩ ⟨-, hs0⟩
    have h1 : (0 : ℝ) < s := hs
    have h2 : s = 0 := hs0
    exact h1.not_ge h2.le
  have hdown_sub : (univ : Set E) ×ˢ Iio (0 : ℝ) ⊆ ((sphere (0 : E) 1) ×ˢ ({0} : Set ℝ))ᶜ := by
    rintro ⟨v, s⟩ ⟨-, hs⟩ ⟨-, hs0⟩
    have h1 : s < 0 := hs
    have h2 : s = 0 := hs0
    exact h1.not_ge h2.ge
  have hline_sub : ∀ v : E, ‖v‖ ≠ 1 →
      ({v} : Set E) ×ˢ (univ : Set ℝ) ⊆ ((sphere (0 : E) 1) ×ˢ ({0} : Set ℝ))ᶜ := by
    rintro v hv ⟨w, s⟩ ⟨hw, -⟩ ⟨hw1, -⟩
    have h1 : w = v := hw
    have h2 : ‖w‖ = 1 := by simpa using hw1
    exact hv (h1 ▸ h2)
  have hupline : ∀ v : E, IsPreconnected
      ((univ : Set E) ×ˢ Ioi (0 : ℝ) ∪ ({v} : Set E) ×ˢ (univ : Set ℝ)) := fun v =>
    hup.union' ⟨(v, 1), ⟨mem_univ _, by simp⟩, ⟨rfl, mem_univ _⟩⟩ (hline v)
  refine isPreconnected_of_forall ((0 : E), (1 : ℝ)) ?_
  rintro ⟨v, s⟩ hvs
  rcases lt_trichotomy s 0 with hs | hs | hs
  · -- below the hyperplane: go through the vertical line over the origin
    refine ⟨((univ : Set E) ×ˢ Ioi (0 : ℝ) ∪ ({0} : Set E) ×ˢ (univ : Set ℝ)) ∪
        (univ : Set E) ×ˢ Iio (0 : ℝ), ?_, ?_, ?_, ?_⟩
    · exact union_subset (union_subset hup_sub (hline_sub 0 (by simp))) hdown_sub
    · exact Or.inl (Or.inl ⟨mem_univ _, by simp⟩)
    · exact Or.inr ⟨mem_univ _, hs⟩
    · exact (hupline 0).union' ⟨(0, -1), Or.inr ⟨rfl, mem_univ _⟩, ⟨mem_univ _, by simp⟩⟩ hdown
  · -- on the hyperplane, off the sphere: go up the vertical line
    have hv : ‖v‖ ≠ 1 := by
      intro h
      exact hvs ⟨by simpa using h, hs⟩
    exact ⟨_, union_subset hup_sub (hline_sub v hv), Or.inl ⟨mem_univ _, by simp⟩,
      Or.inr ⟨rfl, mem_univ _⟩, hupline v⟩
  · exact ⟨_, hup_sub, ⟨mem_univ _, by simp⟩, ⟨mem_univ _, hs⟩, hup⟩

/-- The unit sphere of the hyperplane `E × {0}` bounds no ball in `E × ℝ`: it is not the image of
the unit sphere under an embedding of the closed unit ball whose open ball has open image. -/
theorem image_sphere_ne_sphere_prod_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : closedBall (0 : E) 1 → E × ℝ}
    (hf : IsEmbedding f) (hopen : IsOpen (f '' {x | ‖(x : E)‖ < 1})) :
    f '' {x | ‖(x : E)‖ = 1} ≠ (sphere (0 : E) 1) ×ˢ ({0} : Set ℝ) := by
  intro h
  have hconn : IsPreconnected (f '' {x | ‖(x : E)‖ = 1})ᶜ := by
    rw [h]
    exact isPreconnected_compl_sphere_prod_singleton E
  have hrange := range_eq_univ_of_isPreconnected_compl_image_sphere hf hopen hconn
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcompact : IsCompact (univ : Set (E × ℝ)) := hrange ▸ isCompact_range hf.continuous
  exact noncompact_univ (E × ℝ) hcompact

end Metric

namespace Circle

/-- In the product of a connected space `X` with the circle, the slice `X × {u}` does not
separate: its complement is connected. -/
theorem isConnected_compl_univ_prod_singleton (X : Type*) [TopologicalSpace X] [ConnectedSpace X]
    (u : Circle) : IsConnected ((univ : Set X) ×ˢ ({u} : Set Circle))ᶜ := by
  have h : ((univ : Set X) ×ˢ ({u} : Set Circle))ᶜ = (univ : Set X) ×ˢ ({u}ᶜ : Set Circle) := by
    ext ⟨x, z⟩
    simp
  rw [h]
  exact isConnected_univ.prod (Circle.isPathConnected_compl_singleton u).isConnected

/-- In the product of the circle with a connected space `X`, the slice `{u} × X` does not
separate: its complement is connected. -/
theorem isConnected_compl_singleton_prod_univ (X : Type*) [TopologicalSpace X] [ConnectedSpace X]
    (u : Circle) : IsConnected (({u} : Set Circle) ×ˢ (univ : Set X))ᶜ := by
  have h : (({u} : Set Circle) ×ˢ (univ : Set X))ᶜ = ({u}ᶜ : Set Circle) ×ˢ (univ : Set X) := by
    ext ⟨z, x⟩
    simp
  rw [h]
  exact (Circle.isPathConnected_compl_singleton u).isConnected.prod isConnected_univ

/-- The product of a nonempty space with the circle is not contractible. -/
theorem not_contractibleSpace_prod (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ¬ ContractibleSpace (X × Circle) := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact not_nullhomotopic_of_comp_eq_id
    (⟨fun z => (x₀, z), by fun_prop⟩ : C(Circle, X × Circle)) ⟨Prod.snd, continuous_snd⟩
    (fun _ => rfl) (nullhomotopic_of_contractibleSpace _)

/-- In the product of a connected Hausdorff space `X` with the circle, the slice `X × {u}` bounds
no ball: it is not the image of the unit sphere under an embedding of a closed ball whose open
ball has open image. -/
theorem image_sphere_ne_univ_prod_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type*) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    (u : Circle) {f : closedBall (0 : E) 1 → X × Circle} (hf : IsEmbedding f)
    (hopen : IsOpen (f '' {x | ‖(x : E)‖ < 1})) :
    f '' {x | ‖(x : E)‖ = 1} ≠ (univ : Set X) ×ˢ ({u} : Set Circle) := by
  intro h
  have hconn : IsPreconnected (f '' {x | ‖(x : E)‖ = 1})ᶜ := by
    rw [h]
    exact (isConnected_compl_univ_prod_singleton X u).isPreconnected
  have hrange := range_eq_univ_of_isPreconnected_compl_image_sphere hf hopen hconn
  have hsurj : Function.Surjective f := range_eq_univ.1 hrange
  have e : closedBall (0 : E) 1 ≃ₜ X × Circle := hf.toHomeomorphOfSurjective hsurj
  have : ContractibleSpace (closedBall (0 : E) 1) :=
    (convex_closedBall (0 : E) 1).contractibleSpace ⟨0, by simp⟩
  exact not_contractibleSpace_prod X e.symm.contractibleSpace

/-- The product of the circle with a nonempty space is not contractible. -/
theorem not_contractibleSpace_circle_prod (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ¬ ContractibleSpace (Circle × X) := by
  intro h
  exact not_contractibleSpace_prod X (Homeomorph.prodComm Circle X).symm.contractibleSpace

/-- In the product of the circle with a connected Hausdorff space `X`, the slice `{u} × X` bounds
no ball: it is not the image of the unit sphere under an embedding of a closed ball whose open
ball has open image. -/
theorem image_sphere_ne_singleton_prod_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type*) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    (u : Circle) {f : closedBall (0 : E) 1 → Circle × X} (hf : IsEmbedding f)
    (hopen : IsOpen (f '' {x | ‖(x : E)‖ < 1})) :
    f '' {x | ‖(x : E)‖ = 1} ≠ ({u} : Set Circle) ×ˢ (univ : Set X) := by
  intro h
  have hconn : IsPreconnected (f '' {x | ‖(x : E)‖ = 1})ᶜ := by
    rw [h]
    exact (isConnected_compl_singleton_prod_univ X u).isPreconnected
  have hrange := range_eq_univ_of_isPreconnected_compl_image_sphere hf hopen hconn
  have hsurj : Function.Surjective f := range_eq_univ.1 hrange
  have e : closedBall (0 : E) 1 ≃ₜ Circle × X := hf.toHomeomorphOfSurjective hsurj
  have : ContractibleSpace (closedBall (0 : E) 1) :=
    (convex_closedBall (0 : E) 1).contractibleSpace ⟨0, by simp⟩
  exact not_contractibleSpace_circle_prod X e.symm.contractibleSpace

/-- The map `t ↦ exp (t / √(1 + t²))` from the real line onto an open arc of the circle around `1`. -/
noncomputable def arcMap (t : ℝ) : Circle := Circle.exp (Homeomorph.unitBall t : ℝ)

theorem arcMap_zero : arcMap 0 = 1 := by
  simp [arcMap, Homeomorph.coe_unitBall_apply_zero]

/-- The map `arcMap` is an open embedding of the real line into the circle. -/
theorem isOpenEmbedding_arcMap : IsOpenEmbedding arcMap := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · unfold arcMap
    fun_prop
  · intro s t h
    have hs : |(Homeomorph.unitBall s : ℝ)| < 1 := by
      have := (Homeomorph.unitBall s).2
      rwa [mem_ball_zero_iff, Real.norm_eq_abs] at this
    have ht : |(Homeomorph.unitBall t : ℝ)| < 1 := by
      have := (Homeomorph.unitBall t).2
      rwa [mem_ball_zero_iff, Real.norm_eq_abs] at this
    rw [abs_lt] at hs ht
    have hinj : InjOn Circle.exp (Icc (-1 : ℝ) 1) :=
      Circle.exp_injOn_Icc (by linarith [Real.two_le_pi])
    have := hinj ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩ h
    exact Homeomorph.unitBall.injective (Subtype.ext this)
  · exact isLocalHomeomorph_circleExp.isOpenMap.comp
      ((isOpen_ball.isOpenMap_subtype_val).comp (Homeomorph.unitBall (E := ℝ)).isOpenMap)

/-- A bicollar of the slice `{1} × X` in `S¹ × X`: an open embedding `c : X × ℝ → S¹ × X` with
`c (X × {0}) = {1} × X`. -/
theorem exists_isOpenEmbedding_range_eq_singleton_prod (X : Type*) [TopologicalSpace X] :
    ∃ c : X × ℝ → Circle × X, IsOpenEmbedding c ∧
      (range fun x => c (x, 0)) = ({1} : Set Circle) ×ˢ (univ : Set X) := by
  refine ⟨Prod.map arcMap id ∘ Prod.swap, ?_, ?_⟩
  · exact (isOpenEmbedding_arcMap.prodMap (Homeomorph.refl X).isOpenEmbedding).comp
      (Homeomorph.prodComm X ℝ).isOpenEmbedding
  · ext ⟨z, x⟩
    constructor
    · rintro ⟨y, hy⟩
      have h1 : arcMap 0 = z := congrArg Prod.fst hy
      exact ⟨by rw [← h1, arcMap_zero]; rfl, mem_univ _⟩
    · rintro ⟨hz, -⟩
      have hz' : z = 1 := hz
      refine ⟨x, ?_⟩
      rw [hz', ← arcMap_zero]
      rfl

end Circle
