/-
The orientation of the double of an oriented manifold with boundary exists, over every ring.
-/
import Canon.Lemmas.TopManifold.DoubleOrientation

/-!
# The orientation of a double exists

Let `M` be a manifold with boundary whose interior carries an `R`-orientation `μ`, and let `N` be
glued from two closed copies of `M` along the boundary.  Then `N` carries an `R`-orientation which
the inclusion of the first copy carries `μ` to, and the inclusion of the second copy carries `-μ`
to, over every commutative ring `R`.

The proof is local.  Near a boundary point a chart of `M` in the closed half-space, with convex
image, doubles to a chart of `N` in which the second copy is the mirror image of the first; the
orientation of Euclidean space pulls back to both copies, agrees with a unit multiple of `μ` on
the first copy because the interior of the chart domain is connected, and with the negative of
that multiple on the second copy because the reflection reverses the orientation of Euclidean
space.  The local classes so obtained agree with each other because a class along a small
neighbourhood in a manifold is determined by its value at one point.

## Main results

* `AlgebraicTopology.homologyAlong.exists_family_map_eq`: an injective continuous map carries
  every family of local homology classes of its source to a family of its target.
* `TopManifold.exists_isOpenEmbedding_of_glued`: a chart of a space in the closed half-space
  doubles to a chart of two copies glued along the boundary.
* `TopManifold.ROrientation.exists_of_glued_of_convex`: the orientation of the double, for a
  space with one chart with convex image.
* `TopManifold.ROrientation.exists_class_of_glued_of_mem_boundary`: near a boundary point of a
  manifold with boundary, a class of the double which restricts to the orientation on the first
  copy and to its negative on the second copy.
* `TopManifold.ROrientation.exists_of_glued`: the orientation of the double of a manifold with
  boundary.
-/

open AlgebraicTopology Set Topology

universe u v

namespace AlgebraicTopology

section Extend

variable {R : Type v} [CommRing R] {W X : Type u} [TopologicalSpace W] [TopologicalSpace X]
  {i : ℕ}

/-- An injective continuous map `g : W → X` carries every family of local homology classes of `W`
to a family of classes of `X`: there is a family `ν` with `g_* μ_w = ν_(g w)` for every point `w`
of `W`. -/
theorem homologyAlong.exists_family_map_eq (g : W → X) (hg : Continuous g)
    (hi : Function.Injective g) (μ : ∀ w : W, homologyAlong R ({w} : Set W) i) :
    ∃ ν : ∀ x : X, homologyAlong R ({x} : Set X) i,
      ∀ w, (homologyAlong.map R g hg hi w i).hom (μ w) = ν (g w) := by
  classical
  have key : ∀ x : X, ∃ c : homologyAlong R ({x} : Set X) i,
      ∀ (w : W) (hw : g w = x), hw ▸ (homologyAlong.map R g hg hi w i).hom (μ w) = c := by
    intro x
    by_cases hx : x ∈ range g
    · obtain ⟨w, rfl⟩ := hx
      refine ⟨(homologyAlong.map R g hg hi w i).hom (μ w), fun w' hw' => ?_⟩
      obtain rfl := hi hw'
      rfl
    · exact ⟨0, fun w hw => absurd ⟨w, hw⟩ hx⟩
  choose ν hν using key
  exact ⟨ν, fun w => hν (g w) w rfl⟩

end Extend

end AlgebraicTopology

namespace TopManifold

section Convex

open DoubleModels

variable {R : Type} [CommRing R] {n : ℕ} [NeZero n] {M N : Type} [TopologicalSpace M]
  [TopologicalSpace N] {j₁ j₂ : M → N}

/-- **The doubled chart.**  Let `φ` be an open embedding of a space `M` in the closed half-space
and let `N` be glued from two closed copies of `M` along the boundary.  Then `N` embeds as an open
subset of Euclidean space, the first copy by `φ` and the second copy by the mirror image of
`φ`. -/
theorem exists_isOpenEmbedding_of_glued (φ : M → EuclideanHalfSpace n) (hφ : IsOpenEmbedding φ)
    (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂) (hc : range j₁ ∪ range j₂ = univ)
    (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary n M) :
    ∃ D : N → EuclideanSpace ℝ (Fin n), IsOpenEmbedding D ∧ (∀ x, D (j₁ x) = (φ x).1) ∧
      ∀ x, D (j₂ x) = reflect n (φ x).1 := by
  have hbd : ∀ x : M, x ∈ boundary n M ↔ (φ x).1 0 = 0 := fun x =>
    ((mem_boundary_iff_of_isOpenEmbedding hφ x).symm).trans (mem_boundary_halfSpace_iff (φ x))
  -- the union of the image of `φ` and of its mirror image
  let Q : Set (EuclideanSpace ℝ (Fin n)) :=
    range (fun x : M => ((φ x).1 : EuclideanSpace ℝ (Fin n))) ∪
      range (fun x : M => reflect n (φ x).1)
  have hQ : IsOpen Q := by
    have h := GluedCopies.isOpen_image_union_image (isClosedEmbedding_halfSpace_val n)
      (isClosedEmbedding_halfSpace_reflect n) (range_halfSpace_val_union_range_reflect n)
      (fun x y h => ((halfSpace_val_eq_reflect_iff n x y).1 h).1) hφ.isOpen_range
    rw [← range_comp, ← range_comp] at h
    exact h
  let k₁ : M → ↥Q := fun x => ⟨(φ x).1, Or.inl ⟨x, rfl⟩⟩
  let k₂ : M → ↥Q := fun x => ⟨reflect n (φ x).1, Or.inr ⟨x, rfl⟩⟩
  have hval : IsEmbedding fun x : M => ((φ x).1 : EuclideanSpace ℝ (Fin n)) :=
    (isClosedEmbedding_halfSpace_val n).isEmbedding.comp hφ.isEmbedding
  have hk₁ : IsClosedEmbedding k₁ := by
    refine ⟨hval.codRestrict Q fun x => Or.inl ⟨x, rfl⟩, ?_⟩
    have hr : range k₁ = Subtype.val ⁻¹' {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        exact (φ x).2
      · intro hw
        rcases w.2 with ⟨x, hx⟩ | ⟨x, hx⟩
        · exact ⟨x, Subtype.ext hx⟩
        · have hw' : (0 : ℝ) ≤ w.1 0 := hw
          rw [← hx, reflect_apply_zero] at hw'
          have h0 : (φ x).1 0 = 0 := le_antisymm (by linarith) (φ x).2
          exact ⟨x, Subtype.ext ((reflect_eq_self h0).symm.trans hx)⟩
    rw [hr]
    exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).preimage
      continuous_subtype_val
  have hk₂ : IsClosedEmbedding k₂ := by
    refine ⟨((reflectHomeomorph n).isEmbedding.comp hval).codRestrict Q
      fun x => Or.inr ⟨x, rfl⟩, ?_⟩
    have hr : range k₂ = Subtype.val ⁻¹' {v : EuclideanSpace ℝ (Fin n) | v 0 ≤ 0} := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        change reflect n (φ x).1 0 ≤ 0
        rw [reflect_apply_zero]
        have := (φ x).2
        linarith
      · intro hw
        rcases w.2 with ⟨x, hx⟩ | ⟨x, hx⟩
        · have hw' : w.1 0 ≤ 0 := hw
          rw [← hx] at hw'
          have h0 : (φ x).1 0 = 0 := le_antisymm hw' (φ x).2
          exact ⟨x, Subtype.ext ((reflect_eq_self h0).trans hx)⟩
        · exact ⟨x, Subtype.ext hx⟩
    rw [hr]
    exact (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).preimage
      continuous_subtype_val
  have hcover : range k₁ ∪ range k₂ = univ := by
    refine eq_univ_of_forall fun w => ?_
    rcases w.2 with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Or.inl ⟨x, Subtype.ext hx⟩
    · exact Or.inr ⟨x, Subtype.ext hx⟩
  have hk : ∀ x y, k₁ x = k₂ y ↔ x = y ∧ x ∈ boundary n M := by
    intro x y
    rw [Subtype.ext_iff, hbd]
    change (φ x).1 = reflect n (φ y).1 ↔ _
    rw [halfSpace_val_eq_reflect_iff, hφ.injective.eq_iff]
  obtain ⟨e, he₁, he₂⟩ := GluedCopies.exists_homeomorph h₁ h₂ hc hj hk₁ hk₂ hcover hk
  exact ⟨Subtype.val ∘ e, hQ.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,
    fun x => congrArg Subtype.val (congrFun he₁ x),
    fun x => congrArg Subtype.val (congrFun he₂ x)⟩

/-- The open upper half of Euclidean space is convex. -/
theorem convex_setOf_zero_lt_apply_zero :
    Convex ℝ {v : EuclideanSpace ℝ (Fin n) | 0 < v 0} := by
  intro a ha b hb s t hs ht hst
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst
    subst hst
    simpa using hb
  · have h1 := mul_pos hs' ha
    have h2 := mul_nonneg ht hb.le
    linarith

/-- **The orientation of the double, in one chart.**  Let `M` be a space with an open embedding
`φ` in the closed half-space whose image is convex, let `μ` be an `R`-orientation of its interior
and let `N` be glued from two closed copies of `M` along the boundary.  Then `N` has an
`R`-orientation `ν` such that the inclusion of the interior in the first copy carries `μ` to `ν`
and the inclusion in the second copy carries `μ` to `-ν`. -/
theorem ROrientation.exists_of_glued_of_convex (φ : M → EuclideanHalfSpace n)
    (hφ : IsOpenEmbedding φ)
    (hconv : Convex ℝ (range fun x : M => ((φ x).1 : EuclideanSpace ℝ (Fin n))))
    (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂) (hc : range j₁ ∪ range j₂ = univ)
    (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary n M)
    (hc₁ : Continuous (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hi₁ : Function.Injective (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hc₂ : Continuous (j₂ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hi₂ : Function.Injective (j₂ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (μ : ROrientation R n ↥(boundary n M)ᶜ) :
    ∃ ν : ROrientation R n N,
      (∀ x, (homologyAlong.map R _ hc₁ hi₁ x n).hom (μ.toFun x).val = (ν.toFun (j₁ x)).val) ∧
      ∀ x, (homologyAlong.map R _ hc₂ hi₂ x n).hom (μ.toFun x).val = -(ν.toFun (j₂ x)).val := by
  have hbd : ∀ x : M, x ∈ boundary n M ↔ (φ x).1 0 = 0 := fun x =>
    ((mem_boundary_iff_of_isOpenEmbedding hφ x).symm).trans (mem_boundary_halfSpace_iff (φ x))
  obtain ⟨D, hD, hD₁, hD₂⟩ := exists_isOpenEmbedding_of_glued φ hφ h₁ h₂ hc hj
  have hN2 : T2Space N := hD.isEmbedding.t2Space
  have hN3 : RegularSpace N := hD.isEmbedding.isInducing.regularSpace
  obtain ⟨νE⟩ := ROrientation.nonempty_euclideanSpace R n
  -- the orientation of Euclidean space on `N` and on the interior of the first copy
  obtain ⟨ω, hω⟩ := ROrientation.exists_map_eq D hD νE
  have ho₁ := GluedCopies.isOpenEmbedding_comp_val h₁ h₂ hc hj
  obtain ⟨ω₁, hω₁⟩ := ROrientation.exists_map_eq _ ho₁ ω
  rcases isEmpty_or_nonempty ↥(boundary n M)ᶜ with hI | ⟨⟨y₀⟩⟩
  · exact ⟨ω, fun x => hI.elim x, fun x => hI.elim x⟩
  have : Nonempty ↥(boundary n M)ᶜ := ⟨y₀⟩
  have hb : IsOpenEmbedding (D ∘ (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M))) := hD.comp ho₁
  -- the interior is connected
  have hpre : PreconnectedSpace ↥(boundary n M)ᶜ := by
    refine ⟨?_⟩
    rw [← hb.isInducing.isPreconnected_image, image_univ]
    have hr : range (D ∘ (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M))) =
        range (fun x : M => ((φ x).1 : EuclideanSpace ℝ (Fin n))) ∩ {v | 0 < v 0} := by
      ext v
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨⟨y.1, (hD₁ y.1).symm⟩, ?_⟩
        change 0 < D (j₁ y.1) 0
        rw [hD₁]
        exact lt_of_le_of_ne (φ y.1).2 fun h0 => y.2 ((hbd y.1).2 h0.symm)
      · rintro ⟨⟨x, rfl⟩, hpos⟩
        have hx : x ∉ boundary n M := fun hx => (ne_of_gt hpos) ((hbd x).1 hx)
        exact ⟨⟨x, hx⟩, hD₁ x⟩
    rw [hr]
    exact (hconv.inter convex_setOf_zero_lt_apply_zero).isPreconnected
  -- `μ` is a unit multiple of the orientation of Euclidean space
  have hchart : ∀ y : ↥(boundary n M)ᶜ,
      ∃ e : OpenPartialHomeomorph ↥(boundary n M)ᶜ (EuclideanSpace ℝ (Fin n)), y ∈ e.source :=
    fun y => ⟨hb.toOpenPartialHomeomorph _, mem_univ y⟩
  have hI2 : T2Space ↥(boundary n M)ᶜ := hb.isEmbedding.t2Space
  obtain ⟨e, he⟩ := hchart y₀
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R e he
    finrank_euclideanSpace_fin
  obtain ⟨u₁, hu₁⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ _).1
    (μ.toFun y₀).span_eq_top
  obtain ⟨u₂, hu₂⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ _).1
    (ω₁.toFun y₀).span_eq_top
  have hu : (μ.toFun y₀).val = ((u₁ * u₂⁻¹ : Rˣ) : R) • (ω₁.toFun y₀).val := by
    rw [hu₁, hu₂, smul_smul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  have hall : ∀ y, (μ.toFun y).val = ((u₁ * u₂⁻¹ : Rˣ) : R) • (ω₁.toFun y).val :=
    IsLocallyConsistent.eq_of_eq hchart μ.isLocallyConsistent
      (ω₁.isLocallyConsistent.smul _) hu
  -- the orientation of `N`
  obtain ⟨ν, hν⟩ := ROrientation.exists_of_isLocallyConsistent
    (fun q => ((u₁ * u₂⁻¹ : Rˣ) : R) • (ω.toFun q).val)
    (fun q => by
      rw [Submodule.span_singleton_smul_eq (u₁ * u₂⁻¹).isUnit]
      exact (ω.toFun q).span_eq_top)
    (ω.isLocallyConsistent.smul _)
  -- the mirror image of the first copy
  have key : ∀ (f : ↥(boundary n M)ᶜ → EuclideanSpace ℝ (Fin n)) (hf : Continuous f)
      (hfi : Function.Injective f), f = (fun y => reflect n (D (j₁ y.1))) →
      ∀ y, (homologyAlong.map R f hf hfi y n).hom (ω₁.toFun y).val =
        -(νE.toFun (f y)).val := by
    rintro f hf hfi rfl y
    have h1 := homologyAlong.map_map R (D ∘ (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
      hb.continuous hb.injective (reflect n) (continuous_reflect n) (reflect_injective n) y n
      (ω₁.toFun y).val
    have h2 := homologyAlong.map_map R (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M))
      ho₁.continuous ho₁.injective D hD.continuous hD.injective y n (ω₁.toFun y).val
    have h3 : (homologyAlong.map R (D ∘ (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
        hb.continuous hb.injective y n).hom (ω₁.toFun y).val = (νE.toFun (D (j₁ y.1))).val :=
      h2.symm.trans ((congrArg _ (hω₁ y)).trans (hω (j₁ y.1)))
    exact h1.symm.trans ((congrArg _ h3).trans (νE.map_reflect _))
  refine ⟨ν, fun x => ?_, fun x => ?_⟩
  · rw [hν, hall x, map_smul, hω₁ x]
    rfl
  · rw [hν, hall x, map_smul, ← smul_neg]
    congr 1
    apply homologyAlong.map_injective D hD (j₂ x.1) n
    rw [map_neg, hω (j₂ x.1)]
    refine (AlgebraicTopology.homologyAlong.map_map R _ hc₂ hi₂ D hD.continuous hD.injective x n
      _).trans ?_
    exact key _ _ _ (funext fun y => by
      change D (j₂ y.1) = reflect n (D (j₁ y.1))
      rw [hD₂, hD₁]) x

end Convex

section Glued

variable {R : Type} [CommRing R] {n : ℕ} [NeZero n] {M N : Type} [TopologicalSpace M]
  [TopologicalSpace N] [T2Space M] [RegularSpace M] {j₁ j₂ : M → N}

/-- **The class of the double near a boundary point.**  Let `M` be a regular Hausdorff space, `μ`
an `R`-orientation of its interior and `N` a space glued from two closed copies of `M` along the
boundary.  Every boundary point has an open neighbourhood `U` in `N` with a class of
`H_n(N | U; R)` which restricts to the image of `μ` at the interior points of the first copy in
`U`, and to the negative of the image of `μ` at the interior points of the second copy. -/
theorem ROrientation.exists_class_of_glued_of_mem_boundary
    (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂) (hc : range j₁ ∪ range j₂ = univ)
    (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary n M)
    (hc₁ : Continuous (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hi₁ : Function.Injective (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hc₂ : Continuous (j₂ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hi₂ : Function.Injective (j₂ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (μ : ROrientation R n ↥(boundary n M)ᶜ) {x₀ : M} (hx₀ : x₀ ∈ boundary n M) :
    ∃ U : Set N, IsOpen U ∧ j₁ x₀ ∈ U ∧ ∃ z : homologyAlong R U n,
      (∀ (y : ↥(boundary n M)ᶜ) (hy : j₁ y.1 ∈ U),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom z =
          (homologyAlong.map R _ hc₁ hi₁ y n).hom (μ.toFun y).val) ∧
      ∀ (y : ↥(boundary n M)ᶜ) (hy : j₂ y.1 ∈ U),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom z =
          -(homologyAlong.map R _ hc₂ hi₂ y n).hom (μ.toFun y).val := by
  obtain ⟨Φ, hΦ, -⟩ := hx₀
  obtain ⟨V, hV, hVt⟩ := (DoubleModels.isClosedEmbedding_halfSpace_val
    n).isEmbedding.isInducing.isOpen_iff.1 Φ.open_target
  have hcV : (Φ x₀).1 ∈ V := by
    have h := Φ.map_source hΦ
    rw [← hVt] at h
    exact h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV _ hcV
  have hB : IsOpen ((fun h : EuclideanHalfSpace n => (h.1 : EuclideanSpace ℝ (Fin n))) ⁻¹'
      Metric.ball (Φ x₀).1 r) :=
    Metric.isOpen_ball.preimage (DoubleModels.isClosedEmbedding_halfSpace_val n).continuous
  have hBt : ∀ h : EuclideanHalfSpace n, h.1 ∈ Metric.ball (Φ x₀).1 r → h ∈ Φ.target :=
    fun h hh => hVt ▸ hball hh
  -- the chart over a ball about the image of the point
  let Φ' : OpenPartialHomeomorph M (EuclideanHalfSpace n) :=
    Φ.trans (OpenPartialHomeomorph.ofSet _ hB)
  have hO : IsOpen Φ'.source := Φ'.open_source
  have hx₀O : x₀ ∈ Φ'.source := ⟨hΦ, Metric.mem_ball_self hr⟩
  have hφ : IsOpenEmbedding (Φ'.source.domRestrict Φ') := Φ'.isOpenEmbedding_restrict
  have hrange : range (fun y : ↥Φ'.source =>
      ((Φ'.source.domRestrict Φ' y).1 : EuclideanSpace ℝ (Fin n))) =
      {v | 0 ≤ v 0} ∩ Metric.ball (Φ x₀).1 r := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(Φ y.1).2, y.2.2⟩
    · rintro ⟨hv0, hvr⟩
      have hvt : (⟨v, hv0⟩ : EuclideanHalfSpace n) ∈ Φ.target := hBt ⟨v, hv0⟩ hvr
      exact ⟨⟨Φ.symm ⟨v, hv0⟩, Φ.map_target hvt, by
        change (Φ (Φ.symm ⟨v, hv0⟩)).1 ∈ Metric.ball (Φ x₀).1 r
        rw [Φ.right_inv hvt]
        exact hvr⟩, congrArg Subtype.val (Φ.right_inv hvt)⟩
  have hconv : Convex ℝ (range fun y : ↥Φ'.source =>
      ((Φ'.source.domRestrict Φ' y).1 : EuclideanSpace ℝ (Fin n))) := by
    rw [hrange]
    refine Convex.inter ?_ (convex_ball _ _)
    intro a ha b hb s t hs ht _
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
    exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
  -- the two copies of the chart domain
  have hN₀ : IsOpen (j₁ '' Φ'.source ∪ j₂ '' Φ'.source) :=
    GluedCopies.isOpen_image_union_image h₁ h₂ hc (fun x y h => ((hj x y).1 h).1) hO
  have memO₁ : ∀ x, j₁ x ∈ j₁ '' Φ'.source ∪ j₂ '' Φ'.source → x ∈ Φ'.source := by
    rintro x (⟨o, ho, h⟩ | ⟨o, ho, h⟩)
    · exact h₁.injective h ▸ ho
    · exact ((hj x o).1 h.symm).1 ▸ ho
  have memO₂ : ∀ x, j₂ x ∈ j₁ '' Φ'.source ∪ j₂ '' Φ'.source → x ∈ Φ'.source := by
    rintro x (⟨o, ho, h⟩ | ⟨o, ho, h⟩)
    · exact ((hj o x).1 h).1 ▸ ho
    · exact h₂.injective h ▸ ho
  let k₁ : ↥Φ'.source → ↥(j₁ '' Φ'.source ∪ j₂ '' Φ'.source) :=
    fun y => ⟨j₁ y.1, Or.inl ⟨y.1, y.2, rfl⟩⟩
  let k₂ : ↥Φ'.source → ↥(j₁ '' Φ'.source ∪ j₂ '' Φ'.source) :=
    fun y => ⟨j₂ y.1, Or.inr ⟨y.1, y.2, rfl⟩⟩
  have hk₁ : IsClosedEmbedding k₁ := by
    refine ⟨(h₁.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _
      fun y => Or.inl ⟨y.1, y.2, rfl⟩, ?_⟩
    have hr : range k₁ = Subtype.val ⁻¹' range j₁ := by
      ext w
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y.1, rfl⟩
      · rintro ⟨x, hx⟩
        have hxO : x ∈ Φ'.source := memO₁ x (hx ▸ w.2)
        exact ⟨⟨x, hxO⟩, Subtype.ext hx⟩
    rw [hr]
    exact h₁.isClosed_range.preimage continuous_subtype_val
  have hk₂ : IsClosedEmbedding k₂ := by
    refine ⟨(h₂.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _
      fun y => Or.inr ⟨y.1, y.2, rfl⟩, ?_⟩
    have hr : range k₂ = Subtype.val ⁻¹' range j₂ := by
      ext w
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y.1, rfl⟩
      · rintro ⟨x, hx⟩
        have hxO : x ∈ Φ'.source := memO₂ x (hx ▸ w.2)
        exact ⟨⟨x, hxO⟩, Subtype.ext hx⟩
    rw [hr]
    exact h₂.isClosed_range.preimage continuous_subtype_val
  have hcover : range k₁ ∪ range k₂ = univ := by
    refine eq_univ_of_forall fun w => ?_
    rcases w.2 with ⟨o, ho, h⟩ | ⟨o, ho, h⟩
    · exact Or.inl ⟨⟨o, ho⟩, Subtype.ext h⟩
    · exact Or.inr ⟨⟨o, ho⟩, Subtype.ext h⟩
  have hbO : boundary n ↥Φ'.source = Subtype.val ⁻¹' boundary n M :=
    boundary_subtype_of_isOpen hO
  have hbO' : ∀ y : ↥Φ'.source, y ∈ boundary n ↥Φ'.source ↔ y.1 ∈ boundary n M := fun y => by
    rw [hbO]
    rfl
  have hk : ∀ x y, k₁ x = k₂ y ↔ x = y ∧ x ∈ boundary n ↥Φ'.source := by
    intro x y
    rw [Subtype.ext_iff, hbO', Subtype.ext_iff]
    exact hj x.1 y.1
  -- the orientation of the interior of the chart domain
  let ι : ↥(boundary n ↥Φ'.source)ᶜ → ↥(boundary n M)ᶜ :=
    fun s => ⟨s.1.1, fun h => s.2 ((hbO' s.1).2 h)⟩
  have hιc : Continuous ι :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hι : IsOpenEmbedding ι := by
    have hvv : IsEmbedding fun s : ↥(boundary n ↥Φ'.source)ᶜ => (s.1.1 : M) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    refine ⟨IsEmbedding.of_comp hιc continuous_subtype_val hvv, ?_⟩
    have hr : range ι = Subtype.val ⁻¹' Φ'.source := by
      ext y
      constructor
      · rintro ⟨s, rfl⟩
        exact s.1.2
      · intro hy
        exact ⟨⟨⟨y.1, hy⟩, fun h => y.2 ((hbO' _).1 h)⟩, rfl⟩
    rw [hr]
    exact hO.preimage continuous_subtype_val
  obtain ⟨μ₀, hμ₀⟩ := ROrientation.exists_map_eq ι hι μ
  obtain ⟨ν₀, hν₁, hν₂⟩ := ROrientation.exists_of_glued_of_convex _ hφ hconv hk₁ hk₂ hcover hk
    (hk₁.continuous.comp continuous_subtype_val) (hk₁.injective.comp Subtype.val_injective)
    (hk₂.continuous.comp continuous_subtype_val) (hk₂.injective.comp Subtype.val_injective) μ₀
  -- the class near the point
  obtain ⟨G, hG⟩ := homologyAlong.exists_family_map_eq
    (Subtype.val : ↥(j₁ '' Φ'.source ∪ j₂ '' Φ'.source) → N) continuous_subtype_val
    Subtype.val_injective (fun w => (ν₀.toFun w).val)
  obtain ⟨U, hU, hpU, z, hz⟩ := ν₀.isLocallyConsistent.exists_of_map_eq Subtype.val
    hN₀.isOpenEmbedding_subtypeVal hG ⟨j₁ x₀, Or.inl ⟨x₀, hx₀O, rfl⟩⟩
  refine ⟨U ∩ (j₁ '' Φ'.source ∪ j₂ '' Φ'.source), hU.inter hN₀,
    ⟨hpU, Or.inl ⟨x₀, hx₀O, rfl⟩⟩, (homologyAlong.restrict R inter_subset_left n).hom z,
    fun y hy => ?_, fun y hy => ?_⟩
  · rw [homologyAlong.restrict_restrict, hz _ hy.1]
    have hyO : y.1 ∈ Φ'.source := memO₁ y.1 hy.2
    let s : ↥(boundary n ↥Φ'.source)ᶜ :=
      ⟨⟨y.1, hyO⟩, fun h => y.2 ((hbO' _).1 h)⟩
    have e1 := hG (k₁ s.1)
    have e2 := hν₁ s
    have e3 := hμ₀ s
    have e4 := homologyAlong.map_map R (k₁ ∘ Subtype.val)
      (hk₁.continuous.comp continuous_subtype_val) (hk₁.injective.comp Subtype.val_injective)
      Subtype.val continuous_subtype_val Subtype.val_injective s n (μ₀.toFun s).val
    have e5 := homologyAlong.map_map R ι hι.continuous hι.injective
      (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)) hc₁ hi₁ s n (μ₀.toFun s).val
    exact e1.symm.trans ((congrArg _ e2.symm).trans (e4.trans (e5.symm.trans (congrArg _ e3))))
  · rw [homologyAlong.restrict_restrict, hz _ hy.1]
    have hyO : y.1 ∈ Φ'.source := memO₂ y.1 hy.2
    let s : ↥(boundary n ↥Φ'.source)ᶜ :=
      ⟨⟨y.1, hyO⟩, fun h => y.2 ((hbO' _).1 h)⟩
    have e1 := hG (k₂ s.1)
    have e2 : (ν₀.toFun (k₂ s.1)).val = -(homologyAlong.map R (k₂ ∘ Subtype.val)
        (hk₂.continuous.comp continuous_subtype_val)
        (hk₂.injective.comp Subtype.val_injective) s n).hom (μ₀.toFun s).val := by
      rw [hν₂ s, neg_neg]
    have e3 := hμ₀ s
    have e4 := homologyAlong.map_map R (k₂ ∘ Subtype.val)
      (hk₂.continuous.comp continuous_subtype_val) (hk₂.injective.comp Subtype.val_injective)
      Subtype.val continuous_subtype_val Subtype.val_injective s n (μ₀.toFun s).val
    have e5 := homologyAlong.map_map R ι hι.continuous hι.injective
      (j₂ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)) hc₂ hi₂ s n (μ₀.toFun s).val
    refine e1.symm.trans ((congrArg _ e2).trans ((map_neg _ _).trans (congrArg Neg.neg ?_)))
    exact e4.trans (e5.symm.trans (congrArg _ e3))

/-- **The orientation of the double exists.**  Let `M` be a regular Hausdorff manifold with
boundary, `μ` an `R`-orientation of its interior, and `N` a space glued from two closed copies of
`M` along the boundary.  Over every commutative ring `R`, the space `N` has an `R`-orientation
`ν` such that the inclusion of the interior in the first copy carries `μ` to `ν` and the
inclusion in the second copy carries `μ` to `-ν`. -/
theorem ROrientation.exists_of_glued
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ Φ.source)
    (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂) (hc : range j₁ ∪ range j₂ = univ)
    (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary n M)
    (hc₁ : Continuous (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hi₁ : Function.Injective (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hc₂ : Continuous (j₂ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (hi₂ : Function.Injective (j₂ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)))
    (μ : ROrientation R n ↥(boundary n M)ᶜ) :
    ∃ ν : ROrientation R n N,
      (∀ x, (homologyAlong.map R _ hc₁ hi₁ x n).hom (μ.toFun x).val = (ν.toFun (j₁ x)).val) ∧
      ∀ x, (homologyAlong.map R _ hc₂ hi₂ x n).hom (μ.toFun x).val = -(ν.toFun (j₂ x)).val := by
  have hN2 : T2Space N := GluedCopies.t2Space h₁ h₂ hc fun x y h => ((hj x y).1 h).1
  have hN := exists_chart_of_glued hM h₁ h₂ hc hj
  have ho₁ := GluedCopies.isOpenEmbedding_comp_val h₁ h₂ hc hj
  have ho₂ := GluedCopies.isOpenEmbedding_comp_val' h₁ h₂ hc hj
  -- the interior points of the two copies are dense
  have hd := dense_compl_boundary_of_forall_exists_chart hM
  have hD : Dense (j₁ '' (boundary n M)ᶜ ∪ j₂ '' (boundary n M)ᶜ) := by
    intro q
    have hq : q ∈ range j₁ ∪ range j₂ := hc ▸ mem_univ q
    rcases hq with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine closure_mono subset_union_left
        (image_closure_subset_closure_image h₁.continuous ⟨x, ?_, rfl⟩)
      rw [hd.closure_eq]
      exact mem_univ x
    · refine closure_mono subset_union_right
        (image_closure_subset_closure_image h₂.continuous ⟨x, ?_, rfl⟩)
      rw [hd.closure_eq]
      exact mem_univ x
  -- a class near every point
  have hex : ∀ p : N, ∃ U : Set N, IsOpen U ∧ p ∈ U ∧ ∃ z : homologyAlong R U n,
      (∀ (y : ↥(boundary n M)ᶜ) (hy : j₁ y.1 ∈ U),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom z =
          (homologyAlong.map R _ hc₁ hi₁ y n).hom (μ.toFun y).val) ∧
      ∀ (y : ↥(boundary n M)ᶜ) (hy : j₂ y.1 ∈ U),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom z =
          -(homologyAlong.map R _ hc₂ hi₂ y n).hom (μ.toFun y).val := by
    intro p
    have hp : p ∈ range j₁ ∪ range j₂ := hc ▸ mem_univ p
    have hcases : (∃ x ∈ boundary n M, j₁ x = p) ∨ (∃ y : ↥(boundary n M)ᶜ, j₁ y.1 = p) ∨
        ∃ y : ↥(boundary n M)ᶜ, j₂ y.1 = p := by
      rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · by_cases hx : x ∈ boundary n M
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr (Or.inl ⟨⟨x, hx⟩, rfl⟩)
      · by_cases hx : x ∈ boundary n M
        · exact Or.inl ⟨x, hx, (hj x x).2 ⟨rfl, hx⟩⟩
        · exact Or.inr (Or.inr ⟨⟨x, hx⟩, rfl⟩)
    rcases hcases with ⟨x, hx, rfl⟩ | ⟨y₀, rfl⟩ | ⟨y₀, rfl⟩
    · exact ROrientation.exists_class_of_glued_of_mem_boundary h₁ h₂ hc hj hc₁ hi₁ hc₂ hi₂ μ hx
    · obtain ⟨F, hF⟩ := homologyAlong.exists_family_map_eq
        (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)) hc₁ hi₁ (fun y => (μ.toFun y).val)
      obtain ⟨U, hU, hpU, z, hz⟩ := μ.isLocallyConsistent.exists_of_map_eq _ ho₁ hF y₀
      refine ⟨U ∩ range (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)),
        hU.inter ho₁.isOpen_range, ⟨hpU, y₀, rfl⟩,
        (homologyAlong.restrict R inter_subset_left n).hom z, fun y hy => ?_, fun y hy => ?_⟩
      · rw [homologyAlong.restrict_restrict, hz _ hy.1]
        exact (hF y).symm
      · obtain ⟨y', hy'⟩ := hy.2
        exact absurd ((hj y'.1 y.1).1 hy').2 y'.2
    · obtain ⟨F, hF⟩ := homologyAlong.exists_family_map_eq
        (j₂ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)) hc₂ hi₂ (fun y => -(μ.toFun y).val)
      obtain ⟨U, hU, hpU, z, hz⟩ := μ.isLocallyConsistent.neg.exists_of_map_eq _ ho₂ hF y₀
      refine ⟨U ∩ range (j₂ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)),
        hU.inter ho₂.isOpen_range, ⟨hpU, y₀, rfl⟩,
        (homologyAlong.restrict R inter_subset_left n).hom z, fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨y', hy'⟩ := hy.2
        exact absurd ((hj y.1 y'.1).1 hy'.symm).2 y.2
      · rw [homologyAlong.restrict_restrict, hz _ hy.1, ← map_neg]
        exact (hF y).symm
  -- two such classes agree at every point of both neighbourhoods
  have huniq : ∀ (p : N) (U U' : Set N) (hU : IsOpen U) (hU' : IsOpen U') (hp : p ∈ U)
      (hp' : p ∈ U') (z : homologyAlong R U n) (z' : homologyAlong R U' n),
      (∀ (y : ↥(boundary n M)ᶜ) (hy : j₁ y.1 ∈ U),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom z =
          (homologyAlong.map R _ hc₁ hi₁ y n).hom (μ.toFun y).val) →
      (∀ (y : ↥(boundary n M)ᶜ) (hy : j₂ y.1 ∈ U),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom z =
          -(homologyAlong.map R _ hc₂ hi₂ y n).hom (μ.toFun y).val) →
      (∀ (y : ↥(boundary n M)ᶜ) (hy : j₁ y.1 ∈ U'),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom z' =
          (homologyAlong.map R _ hc₁ hi₁ y n).hom (μ.toFun y).val) →
      (∀ (y : ↥(boundary n M)ᶜ) (hy : j₂ y.1 ∈ U'),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom z' =
          -(homologyAlong.map R _ hc₂ hi₂ y n).hom (μ.toFun y).val) →
      (homologyAlong.restrict R (singleton_subset_iff.2 hp) n).hom z =
        (homologyAlong.restrict R (singleton_subset_iff.2 hp') n).hom z' := by
    intro p U U' hU hU' hp hp' z z' hz₁ hz₂ hz₁' hz₂'
    obtain ⟨Ψ, hΨ⟩ := hN p
    have hmem : {y | y ∈ U ∧ y ∈ U' ∧ ∀ (hy₁ : y ∈ U) (hy₂ : y ∈ U'),
        ((homologyAlong.restrict R (singleton_subset_iff.2 hy₁) n).hom z =
            (homologyAlong.restrict R (singleton_subset_iff.2 hy₂) n).hom z' ↔
          (homologyAlong.restrict R (singleton_subset_iff.2 (mem_of_mem_nhds (hU.mem_nhds hp)))
              n).hom z =
            (homologyAlong.restrict R (singleton_subset_iff.2 (mem_of_mem_nhds (hU'.mem_nhds hp')))
              n).hom z')} ∈ 𝓝 p := by
      filter_upwards [homologyAlong.eventually_restrict_eq_iff R Ψ hΨ (hU.mem_nhds hp)
        (hU'.mem_nhds hp') z z', hU.mem_nhds hp, hU'.mem_nhds hp'] with y hy h1 h2
      exact ⟨h1, h2, hy⟩
    obtain ⟨y, hyD, hy₁, hy₂, hy⟩ := hD.inter_nhds_nonempty hmem
    refine (hy hy₁ hy₂).1 ?_
    rcases hyD with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact (hz₁ ⟨x, hx⟩ hy₁).trans (hz₁' ⟨x, hx⟩ hy₂).symm
    · exact (hz₂ ⟨x, hx⟩ hy₁).trans (hz₂' ⟨x, hx⟩ hy₂).symm
  -- the family of the values of the classes
  choose U hUo hpU z hz₁ hz₂ using hex
  have hfam : ∀ (p q : N) (hq : q ∈ U p),
      (homologyAlong.restrict R (singleton_subset_iff.2 hq) n).hom (z p) =
        (homologyAlong.restrict R (singleton_subset_iff.2 (hpU q)) n).hom (z q) := fun p q hq =>
    huniq q (U p) (U q) (hUo p) (hUo q) hq (hpU q) (z p) (z q) (hz₁ p) (hz₂ p) (hz₁ q) (hz₂ q)
  have hcons : IsLocallyConsistent R n fun p : N =>
      (homologyAlong.restrict R (singleton_subset_iff.2 (hpU p)) n).hom (z p) := fun p =>
    ⟨U p, hUo p, hpU p, z p, fun q hq => hfam p q hq⟩
  have hgen : ∀ p : N, Submodule.span R
      {(homologyAlong.restrict R (singleton_subset_iff.2 (hpU p)) n).hom (z p)} = ⊤ := by
    intro p
    obtain ⟨Ψ, hΨ⟩ := hN p
    obtain ⟨A, hA, hAU, hiso⟩ := homologyAlong.exists_mem_nhds_subset_isIso_restrict R Ψ hΨ
      ((hUo p).mem_nhds (hpU p))
    obtain ⟨q, hqD, hqA⟩ := hD.inter_nhds_nonempty hA
    have hbij : ∀ y (hy : y ∈ A),
        Function.Bijective (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom := by
      intro y hy
      have := hiso y hy n
      exact CategoryTheory.ConcreteCategory.bijective_of_isIso _
    have hq : Submodule.span R
        {(homologyAlong.restrict R (singleton_subset_iff.2 (hAU hqA)) n).hom (z p)} = ⊤ := by
      rcases hqD with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [hz₁ p ⟨x, hx⟩ (hAU hqA)]
        exact (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map R _ ho₁ ⟨x, hx⟩ n)
          _).2 (μ.toFun _).span_eq_top
      · rw [hz₂ p ⟨x, hx⟩ (hAU hqA)]
        exact (span_singleton_apply_eq_top_iff (LinearEquiv.neg R).toLinearMap
          (LinearEquiv.neg R).bijective _).2 ((span_singleton_apply_eq_top_iff _
            (homologyAlong.bijective_map R _ ho₂ ⟨x, hx⟩ n) _).2 (μ.toFun _).span_eq_top)
    have hzA : Submodule.span R {(homologyAlong.restrict R hAU n).hom (z p)} = ⊤ := by
      refine (span_singleton_apply_eq_top_iff _ (hbij q hqA) _).1 ?_
      rw [homologyAlong.restrict_restrict]
      exact hq
    have hzp := (span_singleton_apply_eq_top_iff _ (hbij p (mem_of_mem_nhds hA)) _).2 hzA
    rw [homologyAlong.restrict_restrict] at hzp
    exact hzp
  obtain ⟨ν, hν⟩ := ROrientation.exists_of_isLocallyConsistent _ hgen hcons
  refine ⟨ν, fun x => ?_, fun x => ?_⟩
  · rw [hν]
    exact (hz₁ (j₁ x.1) x (hpU _)).symm
  · rw [hν, hz₂ (j₂ x.1) x (hpU _), neg_neg]

end Glued

end TopManifold
