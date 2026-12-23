/-
Attaching a boundary plane to a cusped hyperbolic 3-manifold.
-/
import Canon.Lemmas.Topology.GluedSpace
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Manifold3.GeometricPieces
import Canon.Lemmas.Manifold3.SeifertBoundary
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# A boundary plane for a cusped hyperbolic manifold

A complete hyperbolic 3-manifold `X` with a cusp, a closed copy of `S¹ × S¹ × [1, ∞)`, is the
complement of the boundary in a connected Hausdorff space whose boundary is a plane: the closed
half-space `{x ∈ ℝ³ | 0 ≤ x₀}` is glued to `X` along a copy of the upper half-space that runs out
into the cusp, so that the result is Hausdorff. Such a space has no Seifert fibration, since its
boundary is not a union of circles; it is an example of a space with hyperbolic interior that is
not Seifert fibred.

## Main statements

* `GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding`, `GluedSpace.boundary_eq_of_isOpenEmbedding`,
  `GluedSpace.connectedSpace_of_nonempty`: gluing two spaces along a common open subspace.
* `Hyperbolic.UpperHalfSpace.toHalfSpace`: the upper half-space as the complement of the boundary
  of the closed half-space.
* `Manifold3.t2Space_glued_halfSpace`: a criterion for the glued space to be Hausdorff.
* `Manifold3.not_compactSpace_glued_halfSpace`: the glued space is not compact.
* `Manifold3.cuspChart`, `Manifold3.isOpenEmbedding_cuspChart`: the copy of the upper half-space
  inside a cusp.
* `Manifold3.nonempty_homeomorph_boundary_glued_cuspChart`,
  `Manifold3.nonempty_homeomorph_compl_boundary_glued_cuspChart`,
  `Manifold3.isEmpty_seifertFibration_glued_cuspChart`: the half-space glued into a cusp of `X`
  gives a space whose boundary is a plane, with `X` as the complement of the boundary, and which
  has no Seifert fibration.
* `Manifold3.exists_boundary_plane`: the space with boundary a plane whose interior is `X`.
-/

open Set Topology Metric Function

namespace GluedSpace

universe u v w

variable {A : Type u} {B : Type v} {N : Type w} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace N] {a : N → A} {b : N → B}

/-- Gluing along open embeddings: the first piece is an open subspace of the glued space. -/
theorem isOpenEmbedding_inl_of_isOpenEmbedding (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) :
    IsOpenEmbedding (inl a b) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_inl
    (inl_injective ha.injective hb.injective) fun U hU => ?_
  rw [isOpen_iff]
  constructor
  · rw [(inl_injective ha.injective hb.injective).preimage_image]
    exact hU
  · have h : inr a b ⁻¹' (inl a b '' U) = b '' (a ⁻¹' U) := by
      ext z
      constructor
      · rintro ⟨x, hx, hxz⟩
        obtain ⟨y, rfl, rfl⟩ := (inl_eq_inr_iff ha.injective hb.injective).1 hxz
        exact ⟨y, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨a y, hy, inl_seam y⟩
    rw [h]
    exact hb.isOpenMap _ (hU.preimage ha.continuous)

/-- Gluing along open embeddings: the second piece is an open subspace of the glued space. -/
theorem isOpenEmbedding_inr_of_isOpenEmbedding (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) :
    IsOpenEmbedding (inr a b) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_inr
    (inr_injective ha.injective hb.injective) fun V hV => ?_
  rw [isOpen_iff]
  constructor
  · have h : inl a b ⁻¹' (inr a b '' V) = a '' (b ⁻¹' V) := by
      ext x
      constructor
      · rintro ⟨z, hz, hzx⟩
        obtain ⟨y, rfl, rfl⟩ := (inl_eq_inr_iff ha.injective hb.injective).1 hzx.symm
        exact ⟨y, hz, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨b y, hy, (inl_seam y).symm⟩
    rw [h]
    exact ha.isOpenMap _ (hV.preimage hb.continuous)
  · rw [(inr_injective ha.injective hb.injective).preimage_image]
    exact hV

omit [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace N] in
/-- A point of the second piece lies in the first piece exactly when it lies on the seam. -/
theorem inr_mem_range_inl_iff (ha : Injective a) (hb : Injective b) {z : B} :
    inr a b z ∈ range (inl a b) ↔ z ∈ range b := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, -, rfl⟩ := (inl_eq_inr_iff ha hb).1 hx
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨a y, inl_seam y⟩

/-- The boundary of a space glued from two pieces along open embeddings is the union of the
boundaries of the pieces. -/
theorem boundary_eq_of_isOpenEmbedding {n : ℕ} [NeZero n] (ha : IsOpenEmbedding a)
    (hb : IsOpenEmbedding b) :
    TopManifold.boundary n (GluedSpace a b) =
      inl a b '' TopManifold.boundary n A ∪ inr a b '' TopManifold.boundary n B := by
  ext x
  rcases exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (isOpenEmbedding_inl_of_isOpenEmbedding ha hb)]
    constructor
    · exact fun h => Or.inl ⟨p, h, rfl⟩
    · rintro (⟨p', hp', h⟩ | ⟨q, hq, h⟩)
      · rwa [← inl_injective ha.injective hb.injective h]
      · obtain ⟨y, rfl, rfl⟩ := (inl_eq_inr_iff ha.injective hb.injective).1 h.symm
        rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding ha]
        rwa [TopManifold.mem_boundary_iff_of_isOpenEmbedding hb] at hq
  · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (isOpenEmbedding_inr_of_isOpenEmbedding ha hb)]
    constructor
    · exact fun h => Or.inr ⟨q, h, rfl⟩
    · rintro (⟨p, hp, h⟩ | ⟨q', hq', h⟩)
      · obtain ⟨y, rfl, rfl⟩ := (inl_eq_inr_iff ha.injective hb.injective).1 h
        rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hb]
        rwa [TopManifold.mem_boundary_iff_of_isOpenEmbedding ha] at hp
      · rwa [← inr_injective ha.injective hb.injective h]

omit [TopologicalSpace N] in
/-- A space glued from two connected pieces along a nonempty seam is connected. -/
theorem connectedSpace_of_nonempty [ConnectedSpace A] [ConnectedSpace B] [Nonempty N] :
    ConnectedSpace (GluedSpace a b) := by
  obtain ⟨y⟩ := ‹Nonempty N›
  have h1 : IsConnected (range (inl a b)) := isConnected_range continuous_inl
  have h2 : IsConnected (range (inr a b)) := isConnected_range continuous_inr
  have h : IsConnected (range (inl a b) ∪ range (inr a b)) :=
    IsConnected.union ⟨inl a b (a y), ⟨a y, rfl⟩, ⟨b y, (inl_seam y).symm⟩⟩ h1 h2
  have huniv : range (inl a b) ∪ range (inr a b) = univ := by
    ext x
    simp only [mem_union, mem_range, mem_univ, iff_true]
    rcases exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨q, rfl⟩
  rw [huniv] at h
  exact connectedSpace_iff_univ.2 h

end GluedSpace

namespace Hyperbolic

namespace UpperHalfSpace

/-- The upper half-space as a subset of the closed half-space `{x ∈ ℝ³ | 0 ≤ x₀}`: the point
`(z, t)` goes to `(t, re z, im z)`. -/
noncomputable def toHalfSpace (p : UpperHalfSpace) : EuclideanHalfSpace 3 :=
  ⟨WithLp.toLp 2 ![p.t, p.z.re, p.z.im], p.t_pos.le⟩

/-- The inclusion of the upper half-space into the closed half-space is continuous. -/
theorem continuous_toHalfSpace : Continuous toHalfSpace := by
  have h1 : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  have h2 : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h1
  · exact Complex.continuous_re.comp h2
  · exact Complex.continuous_im.comp h2

/-- The upper half-space fills the points of positive first coordinate of the closed
half-space. -/
theorem range_toHalfSpace : range toHalfSpace = {x : EuclideanHalfSpace 3 | 0 < x.1 0} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact p.t_pos
  · intro hx
    refine ⟨mk ⟨x.1 1, x.1 2⟩ (x.1 0) hx, Subtype.ext ?_⟩
    ext i
    fin_cases i <;> rfl

/-- The upper half-space is an open subset of the closed half-space. -/
theorem isOpenEmbedding_toHalfSpace : IsOpenEmbedding toHalfSpace := by
  have hψ : Continuous fun x : EuclideanHalfSpace 3 => ((⟨x.1 1, x.1 2⟩ : ℂ), x.1 0) := by
    have h : (fun x : EuclideanHalfSpace 3 => (⟨x.1 1, x.1 2⟩ : ℂ)) =
        fun x => (x.1 1 : ℂ) + (x.1 2 : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp
    refine Continuous.prodMk ?_ (by fun_prop)
    rw [h]
    fun_prop
  have hcomp : (fun x : EuclideanHalfSpace 3 => ((⟨x.1 1, x.1 2⟩ : ℂ), x.1 0)) ∘ toHalfSpace =
      coords := by
    funext p
    rfl
  refine ⟨IsEmbedding.of_comp continuous_toHalfSpace hψ ?_, ?_⟩
  · rw [hcomp]
    exact isOpenEmbedding_coords.isEmbedding
  · rw [range_toHalfSpace]
    exact isOpen_lt continuous_const (by fun_prop)

/-- The complement of the upper half-space in the closed half-space is the boundary. -/
theorem range_toHalfSpace_eq_compl_boundary :
    range toHalfSpace = (TopManifold.boundary 3 (EuclideanHalfSpace 3))ᶜ := by
  rw [range_toHalfSpace, TopManifold.boundary_halfSpace]
  ext x
  have := x.2
  simp only [mem_ofPred_eq, mem_compl_iff]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne x.2 (Ne.symm h)⟩

end UpperHalfSpace

end Hyperbolic

namespace Manifold3

universe u

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The boundary of the closed half-space of dimension three is a plane. -/
theorem nonempty_homeomorph_boundary_halfSpace :
    Nonempty (↥(TopManifold.boundary 3 (EuclideanHalfSpace 3)) ≃ₜ ℂ) := by
  have hmem : ∀ x : ↥(TopManifold.boundary 3 (EuclideanHalfSpace 3)), x.1.1 0 = 0 := fun x =>
    (Set.ext_iff.1 TopManifold.boundary_halfSpace x.1).1 x.2
  have h : (fun x : ↥(TopManifold.boundary 3 (EuclideanHalfSpace 3)) =>
      (⟨x.1.1 1, x.1.1 2⟩ : ℂ)) = fun x => (x.1.1 1 : ℂ) + (x.1.1 2 : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp
  refine ⟨
    { toFun := fun x => ⟨x.1.1 1, x.1.1 2⟩
      invFun := fun z => ⟨⟨WithLp.toLp 2 ![0, z.re, z.im], le_rfl⟩, by
        rw [TopManifold.boundary_halfSpace]
        rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        ext i
        fin_cases i
        · exact (hmem x).symm
        · rfl
        · rfl
      right_inv := fun z => rfl
      continuous_toFun := by
        rw [h]
        fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_const
        · exact Complex.continuous_re
        · exact Complex.continuous_im }⟩

section Glued

variable {X : Type u} [TopologicalSpace X] {a : UpperHalfSpace → X}

/-- Gluing the closed half-space to a space without boundary along an open copy of the upper
half-space: the boundary of the result is the boundary plane of the half-space. -/
theorem boundary_glued_halfSpace (ha : IsOpenEmbedding a) (hX : TopManifold.boundary 3 X = ∅) :
    TopManifold.boundary 3 (GluedSpace a toHalfSpace) =
      GluedSpace.inr a toHalfSpace '' TopManifold.boundary 3 (EuclideanHalfSpace 3) := by
  rw [GluedSpace.boundary_eq_of_isOpenEmbedding ha isOpenEmbedding_toHalfSpace, hX, image_empty,
    empty_union]

/-- Gluing the closed half-space to a space without boundary along an open copy of the upper
half-space: the complement of the boundary of the result is the first piece. -/
theorem compl_boundary_glued_halfSpace (ha : IsOpenEmbedding a)
    (hX : TopManifold.boundary 3 X = ∅) :
    (TopManifold.boundary 3 (GluedSpace a toHalfSpace))ᶜ =
      range (GluedSpace.inl a toHalfSpace) := by
  have hb := isOpenEmbedding_toHalfSpace
  rw [boundary_glued_halfSpace ha hX]
  ext x
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · simp only [mem_compl_iff, mem_range_self, iff_true]
    rintro ⟨q, hq, h⟩
    have hq' : q ∈ range toHalfSpace :=
      (GluedSpace.inr_mem_range_inl_iff ha.injective hb.injective).1 ⟨p, h.symm⟩
    rw [range_toHalfSpace_eq_compl_boundary] at hq'
    exact hq' hq
  · rw [GluedSpace.inr_mem_range_inl_iff ha.injective hb.injective,
      range_toHalfSpace_eq_compl_boundary, mem_compl_iff, mem_compl_iff,
      (GluedSpace.inr_injective ha.injective hb.injective).mem_set_image]

/-- Gluing the closed half-space to a space without boundary along an open copy of the upper
half-space gives a space that is not compact: its boundary is a closed subset homeomorphic to a
plane. -/
theorem not_compactSpace_glued_halfSpace (ha : IsOpenEmbedding a)
    (hX : TopManifold.boundary 3 X = ∅) : ¬ CompactSpace (GluedSpace a toHalfSpace) := by
  intro hc
  have hb := isOpenEmbedding_toHalfSpace
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  have hcl : IsClosed (TopManifold.boundary 3 (GluedSpace a toHalfSpace)) := by
    rw [← isOpen_compl_iff, compl_boundary_glued_halfSpace ha hX]
    exact hinl.isOpen_range
  have hK := hcl.isCompact
  rw [boundary_glued_halfSpace ha hX, ← hinr.isEmbedding.isCompact_iff] at hK
  obtain ⟨e⟩ := nonempty_homeomorph_boundary_halfSpace
  have h1 : CompactSpace ↥(TopManifold.boundary 3 (EuclideanHalfSpace 3)) :=
    isCompact_iff_compactSpace.mp hK
  have h2 : CompactSpace ℂ := e.compactSpace
  exact not_compactSpace_iff.mpr inferInstance h2

/-- Gluing the closed half-space to a Hausdorff space along an open copy of the upper half-space
gives a Hausdorff space, if every point of the space has a neighbourhood that the points of the
upper half-space of small height stay away from. -/
theorem t2Space_glued_halfSpace [T2Space X] (ha : IsOpenEmbedding a)
    (hP : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ ε > 0, ∀ p : UpperHalfSpace, p.t < ε → a p ∉ U) :
    T2Space (GluedSpace a toHalfSpace) := by
  have hb := isOpenEmbedding_toHalfSpace
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  have hT2 : T2Space (EuclideanHalfSpace 3) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have left : ∀ p p' : X, GluedSpace.inl a toHalfSpace p ≠ GluedSpace.inl a toHalfSpace p' →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ GluedSpace.inl a toHalfSpace p ∈ U ∧
        GluedSpace.inl a toHalfSpace p' ∈ V ∧ Disjoint U V := by
    intro p p' h
    obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := t2_separation (fun h' => h (congrArg _ h') : p ≠ p')
    exact ⟨_, _, hinl.isOpenMap _ hU, hinl.isOpenMap _ hV, ⟨p, hpU, rfl⟩, ⟨p', hpV, rfl⟩,
      (disjoint_image_iff hinl.injective).2 hUV⟩
  have mixed : ∀ (p : X) (q : EuclideanHalfSpace 3),
      GluedSpace.inl a toHalfSpace p ≠ GluedSpace.inr a toHalfSpace q →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ GluedSpace.inl a toHalfSpace p ∈ U ∧
        GluedSpace.inr a toHalfSpace q ∈ V ∧ Disjoint U V := by
    intro p q hpq
    by_cases hq : q ∈ range toHalfSpace
    · obtain ⟨y, rfl⟩ := hq
      rw [← GluedSpace.inl_seam y] at hpq ⊢
      exact left p (a y) hpq
    · have hq0 : q.1 0 = 0 := by
        rw [range_toHalfSpace] at hq
        exact le_antisymm (not_lt.1 hq) q.2
      obtain ⟨U, hU, ε, hε, hUε⟩ := hP p
      obtain ⟨U', hU'U, hU'open, hpU'⟩ := mem_nhds_iff.1 hU
      refine ⟨GluedSpace.inl a toHalfSpace '' U',
        GluedSpace.inr a toHalfSpace '' {x : EuclideanHalfSpace 3 | x.1 0 < ε},
        hinl.isOpenMap _ hU'open,
        hinr.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const), ⟨p, hpU', rfl⟩,
        ⟨q, by simp only [mem_ofPred_eq, hq0, hε], rfl⟩, ?_⟩
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
      obtain ⟨y, rfl, rfl⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 heq.symm
      exact hUε y hz (hU'U hx)
  refine ⟨fun x y hxy => ?_⟩
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩ <;>
    rcases GluedSpace.exists_inl_or_inr y with ⟨p', rfl⟩ | ⟨q', rfl⟩
  · exact left p p' hxy
  · exact mixed p q' hxy
  · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := mixed p' q hxy.symm
    exact ⟨V, U, hV, hU, hqV, hpU, hUV.symm⟩
  · obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := t2_separation (fun h' => hxy (congrArg _ h') : q ≠ q')
    exact ⟨_, _, hinr.isOpenMap _ hU, hinr.isOpenMap _ hV, ⟨q, hpU, rfl⟩, ⟨q', hpV, rfl⟩,
      (disjoint_image_iff hinr.injective).2 hUV⟩

end Glued

section Cusp

variable {X : Type u} [TopologicalSpace X]

/-- A copy of the upper half-space inside a cusp `S¹ × S¹ × [1, ∞)`: the point `(x + iy, t)` goes
to the point of height `1 + 1 / t` over `(exp (i arctan x), exp (i arctan y))`, so that points of
small height `t` go far out in the cusp. -/
noncomputable def cuspChart (G : Circle × Circle × Ici (1 : ℝ) → X) (p : UpperHalfSpace) : X :=
  G (Circle.exp (Real.arctan p.z.re), Circle.exp (Real.arctan p.z.im),
    ⟨1 + 1 / p.t, le_add_of_nonneg_right (one_div_pos.2 p.t_pos).le⟩)

/-- The copy of the upper half-space inside a cusp is given by a continuous map. -/
theorem continuous_cuspChart {G : Circle × Circle × Ici (1 : ℝ) → X} (hG : Continuous G) :
    Continuous (cuspChart G) := by
  have h1 : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  have h2 : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
  refine hG.comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)))
  · exact Circle.exp.continuous.comp
      (Real.continuous_arctan.comp (Complex.continuous_re.comp h2))
  · exact Circle.exp.continuous.comp
      (Real.continuous_arctan.comp (Complex.continuous_im.comp h2))
  · exact continuous_const.add (continuous_const.div h1 fun p => p.t_pos.ne')

/-- The map `x ↦ exp (i arctan x)` from the line to the circle is injective. -/
theorem injective_circle_exp_arctan : Injective fun x : ℝ => Circle.exp (Real.arctan x) := by
  intro x y h
  have key : ∀ u : ℝ, Complex.arg (Circle.exp (Real.arctan u) : ℂ) = Real.arctan u := fun u =>
    Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan u, Real.pi_pos])
      (by linarith [Real.arctan_lt_pi_div_two u, Real.pi_pos])
  have h' : Real.arctan x = Real.arctan y := by
    rw [← key x, ← key y]
    exact congrArg (fun ζ : Circle => Complex.arg (ζ : ℂ)) h
  exact Real.arctan_injective h'

omit [TopologicalSpace X] in
/-- The copy of the upper half-space inside a cusp is given by an injective map. -/
theorem injective_cuspChart {G : Circle × Circle × Ici (1 : ℝ) → X} (hG : Injective G) :
    Injective (cuspChart G) := by
  intro p q h
  have h' := hG h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  refine UpperHalfSpace.ext (Complex.ext (injective_circle_exp_arctan h1)
    (injective_circle_exp_arctan h2)) ?_
  have h3' : 1 + 1 / p.t = 1 + 1 / q.t := congrArg Subtype.val h3
  have h4 : (p.t)⁻¹ = (q.t)⁻¹ := by
    rw [one_div, one_div] at h3'
    linarith
  exact inv_injective h4

/-- The copy of the upper half-space inside a cusp of a complete hyperbolic manifold is open, by
invariance of domain. -/
theorem isOpenEmbedding_cuspChart (S : CompleteStructure X)
    {G : Circle × Circle × Ici (1 : ℝ) → X} (hG : IsClosedEmbedding G) :
    IsOpenEmbedding (cuspChart G) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_cuspChart hG.continuous)
    (injective_cuspChart hG.injective) ?_
  refine Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ × ℝ) (F := ℂ × ℝ) rfl
    continuous_coords coords_injective (fun p => ?_) (fun q => ?_)
    (continuous_cuspChart hG.continuous) (injective_cuspChart hG.injective)
  · have : Nonempty UpperHalfSpace := ⟨p⟩
    exact ⟨isOpenEmbedding_coords.toOpenPartialHomeomorph coords, by simp⟩
  · obtain ⟨p, rfl⟩ := S.proj_surj q
    obtain ⟨e, hpe, he⟩ := S.proj_isCoveringMap.isLocalHomeomorph p
    exact ⟨e.symm, by rw [he]; exact e.map_source hpe⟩

/-- Every point of a space with a cusp `S¹ × S¹ × [1, ∞)` has a neighbourhood that the points of
small height of the copy of the upper half-space inside the cusp stay away from. -/
theorem exists_nhds_forall_cuspChart_notMem {G : Circle × Circle × Ici (1 : ℝ) → X}
    (hG : IsClosedEmbedding G) (x : X) :
    ∃ U ∈ 𝓝 x, ∃ ε > 0, ∀ p : UpperHalfSpace, p.t < ε → cuspChart G p ∉ U := by
  obtain ⟨τ, hτ, hx⟩ : ∃ τ : ℝ, 1 ≤ τ ∧ x ∉ G '' {q | τ ≤ (q.2.2 : ℝ)} := by
    by_cases h : x ∈ range G
    · obtain ⟨q, rfl⟩ := h
      have hq1 : (1 : ℝ) ≤ q.2.2 := q.2.2.2
      refine ⟨q.2.2 + 1, by linarith, ?_⟩
      rintro ⟨q', hq', h⟩
      rw [hG.injective h] at hq'
      simp only [mem_ofPred_eq] at hq'
      linarith
    · exact ⟨1, le_rfl, fun ⟨q, _, hq⟩ => h ⟨q, hq⟩⟩
  have hclosed : IsClosed (G '' {q | τ ≤ (q.2.2 : ℝ)}) :=
    hG.isClosedMap _ (isClosed_le continuous_const (by fun_prop))
  refine ⟨(G '' {q | τ ≤ (q.2.2 : ℝ)})ᶜ, hclosed.isOpen_compl.mem_nhds hx, 1 / τ, by positivity,
    fun p hp h => h ⟨_, ?_, rfl⟩⟩
  show τ ≤ 1 + 1 / p.t
  have hpos := p.t_pos
  have h1 : τ < 1 / p.t := by
    rw [lt_div_iff₀ hpos]
    rw [lt_div_iff₀ (by linarith)] at hp
    linarith [mul_comm τ p.t]
  linarith

/-- The boundary of a complete hyperbolic manifold with the closed half-space glued into a cusp
`S¹ × S¹ × [1, ∞)` is a plane. -/
theorem nonempty_homeomorph_boundary_glued_cuspChart (S : CompleteStructure X)
    {G : Circle × Circle × Ici (1 : ℝ) → X} (hG : IsClosedEmbedding G) :
    Nonempty (↥(TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace)) ≃ₜ ℂ) := by
  have ha := isOpenEmbedding_cuspChart S hG
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha isOpenEmbedding_toHalfSpace
  obtain ⟨e₀⟩ := nonempty_homeomorph_boundary_halfSpace
  exact ⟨(Homeomorph.setCongr (boundary_glued_halfSpace ha S.boundary_eq_empty)).trans
    ((hinr.isEmbedding.homeomorphImage _).symm.trans e₀)⟩

/-- A complete hyperbolic manifold is the complement of the boundary in the space obtained from it
by gluing the closed half-space into a cusp `S¹ × S¹ × [1, ∞)`. -/
theorem nonempty_homeomorph_compl_boundary_glued_cuspChart (S : CompleteStructure X)
    {G : Circle × Circle × Ici (1 : ℝ) → X} (hG : IsClosedEmbedding G) :
    Nonempty (X ≃ₜ ↥(TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace))ᶜ) := by
  have ha := isOpenEmbedding_cuspChart S hG
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha isOpenEmbedding_toHalfSpace
  exact ⟨hinl.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (compl_boundary_glued_halfSpace ha S.boundary_eq_empty).symm)⟩

/-- A complete hyperbolic manifold with the closed half-space glued into a cusp
`S¹ × S¹ × [1, ∞)` has no Seifert fibration: its boundary is a plane. -/
theorem isEmpty_seifertFibration_glued_cuspChart (S : CompleteStructure X)
    {G : Circle × Circle × Ici (1 : ℝ) → X} (hG : IsClosedEmbedding G) :
    IsEmpty (SeifertFibration (GluedSpace (cuspChart G) toHalfSpace)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_boundary_glued_cuspChart S hG
  exact isEmpty_seifertFibration_of_homeomorph_boundary e

/-- A complete hyperbolic manifold with a cusp `S¹ × S¹ × [1, ∞)` is the complement of the
boundary in a connected Hausdorff space whose boundary is a plane, and which therefore has no
Seifert fibration: glue the closed half-space to the manifold along a copy of the upper
half-space inside the cusp. -/
theorem exists_boundary_plane [T2Space X] (S : CompleteStructure X)
    {G : Circle × Circle × Ici (1 : ℝ) → X} (hG : IsClosedEmbedding G) :
    ∃ (M : Type u) (_ : TopologicalSpace M), T2Space M ∧ ConnectedSpace M ∧
      Nonempty (↥(TopManifold.boundary 3 M) ≃ₜ ℂ) ∧
      Nonempty (X ≃ₜ ↥(TopManifold.boundary 3 M)ᶜ) ∧ IsEmpty (SeifertFibration M) := by
  have : ConnectedSpace X := S.connectedSpace
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  exact ⟨GluedSpace (cuspChart G) toHalfSpace, inferInstance,
    t2Space_glued_halfSpace (isOpenEmbedding_cuspChart S hG)
      (exists_nhds_forall_cuspChart_notMem hG),
    GluedSpace.connectedSpace_of_nonempty, nonempty_homeomorph_boundary_glued_cuspChart S hG,
    nonempty_homeomorph_compl_boundary_glued_cuspChart S hG,
    isEmpty_seifertFibration_glued_cuspChart S hG⟩

end Cusp

end Manifold3
