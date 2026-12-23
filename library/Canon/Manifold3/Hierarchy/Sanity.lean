/-
Tests for hierarchies and their descriptions.
-/
import Canon.Manifold3.Hierarchy
import Canon.Manifold3.Hierarchy.Proofs
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Reduction
import Canon.Manifold3.Hierarchy.Witnesses
import Canon.Manifold3.TopologicalHaken.Sanity
import Canon.Manifold3.CutAlong.Sanity
import Canon.NormalSurface.Basic.Sanity
import Canon.TopManifold.OrientationPreserving.Sanity
import Canon.Triangulation.Listed.Sanity
import Canon.Lemmas.Manifold3.BoundaryParallelDisc
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.Manifold3.ProperSurface
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.TwoSidedOrientation
import Canon.Lemmas.Topology.BallGluing
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Topology.SimplexBallHomeomorph

/-!
# Tests for `Manifold3.IsHierarchy` and `Manifold3.IsHierarchyDescription`

* Examples: a ball and two balls, with no surface; the solid torus, cut along a meridian disc into
  a ball.
* Non-examples: countably many balls; the solid torus with no surface, or starting from a part of it, or followed by the
  empty set; the cylinder cut along its middle disc into two balls, the disc being parallel to the
  boundary; an empty surface; a Möbius band.
* The source's setting: all steps and surfaces are compact and all surfaces are orientable.
* Records: the triangle cutting off a vertex of a tetrahedron is recorded by one disc of that type.
* Descriptions: one tetrahedron is described by itself. A solid torus of nine tetrahedra has a
  description, which has a surface; three discs record its meridian disc. Other heads, wrong lengths,
  an empty complex and a surface with no disc are refused.
-/

namespace Manifold3.HierarchySanity

open Set Metric Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The closed 3-ball. -/
abbrev ball3 : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 1

/-! ### Auxiliary facts -/

/-- A homeomorphism carries a cut manifold to a cut manifold. -/
theorem isCutAlong_image (e : M ≃ₜ N) {S X : Set M} (h : IsCutAlong S X) :
    IsCutAlong (e '' S) (e '' X) := by
  obtain ⟨c, hc, h0, hcl, rfl⟩ := h
  let g : (e '' S : Set N) × ℝ ≃ₜ S × ℝ := (e.image S).symm.prodCongr (Homeomorph.refl ℝ)
  have himage : ∀ A : Set ℝ, (e ∘ c ∘ g) '' {p | p.2 ∈ A} = e '' (c '' {p | p.2 ∈ A}) := fun A => by
    rw [image_comp, image_comp]
    congr 2
    ext p
    exact ⟨fun ⟨q, hq, hp⟩ => hp ▸ hq, fun hp => ⟨g.symm p, hp, g.apply_symm_apply p⟩⟩
  refine ⟨e ∘ c ∘ g, e.isOpenEmbedding.comp (hc.comp g.isOpenEmbedding), fun x => ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (e.image S).surjective x
    change e (c ((e.image S).symm (e.image S y), 0)) = _
    rw [Homeomorph.symm_apply_apply, h0]
    rfl
  · rw [himage]
    exact e.isClosedMap _ hcl
  · rw [himage, e.image_compl]

/-- Read in the whole space as a subspace, a set is its image under the canonical map. -/
theorem image_univ_symm (S : Set M) :
    (Homeomorph.Set.univ M).symm '' S = (Subtype.val ⁻¹' S : Set (univ : Set M)) := by
  ext p
  exact ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hp => ⟨p.1, hp, rfl⟩⟩

/-- The component of a point of one of two disjoint closed sets, the first preconnected, in their
union is that set. -/
theorem connectedComponentIn_eq {X A B : Set M} {x : M} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (hX : X = A ∪ B) (hc : IsPreconnected A) (hx : x ∈ A) :
    connectedComponentIn X x = A := by
  subst hX
  have hm : x ∈ connectedComponentIn (A ∪ B) x := mem_connectedComponentIn (Or.inl hx)
  refine Subset.antisymm (fun y hy => ?_)
    (hc.subset_connectedComponentIn hx subset_union_left)
  by_contra hyA
  have hyB : y ∈ B := ((connectedComponentIn_subset _ _ hy)).resolve_left hyA
  obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn A B
    hA hB (connectedComponentIn_subset _ _) ⟨x, hm, hx⟩ ⟨y, hy, hyB⟩
  exact disjoint_left.1 hd hzA hzB

/-- A set homeomorphic to a ball is preconnected. -/
theorem isPreconnected_of_homeomorph_ball {A : Set M} (e : A ≃ₜ ball3) : IsPreconnected A := by
  have : PreconnectedSpace ball3 :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have : PreconnectedSpace A := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance

/-- A product of a disc and an interval is a ball. -/
theorem nonempty_cylinder_homeomorph_ball {a b : ℝ} (hab : a < b) :
    Nonempty ((closedBall (0 : ℂ) 1 ×ˢ Icc a b : Set (ℂ × ℝ)) ≃ₜ ball3) := by
  obtain ⟨e, -⟩ := Convex.exists_homeomorph_of_finrank_eq
    (show Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp)
    ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc a b))
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc)
    (by
      rw [interior_prod_eq, interior_Icc]
      exact ⟨(0, (a + b) / 2), ball_subset_interior_closedBall (mem_ball_self one_pos),
        by constructor <;> linarith⟩)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (isCompact_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  exact ⟨e⟩

/-- The solid torus is no ball. -/
theorem not_nonempty_solidTorus_homeomorph_ball :
    ¬ Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ ball3) := by
  rintro ⟨e⟩
  have : ContractibleSpace ball3 :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1 × Circle) := e.toHomotopyEquiv.contractibleSpace
  obtain ⟨y, hy⟩ := id_nullhomotopic (closedBall (0 : ℂ) 1 × Circle)
  let i : C(Circle, closedBall (0 : ℂ) 1 × Circle) :=
    ⟨fun z => (⟨0, mem_closedBall_self zero_le_one⟩, z), by fun_prop⟩
  let r : C(closedBall (0 : ℂ) 1 × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
  have h : (ContinuousMap.id Circle).Nullhomotopic :=
    ⟨y.2, (ContinuousMap.Homotopic.refl r).comp (hy.comp (ContinuousMap.Homotopic.refl i))⟩
  exact Circle.not_nullhomotopic_of_odd _ (fun _ => rfl) h

/-! ### Examples -/

/-- A ball is its own hierarchy, with no surface. -/
theorem isHierarchy_ball {M : Type} [TopologicalSpace M] (e : M ≃ₜ ball3) :
    IsHierarchy (fun _ : Fin 1 => (univ : Set M)) (fun i : Fin 0 => i.elim0) := by
  refine ⟨CompactOrientableModels.of_homeomorph_ball e, rfl, fun i => i.elim0, fun x _ => ?_⟩
  have hb : IsPreconnected (univ : Set M) :=
    isPreconnected_of_homeomorph_ball ((Homeomorph.Set.univ M).trans e)
  rw [connectedComponentIn_eq isClosed_univ isClosed_empty (by simp) (by simp) hb (mem_univ x)]
  exact ⟨(Homeomorph.Set.univ M).trans e⟩

/-- Two balls form a hierarchy with no surface. -/
theorem isHierarchy_two_balls :
    IsHierarchy (fun _ : Fin 1 => (univ : Set (ball3 ⊕ ball3))) (fun i : Fin 0 => i.elim0) := by
  refine ⟨CompactOrientableModels.two_balls, rfl, fun i => i.elim0, fun x _ => ?_⟩
  have hd : Disjoint (range (Sum.inl : ball3 → ball3 ⊕ ball3)) (range Sum.inr) :=
    isCompl_range_inl_range_inr.disjoint
  have hu : (univ : Set (ball3 ⊕ ball3)) = range Sum.inl ∪ range Sum.inr :=
    range_inl_union_range_inr.symm
  rcases x with x | x
  · let f := (IsEmbedding.inl (X := ball3) (Y := ball3)).toHomeomorph
    rw [connectedComponentIn_eq isClosed_range_inl isClosed_range_inr hd hu
      (isPreconnected_of_homeomorph_ball f.symm) (mem_range_self x)]
    exact ⟨f.symm⟩
  · let f := (IsEmbedding.inr (X := ball3) (Y := ball3)).toHomeomorph
    rw [connectedComponentIn_eq isClosed_range_inr isClosed_range_inl hd.symm
      (hu.trans (union_comm _ _)) (isPreconnected_of_homeomorph_ball f.symm) (mem_range_self x)]
    exact ⟨f.symm⟩

/-- The solid torus `D² × S¹`. -/
abbrev solidTorus : Type := closedBall (0 : ℂ) 1 × Circle

/-- What is left of the solid torus on cutting along its meridian disc: `D²` times the left half
of the circle. -/
def halfTorus : Set solidTorus := {p | ((p.2 : Circle) : ℂ).re ≤ 0}

/-- The parametrisation `t ↦ exp (2 i arctan t)` of the circle without `-1`. -/
noncomputable def band (t : ℝ) : Circle := Circle.exp (2 * Real.arctan t)

/-- The parametrisation of the circle without `-1` is an open embedding. -/
theorem isOpenEmbedding_band : IsOpenEmbedding band := by
  have harc : IsOpenEmbedding Real.arctan :=
    ⟨Real.arctan_strictMono.isEmbedding_of_ordConnected
      (by rw [Real.range_arctan]; exact ordConnected_Ioo), by
      rw [Real.range_arctan]; exact isOpen_Ioo⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp (continuous_const.mul Real.continuous_arctan))
    (fun s t h => ?_) ?_
  · have key : ∀ u : ℝ, Complex.arg (band u) = 2 * Real.arctan u := fun u =>
      Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan u])
        (by linarith [Real.arctan_lt_pi_div_two u])
    have h2 : 2 * Real.arctan s = 2 * Real.arctan t := by rw [← key s, ← key t, h]
    exact Real.arctan_injective (by linarith)
  · exact Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
      ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenMap.comp harc.isOpenMap)

/-- The middle of the band is the open right half of the circle. -/
theorem image_band : band '' Ioo (-1 : ℝ) 1 = {z : Circle | 0 < (z : ℂ).re} := by
  ext z
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    have := Real.arctan_strictMono h1
    have := Real.arctan_strictMono h2
    simp only [Real.arctan_neg, Real.arctan_one] at *
    change 0 < ((Circle.exp (2 * Real.arctan t) : Circle) : ℂ).re
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  · intro hz
    obtain ⟨hl, hu⟩ := abs_lt.1
      (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz) : |Complex.arg (z : ℂ)| < Real.pi / 2)
    have hlo : Real.arctan (-1) < Complex.arg (z : ℂ) / 2 := by
      rw [Real.arctan_neg, Real.arctan_one]; linarith
    have hhi : Complex.arg (z : ℂ) / 2 < Real.arctan 1 := by
      rw [Real.arctan_one]; linarith
    have he : Real.arctan (Real.tan (Complex.arg (z : ℂ) / 2)) = Complex.arg (z : ℂ) / 2 :=
      Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine ⟨Real.tan (Complex.arg (z : ℂ) / 2), ⟨?_, ?_⟩, ?_⟩
    · exact Real.arctan_strictMono.lt_iff_lt.1 (he.symm ▸ hlo)
    · exact Real.arctan_strictMono.lt_iff_lt.1 (he.symm ▸ hhi)
    · change Circle.exp (2 * Real.arctan _) = z
      rw [he, mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]

/-- Cutting the solid torus along its meridian disc leaves the half torus. -/
theorem isCutAlong_spanningDisc : IsCutAlong SolidTorus.spanningDisc halfTorus := by
  have h := CutAlongSanity.isCutAlong_level (F := closedBall (0 : ℂ) 1) band isOpenEmbedding_band
  have h0 : band 0 = 1 := by simp [band]
  rw [h0, image_band] at h
  suffices e : halfTorus = (univ ×ˢ {z : Circle | 0 < (z : ℂ).re})ᶜ by rw [e]; exact h
  ext p
  simp [halfTorus]

/-- The meridian disc of the solid torus is an admitted surface. -/
theorem isWitness_spanningDisc : IsTopologicalHaken.IsWitness SolidTorus.spanningDisc := by
  have h := TopologicalHakenSanity.isWitness_image SolidTorus.toComplexModel
    TopologicalHakenSanity.isWitness_meridianDisc.1
  rwa [← SolidTorus.toComplexModel_symm_image_spanningDisc, ← image_comp,
    show (SolidTorus.toComplexModel ∘ SolidTorus.toComplexModel.symm) = id from
      funext SolidTorus.toComplexModel.apply_symm_apply, image_id] at h

/-- The half torus is a ball. -/
theorem nonempty_halfTorus_homeomorph_ball : Nonempty (halfTorus ≃ₜ ball3) := by
  let f : halfTorus → ℂ × ℝ := fun p => ((p.1.1 : ℂ), ((p.1.2 : Circle) : ℂ).im)
  have hsq : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z => by
    have := Complex.sq_norm (z : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  have hinj : Function.Injective f := by
    rintro ⟨⟨a, z⟩, hz⟩ ⟨⟨b, w⟩, hw⟩ h
    obtain ⟨hab, him⟩ := Prod.ext_iff.1 h
    change (a : ℂ) = b at hab
    change (z : ℂ).im = (w : ℂ).im at him
    change (z : ℂ).re ≤ 0 at hz
    change (w : ℂ).re ≤ 0 at hw
    have hre : (z : ℂ).re = (w : ℂ).re := by
      have := hsq z
      have := hsq w
      rw [him] at *
      nlinarith [sq_nonneg ((z : ℂ).re - (w : ℂ).re)]
    exact Subtype.ext (Prod.ext (Subtype.ext hab) (Subtype.ext (Complex.ext hre him)))
  have : CompactSpace halfTorus := by
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    exact isClosed_le (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const
  have hc : Continuous f := by fun_prop
  have hrange : range f = closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    ext ⟨a, y⟩
    constructor
    · rintro ⟨⟨⟨b, z⟩, hz⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      refine ⟨b.2, abs_le.1 ?_⟩
      exact (Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le
    · rintro ⟨ha, hy1, hy2⟩
      let w : ℂ := ⟨-Real.sqrt (1 - y ^ 2), y⟩
      have hw : ‖w‖ = 1 := by
        have hnn : 0 ≤ 1 - y ^ 2 := by nlinarith
        have : ‖w‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          change -Real.sqrt (1 - y ^ 2) * -Real.sqrt (1 - y ^ 2) + y * y = 1
          rw [neg_mul_neg, Real.mul_self_sqrt hnn]
          ring
        nlinarith [norm_nonneg w]
      exact ⟨⟨(⟨a, ha⟩, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩),
        show -Real.sqrt (1 - y ^ 2) ≤ 0 by simp⟩, rfl⟩
  obtain ⟨e⟩ := nonempty_cylinder_homeomorph_ball (show (-1 : ℝ) < 1 by norm_num)
  exact ⟨((hc.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)).trans e⟩

/-- A manifold cut along an admitted compact surface into one ball has a hierarchy of length
one. -/
theorem isHierarchy_one (hM : CompactSpace M ∧ TopManifold.IsTopologicalManifold 3 M ∧
    Nonempty (TopManifold.Orientation 3 M)) {S X : Set M} (hw : IsTopologicalHaken.IsWitness S) (hS : IsCompact S)
    (hcut : IsCutAlong S X) (hX : IsClosed X) (e : X ≃ₜ ball3) :
    IsHierarchy ![(univ : Set M), X] ![S] := by
  refine ⟨hM, rfl, Fin.forall_fin_one.2 ⟨subset_univ _, subset_univ _, hS, ?_, ?_⟩,
    fun x (hx : x ∈ X) => ?_⟩
  · change IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' S : Set (univ : Set M))
    rw [← image_univ_symm]
    exact TopologicalHakenSanity.isWitness_image _ hw
  · change IsCutAlong (Subtype.val ⁻¹' S : Set (univ : Set M)) (Subtype.val ⁻¹' X)
    rw [← image_univ_symm, ← image_univ_symm]
    exact isCutAlong_image _ hcut
  · change Nonempty (connectedComponentIn X x ≃ₜ ball3)
    rw [connectedComponentIn_eq hX isClosed_empty (by simp) (union_empty _).symm
      (isPreconnected_of_homeomorph_ball e) hx]
    exact ⟨e⟩

/-- The half torus is closed. -/
theorem isClosed_halfTorus : IsClosed halfTorus :=
  isClosed_le (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))
    continuous_const

/-- The solid torus, cut along its meridian disc into a ball, is a hierarchy of length one. -/
theorem isHierarchy_solidTorus :
    IsHierarchy ![(univ : Set solidTorus), halfTorus] ![SolidTorus.spanningDisc] := by
  obtain ⟨e⟩ := nonempty_halfTorus_homeomorph_ball
  exact isHierarchy_one CompactOrientableModels.solidTorus isWitness_spanningDisc SolidTorus.isCompact_spanningDisc
    isCutAlong_spanningDisc isClosed_halfTorus e

/-! ### Non-examples -/

/-- The solid torus needs a surface. -/
theorem not_isHierarchy_solidTorus :
    ¬ IsHierarchy (fun _ : Fin 1 => (univ : Set solidTorus)) (fun i : Fin 0 => i.elim0) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨e⟩ := h (⟨0, mem_closedBall_self zero_le_one⟩, 1) (mem_univ _)
  have : ConnectedSpace Circle := Circle.connectedSpace
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  refine not_nonempty_solidTorus_homeomorph_ball ⟨((Homeomorph.Set.univ solidTorus).symm.trans
    (Homeomorph.setCongr ?_)).trans e⟩
  rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

/-- A hierarchy starts with the whole manifold: a ball in the solid torus is none of it. -/
theorem not_isHierarchy_part :
    (∀ x ∈ halfTorus, Nonempty (connectedComponentIn halfTorus x ≃ₜ ball3)) ∧
      ¬ IsHierarchy (fun _ : Fin 1 => halfTorus) (fun i : Fin 0 => i.elim0) := by
  refine ⟨fun x hx => ?_, fun ⟨_, h, _⟩ => ?_⟩
  · obtain ⟨e⟩ := nonempty_halfTorus_homeomorph_ball
    rw [connectedComponentIn_eq isClosed_halfTorus isClosed_empty (by simp) (union_empty _).symm
      (isPreconnected_of_homeomorph_ball e) hx]
    exact ⟨e⟩
  · have : ((⟨0, mem_closedBall_self zero_le_one⟩, 1) : solidTorus) ∈ halfTorus := by
      rw [show halfTorus = univ from h]
      trivial
    norm_num [halfTorus] at this

/-- Nothing is left out on cutting: after a surface the next manifold is not empty. -/
theorem not_isHierarchy_empty_step {S : Set M} :
    ¬ IsHierarchy ![(univ : Set M), ∅] ![S] := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨-, -, -, hw, c, hc, hc0, -, hX⟩ := h 0
  obtain ⟨x, hx⟩ := hw.2.2.nonempty
  have h1 : c (⟨x, hx⟩, 1) ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    by_contra hn
    have : c (⟨x, hx⟩, 1) ∈ (Subtype.val ⁻¹' (∅ : Set M) : Set (univ : Set M)) := by
      rw [show (Subtype.val ⁻¹' (∅ : Set M) : Set (univ : Set M)) = _ from hX]
      exact hn
    exact this
  obtain ⟨q, hq, he⟩ := h1
  rw [hc.injective he] at hq
  exact lt_irrefl (1 : ℝ) hq.2

/-- The meridian disc is compact and admitted, and still the solid torus is not followed by the
empty set. -/
theorem not_isHierarchy_solidTorus_empty :
    (IsTopologicalHaken.IsWitness SolidTorus.spanningDisc ∧ IsCompact SolidTorus.spanningDisc) ∧
      ¬ IsHierarchy ![(univ : Set solidTorus), ∅] ![SolidTorus.spanningDisc] :=
  ⟨⟨isWitness_spanningDisc, SolidTorus.isCompact_spanningDisc⟩, not_isHierarchy_empty_step⟩

/-- A hierarchy cuts along surfaces: cutting along the empty set is no step. -/
theorem not_isHierarchy_empty_surface :
    ¬ IsHierarchy ![(univ : Set ball3), univ] ![∅] := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨-, -, -, hw, -⟩ := h 0
  obtain ⟨x, hx⟩ := hw.2.2.nonempty
  exact hx

/-- The two slabs left on cutting the cylinder along its middle disc. -/
def cylinderSlabs : Set (closedBall (0 : ℂ) 1 × unitInterval) :=
  {p | (p.2 : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (p.2 : ℝ)}

/-- A slab of the cylinder is a ball. -/
theorem nonempty_slab_homeomorph_ball {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Nonempty ({p : closedBall (0 : ℂ) 1 × unitInterval | (p.2 : ℝ) ∈ Icc a b} ≃ₜ ball3) := by
  let f : {p : closedBall (0 : ℂ) 1 × unitInterval | (p.2 : ℝ) ∈ Icc a b} → ℂ × ℝ :=
    Prod.map Subtype.val Subtype.val ∘ Subtype.val
  have hf : IsEmbedding f :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  have hrange : range f = closedBall (0 : ℂ) 1 ×ˢ Icc a b := by
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨⟨w, s⟩, hs⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨w.2, hs⟩
    · rintro ⟨hz, ht⟩
      exact ⟨⟨(⟨z, hz⟩, ⟨t, ha.trans ht.1, ht.2.trans hb⟩), ht⟩, rfl⟩
  obtain ⟨e⟩ := nonempty_cylinder_homeomorph_ball hab
  exact ⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans e⟩

/-- The cylinder cut along its middle disc leaves two balls, yet it is no hierarchy: the disc is
parallel to the boundary. -/
theorem not_isHierarchy_midDisc :
    (IsCutAlong BoundaryParallelDisc.disc cylinderSlabs ∧
      ∀ x ∈ cylinderSlabs, Nonempty (connectedComponentIn cylinderSlabs x ≃ₜ ball3)) ∧
      ¬ IsHierarchy ![univ, cylinderSlabs] ![BoundaryParallelDisc.disc] := by
  refine ⟨⟨?_, fun x hx => ?_⟩, fun ⟨_, _, h, _⟩ => ?_⟩
  · have h := CutAlongSanity.isCutAlong_level (F := closedBall (0 : ℂ) 1) _
      LevelTorus.isOpenEmbedding_arctanUnitInterval
    have hmid : LevelTorus.arctanUnitInterval 0 = midLevel :=
      Subtype.ext (by rw [LevelTorus.coe_arctanUnitInterval_zero]; rfl)
    rw [hmid] at h
    suffices e : cylinderSlabs = (univ ×ˢ (LevelTorus.arctanUnitInterval '' Ioo (-1 : ℝ) 1))ᶜ by
      rw [e]
      exact h
    have hpi := Real.pi_pos
    have h4 : Real.arctan 1 / Real.pi = 1 / 4 := by rw [Real.arctan_one]; field_simp
    ext ⟨x, s⟩
    simp only [cylinderSlabs, mem_ofPred_eq, mem_compl_iff, mem_prod, mem_univ, true_and]
    constructor
    · rintro hs ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hlo := div_lt_div_of_pos_right (Real.arctan_strictMono ht1) hpi
      have hhi := div_lt_div_of_pos_right (Real.arctan_strictMono ht2) hpi
      rw [Real.arctan_neg, neg_div, h4] at hlo
      rw [h4] at hhi
      rw [LevelTorus.coe_arctanUnitInterval] at hs
      rcases hs with hs | hs <;> linarith
    · intro hs
      by_contra! hc
      obtain ⟨h1, h2⟩ := hc
      have hb1 : Real.arctan (-1) < Real.pi * ((s : ℝ) - 1 / 2) := by
        rw [Real.arctan_neg, Real.arctan_one]; nlinarith
      have hb2 : Real.pi * ((s : ℝ) - 1 / 2) < Real.arctan 1 := by
        rw [Real.arctan_one]; nlinarith
      have he : Real.arctan (Real.tan (Real.pi * ((s : ℝ) - 1 / 2))) =
          Real.pi * ((s : ℝ) - 1 / 2) :=
        Real.arctan_tan (by nlinarith) (by nlinarith)
      refine hs ⟨Real.tan (Real.pi * ((s : ℝ) - 1 / 2)),
        ⟨Real.arctan_strictMono.lt_iff_lt.1 (he.symm ▸ hb1),
          Real.arctan_strictMono.lt_iff_lt.1 (he.symm ▸ hb2)⟩, Subtype.ext ?_⟩
      rw [LevelTorus.coe_arctanUnitInterval, he]
      field_simp
      ring
  · let A : Set (closedBall (0 : ℂ) 1 × unitInterval) := {p | (p.2 : ℝ) ∈ Icc 0 (1 / 4)}
    let B : Set (closedBall (0 : ℂ) 1 × unitInterval) := {p | (p.2 : ℝ) ∈ Icc (3 / 4) 1}
    have hAB : cylinderSlabs = A ∪ B := by
      ext p
      have h0 := p.2.2.1
      have h1 := p.2.2.2
      exact ⟨Or.imp (fun h => ⟨h0, h⟩) (fun h => ⟨h, h1⟩),
        Or.imp (fun h => h.2) fun h => h.1⟩
    have hA : IsClosed A := isClosed_Icc.preimage (by fun_prop)
    have hB : IsClosed B := isClosed_Icc.preimage (by fun_prop)
    have hd : Disjoint A B := disjoint_left.2 fun p hp hq => by linarith [hp.2, hq.1]
    obtain ⟨eA⟩ := nonempty_slab_homeomorph_ball (le_refl (0 : ℝ)) (show (0 : ℝ) < 1 / 4 by norm_num)
      (by norm_num)
    obtain ⟨eB⟩ := nonempty_slab_homeomorph_ball (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      (show (3 / 4 : ℝ) < 1 by norm_num) le_rfl
    rcases (hAB ▸ hx : x ∈ A ∪ B) with hx | hx
    · rw [connectedComponentIn_eq hA hB hd hAB (isPreconnected_of_homeomorph_ball eA) hx]
      exact ⟨eA⟩
    · rw [connectedComponentIn_eq hB hA hd.symm (hAB.trans (union_comm _ _))
        (isPreconnected_of_homeomorph_ball eB) hx]
      exact ⟨eB⟩
  · have hw := (h 0).2.2.2.1
    change IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' BoundaryParallelDisc.disc :
      Set (univ : Set (closedBall (0 : ℂ) 1 × unitInterval))) at hw
    have hw' := TopologicalHakenSanity.isWitness_image (Homeomorph.Set.univ _) hw
    rw [← image_univ_symm, ← image_comp,
      show (Homeomorph.Set.univ _ ∘ (Homeomorph.Set.univ _).symm) = id from
        funext (Homeomorph.Set.univ (closedBall (0 : ℂ) 1 × unitInterval)).apply_symm_apply,
      image_id] at hw'
    exact TopologicalHakenSanity.not_isWitness_midDisc.2.1 hw'

/-- Countably many balls: every component is a ball, but there is no hierarchy, as the manifold
is not compact. -/
theorem not_isHierarchy_infinitely_many_balls :
    (∀ p : ℕ × ball3, Nonempty (connectedComponentIn univ p ≃ₜ ball3)) ∧
      ¬ IsHierarchy (fun _ : Fin 1 => (univ : Set (ℕ × ball3))) (fun i : Fin 0 => i.elim0) := by
  refine ⟨fun p => ?_, fun h => ?_⟩
  · have hemb : IsEmbedding (fun q : ball3 => (p.1, q)) := isEmbedding_prodMkRight p.1
    have hr : range (fun q : ball3 => (p.1, q)) = ({p.1} : Set ℕ) ×ˢ univ := by
      rw [← image_univ, singleton_prod]
    let f := hemb.toHomeomorph.trans (Homeomorph.setCongr hr)
    rw [connectedComponentIn_eq (B := ({p.1}ᶜ : Set ℕ) ×ˢ univ)
      ((isClosed_discrete _).prod isClosed_univ) ((isClosed_discrete _).prod isClosed_univ)
      (disjoint_left.2 fun q hq hq' => hq'.1 hq.1) (by rw [← union_prod, union_compl_self,
        univ_prod_univ]) (isPreconnected_of_homeomorph_ball f.symm) ⟨rfl, trivial⟩]
    exact ⟨f.symm⟩
  · have hc := (@isCompact_univ _ _ h.1.1).image (continuous_fst (X := ℕ) (Y := ball3))
    rw [image_univ, Prod.range_fst] at hc
    exact noncompact_univ ℕ hc

/-! ### The manifolds and surfaces of a hierarchy -/

/-- Every manifold and every surface of a hierarchy is compact. -/
theorem isCompact_of_isHierarchy {n : ℕ} {X : Fin (n + 1) → Set M}
    {S : Fin n → Set M} (h : IsHierarchy X S) :
    (∀ i, IsCompact (X i)) ∧ ∀ i, IsCompact (S i) := by
  have := h.1.1
  refine ⟨fun i => ?_, fun i => (h.2.2.1 i).2.2.1⟩
  induction i using Fin.induction with
  | zero => rw [h.2.1]; exact isCompact_univ
  | succ i ih =>
    obtain ⟨-, hsub, -, -, hcut⟩ := h.2.2.1 i
    have : CompactSpace (X i.castSucc) := isCompact_iff_compactSpace.1 ih
    have hc := (CutAlongSanity.isClosed_of_isCutAlong hcut).isCompact.image continuous_subtype_val
    rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hsub] at hc

/-- Every surface of a hierarchy is a non-empty proper two-dimensional submanifold of its
manifold, two-sided there, and the next manifold misses it. -/
theorem surface_of_isHierarchy {n : ℕ} {X : Fin (n + 1) → Set M} {S : Fin n → Set M}
    (h : IsHierarchy X S) (i : Fin n) :
    (S i).Nonempty ∧
      TopManifold.IsProperSubmanifold 3 2 (Subtype.val ⁻¹' S i : Set (X i.castSucc)) ∧
      IsTwoSided (Subtype.val ⁻¹' S i : Set (X i.castSucc)) ∧ Disjoint (X i.succ) (S i) := by
  obtain ⟨hS, hsub, -, hw, hcut⟩ := h.2.2.1 i
  refine ⟨?_, hw.1, hw.2.1, disjoint_left.2 fun x hx hx' => ?_⟩
  · obtain ⟨x, hx⟩ := hw.2.2.nonempty
    exact ⟨x.1, hx⟩
  · exact disjoint_left.1 (CutAlongSanity.disjoint_of_isCutAlong hcut)
      (show (⟨x, hS hx'⟩ : X i.castSucc) ∈ Subtype.val ⁻¹' X i.succ from hx) hx'

/-- Every surface of a hierarchy is orientable, as the source asks. -/
theorem orientable_of_isHierarchy {M : Type} [TopologicalSpace M]
    {n : ℕ} {X : Fin (n + 1) → Set M} {S : Fin n → Set M} (h : IsHierarchy X S) (i : Fin n) :
    Nonempty (TopManifold.Orientation 2 (S i)) := by
  obtain ⟨⟨-, hM, ho⟩, -⟩ := id h
  obtain ⟨hS, -, -, hw, -⟩ := h.2.2.1 i
  have := hM.t2Space
  obtain ⟨hchart, ν, hν, hc⟩ :=
    exists_isLocallyConsistent_interior_of_isTwoSided hM ho IsEmbedding.subtypeVal hw.1 hw.2.1
  obtain ⟨o, -⟩ := TopManifold.exists_orientation_of_isLocallyConsistent hchart ν hν hc
  let e : S i ≃ₜ (Subtype.val ⁻¹' S i : Set (X i.castSucc)) :=
    { toFun := fun x => ⟨⟨x.1, hS x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨o', -⟩ := TopManifold.exists_orientation_preservesOn e.isOpenEmbedding o
  exact ⟨o'⟩

/-- A one-sided surface is refused: no hierarchy of the solid torus starts with the Möbius band,
a compact proper surface. -/
theorem not_isHierarchy_moebiusBand :
    (TopManifold.IsProperSubmanifold 3 2 (moebiusBandIn (closedBall (0 : ℂ) 1)) ∧
      IsCompact (moebiusBandIn (closedBall (0 : ℂ) 1))) ∧
      ∀ {n : ℕ} (X : Fin (n + 2) → Set solidTorus) (S : Fin (n + 1) → Set solidTorus),
        S 0 = moebiusBandIn (closedBall (0 : ℂ) 1) → ¬ IsHierarchy X S := by
  refine ⟨⟨isProperSubmanifold_moebiusBandIn_closedBall, (isClosed_moebiusBandIn _).isCompact⟩,
    fun {n} X S hS h => not_isTwoSided_moebiusBandIn_closedBall ?_⟩
  obtain ⟨-, -, -, hw, -⟩ := h.2.2.1 0
  have hX : X (Fin.castSucc 0) = univ := h.2.1
  rw [hX, ← image_univ_symm, hS] at hw
  have hw' := TopologicalHakenSanity.isWitness_image (Homeomorph.Set.univ solidTorus) hw
  rw [← image_comp, show (Homeomorph.Set.univ _ ∘ (Homeomorph.Set.univ _).symm) = id from
      funext (Homeomorph.Set.univ solidTorus).apply_symm_apply, image_id] at hw'
  exact hw'.2.1

/-! ### Records of normal surfaces -/

open TriangulationB.NormalSurfaceSanity NormalSurface in
/-- The triangle cutting off the vertex `0` is recorded by one disc of type `0`, its labels in any
order. -/
theorem isRecordedBy_level :
    IsRecordedBy TriangulationB.ListedSanity.tetrahedron (fun v => v.val) [([3, 2, 1, 0], 0, 1)]
      {x | x.1 0 = 1 / 2} := by
  refine ⟨isNormalSurface_level_zero, fun s k => ?_⟩
  obtain rfl : s = tetTop := Subtype.ext (Finset.eq_univ_of_card _ s.2.2)
  rw [normalCoord_level_zero]
  revert k
  decide

open TriangulationB.NormalSurfaceSanity NormalSurface in
/-- That triangle is not recorded by a disc of type `1`, by no disc, by two discs, or on other
labels. -/
theorem not_isRecordedBy_level :
    ¬ IsRecordedBy TriangulationB.ListedSanity.tetrahedron (fun v => v.val) [([0, 1, 2, 3], 1, 1)]
        {x | x.1 0 = 1 / 2} ∧
      ¬ IsRecordedBy TriangulationB.ListedSanity.tetrahedron (fun v => v.val) []
        {x | x.1 0 = 1 / 2} ∧
      ¬ IsRecordedBy TriangulationB.ListedSanity.tetrahedron (fun v => v.val)
        [([0, 1, 2, 3], 0, 1), ([0, 1, 2, 3], 0, 1)] {x | x.1 0 = 1 / 2} ∧
      ¬ IsRecordedBy TriangulationB.ListedSanity.tetrahedron (fun v => v.val)
        [([1, 2, 3, 4], 0, 1)] {x | x.1 0 = 1 / 2} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rintro ⟨-, h⟩
    have h0 := h tetTop 0
    rw [normalCoord_level_zero, Pi.single_eq_same] at h0
    revert h0
    decide

/-- The entries for one tetrahedron and one type are added; other types and tetrahedra do not
count. -/
theorem discWeight_values :
    discWeight [([0, 1, 2, 3], 4, 2), ([3, 1, 0, 2], 4, 3)] {0, 1, 2, 3} 4 = 5 ∧
      discWeight [([0, 1, 2, 3], 4, 2)] {0, 1, 2, 3} 5 = 0 ∧
      discWeight [([0, 1, 2, 3], 4, 2)] {0, 1, 2, 4} 4 = 0 := by
  decide

/-! ### Descriptions -/

/-- One tetrahedron. -/
abbrev oneTetrahedron : ℕ × List (List ℕ) := (3, [[0, 1, 2, 3]])

/-- The space of one tetrahedron is a ball. -/
theorem nonempty_oneTetrahedron_homeomorph_ball :
    Nonempty (tetrahedraSpace oneTetrahedron ≃ₜ ball3) := by
  obtain ⟨e⟩ := TriangulationB.ListedSanity.nonempty_homeomorph_tetrahedraSpace
    TriangulationB.ListedSanity.isListedBy_tetrahedron
  obtain ⟨b⟩ := SimplexBall.nonempty_homeomorph_closedBall 3
  exact ⟨(e.symm.trans (Homeomorph.setCongr NormalSurface.realization_top)).trans b⟩

/-- One tetrahedron, a ball, is described by itself and no surface. -/
theorem isHierarchyDescription_oneTetrahedron :
    IsHierarchyDescription oneTetrahedron ([oneTetrahedron], [], []) :=
  have ⟨e⟩ := nonempty_oneTetrahedron_homeomorph_ball
  ⟨0, fun _ => univ, fun i => i.elim0, isHierarchy_ball e, fun _ => oneTetrahedron,
    fun _ => (Homeomorph.Set.univ _).symm, by simp, rfl, rfl, ⟨rfl, fun _ => HEq.rfl⟩,
    fun i => i.elim0⟩

/-- A description has one more triangulation than surfaces and inclusions, and starts with the
input. -/
theorem not_isHierarchyDescription_shape :
    ¬ IsHierarchyDescription oneTetrahedron ([], [], []) ∧
      ¬ IsHierarchyDescription oneTetrahedron ([oneTetrahedron, oneTetrahedron], [], []) ∧
      ¬ IsHierarchyDescription oneTetrahedron ([oneTetrahedron], [[]], []) ∧
      ¬ IsHierarchyDescription oneTetrahedron ([oneTetrahedron], [], [([], [], [])]) ∧
      ¬ IsHierarchyDescription oneTetrahedron ([(4, [[1, 2, 3, 4]])], [], []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rintro ⟨n, X, S, -, d, e, h1, h2, h3, ⟨h4, -⟩, -⟩
    have h5 := congrArg List.length h1
    simp only [List.length_ofFn, List.length_cons, List.length_nil] at h2 h3 h5
    first
      | omega
      | obtain rfl : n = 0 := by omega
        simp [h4] at h1

/-- The same complex under another number of labels is not the input. -/
theorem not_isHierarchyDescription_other_head :
    IsHierarchyDescription oneTetrahedron ([oneTetrahedron], [], []) ∧
      ¬ IsHierarchyDescription oneTetrahedron ([(4, [[0, 1, 2, 3]])], [], []) := by
  refine ⟨isHierarchyDescription_oneTetrahedron, ?_⟩
  rintro ⟨n, X, S, -, d, e, h1, h2, -, ⟨h4, -⟩, -⟩
  obtain rfl : n = 0 := by simpa using h2.symm
  simp [h4] at h1

/-- The empty complex is not what is left of a manifold after one step. -/
theorem not_isHierarchyDescription_empty_step (c : ℕ × List (List ℕ))
    (w : List (List ℕ × ℕ × ℕ)) (m : List (List ℕ) × List (List ℕ) × List (List ℕ)) :
    ¬ IsHierarchyDescription c ([c, (0, [])], [w], [m]) := by
  rintro ⟨n, X, S, hH, d, e, h1, h2, -⟩
  obtain rfl : n = 1 := by simpa using h2.symm
  have hd : d 1 = (0, []) := by
    have := congrArg (·[1]?) h1
    simpa using this.symm
  have h0 : X 1 = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => by
    have hempty {a : ℕ × List (List ℕ)} (ha : a = (0, [])) : IsEmpty (tetrahedraSpace a) := by
      subst ha
      exact ⟨fun p => by simpa [tetrahedraSpace] using p.2⟩
    exact (hempty hd).false ((e 1).symm ⟨x, hx⟩)
  have hX : X = ![univ, ∅] := by
    funext i
    fin_cases i
    · exact hH.2.1
    · exact h0
  have hS : S = ![S 0] := by
    funext i
    fin_cases i
    rfl
  rw [hX, hS] at hH
  exact not_isHierarchy_empty_step hH

/-! ### A solid torus -/

open TorusCode AbstractSimplicialComplex NormalSurface TriangulationB.NormalSurfaceSanity

/-- The solid torus of nine tetrahedra. -/
abbrev torusSpace : Set (Fin 9 → ℝ) := tetrahedraSpace TorusCode.code

/-- Its triangulation by the nine tetrahedra. -/
noncomputable abbrev torusTriangulation : TriangulationB (univ : Set torusSpace) :=
  TriangulationB.ofHomeomorph TorusCode.complex
    ((Homeomorph.setCongr TorusCode.space_eq).trans (Homeomorph.Set.univ _).symm)

/-- Its meridian disc. -/
def meridian : Set torusSpace := toSolidTorus ⁻¹' SolidTorus.spanningDisc

/-- The coordinates of the meridian disc: a triangle, a quadrilateral and a triangle. -/
abbrev meridianRecord : List (List ℕ × ℕ × ℕ) :=
  [([0, 3, 4, 5], 0, 1), ([0, 1, 4, 5], 4, 1), ([0, 1, 2, 5], 3, 1)]

/-- The type of the disc in a tetrahedron of the first prism. -/
def meridianType (t : Finset (Fin 9)) : Fin 7 :=
  if t = {0, 3, 4, 5} then 0 else if t = {0, 1, 4, 5} then 4 else 3

/-- A point of the space in the meridian disc, by coordinates. -/
theorem mem_meridian_iff {x : torusSpace} :
    x ∈ meridian ↔ x.1 6 + x.1 7 + x.1 8 = 0 ∧ x.1 0 + x.1 1 + x.1 2 = 1 / 2 :=
  toSolidTorus_snd_eq_one_iff x

/-- The simplices of the triangulation are the closed faces. -/
theorem mem_simplex_torusTriangulation {t : Finset (Fin 9)} {x : (univ : Set torusSpace)} :
    x ∈ torusTriangulation.simplex t ↔ x.1.1 ∈ closedFace t := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x.1.1, (Set.ext_iff.1 TorusCode.space_eq _).2 x.1.2⟩, hx, rfl⟩

set_option maxRecDepth 8000 in
/-- A tetrahedron of the first prism meets the meridian disc in an elementary disc of its type. -/
theorem isElementaryDisc_meridian
    (s : {t : Finset (Fin torusTriangulation.numVertices) //
      t ∈ torusTriangulation.complex ∧ t.card = 4})
    (hs : s.1 ∈ ({{0, 3, 4, 5}, {0, 1, 4, 5}, {0, 1, 2, 5}} : Finset (Finset (Fin 9)))) :
    torusTriangulation.IsElementaryDisc s (meridianType s.1)
      ((Subtype.val ⁻¹' meridian) ∩ torusTriangulation.simplex s.1) := by
  have hmem : ∀ t ∈ ({{0, 3, 4, 5}, {0, 1, 4, 5}, {0, 1, 2, 5}} : Finset (Finset (Fin 9))),
      (∀ v ∈ discCut t (meridianType t), (v.val ≤ 2 ↔ t ≠ {0, 1, 2, 5})) ∧
      (∀ v ∈ t \ discCut t (meridianType t), ¬ (v.val ≤ 2 ↔ t ≠ {0, 1, 2, 5})) ∧
      ∀ v ∈ t, v.val ≤ 5 := by
    decide
  obtain ⟨hlo, hhi, h5⟩ := hmem _ hs
  refine ⟨id, fun i : Fin 9 => if (i.val ≤ 2 ↔ s.1 ≠ {0, 1, 2, 5}) then -1 else 1, continuousOn_id,
    injOn_id _, fun _ _ => image_id _, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · dsimp only
    rw [if_pos (hlo v hv)]
    norm_num
  · dsimp only
    rw [if_neg (hhi v hv)]
    norm_num
  · have hform : ∀ y : Fin 9 → ℝ,
        ∑ i : Fin 9, (if (i.val ≤ 2 ↔ s.1 ≠ {0, 1, 2, 5}) then -1 else (1 : ℝ)) * y i = 0 ↔
          y 0 + y 1 + y 2 = y 3 + y 4 + y 5 + y 6 + y 7 + y 8 := fun y => by
      by_cases h : s.1 = {0, 1, 2, 5} <;> simp [h, Fin.sum_univ_succ] <;>
        constructor <;> intro <;> linarith
    have hhigh : ∀ y : Fin 9 → ℝ, y ∈ closedFace (s.1 : Finset (Fin 9)) →
        y 6 + y 7 + y 8 = 0 ∧ y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8 = 1 := by
      rintro y ⟨⟨-, hsum⟩, hy⟩
      change ∑ i : Fin 9, y i = 1 at hsum
      rw [TorusCode.sum_nine] at hsum
      have h6 : ∀ v : Fin 9, 5 < v.val → y v = 0 := fun v hv => hy v fun h => by
        have := h5 v h
        omega
      exact ⟨by rw [h6 6 (by decide), h6 7 (by decide), h6 8 (by decide)]; norm_num, hsum⟩
    ext x
    constructor
    · rintro ⟨hm, hx⟩
      have hx' := mem_simplex_torusTriangulation.1 hx
      obtain ⟨h678, hsum⟩ := hhigh _ hx'
      obtain ⟨-, h012⟩ := mem_meridian_iff.1 hm
      refine ⟨⟨x.1.1, (Set.ext_iff.1 TorusCode.space_eq _).2 x.1.2⟩, ⟨x.1.1, ⟨hx', ?_⟩, rfl⟩, rfl⟩
      exact (hform _).2 (by linarith)
    · rintro ⟨y, ⟨z, ⟨hz, hzero⟩, hzy⟩, rfl⟩
      obtain rfl : z = y.1 := hzy
      obtain ⟨h678, hsum⟩ := hhigh _ hz
      have hzero' := (hform y.1).1 hzero
      exact ⟨mem_meridian_iff.2 ⟨h678, show y.1 0 + y.1 1 + y.1 2 = 1 / 2 by linarith⟩,
        mem_simplex_torusTriangulation.2 hz⟩

set_option maxRecDepth 8000 in
/-- The meridian disc misses the other six tetrahedra. -/
theorem meridian_inter_simplex_eq_empty {t : Finset (Fin 9)}
    (ht : t ∈ facets \ {{0, 3, 4, 5}, {0, 1, 4, 5}, {0, 1, 2, 5}}) :
    (Subtype.val ⁻¹' meridian : Set (univ : Set torusSpace)) ∩ torusTriangulation.simplex t = ∅ := by
  have hcol : ∀ t ∈ facets \ {{0, 3, 4, 5}, {0, 1, 4, 5}, {0, 1, 2, 5}},
      (∀ v : Fin 9, v ∈ t → 3 ≤ v.val) ∨ ∀ v : Fin 9, v ∈ t → v.val ≤ 2 ∨ 6 ≤ v.val := by
    decide
  refine eq_empty_iff_forall_notMem.2 fun x ⟨hm, hx⟩ => ?_
  obtain ⟨⟨hn, hsum⟩, hzero⟩ := mem_simplex_torusTriangulation.1 hx
  rw [TorusCode.sum_nine] at hsum
  obtain ⟨h678, h012⟩ := mem_meridian_iff.1 hm
  rcases hcol t ht with h | h
  · have hz : ∀ v : Fin 9, v.val ≤ 2 → x.1.1 v = 0 := fun v hv => hzero v fun hvt => by
      have := h v hvt
      omega
    have := hz 0 (by decide)
    have := hz 1 (by decide)
    have := hz 2 (by decide)
    linarith
  · have hz : ∀ v : Fin 9, 3 ≤ v.val → v.val ≤ 5 → x.1.1 v = 0 := fun v hv hv' =>
      hzero v fun hvt => by
        have := h v hvt
        omega
    have := hz 3 (by decide) (by decide)
    have := hz 4 (by decide) (by decide)
    have := hz 5 (by decide) (by decide)
    linarith

set_option maxRecDepth 8000 in
/-- The tetrahedra of the triangulation are the nine. -/
theorem mem_facets (s : {t : Finset (Fin torusTriangulation.numVertices) //
    t ∈ torusTriangulation.complex ∧ t.card = 4}) : (s.1 : Finset (Fin 9)) ∈ facets :=
  (mem_facetComplex_card_four (by decide)).1 s.2

set_option maxRecDepth 8000 in
/-- The meridian disc is recorded by three discs. -/
theorem isRecordedBy_meridian :
    IsRecordedBy torusTriangulation (fun v => v.val) meridianRecord (Subtype.val ⁻¹' meridian) := by
  have hproper : IsProperSurface (Subtype.val ⁻¹' meridian : Set (univ : Set torusSpace)) := by
    refine isProperSurface_of_isProperDisc ?_
    rw [← image_univ_symm, isProperDisc_image_iff, meridian, ← Homeomorph.image_symm,
      isProperDisc_image_iff]
    exact SolidTorus.isProperDisc_spanningDisc
  refine ⟨⟨hproper, fun x _ => ?_, fun s => ?_⟩, fun s k => ?_⟩
  · obtain ⟨hstd, l, hl, hz⟩ := TorusCode.mem_space.1 x.1.2
    have hback : ∀ l ∈ TorusCode.code.2,
        Finset.univ.filter (fun i : Fin 9 => (i : ℕ) ∈ l) ∈ facets := by decide
    exact mem_iUnion.2 ⟨⟨_, (mem_facetComplex_card_four (by decide)).2 (hback l hl)⟩,
      mem_simplex_torusTriangulation.2
        ⟨hstd, fun i hi => hz i fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩⟩
  · by_cases hs : (s.1 : Finset (Fin 9)) ∈
        ({{0, 3, 4, 5}, {0, 1, 4, 5}, {0, 1, 2, 5}} : Finset (Finset (Fin 9)))
    · have h := isElementaryDisc_meridian s hs
      rw [pieces_of_isPreconnected (isPreconnected_of_isElementaryDisc h)
        (nonempty_of_isElementaryDisc h)]
      exact ⟨finite_singleton _, fun δ hδ => ⟨_, (mem_singleton_iff.1 hδ) ▸ h⟩⟩
    · rw [meridian_inter_simplex_eq_empty (Finset.mem_sdiff.2 ⟨mem_facets s, hs⟩), pieces_empty]
      exact ⟨finite_empty, fun δ hδ => hδ.elim⟩
  · have hval : ∀ t ∈ facets, ∀ k : Fin 7,
        (if t ∈ ({{0, 3, 4, 5}, {0, 1, 4, 5}, {0, 1, 2, 5}} : Finset (Finset (Fin 9))) ∧
          k = meridianType t then 1 else 0) =
            discWeight meridianRecord (t.image fun v => v.val) k := by
      decide
    refine Eq.trans ?_ (hval _ (mem_facets s) k)
    unfold TriangulationB.normalCoord
    by_cases hs : (s.1 : Finset (Fin 9)) ∈
        ({{0, 3, 4, 5}, {0, 1, 4, 5}, {0, 1, 2, 5}} : Finset (Finset (Fin 9)))
    · have h := isElementaryDisc_meridian s hs
      simp only
      rw [pieces_of_isPreconnected (isPreconnected_of_isElementaryDisc h)
        (nonempty_of_isElementaryDisc h)]
      by_cases hk : k = meridianType s.1
      · subst hk
        rw [if_pos ⟨hs, rfl⟩, ncard_eq_one]
        exact ⟨_, Set.ext fun δ => ⟨fun hδ => hδ.1, fun hδ => ⟨hδ, (mem_singleton_iff.1 hδ) ▸ h⟩⟩⟩
      · rw [if_neg fun hc => hk hc.2, ← ncard_empty (α := Set (univ : Set torusSpace))]
        congr 1
        exact eq_empty_iff_forall_notMem.2 fun δ hδ =>
          hk (eq_of_isElementaryDisc hδ.2 ((mem_singleton_iff.1 hδ.1) ▸ h))
    · simp only
      rw [meridian_inter_simplex_eq_empty (Finset.mem_sdiff.2 ⟨mem_facets s, hs⟩), pieces_empty,
        if_neg fun hc => hs hc.1]
      simp

set_option maxRecDepth 8000 in
/-- The triangulation is written by the nine lists. -/
theorem isListedVia_torusTriangulation :
    torusTriangulation.IsListedVia TorusCode.code fun v => v.val := by
  have hcover : ∀ t ∈ facets, ∃ l ∈ TorusCode.code.2,
      t.image (fun v => v.val) ⊆ l.toFinset := by decide
  have hback : ∀ l ∈ TorusCode.code.2,
      Finset.univ.filter (fun i : Fin 9 => (i : ℕ) ∈ l) ∈ facets := by decide
  refine ⟨fun a b h => h, fun v => Nat.le_of_lt_succ v.isLt,
    fun l _ a _ ha => ⟨⟨a, Nat.lt_succ_of_le ha⟩, rfl⟩, fun t => ?_⟩
  constructor
  · rintro ⟨hne, ⟨u, hu, htu⟩ | ⟨v, rfl⟩⟩
    · obtain ⟨l, hl, hsub⟩ := hcover u hu
      exact ⟨hne, l, hl, (Finset.image_subset_image htu).trans hsub⟩
    · have hvertex : ∀ i : Fin 9, ∃ l ∈ TorusCode.code.2, (i : ℕ) ∈ l := by decide
      obtain ⟨l, hl, hv⟩ := hvertex v
      refine ⟨hne, l, hl, ?_⟩
      rw [Finset.image_singleton, Finset.singleton_subset_iff, List.mem_toFinset]
      exact hv
  · rintro ⟨hne, l, hl, hsub⟩
    exact ⟨hne, Or.inl ⟨_, hback l hl, fun v hv => Finset.mem_filter.2
      ⟨Finset.mem_univ _, List.mem_toFinset.1 (hsub (Finset.mem_image_of_mem _ hv))⟩⟩⟩

/-- The meridian disc is recorded in the space of the nine tetrahedra. -/
theorem isRecordedIn_meridian : IsRecordedIn TorusCode.code meridianRecord meridian := by
  obtain ⟨hι, hr⟩ := NormalSurfaces.Haken.map_triangulation (Homeomorph.Set.univ torusSpace)
    isListedVia_torusTriangulation
  refine ⟨_, _, hι, fun p v a ha => ?_, ?_⟩
  · obtain rfl : a = v := Fin.ext ha
    rfl
  · have h := hr _ _ isRecordedBy_meridian
    rwa [show Homeomorph.Set.univ torusSpace '' (Subtype.val ⁻¹' meridian) = meridian from
      ext fun x => ⟨fun ⟨_, hy, hx⟩ => hx ▸ hy, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩] at h

/-- A solid torus is no ball, so a description of one has a surface. -/
theorem ne_nil_of_isHierarchyDescription_torus
    {out : List (ℕ × List (List ℕ)) × List (List (List ℕ × ℕ × ℕ)) ×
      List (List (List ℕ) × List (List ℕ) × List (List ℕ))}
    (h : IsHierarchyDescription TorusCode.code out) : out.2.1 ≠ [] := by
  obtain ⟨n, X, S, hH, d, e, -, h2, -⟩ := h
  intro h0
  obtain rfl : n = 0 := by simpa [h0] using h2.symm
  let x : torusSpace := toSolidTorus.symm (⟨0, mem_closedBall_self zero_le_one⟩, 1)
  obtain ⟨b⟩ := hH.2.2.2 x (hH.2.1 ▸ mem_univ x)
  have hX : X (Fin.last 0) = univ := hH.2.1
  have : ConnectedSpace Circle := Circle.connectedSpace
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  have : ConnectedSpace torusSpace :=
    toSolidTorus.symm.surjective.connectedSpace toSolidTorus.symm.continuous
  rw [hX, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at b
  exact not_nonempty_solidTorus_homeomorph_ball
    ⟨(toSolidTorus.symm.trans (Homeomorph.Set.univ _).symm).trans b⟩

/-- A solid torus of nine tetrahedra has a description, with at least one surface. -/
theorem exists_isHierarchyDescription_torus :
    ∃ out, IsHierarchyDescription TorusCode.code out ∧ out.2.1 ≠ [] := by
  obtain ⟨f, -, hf⟩ := exists_algorithm_hierarchy_proved
  obtain ⟨out, -, h⟩ := hf TorusCode.code (Or.inl (isTopologicalHaken_of_homeomorph
    (SolidTorus.toComplexModel.trans toSolidTorus.symm)
    TopologicalHakenSanity.isTopologicalHaken_solidTorus.1))
  exact ⟨out, h, ne_nil_of_isHierarchyDescription_torus h⟩

/-- In a description every record counts a disc of the surface: some tetrahedron and type get a
positive number. -/
theorem exists_discWeight_pos_of_isHierarchyDescription {c : ℕ × List (List ℕ)}
    {cs : List (ℕ × List (List ℕ))} {ws : List (List (List ℕ × ℕ × ℕ))}
    {ms : List (List (List ℕ) × List (List ℕ) × List (List ℕ))}
    (h : IsHierarchyDescription c (cs, ws, ms)) {w : List (List ℕ × ℕ × ℕ)} (hw : w ∈ ws) :
    ∃ (s : Finset ℕ) (k : Fin 7), s.card = 4 ∧ 0 < discWeight w s k := by
  obtain ⟨n, X, S, hH, d, e, -, hlen, -, -, hrec⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  let i : Fin n := ⟨j, hj.trans_eq hlen⟩
  obtain ⟨T, ι, hι, -, hS, hcoord⟩ := (hrec i).1 (ws[j]) (List.getElem?_eq_getElem hj)
  obtain ⟨hsub, -, -, hwit, -⟩ := hH.2.2.1 i
  obtain ⟨x, hx⟩ := hwit.2.2.nonempty
  have hx' : (e i.castSucc).symm x ∈ {x | (e i.castSucc x : tetrahedraSpace c) ∈ S i} := by
    change (e i.castSucc ((e i.castSucc).symm x) : tetrahedraSpace c) ∈ S i
    rw [(e i.castSucc).apply_symm_apply]
    exact hx
  obtain ⟨t, ht⟩ := mem_iUnion.1 (hS.2.1 hx')
  obtain ⟨hfin, hdisc⟩ := hS.2.2 t
  obtain ⟨k, hk⟩ := hdisc _ ⟨_, ⟨hx', ht⟩, rfl⟩
  have hpos := (ncard_pos (hfin.subset fun δ (hδ : δ ∈ {δ | δ ∈ TriangulationB.pieces _ ∧
    T.IsElementaryDisc t k δ}) => hδ.1)).2 ⟨_, ⟨_, ⟨hx', ht⟩, rfl⟩, hk⟩
  have h' := hcoord t k
  unfold TriangulationB.normalCoord at h'
  rw [h'] at hpos
  exact ⟨_, k, by rw [Finset.card_image_of_injective _ hι.1.injective, t.2.2], hpos⟩

/-- The surface record matters: data with no disc for a surface describe no hierarchy. -/
theorem not_isHierarchyDescription_torus_record
    (cs : List (ℕ × List (List ℕ))) (ms : List (List (List ℕ) × List (List ℕ) × List (List ℕ))) :
    ¬ IsHierarchyDescription TorusCode.code (cs, [[]], ms) := fun h => by
  obtain ⟨s, k, -, hk⟩ := exists_discWeight_pos_of_isHierarchyDescription h (List.mem_singleton_self _)
  simp [discWeight] at hk

end Manifold3.HierarchySanity
