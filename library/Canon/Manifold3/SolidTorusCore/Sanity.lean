/-
Tests for cores of solid tori.
-/
import Canon.Manifold3.SolidTorusCore
import Canon.Knot.Tame
import Canon.Manifold3.DehnFilling
import Canon.Manifold3.Heegaard
import Canon.Manifold3.LensSpace
import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Lemmas.Manifold3.RevolutionTorus
import Canon.Lemmas.Manifold3.SphereCircleComplement
import Canon.Lemmas.Surface.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tests for cores of solid tori

Examples: the circle `{0} × S¹` in `D² × S¹`, the central circle of a solid torus of revolution
in three-space, which is a closed tubular neighbourhood of that circle, and the image of the
circle `z = 0` in the solid torus `‖z‖ ≤ ‖w‖` of a lens space. The three-sphere is the union of
two solid tori with cores the circles `z = 0` and `w = 0`; these are unknotted and linked once:
each bounds an embedded disc that the other meets in one point, and the complement of the first
is an open solid torus with the second as its central circle. Every solid torus of a
Heegaard splitting of genus one has a core away from the other solid torus. A subset of a space
is a tame knot exactly when it is a core of some solid torus.

Properties: a core lies in its solid torus, is compact, is homeomorphic to a circle, and its
inclusion in the solid torus is not null-homotopic; cores are carried to cores by homeomorphisms
of the ambient space, and any two cores of a solid torus are exchanged by a homeomorphism of it.

Non-examples: the empty set, the solid torus itself, a meridian disc, its boundary circle and a
longitude on the boundary are not cores, and a contractible set such as a closed ball has no core.
-/

namespace Manifold3.SolidTorusCoreSanity

open Set Metric

/-- The central point of the disc. -/
def zeroBall : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩

/-- A boundary point of the disc. -/
def oneBall : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩

/-- The circle `{0} × S¹` is a core of the standard solid torus `D² × S¹`. -/
theorem isSolidTorusCore_model :
    IsSolidTorusCore (univ : Set (closedBall (0 : ℂ) 1 × Circle)) {x | (x.1 : ℂ) = 0} := by
  refine ⟨Homeomorph.Set.univ _, ?_⟩
  ext x
  constructor
  · intro h
    exact ⟨⟨x, mem_univ x⟩, h, rfl⟩
  · rintro ⟨y, h, rfl⟩
    exact h

/-- The circle of radius `2` in the plane `t = 0` of `ℂ × ℝ` is a core of the solid torus of
revolution formed by the points at distance at most `1` from it. -/
theorem isSolidTorusCore_revolution :
    IsSolidTorusCore {y : ℂ × ℝ | (‖y.1‖ - 2) ^ 2 + y.2 ^ 2 ≤ 1} {y | ‖y.1‖ = 2 ∧ y.2 = 0} := by
  refine ⟨RevolutionTorus.homeomorph, ?_⟩
  ext y
  constructor
  · intro hy
    exact ⟨⟨y, RevolutionTorus.centreCircle_subset hy⟩,
      (RevolutionTorus.homeomorph_fst_eq_zero_iff _).2 hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact (RevolutionTorus.homeomorph_fst_eq_zero_iff z).1 hz

/-- In the lens space `L(p, q)`, for `p ≥ 1` coprime to `q`, the image of the circle `z = 0` of
the sphere is a core of the solid torus formed by the image of the piece `‖z‖ ≤ ‖w‖`. -/
theorem isSolidTorusCore_lensSpace (p : ℕ) (q : ℤ) (hp : 1 ≤ p) (hpq : IsCoprime (p : ℤ) q) :
    IsSolidTorusCore
      (LensSpace.mk p q ''
        {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖})
      (LensSpace.mk p q '' {x | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0}) :=
  ComplexSphere.exists_homeomorph_solidTorus_core (f := LensSpace.mk p q)
    isQuotientMap_quotient_mk' (Circle.isPrimitiveRoot_exp_two_pi_div p (by omega)) (by omega) hpq
    (fun _ _ => Quotient.eq (r := lensSetoid p q))

/-- A set homeomorphic to `D² × S¹` has a core. -/
theorem exists_isSolidTorusCore_of_homeomorph {M : Type*} [TopologicalSpace M] {V : Set M}
    (e : V ≃ₜ closedBall (0 : ℂ) 1 × Circle) : ∃ c, IsSolidTorusCore V c :=
  ⟨_, e, rfl⟩

/-- In a Heegaard splitting of genus one, the first piece is a solid torus with a core that does
not meet the second piece. -/
theorem exists_isSolidTorusCore_of_isHeegaardSplitting {M : Type*} [TopologicalSpace M]
    [T2Space M] {V₁ V₂ : Set M} (h : IsHeegaardSplitting 1 V₁ V₂) :
    ∃ c, IsSolidTorusCore V₁ c ∧ Disjoint c V₂ := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_fst
  obtain ⟨f, hf⟩ := exists_homeomorph_handlebody_one
  refine ⟨_, ⟨e.trans f, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hx2
  have h0 : ((f (e x)).1 : ℂ) = 0 := hx
  have h1 : ‖((f (e x)).1 : ℂ)‖ = 1 := (hf (e x)).1 ((he x).1 hx2)
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- A core lies in its solid torus. -/
theorem subset_of_isSolidTorusCore {M : Type*} [TopologicalSpace M] {V c : Set M}
    (h : IsSolidTorusCore V c) : c ⊆ V := by
  obtain ⟨e, rfl⟩ := h
  rintro _ ⟨x, -, rfl⟩
  exact x.2

/-- A core is not empty. -/
theorem nonempty_of_isSolidTorusCore {M : Type*} [TopologicalSpace M] {V c : Set M}
    (h : IsSolidTorusCore V c) : c.Nonempty := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e.symm (zeroBall, 1), e.symm (zeroBall, 1), ?_, rfl⟩
  show ((e (e.symm (zeroBall, 1))).1 : ℂ) = 0
  rw [e.apply_symm_apply]
  rfl

/-- A core is a compact set. -/
theorem isCompact_of_isSolidTorusCore {M : Type*} [TopologicalSpace M] {V c : Set M}
    (h : IsSolidTorusCore V c) : IsCompact c := by
  obtain ⟨e, rfl⟩ := h
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hS : IsCompact {x : closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) = 0} :=
    (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const).isCompact
  have hc : IsCompact (e ⁻¹' {x : closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) = 0}) := by
    rw [← e.image_symm]
    exact hS.image e.symm.continuous
  exact hc.image continuous_subtype_val

/-- A core is homeomorphic to a circle. -/
theorem nonempty_homeomorph_circle_of_isSolidTorusCore {M : Type*} [TopologicalSpace M]
    {V c : Set M} (h : IsSolidTorusCore V c) : Nonempty (c ≃ₜ Circle) := by
  obtain ⟨e, rfl⟩ := h
  have hsub : ∀ x : Subtype.val '' (e ⁻¹' {x : closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) = 0}),
      (x : M) ∈ V := by
    rintro ⟨_, y, -, rfl⟩
    exact y.2
  have hmem : ∀ u : Circle, ((e.symm (zeroBall, u) : V) : M) ∈
      Subtype.val '' (e ⁻¹' {x : closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) = 0}) := by
    intro u
    refine ⟨e.symm (zeroBall, u), ?_, rfl⟩
    show ((e (e.symm (zeroBall, u))).1 : ℂ) = 0
    rw [e.apply_symm_apply]
    rfl
  refine ⟨{ toFun := fun x => (e ⟨x, hsub x⟩).2
            invFun := fun u => ⟨e.symm (zeroBall, u), hmem u⟩
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · rintro ⟨_, y, hy, rfl⟩
    apply Subtype.ext
    show ((e.symm (zeroBall, (e ⟨(y : M), _⟩).2) : V) : M) = y
    have h0 : (e y).1 = zeroBall := Subtype.ext hy
    have h1 : (zeroBall, (e y).2) = e y := Prod.ext h0.symm rfl
    have h2 : (⟨(y : M), y.2⟩ : V) = y := rfl
    rw [h2, h1, e.symm_apply_apply]
  · intro u
    show (e ⟨((e.symm (zeroBall, u) : V) : M), _⟩).2 = u
    have h2 : (⟨((e.symm (zeroBall, u) : V) : M), (e.symm (zeroBall, u)).2⟩ : V) =
        e.symm (zeroBall, u) := rfl
    rw [h2, e.apply_symm_apply]
  · exact continuous_snd.comp (e.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))
  · exact Continuous.subtype_mk (continuous_subtype_val.comp
      (e.symm.continuous.comp (Continuous.prodMk continuous_const continuous_id))) _

/-- A core is essential: its inclusion in the solid torus is not null-homotopic. -/
theorem not_nullhomotopic_of_isSolidTorusCore {M : Type*} [TopologicalSpace M] {V c : Set M}
    (h : IsSolidTorusCore V c) (i : C(c, V)) (hi : ∀ x : c, (i x : M) = x) :
    ¬ i.Nullhomotopic := by
  obtain ⟨e, rfl⟩ := h
  intro hn
  have hmem : ∀ u : Circle, ((e.symm (zeroBall, u) : V) : M) ∈
      Subtype.val '' (e ⁻¹' {x : closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) = 0}) := by
    intro u
    refine ⟨e.symm (zeroBall, u), ?_, rfl⟩
    show ((e (e.symm (zeroBall, u))).1 : ℂ) = 0
    rw [e.apply_symm_apply]
    rfl
  let γ : C(Circle, Subtype.val '' (e ⁻¹' {x : closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) = 0})) :=
    ⟨fun u => ⟨e.symm (zeroBall, u), hmem u⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp
        (e.symm.continuous.comp (Continuous.prodMk continuous_const continuous_id))) _⟩
  let r : C(V, Circle) := ⟨fun x => (e x).2, continuous_snd.comp e.continuous⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id (i.comp γ) r (fun u => ?_) (hn.comp_left γ)
  have h1 : i (γ u) = e.symm (zeroBall, u) := Subtype.ext (hi (γ u))
  show (e (i (γ u))).2 = u
  rw [h1, e.apply_symm_apply]

/-- Cores are carried to cores by a homeomorphism of the ambient space. -/
theorem isSolidTorusCore_image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) {V c : Set M} (h : IsSolidTorusCore V c) :
    IsSolidTorusCore (f '' V) (f '' c) := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨(f.image V).symm.trans e, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨f.image V x, ?_, rfl⟩
    simpa using hx
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(f.image V).symm z, ⟨(f.image V).symm z, by simpa using hz, rfl⟩, ?_⟩
    exact congrArg Subtype.val ((f.image V).apply_symm_apply z)

/-- Any two cores of a solid torus are exchanged by a homeomorphism of the solid torus. -/
theorem exists_homeomorph_of_isSolidTorusCore {M : Type*} [TopologicalSpace M] {V c c' : Set M}
    (h : IsSolidTorusCore V c) (h' : IsSolidTorusCore V c') :
    ∃ g : V ≃ₜ V, ∀ x : V, (x : M) ∈ c ↔ (g x : M) ∈ c' := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨e', rfl⟩ := h'
  refine ⟨e.trans e'.symm, fun x => ?_⟩
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain rfl : y = x := Subtype.ext hyx
    exact ⟨_, by simpa using hy, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    obtain rfl : y = (e.trans e'.symm) x := Subtype.ext hyx
    exact ⟨x, by simpa using hy, rfl⟩

/-- A subset of a space has a tube, as a tame knot does, exactly when it is a core of some solid
torus that is a neighbourhood of it. -/
theorem exists_isTube_iff_exists_isSolidTorusCore {M : Type*} [TopologicalSpace M] (K : Set M) :
    (∃ ν, Knot.IsTube K ν) ↔ ∃ V, V ∈ nhdsSet K ∧ IsSolidTorusCore V K := by
  constructor
  · rintro ⟨ν, hν, rfl, hn⟩
    refine ⟨range ν, hn, hν.toHomeomorph.symm.trans (Homeomorph.prodComm _ _), ?_⟩
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨hν.toHomeomorph p, ?_, rfl⟩
      show (((Homeomorph.prodComm _ _) (hν.toHomeomorph.symm (hν.toHomeomorph p))).1 : ℂ) = 0
      rw [Homeomorph.symm_apply_apply]
      exact hp
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hν.toHomeomorph.symm y, hy, ?_⟩
      have h := hν.toHomeomorph.apply_symm_apply y
      exact congrArg Subtype.val h
  · rintro ⟨V, hV, e, rfl⟩
    have hr : range (fun p : Circle × closedBall (0 : ℂ) 1 => ((e.symm (p.2, p.1) : V) : M)) =
        V := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact (e.symm (p.2, p.1)).2
      · intro hx
        refine ⟨((e ⟨x, hx⟩).2, (e ⟨x, hx⟩).1), ?_⟩
        show ((e.symm ((e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2) : V) : M) = x
        rw [Prod.mk.eta, e.symm_apply_apply]
    refine ⟨fun p => (e.symm (p.2, p.1) : V), ?_, ?_, by rw [hr]; exact hV⟩
    · exact Topology.IsEmbedding.subtypeVal.comp
        (e.symm.isEmbedding.comp (Homeomorph.prodComm _ _).isEmbedding)
    · ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨e.symm (p.2, p.1), ?_, rfl⟩
        show ((e (e.symm (p.2, p.1))).1 : ℂ) = 0
        rw [e.apply_symm_apply]
        exact hp
      · rintro ⟨y, hy, rfl⟩
        refine ⟨((e y).2, (e y).1), hy, ?_⟩
        show ((e.symm ((e y).1, (e y).2) : V) : M) = y
        rw [Prod.mk.eta, e.symm_apply_apply]

/-- The three-sphere, the unit sphere of `ℂ²`, is the union of the two solid tori `‖z‖ ≤ ‖w‖` and
`‖w‖ ≤ ‖z‖`, and the circles `z = 0` and `w = 0` are cores of them. -/
theorem isSolidTorusCore_sphere :
    IsSolidTorusCore
        {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}
        {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0} ∧
      IsSolidTorusCore
        {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}
        {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} ∧
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} ∪
        {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} = univ := by
  have h1 : IsSolidTorusCore
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0} := by
    have h : IsSolidTorusCore
        (id '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖})
        (id '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          (x : EuclideanSpace ℂ (Fin 2)) 0 = 0}) :=
      ComplexSphere.exists_homeomorph_solidTorus_core (ζ := 1) (n := 1) (m := 0)
        Topology.IsQuotientMap.id IsPrimitiveRoot.one one_ne_zero
        (by rw [Nat.cast_one]; exact isCoprime_one_left) (fun x y => by
          simp only [one_zpow, Circle.coe_one, one_mul]
          constructor
          · rintro rfl
            exact ⟨0, rfl, rfl⟩
          · rintro ⟨-, h0, h1⟩
            exact ComplexSphere.ext h0.symm h1.symm)
    rw [image_id, image_id] at h
    exact h
  have himg : ∀ P : ℂ → ℂ → Prop, ComplexSphere.swap ''
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        P ((x : EuclideanSpace ℂ (Fin 2)) 0) ((x : EuclideanSpace ℂ (Fin 2)) 1)} =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        P ((x : EuclideanSpace ℂ (Fin 2)) 1) ((x : EuclideanSpace ℂ (Fin 2)) 0)} := by
    intro P
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show P _ _
      rw [ComplexSphere.swap_zero, ComplexSphere.swap_one]
      exact hy
    · intro hx
      refine ⟨ComplexSphere.swap x, ?_, ComplexSphere.swap_swap x⟩
      show P _ _
      rw [ComplexSphere.swap_zero, ComplexSphere.swap_one]
      exact hx
  refine ⟨h1, ?_, ?_⟩
  · have h2 := isSolidTorusCore_image ComplexSphere.swap h1
    rw [himg fun z w => ‖z‖ ≤ ‖w‖, himg fun z _ => z = 0] at h2
    exact h2
  · exact eq_univ_of_forall fun x =>
      le_total ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖

/-- The cores `z = 0` and `w = 0` of the two solid tori of the three-sphere are unknotted and
linked once: the complement of the first is an open solid torus, homeomorphic to the product of
the open unit disc and the circle, in which the second is the central circle `{0} × S¹`. -/
theorem exists_homeomorph_compl_core_sphere :
    ∃ e : ({x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          (x : EuclideanSpace ℂ (Fin 2)) 0 = 0}ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) ≃ₜ
        ball (0 : ℂ) 1 × Circle,
      ∀ x : ({x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          (x : EuclideanSpace ℂ (Fin 2)) 0 = 0}ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)),
        ((x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : EuclideanSpace ℂ (Fin 2)) 1 = 0 ↔
          ((e x).1 : ℂ) = 0 :=
  ⟨ComplexSphere.complCircleHomeomorph, fun _ => Iff.rfl⟩

/-- The cores of the two solid tori of the three-sphere are linked: the inclusion of the circle
`w = 0` in the complement of the circle `z = 0` is not null-homotopic. -/
theorem not_nullhomotopic_core_compl_core_sphere
    (i : C({x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0},
      ({x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 = 0}ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))))
    (hi : ∀ x, (i x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) = x) : ¬ i.Nullhomotopic := by
  intro hn
  have hu : ∀ u : Circle, ‖(u : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := fun u => by
    rw [Circle.norm_coe, norm_zero]
    norm_num
  let γ : C(Circle, {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 1 = 0}) :=
    ⟨fun u => ⟨ComplexSphere.mk (u : ℂ) 0 (hu u), rfl⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp (continuous_pi fun j => ?_)
      fin_cases j
      · exact continuous_subtype_val
      · exact continuous_const⟩
  let r : C(({x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 = 0}ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)),
      Circle) :=
    ⟨fun x => (ComplexSphere.complCircleHomeomorph x).2,
      continuous_snd.comp ComplexSphere.complCircleHomeomorph.continuous⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id (i.comp γ) r (fun u => ?_) (hn.comp_left γ)
  apply Circle.ext
  show ((ComplexSphere.complCircleHomeomorph (i (γ u))).2 : ℂ) = u
  rw [ComplexSphere.coe_complCircleHomeomorph_snd, hi (γ u)]
  show (u : ℂ) / (‖(u : ℂ)‖ : ℂ) = u
  rw [Circle.norm_coe, Complex.ofReal_one, div_one]

/-- The three-sphere is the union of two solid tori whose cores are unknotted and linked once:
each core bounds an embedded disc, which the other core meets in exactly one point. -/
theorem exists_isSolidTorusCore_sphere_linked :
    ∃ V₁ V₂ c₁ c₂ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      V₁ ∪ V₂ = univ ∧ IsSolidTorusCore V₁ c₁ ∧ IsSolidTorusCore V₂ c₂ ∧
      (∃ f : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        Topology.IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = c₂ ∧ ∃! x, x ∈ range f ∧ x ∈ c₁) ∧
      ∃ f : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        Topology.IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = c₁ ∧ ∃! x, x ∈ range f ∧ x ∈ c₂ := by
  obtain ⟨h1, h2, h3⟩ := isSolidTorusCore_sphere
  refine ⟨_, _, _, _, h3, h1, h2, ⟨ComplexSphere.discPoint, ComplexSphere.isEmbedding_discPoint,
    ComplexSphere.image_discPoint_sphere, ComplexSphere.existsUnique_mem_range_discPoint⟩,
    ⟨ComplexSphere.swap ∘ ComplexSphere.discPoint,
      ComplexSphere.swap.isEmbedding.comp ComplexSphere.isEmbedding_discPoint, ?_, ?_⟩⟩
  · rw [image_comp, ComplexSphere.image_discPoint_sphere]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show (ComplexSphere.swap y : EuclideanSpace ℂ (Fin 2)) 0 = 0
      rw [ComplexSphere.swap_zero]
      exact hy
    · intro hx
      refine ⟨ComplexSphere.swap x, ?_, ComplexSphere.swap_swap x⟩
      show (ComplexSphere.swap x : EuclideanSpace ℂ (Fin 2)) 1 = 0
      rw [ComplexSphere.swap_one]
      exact hx
  · obtain ⟨x, ⟨⟨z, hz⟩, hx0⟩, huniq⟩ := ComplexSphere.existsUnique_mem_range_discPoint
    refine ⟨ComplexSphere.swap x, ⟨⟨z, congrArg ComplexSphere.swap hz⟩, ?_⟩, ?_⟩
    · show (ComplexSphere.swap x : EuclideanSpace ℂ (Fin 2)) 1 = 0
      rw [ComplexSphere.swap_one]
      exact hx0
    · rintro y ⟨⟨z', rfl⟩, hy⟩
      have hy' : (ComplexSphere.swap (ComplexSphere.discPoint z') : EuclideanSpace ℂ (Fin 2)) 1
          = 0 := hy
      rw [ComplexSphere.swap_one] at hy'
      exact congrArg ComplexSphere.swap (huniq _ ⟨mem_range_self z', hy'⟩)

/-- A point of `ℂ × ℝ` lies in the solid torus of revolution exactly when its Euclidean distance
from some point of the circle of radius `2` in the plane `t = 0` is at most `1`. -/
theorem revolution_eq_tubularNeighbourhood :
    {y : ℂ × ℝ | (‖y.1‖ - 2) ^ 2 + y.2 ^ 2 ≤ 1} =
      {y | ∃ c : ℂ × ℝ, (‖c.1‖ = 2 ∧ c.2 = 0) ∧ ‖y.1 - c.1‖ ^ 2 + (y.2 - c.2) ^ 2 ≤ 1} := by
  ext y
  constructor
  · intro hy
    have hy' : (‖y.1‖ - 2) ^ 2 + y.2 ^ 2 ≤ 1 := hy
    have h0 : y.1 ≠ 0 := RevolutionTorus.ne_zero_of_mem hy
    have hn : (‖y.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    refine ⟨(2 * (RevolutionTorus.direction y.1 h0 : ℂ), 0), ⟨?_, rfl⟩, ?_⟩
    · show ‖2 * (RevolutionTorus.direction y.1 h0 : ℂ)‖ = 2
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_ofNat]
    have h1 : y.1 - 2 * (RevolutionTorus.direction y.1 h0 : ℂ) =
        ((‖y.1‖ - 2 : ℝ) : ℂ) * (RevolutionTorus.direction y.1 h0 : ℂ) := by
      rw [RevolutionTorus.coe_direction]
      push_cast
      field_simp
    show ‖y.1 - 2 * (RevolutionTorus.direction y.1 h0 : ℂ)‖ ^ 2 + (y.2 - 0) ^ 2 ≤ 1
    rw [h1, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, sq_abs,
      sub_zero]
    exact hy'
  · rintro ⟨c, ⟨hc1, hc2⟩, h⟩
    show (‖y.1‖ - 2) ^ 2 + y.2 ^ 2 ≤ 1
    have h1 : |‖y.1‖ - 2| ≤ ‖y.1 - c.1‖ := by
      rw [← hc1]
      exact abs_norm_sub_norm_le y.1 c.1
    have h2 : (‖y.1‖ - 2) ^ 2 ≤ ‖y.1 - c.1‖ ^ 2 := by
      rw [← sq_abs (‖y.1‖ - 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [hc2, sub_zero] at h
    linarith

/-- The closed tubular neighbourhood of radius `1` of the circle of radius `2` in the plane
`t = 0` of `ℂ × ℝ` is a solid torus with this circle as a core. -/
theorem isSolidTorusCore_tubularNeighbourhood :
    IsSolidTorusCore
      {y : ℂ × ℝ | ∃ c : ℂ × ℝ, (‖c.1‖ = 2 ∧ c.2 = 0) ∧ ‖y.1 - c.1‖ ^ 2 + (y.2 - c.2) ^ 2 ≤ 1}
      {y | ‖y.1‖ = 2 ∧ y.2 = 0} := by
  rw [← revolution_eq_tubularNeighbourhood]
  exact isSolidTorusCore_revolution

/-- The empty set is not a core of the standard solid torus. -/
theorem not_isSolidTorusCore_empty :
    ¬ IsSolidTorusCore (univ : Set (closedBall (0 : ℂ) 1 × Circle)) ∅ := fun h =>
  (nonempty_of_isSolidTorusCore h).ne_empty rfl

/-- A solid torus is not a core of itself. -/
theorem not_isSolidTorusCore_self {M : Type*} [TopologicalSpace M] (V : Set M) :
    ¬ IsSolidTorusCore V V := by
  rintro ⟨e, h⟩
  have hx : ((e.symm (oneBall, 1) : V) : M) ∈ Subtype.val '' (e ⁻¹' {x | (x.1 : ℂ) = 0}) :=
    h ▸ (e.symm (oneBall, 1)).2
  obtain ⟨y, hy, hyx⟩ := hx
  obtain rfl : y = e.symm (oneBall, 1) := Subtype.ext hyx
  have h1 : ((e (e.symm (oneBall, 1))).1 : ℂ) = 0 := hy
  rw [e.apply_symm_apply] at h1
  exact one_ne_zero h1

/-- A subset of a meridian disc `D² × {1}` of the standard solid torus is not a core: its
inclusion is null-homotopic, through the disc. -/
theorem not_isSolidTorusCore_of_subset_meridianDisc {c : Set (closedBall (0 : ℂ) 1 × Circle)}
    (hc : ∀ x ∈ c, x.2 = 1) :
    ¬ IsSolidTorusCore (univ : Set (closedBall (0 : ℂ) 1 × Circle)) c := by
  intro h
  let i : C(c, (univ : Set (closedBall (0 : ℂ) 1 × Circle))) :=
    ⟨fun x => ⟨x, mem_univ _⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  refine not_nullhomotopic_of_isSolidTorusCore h i (fun _ => rfl) ?_
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := Metric.contractibleSpace_closedBall zero_le_one
  let j : C(c, closedBall (0 : ℂ) 1) :=
    ⟨fun x => x.1.1, continuous_fst.comp continuous_subtype_val⟩
  let d : C(closedBall (0 : ℂ) 1, (univ : Set (closedBall (0 : ℂ) 1 × Circle))) :=
    ⟨fun z => ⟨(z, 1), mem_univ _⟩,
      Continuous.subtype_mk (Continuous.prodMk continuous_id continuous_const) _⟩
  have h1 : (d.comp ((ContinuousMap.id (closedBall (0 : ℂ) 1)).comp j)).Nullhomotopic :=
    ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_left j).comp_right d
  have h2 : d.comp ((ContinuousMap.id (closedBall (0 : ℂ) 1)).comp j) = i := by
    ext1 x
    exact Subtype.ext (Prod.ext rfl (hc x x.2).symm)
  rwa [h2] at h1

/-- The meridian disc `D² × {1}` is not a core of the standard solid torus. -/
theorem not_isSolidTorusCore_meridianDisc :
    ¬ IsSolidTorusCore (univ : Set (closedBall (0 : ℂ) 1 × Circle)) {x | x.2 = 1} :=
  not_isSolidTorusCore_of_subset_meridianDisc fun _ hx => hx

/-- The meridian `∂D² × {1}` of the standard solid torus, the curve along which a solid torus is
attached in a Dehn filling, is not a core. -/
theorem not_isSolidTorusCore_meridian :
    ¬ IsSolidTorusCore (univ : Set (closedBall (0 : ℂ) 1 × Circle)) (range solidTorusMeridian) :=
  not_isSolidTorusCore_of_subset_meridianDisc fun _ ⟨_, hu⟩ => hu ▸ rfl

/-- The longitude `{1} × S¹` on the boundary of the standard solid torus is not a core: a meridian
disc can be pushed off it. -/
theorem not_isSolidTorusCore_longitude :
    ¬ IsSolidTorusCore (univ : Set (closedBall (0 : ℂ) 1 × Circle)) {x | (x.1 : ℂ) = 1} := by
  rintro ⟨e, he⟩
  let h := (Homeomorph.Set.univ (closedBall (0 : ℂ) 1 × Circle)).symm.trans e
  have hh : ∀ x, (x.1 : ℂ) = 1 ↔ ((h x).1 : ℂ) = 0 := fun x => (Set.ext_iff.1 he x).trans
    ⟨fun ⟨_, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, mem_univ x⟩, hx, rfl⟩⟩
  have hn : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≤ 1 := fun w => mem_closedBall_zero_iff.1 w.2
  let φ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1 × Circle) :=
    ⟨fun w => (⟨‖(w : ℂ)‖ * (h.symm (w, 1)).1, mem_closedBall_zero_iff.2 (by
        rw [norm_mul, Complex.norm_real, norm_norm]
        exact mul_le_one₀ (hn w) (norm_nonneg _) (hn _))⟩, (h.symm (w, 1)).2), by fun_prop⟩
  have hφ : ∀ w, ((h (φ w)).1 : ℂ) ≠ 0 := fun w h0 => by
    have h1 : (‖(w : ℂ)‖ : ℂ) * (h.symm (w, 1)).1 = 1 := (hh _).2 h0
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_real, norm_norm, norm_one] at h2
    have h3 : ‖(w : ℂ)‖ = 1 :=
      le_antisymm (hn w) (by nlinarith [hn (h.symm (w, 1)).1, norm_nonneg (w : ℂ)])
    rw [h3, Complex.ofReal_one, one_mul, hh, h.apply_symm_apply] at h1
    rw [show (w : ℂ) = 0 from h1, norm_zero] at h3
    exact zero_ne_one h3
  let F : C(closedBall (0 : ℂ) 1, {z : ℂ // z ≠ 0}) :=
    ⟨fun w => ⟨(h (φ w)).1, hφ w⟩, by fun_prop⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id (F.comp Circle.toClosedBall) Circle.ofNonzero
    (fun u => ?_) (Circle.nullhomotopic_of_extends_closedBall F)
  have hu : φ (Circle.toClosedBall u) = h.symm (Circle.toClosedBall u, 1) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change (‖(u : ℂ)‖ : ℂ) * (h.symm (Circle.toClosedBall u, 1)).1 = _
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul]
  have hF : F (Circle.toClosedBall u) = Circle.toNonzero u := by
    refine Subtype.ext ?_
    change ((h (φ (Circle.toClosedBall u))).1 : ℂ) = u
    rw [hu, h.apply_symm_apply]
    rfl
  change Circle.ofNonzero (F (Circle.toClosedBall u)) = u
  rw [hF, Circle.ofNonzero_toNonzero]

/-- A contractible set has no core: it is not a solid torus. -/
theorem not_isSolidTorusCore_of_contractibleSpace {M : Type*} [TopologicalSpace M] {V : Set M}
    [ContractibleSpace V] (c : Set M) : ¬ IsSolidTorusCore V c := by
  rintro ⟨e, -⟩
  let γ : C(Circle, V) :=
    ⟨fun u => e.symm (zeroBall, u),
      e.symm.continuous.comp (Continuous.prodMk continuous_const continuous_id)⟩
  let r : C(V, Circle) := ⟨fun x => (e x).2, continuous_snd.comp e.continuous⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id γ r (fun u => ?_)
    (Circle.nullhomotopic_of_contractibleSpace γ)
  show (e (e.symm (zeroBall, u))).2 = u
  rw [e.apply_symm_apply]

/-- The closed unit ball of three-space has no core. -/
theorem not_isSolidTorusCore_closedBall (c : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsSolidTorusCore (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) c := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  exact not_isSolidTorusCore_of_contractibleSpace c

end Manifold3.SolidTorusCoreSanity
