/-
Tests for Dehn filling with coefficients.
-/
import Canon.Manifold3.CoefficientFilling
import Canon.Manifold3.DehnFilling.Sanity
import Canon.Lemmas.Manifold3.AnnulusOuterFilling
import Canon.Lemmas.Manifold3.DehnFillingAnnulus
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.FillingInterior
import Canon.Lemmas.Surgery.SolidTorusLensSpace
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Torus.CircleCurve

/-!
# Tests for `Manifold3.BoundaryTori.IsFilling`

* The source's own statement: when every coefficient is `∞` nothing is attached, and the manifold
  is the interior of `M`, in Mathlib's sense and as the complement of the boundary.
* Link with `Manifold3.IsDehnFilling`: the interior of any space obtained by attaching solid tori
  along the tori with coefficient other than `∞`, with the coefficient curves as slopes, is the
  manifold; when no coefficient is `∞`, the manifolds are the Dehn fillings themselves.
* Properties: the manifold is determined up to homeomorphism; it exists exactly when every pair
  is coprime, over a second countable Hausdorff manifold, and only over such a manifold; it is a
  3-manifold without boundary; the pairs `(α, β)` and `(-α, -β)` give the same manifold.
* The solid torus `D² × S¹`, with its boundary torus marked by the meridian `∂D² × {1}` and the
  longitude `{1} × S¹`: the coefficient `∞` gives the open solid torus, `(1, 0)` gives `S² × S¹`,
  `(0, 1)` gives the 3-sphere, and `(α, β)` gives a manifold with cyclic fundamental group of
  order `|β|`, which is the 3-sphere exactly for `β = ± 1`.
* The thickened torus, the exterior of the Hopf link, with its two boundary tori marked: the
  coefficients `(∞, ∞)` give the open thickened torus, `((α, β), ∞)` the open solid torus, and
  `((α, β), (γ, δ))` give the 3-sphere exactly when `α δ - β γ = ± 1`.
* Non-examples: a pair that is not coprime has no manifold; the compact solid torus is not the
  manifold with coefficient `∞`; the 3-sphere is not the manifold with coefficient `(1, 0)`.
-/

namespace Manifold3

open Set Metric Topology
open scoped Manifold OnePoint

universe u w

section Properties

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}
  (T : BoundaryTori M k) {d : Fin k → OnePoint (ℤ × ℤ)} {X : Type w} [TopologicalSpace X]

/-- Link with `Manifold3.IsDehnFilling`. Let `W` be any space, in any universe, obtained from `M`
by attaching solid tori along the boundary tori whose coefficient is a pair, with meridians glued
onto the curves of these pairs. Then the complement of the boundary of `W` is the manifold with
coefficients `d`. That the pairs are coprime need not be assumed. -/
theorem BoundaryTori.isFilling_compl_boundary_of_isDehnFilling
    {p : {i // d i ≠ ∞} → ℤ × ℤ} (hp : ∀ i, d i.1 = p i) {W : Type w} [TopologicalSpace W]
    (h : IsDehnFilling M (fun i : {i // d i ≠ ∞} => range (T.torus i))
      (fun i => T.curve i (p i).1 (p i).2) W) :
    T.IsFilling d ↥(TopManifold.boundary 3 W)ᶜ := by
  obtain ⟨W', _, ⟨e⟩⟩ := h.exists_homeomorph_small
  refine ⟨p, fun i => ⟨hp i, ?_⟩, W', inferInstance, h.of_homeomorph_right e,
    ⟨TopManifold.complBoundaryHomeomorph 3 e⟩⟩
  exact Torus.slopeMap_injective_iff.1 fun u v huv =>
    (h.curve i).2.1 (congrArg (T.torus i) huv)

/-- Uniqueness. The manifold with given coefficients is determined up to homeomorphism: if `X`
is one, the others are the spaces homeomorphic to `X`. -/
theorem BoundaryTori.IsFilling.iff_nonempty_homeomorph {Y : Type*} [TopologicalSpace Y]
    (h : T.IsFilling d X) : T.IsFilling d Y ↔ Nonempty (X ≃ₜ Y) := by
  obtain ⟨p, hp, W, _, hW, ⟨e⟩⟩ := h
  constructor
  · rintro ⟨p', hp', W', _, hW', ⟨e'⟩⟩
    have hpp : p' = p := funext fun i => OnePoint.coe_injective ((hp' i).1.symm.trans (hp i).1)
    subst hpp
    obtain ⟨f⟩ := hW.nonempty_homeomorph hW'
    exact ⟨e.trans ((TopManifold.complBoundaryHomeomorph 3 f).trans e'.symm)⟩
  · rintro ⟨f⟩
    exact ⟨p, hp, W, inferInstance, hW, ⟨f.symm.trans e⟩⟩

/-- The source's statement `M_{∞, …, ∞} = M`, with the interior as the complement of the
boundary: when every coefficient is `∞`, the manifold is the interior of `M`. -/
theorem BoundaryTori.isFilling_infty_iff_compl_boundary [T2Space M] [SecondCountableTopology M] :
    T.IsFilling (fun _ => ∞) X ↔ Nonempty (X ≃ₜ ↥(TopManifold.boundary 3 M)ᶜ) := by
  have : IsEmpty {i : Fin k // (fun _ : Fin k => (∞ : OnePoint (ℤ × ℤ))) i ≠ ∞} :=
    ⟨fun i => i.2 rfl⟩
  constructor
  · rintro ⟨p, -, W, _, hW, ⟨e⟩⟩
    obtain ⟨-, ⟨f⟩⟩ := isDehnFilling_isEmpty_iff.1 hW
    exact ⟨e.trans (TopManifold.complBoundaryHomeomorph 3 f.symm)⟩
  · rintro ⟨e⟩
    exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, M, inferInstance,
      isDehnFilling_isEmpty_iff.2
        ⟨TopManifold.IsTopologicalManifold.of_chartedSpace, ⟨Homeomorph.refl M⟩⟩, ⟨e⟩⟩

/-- The source's statement `M_{∞, …, ∞} = M`, with Mathlib's interior of a manifold with
boundary: when every coefficient is `∞`, the manifold is the interior of `M`. -/
theorem BoundaryTori.isFilling_infty_iff [T2Space M] [SecondCountableTopology M] :
    T.IsFilling (fun _ => ∞) X ↔ Nonempty (X ≃ₜ ↥((𝓡∂ 3).interior M)) := by
  have hint : (TopManifold.boundary 3 M)ᶜ = (𝓡∂ 3).interior M := by
    rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
  rw [T.isFilling_infty_iff_compl_boundary]
  exact ⟨fun ⟨e⟩ => ⟨e.trans (Homeomorph.setCongr hint)⟩,
    fun ⟨e⟩ => ⟨e.trans (Homeomorph.setCongr hint.symm)⟩⟩

/-- Property. The pairs of a tuple of coefficients that has a manifold are coprime. -/
theorem BoundaryTori.IsFilling.isCoprime (h : T.IsFilling d X) {i : Fin k} {a b : ℤ}
    (hi : d i = ((a, b) : ℤ × ℤ)) : IsCoprime a b := by
  obtain ⟨p, hp, -⟩ := h
  have hne : d i ≠ ∞ := hi ▸ OnePoint.coe_ne_infty _
  obtain ⟨h1, h2⟩ := hp ⟨i, hne⟩
  have h3 : p ⟨i, hne⟩ = (a, b) := OnePoint.coe_injective (h1.symm.trans hi)
  rw [h3] at h2
  exact h2

/-- Domain. A manifold with coefficients exists only over a 3-manifold in the strict sense: if
some space is the manifold with coefficients `d`, then `M` is Hausdorff and second countable. -/
theorem BoundaryTori.IsFilling.t2Space_and_secondCountableTopology (h : T.IsFilling d X) :
    T2Space M ∧ SecondCountableTopology M := by
  obtain ⟨p, hp, W, _, hW, -⟩ := h
  exact ⟨hW.isTopologicalManifold.t2Space, hW.isTopologicalManifold.secondCountableTopology⟩

/-- Existence. On a second countable Hausdorff manifold, a tuple of coefficients has a manifold
exactly when each of its pairs is coprime. -/
theorem BoundaryTori.exists_isFilling_iff [T2Space M] [SecondCountableTopology M] :
    (∃ (X : Type u) (_ : TopologicalSpace X), T.IsFilling d X) ↔
      ∀ i a b, d i = (((a, b) : ℤ × ℤ) : OnePoint (ℤ × ℤ)) → IsCoprime a b := by
  constructor
  · rintro ⟨X, _, h⟩ i a b hi
    exact h.isCoprime T hi
  · intro hd
    have hex : ∀ i : {i // d i ≠ ∞}, ∃ x : ℤ × ℤ, d i.1 = x := fun i =>
      (OnePoint.ne_infty_iff_exists.1 i.2).imp fun x hx => hx.symm
    choose p hp using hex
    obtain ⟨W, _, hW⟩ := T.exists_isDehnFilling_curve (f := fun i : {i // d i ≠ ∞} => i.1)
      Subtype.val_injective p fun i => hd i.1 _ _ (hp i)
    exact ⟨_, _, T.isFilling_compl_boundary_of_isDehnFilling hp hW⟩

/-- Link with `Manifold3.IsDehnFilling` (closed fillings). When no coefficient is `∞`, the
manifolds with the coefficients `p` are the spaces obtained from `M` by attaching a solid torus
along every boundary torus, with the curves of the pairs as slopes: nothing of the boundary is
left, so no interior has to be taken. -/
theorem BoundaryTori.isFilling_coe_iff (p : Fin k → ℤ × ℤ) :
    T.IsFilling (fun i => (p i : OnePoint (ℤ × ℤ))) X ↔
      IsDehnFilling M (fun i => range (T.torus i)) (fun i => T.curve i (p i).1 (p i).2) X := by
  have hP : ∀ i, (fun i => (p i : OnePoint (ℤ × ℤ))) i ≠ ∞ := fun i => OnePoint.coe_ne_infty _
  have hbd := T.iUnion_range_eq_boundary
  constructor
  · rintro ⟨p', hp', W, _, hW, ⟨e⟩⟩
    have hpp : p' = fun i => p i.1 := funext fun i => OnePoint.coe_injective (hp' i).1.symm
    subst hpp
    have hW' : IsDehnFilling M (fun i => range (T.torus i))
        (fun i => T.curve i (p i).1 (p i).2) W := (isDehnFilling_subtype_iff hP).1 hW
    obtain ⟨f⟩ := hW'.nonempty_homeomorph_compl_boundary hbd
    exact hW'.of_homeomorph_right (f.trans e.symm)
  · intro h
    have h' : IsDehnFilling M
        (fun i : {i // (fun i => (p i : OnePoint (ℤ × ℤ))) i ≠ ∞} => range (T.torus i))
        (fun i => T.curve i (p i).1 (p i).2) X := (isDehnFilling_subtype_iff hP).2 h
    obtain ⟨f⟩ := h.nonempty_homeomorph_compl_boundary hbd
    exact ((T.isFilling_compl_boundary_of_isDehnFilling (fun i => rfl) h').iff_nonempty_homeomorph
      T).2 ⟨f.symm⟩

/-- Property. The manifold with given coefficients is a 3-manifold without boundary. -/
theorem BoundaryTori.IsFilling.isTopologicalManifold (h : T.IsFilling d X) :
    TopManifold.IsTopologicalManifold 3 X ∧ TopManifold.boundary 3 X = ∅ := by
  obtain ⟨p, hp, W, _, hW, ⟨e⟩⟩ := h
  have hWm := hW.isTopologicalManifold_filling
  have ho : IsOpen (TopManifold.boundary 3 W)ᶜ := hWm.isClosed_boundary.isOpen_compl
  refine ⟨(hWm.of_isOpen ho).of_homeomorph e.symm, ?_⟩
  have h1 : TopManifold.boundary 3 ↥(TopManifold.boundary 3 W)ᶜ = ∅ := by
    rw [TopManifold.boundary_subtype_of_isOpen ho]
    ext x
    simp
  rw [← TopManifold.preimage_boundary (n := 3) e, h1, preimage_empty]

/-- Property. The pairs `(α, β)` and `(-α, -β)` give the same manifold: they give the same curve,
run in its two directions. -/
theorem BoundaryTori.isFilling_neg_iff (p : Fin k → ℤ × ℤ) :
    T.IsFilling (fun i => ((-p i : ℤ × ℤ) : OnePoint (ℤ × ℤ))) X ↔
      T.IsFilling (fun i => (p i : OnePoint (ℤ × ℤ))) X := by
  rw [T.isFilling_coe_iff, T.isFilling_coe_iff]
  have hc : (fun i => T.curve i (-p i).1 (-p i).2) =
      fun i u => T.curve i (p i).1 (p i).2 (Homeomorph.inv Circle u) := by
    funext i u
    simp [BoundaryTori.curve, zpow_neg]
  rw [hc]
  exact isDehnFilling_comp_homeomorph_iff fun _ => Homeomorph.inv Circle

/-- Non-example. A tuple of coefficients with a pair that is not coprime, such as `(2, 0)` or
`(0, 0)`, has no manifold. -/
theorem BoundaryTori.not_isFilling_of_not_isCoprime {i : Fin k} {a b : ℤ}
    (hi : d i = ((a, b) : ℤ × ℤ)) (hab : ¬ IsCoprime a b) : ¬ T.IsFilling d X :=
  fun h => hab (h.isCoprime T hi)

end Properties

section SolidTorus

/-- Example. The solid torus `D² × S¹` is a manifold with one boundary torus, which may be marked
so that the point `(u, v)` of the torus has disc coordinate `u` and circle coordinate `v`: the
first generator is the meridian `∂D² × {1}`, the second one the longitude `{1} × S¹`. -/
theorem exists_boundaryTori_solidTorus_coord :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (closedBall (0 : ℂ) 1 × Circle))
      (T : BoundaryTori (closedBall (0 : ℂ) 1 × Circle) 1),
      ∀ u v : Circle, ((T.torus 0 (u, v)).1 : ℂ) = u ∧ (T.torus 0 (u, v)).2 = v :=
  exists_boundaryTori_closedBall_prod_circle

variable [ChartedSpace (EuclideanHalfSpace 3) (closedBall (0 : ℂ) 1 × Circle)]
  (T : BoundaryTori (closedBall (0 : ℂ) 1 × Circle) 1) {X : Type w} [TopologicalSpace X]

/-- Value. With the coefficient `∞` the manifold of the solid torus `D² × S¹` is the open solid
torus. -/
theorem isFilling_solidTorus_infty_iff :
    T.IsFilling (fun _ => ∞) X ↔ Nonempty (X ≃ₜ ball (0 : ℂ) 1 × Circle) := by
  obtain ⟨f⟩ := nonempty_homeomorph_compl_boundary_solidTorus
  rw [T.isFilling_infty_iff_compl_boundary]
  exact ⟨fun ⟨e⟩ => ⟨e.trans f⟩, fun ⟨e⟩ => ⟨e.trans f.symm⟩⟩

/-- Non-example. The interior has to be taken: the compact solid torus is not the manifold of
the solid torus with the coefficient `∞`. -/
theorem not_isFilling_solidTorus_infty_self :
    ¬ T.IsFilling (fun _ => ∞) (closedBall (0 : ℂ) 1 × Circle) := by
  rw [isFilling_solidTorus_infty_iff]
  rintro ⟨e⟩
  exact not_compactSpace_ball_prod_circle e.compactSpace

/-- Non-example. The pair `(2, 0)` is not coprime, and no space is the manifold of the solid
torus with this coefficient. -/
theorem not_isFilling_solidTorus_two_zero :
    ¬ T.IsFilling (fun _ => (((2, 0) : ℤ × ℤ) : OnePoint (ℤ × ℤ))) X :=
  T.not_isFilling_of_not_isCoprime (i := 0) rfl (by rw [Int.isCoprime_iff_gcd_eq_one]; decide)

variable (hT : ∀ u v : Circle, ((T.torus 0 (u, v)).1 : ℂ) = u ∧ (T.torus 0 (u, v)).2 = v)
include hT

/-- Value. For the solid torus `D² × S¹` with its boundary torus marked by the meridian and the
longitude, the manifolds with the coefficient `(α, β)` are the spaces obtained from the solid
torus by attaching a solid torus along the curve `u ↦ (u ^ α, u ^ β)` of the boundary torus. -/
theorem isFilling_solidTorus_coe_iff (a b : ℤ) :
    T.IsFilling (fun _ => (((a, b) : ℤ × ℤ) : OnePoint (ℤ × ℤ))) X ↔
      IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩,
          u ^ b)) X :=
  (T.isFilling_coe_iff fun _ => (a, b)).trans (isDehnFilling_solidTorus_curve_iff T hT a b)

/-- Value. The manifold of the solid torus with the coefficient `(α, β)` is the 3-sphere exactly
when `β = ± 1`: the generators are not interchangeable. -/
theorem isFilling_solidTorus_sphere_iff (a b : ℤ) :
    T.IsFilling (fun _ => (((a, b) : ℤ × ℤ) : OnePoint (ℤ × ℤ)))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ b = 1 ∨ b = -1 :=
  (isFilling_solidTorus_coe_iff T hT a b).trans
    (Surgery.Unknot.isDehnFilling_solidTorus_sphere_iff a b)

/-- Value. The manifold of the solid torus with the coefficient `(α, β)` is path connected, and
its fundamental group is cyclic of order `|β|`, infinite cyclic for `β = 0`: it is a lens
space. -/
theorem fundamentalGroup_of_isFilling_solidTorus {a b : ℤ}
    (h : T.IsFilling (fun _ => (((a, b) : ℤ × ℤ) : OnePoint (ℤ × ℤ))) X) :
    PathConnectedSpace X ∧
      ∀ x : X, Nonempty (FundamentalGroup X x ≃* Multiplicative (ZMod b.natAbs)) :=
  Surgery.Unknot.pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling
    ((isFilling_solidTorus_coe_iff T hT a b).1 h)

/-- Value. With the coefficient `(1, 0)`, the meridian, the manifold of the solid torus is
`S² × S¹`. -/
theorem isFilling_solidTorus_meridian_iff :
    T.IsFilling (fun _ => (((1, 0) : ℤ × ℤ) : OnePoint (ℤ × ℤ))) X ↔
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle ≃ₜ X) := by
  rw [isFilling_solidTorus_coe_iff T hT 1 0, ← isDehnFilling_solidTorus_meridian_iff]
  have hc : (fun (_ : Fin 1) (u : Circle) => ((⟨((u ^ (1 : ℤ) : Circle) : ℂ),
      mem_closedBall_zero_iff.2 (u ^ (1 : ℤ)).norm_coe.le⟩ : closedBall (0 : ℂ) 1),
      u ^ (0 : ℤ))) = fun _ => solidTorusMeridian := by
    funext _ u
    simp [solidTorusMeridian]
  rw [hc]
  exact (isDehnFilling_comp_equiv_iff (M := X) (T := fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
    (c := fun _ => solidTorusMeridian) (Equiv.ofUnique Unit (Fin 1))).symm

/-- Value. With the coefficient `(0, 1)`, the longitude, the manifold of the solid torus is the
3-sphere. -/
theorem isFilling_solidTorus_longitude_iff :
    T.IsFilling (fun _ => (((0, 1) : ℤ × ℤ) : OnePoint (ℤ × ℤ))) X ↔
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ X) := by
  rw [isFilling_solidTorus_coe_iff T hT 0 1, ← isDehnFilling_solidTorus_longitude_iff]
  have hc : (fun (_ : Fin 1) (u : Circle) => ((⟨((u ^ (0 : ℤ) : Circle) : ℂ),
      mem_closedBall_zero_iff.2 (u ^ (0 : ℤ)).norm_coe.le⟩ : closedBall (0 : ℂ) 1),
      u ^ (1 : ℤ))) = fun _ u => (⟨1, mem_closedBall_zero_iff.mpr norm_one.le⟩, u) := by
    funext _ u
    simp
  rw [hc]
  exact (isDehnFilling_comp_equiv_iff (M := X) (T := fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
    (c := fun _ u => ((⟨1, mem_closedBall_zero_iff.mpr norm_one.le⟩ : closedBall (0 : ℂ) 1), u))
    (Equiv.ofUnique Unit (Fin 1))).symm

/-- Non-example. The 3-sphere is not the manifold of the solid torus with the coefficient
`(1, 0)`, which is `S² × S¹`. -/
theorem not_isFilling_solidTorus_meridian_sphere :
    ¬ T.IsFilling (fun _ => (((1, 0) : ℤ × ℤ) : OnePoint (ℤ × ℤ)))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isFilling_solidTorus_sphere_iff T hT]
  norm_num

end SolidTorus

section ThickenedTorus

/-- Example (the source's). The exterior of the Hopf link is the thickened torus, here the
product of the annulus `1/4 ≤ ‖x‖ ≤ 2` and the circle. It is a manifold with two boundary tori,
which may be marked so that the point `(u, v)` of the outer torus has the coordinates `(2 u, v)`
and the point `(u, v)` of the inner torus the coordinates `(u / 4, v)`. -/
theorem exists_boundaryTori_thickenedTorus_coord :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3)
        (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle))
      (T : BoundaryTori (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle) 2),
      (∀ u v : Circle, ((T.torus 0 (u, v)).1 : ℂ) = 2 * u ∧ (T.torus 0 (u, v)).2 = v) ∧
      ∀ u v : Circle, ((T.torus 1 (u, v)).1 : ℂ) = 1 / 4 * u ∧ (T.torus 1 (u, v)).2 = v :=
  exists_boundaryTori_annulus_prod_circle

variable [ChartedSpace (EuclideanHalfSpace 3)
    (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle)]
  (T : BoundaryTori (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle) 2)
  {X : Type w} [TopologicalSpace X]

/-- Value. With the coefficients `(∞, ∞)` the manifold of the thickened torus is the open
thickened torus. -/
theorem isFilling_thickenedTorus_infty_iff :
    T.IsFilling ![∞, ∞] X ↔
      Nonempty (X ≃ₜ ↥(ball (0 : ℂ) 2 \ closedBall (0 : ℂ) (1 / 4)) × Circle) := by
  obtain ⟨f⟩ := nonempty_homeomorph_compl_boundary_thickenedTorus
  have hd : (![∞, ∞] : Fin 2 → OnePoint (ℤ × ℤ)) = fun _ => ∞ := by
    funext i
    fin_cases i <;> rfl
  rw [hd, T.isFilling_infty_iff_compl_boundary]
  exact ⟨fun ⟨e⟩ => ⟨e.trans f⟩, fun ⟨e⟩ => ⟨e.trans f.symm⟩⟩

variable (h₀ : ∀ u v : Circle, ((T.torus 0 (u, v)).1 : ℂ) = 2 * u ∧ (T.torus 0 (u, v)).2 = v)
  (h₁ : ∀ u v : Circle, ((T.torus 1 (u, v)).1 : ℂ) = 1 / 4 * u ∧ (T.torus 1 (u, v)).2 = v)

include h₀ in
/-- Value. With a coprime pair `(α, β)` at the outer torus and `∞` at the inner torus, the
manifold of the thickened torus is the open solid torus, whatever the pair. -/
theorem isFilling_thickenedTorus_outer_iff {a b : ℤ} (hab : IsCoprime a b) :
    T.IsFilling ![(((a, b) : ℤ × ℤ) : OnePoint (ℤ × ℤ)), ∞] X ↔
      Nonempty (X ≃ₜ ball (0 : ℂ) 1 × Circle) := by
  obtain ⟨x, y, hxy⟩ := hab
  have hr : range (T.torus 0) = {z | ‖(z.1 : ℂ)‖ = 2} := by
    rw [range_eq_of_coord (r := 2) two_ne_zero h₀]
    norm_num
  have h1 := AnnulusOuterFilling.isDehnFilling_outer hxy (T.curve 0 a b)
    fun t => h₀ (t ^ a) (t ^ b)
  rw [← hr] at h1
  let σ : Fin 1 ≃ {i : Fin 2 // ![(((a, b) : ℤ × ℤ) : OnePoint (ℤ × ℤ)), ∞] i ≠ ∞} :=
    { toFun := fun _ => ⟨0, OnePoint.coe_ne_infty _⟩
      invFun := fun _ => 0
      left_inv := fun i => (Fin.fin_one_eq_zero i).symm
      right_inv := fun ⟨i, hi⟩ => by
        fin_cases i
        · rfl
        · exact absurd rfl hi }
  have h2 : IsDehnFilling (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle)
      (fun i : {i : Fin 2 // ![(((a, b) : ℤ × ℤ) : OnePoint (ℤ × ℤ)), ∞] i ≠ ∞} =>
        range (T.torus i))
      (fun i => T.curve i ((fun _ => ((a, b) : ℤ × ℤ)) i).1 ((fun _ => ((a, b) : ℤ × ℤ)) i).2)
      (closedBall (0 : ℂ) 1 × Circle) :=
    (isDehnFilling_comp_equiv_iff σ).1 h1
  have h3 := T.isFilling_compl_boundary_of_isDehnFilling (p := fun _ => (a, b))
    (fun ⟨i, hi⟩ => by
      fin_cases i
      · rfl
      · exact absurd rfl hi) h2
  obtain ⟨f⟩ := nonempty_homeomorph_compl_boundary_solidTorus
  rw [h3.iff_nonempty_homeomorph T]
  exact ⟨fun ⟨e⟩ => ⟨e.symm.trans f⟩, fun ⟨e⟩ => ⟨(e.trans f.symm).symm⟩⟩

include h₀ h₁ in
/-- Value. With the pairs `(α, β)` at the outer torus and `(γ, δ)` at the inner torus, the
manifold of the thickened torus is the 3-sphere exactly when `α δ - β γ = ± 1`. -/
theorem isFilling_thickenedTorus_sphere_iff (a b c d : ℤ) :
    T.IsFilling ![(((a, b) : ℤ × ℤ) : OnePoint (ℤ × ℤ)), (((c, d) : ℤ × ℤ) : OnePoint (ℤ × ℤ))]
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ a * d - b * c = 1 ∨ a * d - b * c = -1 := by
  have hd : (![(((a, b) : ℤ × ℤ) : OnePoint (ℤ × ℤ)), (((c, d) : ℤ × ℤ) : OnePoint (ℤ × ℤ))] :
      Fin 2 → OnePoint (ℤ × ℤ)) =
      fun i => ((![(a, b), (c, d)] i : ℤ × ℤ) : OnePoint (ℤ × ℤ)) := by
    funext i
    fin_cases i <;> rfl
  have hr0 : range (T.torus 0) = {z | ‖(z.1 : ℂ)‖ = 2} := by
    rw [range_eq_of_coord (r := 2) two_ne_zero h₀]
    norm_num
  have hr1 : range (T.torus 1) = {z | ‖(z.1 : ℂ)‖ = 1 / 4} := by
    rw [range_eq_of_coord (r := 1 / 4) (by norm_num) h₁]
    norm_num
  rw [hd, T.isFilling_coe_iff,
    isDehnFilling_annulus_pair_sphere_iff (Homeomorph.refl _) b a d c hr0 hr1
      (fun t => h₀ (t ^ a) (t ^ b)) fun t => h₁ (t ^ c) (t ^ d)]
  constructor
  · rintro (h | h)
    · right
      linarith
    · left
      linarith
  · rintro (h | h)
    · right
      linarith
    · left
      linarith

end ThickenedTorus

section Examples

/-- Example, with nothing assumed. The solid torus `D² × S¹` has an atlas and a marking of its
boundary torus for which the manifold with the coefficient `∞` is the open solid torus, the one
with `(1, 0)` is `S² × S¹` and not the 3-sphere, the one with `(0, 1)` is the 3-sphere, and
`(2, 0)` has none. -/
theorem exists_isFilling_solidTorus :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (closedBall (0 : ℂ) 1 × Circle))
      (T : BoundaryTori (closedBall (0 : ℂ) 1 × Circle) 1),
      T.IsFilling (fun _ => ∞) (ball (0 : ℂ) 1 × Circle) ∧
      T.IsFilling (fun _ => (((1, 0) : ℤ × ℤ) : OnePoint (ℤ × ℤ)))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ∧
      ¬ T.IsFilling (fun _ => (((1, 0) : ℤ × ℤ) : OnePoint (ℤ × ℤ)))
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      T.IsFilling (fun _ => (((0, 1) : ℤ × ℤ) : OnePoint (ℤ × ℤ)))
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      ∀ (X : Type w) [TopologicalSpace X],
        ¬ T.IsFilling (fun _ => (((2, 0) : ℤ × ℤ) : OnePoint (ℤ × ℤ))) X := by
  obtain ⟨cs, T, hT⟩ := exists_boundaryTori_solidTorus_coord
  exact ⟨cs, T, (isFilling_solidTorus_infty_iff T).2 ⟨Homeomorph.refl _⟩,
    (isFilling_solidTorus_meridian_iff T hT).2 ⟨Homeomorph.refl _⟩,
    not_isFilling_solidTorus_meridian_sphere T hT,
    (isFilling_solidTorus_longitude_iff T hT).2 ⟨Homeomorph.refl _⟩,
    fun _ _ => not_isFilling_solidTorus_two_zero T⟩

/-- Example, with nothing assumed (the source's exterior of the Hopf link). The thickened torus
has an atlas and a marking of its two boundary tori for which `(∞, ∞)` gives the open thickened
torus, `((1, 0), ∞)` the open solid torus, `((1, 0), (0, 1))` the 3-sphere, and
`((1, 0), (1, 0))` does not give the 3-sphere. -/
theorem exists_isFilling_thickenedTorus :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3)
        (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle))
      (T : BoundaryTori (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle) 2),
      T.IsFilling ![∞, ∞] (↥(ball (0 : ℂ) 2 \ closedBall (0 : ℂ) (1 / 4)) × Circle) ∧
      T.IsFilling ![(((1, 0) : ℤ × ℤ) : OnePoint (ℤ × ℤ)), ∞] (ball (0 : ℂ) 1 × Circle) ∧
      T.IsFilling ![(((1, 0) : ℤ × ℤ) : OnePoint (ℤ × ℤ)), (((0, 1) : ℤ × ℤ) : OnePoint (ℤ × ℤ))]
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      ¬ T.IsFilling
        ![(((1, 0) : ℤ × ℤ) : OnePoint (ℤ × ℤ)), (((1, 0) : ℤ × ℤ) : OnePoint (ℤ × ℤ))]
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨cs, T, h₀, h₁⟩ := exists_boundaryTori_thickenedTorus_coord
  exact ⟨cs, T, (isFilling_thickenedTorus_infty_iff T).2 ⟨Homeomorph.refl _⟩,
    (isFilling_thickenedTorus_outer_iff T h₀ isCoprime_one_left).2 ⟨Homeomorph.refl _⟩,
    (isFilling_thickenedTorus_sphere_iff T h₀ h₁ 1 0 0 1).2 (Or.inl (by norm_num)),
    fun h => by
      have := (isFilling_thickenedTorus_sphere_iff T h₀ h₁ 1 0 1 0).1 h
      norm_num at this⟩

end Examples

end Manifold3
