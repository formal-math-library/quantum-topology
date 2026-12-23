/-
The order of stacking matters for the action of the skein algebra of a Heegaard surface on the
skein module of the first handlebody: the meridian and the longitude of the Clifford torus do
not commute on the vector of the empty link.
-/
import Canon.Lemmas.WRT.CliffordVectors
import Canon.Lemmas.Skein.TorusCrossing

/-!
# The action through the collar is not commutative

Let `s` be a Heegaard splitting of the 3-sphere along a surface `F`.  A skein of the thickened
surface acts on a skein of the first handlebody through the collar, after the skein of the
handlebody has been pushed off the collar.

* `WRT.HeegaardSplitting.collarAction_comm_of_forall_union`: if the values of the action on
  framed links were asked for every framed link of the handlebody, pushed off the collar or
  not, any two skeins of the surface would commute on the class of the empty link.
* `WRT.Clifford.skeinOperator_meridian_longitude_mk_empty`: for the splitting along the Clifford
  torus, the operator of the meridian multiplies the vector of the core of the first solid
  torus by `-(A⁴ + A⁻⁴)`.
* `WRT.Clifford.skeinOperator_meridian_longitude_ne`: over a field, when `A² + A⁻² ≠ 0` and
  `A⁴ + A⁻⁴ ≠ A² + A⁻²`, the operators of the meridian and of the longitude do not commute on
  the vector of the empty link; `WRT.Clifford.exists_collarAction_comm_ne` gives such a
  splitting over the rationals at `A = 2`.
-/

open scoped Manifold ContDiff
open Skein Set

namespace WRT

open BHMVSpace (collarAction)

namespace HeegaardSplitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **Why the link of the handlebody is pushed off the collar.**  Suppose that a bilinear map
sends the classes of a framed link `L` of the thickened surface and of every framed link `L'` of
the first handlebody, on the collar or off it, to the class of every framed link formed by `L'`
and the copy of `L` in the collar.  Then any two skeins of the surface commute on the class of
the empty link: a link of the collar lying above the copy of `L` is among the links `L'`. -/
theorem collarAction_comm_of_forall_union [T2Space F]
    {act : SkeinAlgebra oF R A →ₗ[R] SkeinModule s.lowerOrientation R A →ₗ[R]
      SkeinModule s.lowerOrientation R A}
    (hact : ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L' K : FramedLink (𝓡 3) s.lower),
      (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower) →
        act (SkeinModule.mk (thickenedOrientation oF) R A L)
          (SkeinModule.mk s.lowerOrientation R A L') = SkeinModule.mk s.lowerOrientation R A K)
    (x y : SkeinAlgebra oF R A) :
    collarAction s R A y (collarAction s R A x (SkeinModule.mk s.lowerOrientation R A ∅)) =
      collarAction s R A x (collarAction s R A y (SkeinModule.mk s.lowerOrientation R A ∅)) := by
  have e : act = collarAction s R A :=
    (s.existsUnique_collarAction R A).unique (fun L L' K _ hK => hact L L' K hK)
      (s.isCollarAction_collarAction R A)
  subst e
  have hoff : Disjoint (range s.collar) ((∅ : FramedLink (𝓡 3) s.lower) : Set s.lower) := by
    rw [FramedLink.coe_empty]
    exact disjoint_empty _
  -- the two orders of stacking on framed links
  have key : ∀ Lx Ly : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Ly)
          (collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Lx)
            (SkeinModule.mk s.lowerOrientation R A ∅)) =
        collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Lx)
          (collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Ly)
            (SkeinModule.mk s.lowerOrientation R A ∅)) := by
    intro Lx Ly
    obtain ⟨K₁, hK₁⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower
      s.coe_collar (Lx.stack ∅) hoff
    obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower
      s.coe_collar (Lx.stack Ly) hoff
    have h₁ : collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Lx)
        (SkeinModule.mk s.lowerOrientation R A ∅) = SkeinModule.mk s.lowerOrientation R A K₁ := by
      rw [← hact (Lx.stack ∅) ∅ K₁ hK₁, ← SkeinAlgebra.mk_mul_mk, ← SkeinAlgebra.one_def, mul_one]
    have h₂ : collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Lx)
        (collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Ly)
          (SkeinModule.mk s.lowerOrientation R A ∅)) = SkeinModule.mk s.lowerOrientation R A K := by
      rw [← hact (Lx.stack Ly) ∅ K hK, ← SkeinAlgebra.mk_mul_mk, s.collarAction_mul R A]
    have h₃ : collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Ly)
        (SkeinModule.mk s.lowerOrientation R A K₁) = SkeinModule.mk s.lowerOrientation R A K := by
      rw [← hact ((∅ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)).stack Ly) K₁ K, ← SkeinAlgebra.mk_mul_mk,
        ← SkeinAlgebra.one_def, one_mul]
      rw [hK, hK₁, FramedLink.coe_empty, union_empty, union_empty, FramedLink.coe_stack,
        FramedLink.coe_stack, FramedLink.coe_stack, FramedLink.coe_empty, image_empty, image_empty,
        empty_union, union_empty, image_union, union_comm]
    rw [h₁, h₃, h₂]
  -- both sides are linear in `x` and in `y`
  have hx : ∀ (Lx : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (y : SkeinAlgebra oF R A),
      collarAction s R A y (collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Lx)
          (SkeinModule.mk s.lowerOrientation R A ∅)) =
        collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Lx)
          (collarAction s R A y (SkeinModule.mk s.lowerOrientation R A ∅)) := fun Lx y =>
    LinearMap.congr_fun (SkeinModule.hom_ext (thickenedOrientation oF) R A
      (g := (collarAction s R A).flip (collarAction s R A
        (SkeinModule.mk (thickenedOrientation oF) R A Lx) (SkeinModule.mk s.lowerOrientation R A ∅)))
      (g' := (collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A Lx)).comp
        ((collarAction s R A).flip (SkeinModule.mk s.lowerOrientation R A ∅)))
      fun Ly => key Lx Ly) y
  exact LinearMap.congr_fun (SkeinModule.hom_ext (thickenedOrientation oF) R A
    (g := (collarAction s R A y).comp
      ((collarAction s R A).flip (SkeinModule.mk s.lowerOrientation R A ∅)))
    (g' := (collarAction s R A).flip
      (collarAction s R A y (SkeinModule.mk s.lowerOrientation R A ∅)))
    fun Lx => hx Lx y) x

end HeegaardSplitting

namespace Clifford

variable {R : Type*} [CommRing R] (s : HeegaardSplitting Surface.torusOrientation 1)

/-- In a module: `a • c • w + b • d • w = -(e • w)` when `a c + b d = -e`. -/
theorem smul_smul_add_smul_smul_eq_neg {V : Type*} [AddCommGroup V] [Module R V] (w : V)
    {a b c d e : R} (h : a * c + b * d = -e) : a • c • w + b • d • w = -(e • w) := by
  rw [smul_smul, smul_smul, ← add_smul, h, neg_smul]

/-- In a module over a field: if `-(a • w) = -(b • w)` with `a ≠ b`, then `w = 0`. -/
theorem eq_zero_of_neg_smul_eq_neg_smul {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {w : V} {a b : k} (h : -(a • w) = -(b • w)) (hab : a ≠ b) : w = 0 := by
  have h0 : (a - b) • w = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact neg_injective h
  exact (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hab)

/-- **The meridian slides over the core with two more twists**: the operator of the meridian
`(0, 1)` multiplies the image of the vector of the empty link under the operator of the
longitude `(1, 0)`, the vector of the core of the first solid torus, by `-(A⁴ + A⁻⁴)`. -/
theorem skeinOperator_meridian_longitude_mk_empty (hl : s.lower = lower)
    (hb : s.bicollar = bicollar) (A : Rˣ) :
    skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅))) =
      -(((A : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 4) •
        skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅))) := by
  have hmul := curveClass_torusCurve_mul_of_det_eq_one R A (p := 0) (q := 1) (r := -1) (s := 0)
    (by norm_num)
  have h1 : torusCurve (-1) 0 = torusCurve 1 0 := by
    have e := Torus.range_slopeMap_neg 1 0
    rw [neg_zero] at e
    exact e
  have h2 : torusCurve (0 + -1) (1 + 0) = torusCurve 1 (-1) := by
    have e := Torus.range_slopeMap_neg 1 (-1)
    rw [neg_neg] at e
    rw [zero_add, add_zero]
    exact e
  have h3 : torusCurve (0 - -1) (1 - 0) = torusCurve 1 1 := by
    rw [sub_neg_eq_add, zero_add, sub_zero]
  rw [h1, h2, h3] at hmul
  have e1 : (((-(A ^ 3)) ^ (-(-1 : ℤ)) : Rˣ) : R) = -(A : R) ^ 3 := by
    rw [neg_neg, zpow_one, Units.val_neg, Units.val_pow_eq_pow_val]
  have e2 : (((-(A ^ 3)) ^ (-1 : ℤ) : Rˣ) : R) = -((A⁻¹ : Rˣ) : R) ^ 3 := by
    rw [zpow_neg_one, inv_neg, Units.val_neg, ← inv_pow, Units.val_pow_eq_pow_val]
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  have hm : ∀ (x y : SkeinAlgebra Surface.torusOrientation R A) (v : BHMVSpace s R A),
      skeinOperator s R A x (skeinOperator s R A y v) = skeinOperator s R A (x * y) v := by
    intro x y v
    rw [← hρ x, ← hρ y, ← hρ (x * y), map_mul]
    rfl
  have hadd : ∀ (a b : R) (x y : SkeinAlgebra Surface.torusOrientation R A) (v : BHMVSpace s R A),
      skeinOperator s R A (a • x + b • y) v =
        a • skeinOperator s R A x v + b • skeinOperator s R A y v := by
    intro a b x y v
    rw [← hρ (a • x + b • y), ← hρ x, ← hρ y, map_add, map_smul, map_smul]
    rfl
  rw [hm, hmul, hadd, skeinOperator_torusCurve_one_mk_empty s hl hb A (-1),
    skeinOperator_torusCurve_one_mk_empty s hl hb A 1, e1, e2]
  exact smul_smul_add_smul_smul_eq_neg _ (by ring)

/-- **The operators of the meridian and of the longitude do not commute** on the vector of the
empty link, over a field, when `A² + A⁻² ≠ 0` and `A⁴ + A⁻⁴ ≠ A² + A⁻²`: the vector of the core
of the first solid torus is not zero, and the two composites multiply it by `-(A⁴ + A⁻⁴)` and by
`-(A² + A⁻²)`. -/
theorem skeinOperator_meridian_longitude_ne {k : Type*} [Field k] (hl : s.lower = lower)
    (hb : s.bicollar = bicollar) (A : kˣ)
    (hδ : (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k) ≠ 0)
    (hne : (A : k) ^ 4 + ((A⁻¹ : kˣ) : k) ^ 4 ≠
      (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k)) :
    skeinOperator s k A (curveClass Surface.torusOrientation k A (torusCurve 0 1))
        (skeinOperator s k A (curveClass Surface.torusOrientation k A (torusCurve 1 0))
          (BHMVSpace.mk s k A (SkeinModule.mk s.lowerOrientation k A ∅))) ≠
      skeinOperator s k A (curveClass Surface.torusOrientation k A (torusCurve 1 0))
        (skeinOperator s k A (curveClass Surface.torusOrientation k A (torusCurve 0 1))
          (BHMVSpace.mk s k A (SkeinModule.mk s.lowerOrientation k A ∅))) := by
  intro h
  rw [skeinOperator_meridian_longitude_mk_empty s hl hb A,
    skeinOperator_meridian_mk_empty s hl hb A, map_neg, map_smul] at h
  exact skeinOperator_longitude_mk_empty_ne_zero s hb A hδ
    (eq_zero_of_neg_smul_eq_neg_smul h hne)

/-- **A splitting on which the action is not commutative**: there is a Heegaard splitting of
genus one of the 3-sphere along the torus for which, over the rationals at `A = 2`, the meridian
and the longitude of the torus do not commute on the class of the empty link of the first
handlebody. -/
theorem exists_collarAction_comm_ne :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      collarAction s ℚ (Units.mk0 2 two_ne_zero)
          (curveClass Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero) (torusCurve 0 1))
          (collarAction s ℚ (Units.mk0 2 two_ne_zero)
            (curveClass Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero) (torusCurve 1 0))
            (SkeinModule.mk s.lowerOrientation ℚ (Units.mk0 2 two_ne_zero) ∅)) ≠
        collarAction s ℚ (Units.mk0 2 two_ne_zero)
          (curveClass Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero) (torusCurve 1 0))
          (collarAction s ℚ (Units.mk0 2 two_ne_zero)
            (curveClass Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero) (torusCurve 0 1))
            (SkeinModule.mk s.lowerOrientation ℚ (Units.mk0 2 two_ne_zero) ∅)) := by
  obtain ⟨s, hl, -, hb⟩ := exists_heegaardSplitting
  have e : ((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) = Units.mk0 (2⁻¹ : ℚ) (by norm_num) := by
    ext
    simp
  refine ⟨s, fun h => skeinOperator_meridian_longitude_ne s hl hb (Units.mk0 (2 : ℚ) two_ne_zero)
    (by rw [e]; norm_num) (by rw [e]; norm_num) ?_⟩
  exact congrArg (BHMVSpace.mk s ℚ (Units.mk0 2 two_ne_zero)) h

end Clifford

end WRT
