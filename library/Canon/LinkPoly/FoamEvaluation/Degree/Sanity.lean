/-
Tests for the degree of a foam.
-/
import Canon.LinkPoly.FoamEvaluation.Degree
import Canon.LinkPoly.FoamEvaluation.Witnesses.Foams
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeDecide
import Canon.Lemmas.LinkPoly.FoamEvaluation.SingularCone
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThetaProduct
import Canon.LinkPoly.FoamEvaluation.Foam.Sanity
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.FinCases
import Canon.Lemmas.Checks.GlFoam.DegreeStrata

/-!
# Tests for the degree of a foam

* A sphere of thickness `a` has degree `-2 a (N - a)`.
* A theta foam has minus the weights of its three discs, its circle not counting.
* A theta web times an interval, whose two bindings end on the boundary, has degree `0`.
* The septum foam, with four interval bindings and two singular points, has `12 - 6 N`.
* A neighbourhood of a singular point of thicknesses `a`, `b`, `c` has minus the weight of the
  point, the sum of the products of two of `a`, `b`, `c`, `N - a - b - c`.
* A disc has minus the weight of its thickness, the boundary being counted in.
* The decoration `x^k` adds `2 k`; `x + 1` is no homogeneous decoration and adds `2`, `x₁ + x₂` is
  one, and decorations that all vanish add nothing.
* Homogeneous decorations add twice the sum of their degrees, which may differ from facet to facet:
  a theta foam decorated by `x`, `x₁ x₂` and `1`.
* The degree of a closed foam is the source's sum over the facets, with their Euler characteristics,
  the interval bindings and the singular points.
-/

namespace GlFoam.DegreeTest

open Triangulation Witness FiniteCheck

/-- Spheres of thicknesses `1`, `2`, `3`: twice minus `a (N - a)`. -/
theorem sphere_degree :
    (sphere 1 Nat.one_pos).degree 2 = -2 ∧ (sphere 2 Nat.two_pos).degree 5 = -12 ∧
      (sphere 3 (by decide)).degree 3 = 0 := by
  simp only [Foam.degree_fin]
  decide +kernel

/-- Theta foams: three discs of Euler characteristic `1` and no interval binding. -/
theorem theta_degree :
    (theta 1 1 Nat.one_pos Nat.one_pos).degree 2 = -2 ∧
      (theta 1 2 Nat.one_pos Nat.two_pos).degree 5 = -16 ∧
        (theta 2 2 Nat.two_pos Nat.two_pos).degree 4 = -8 := by
  simp only [Foam.degree_fin]
  decide +kernel

/-- The product of a web with an interval has degree `0`: here the theta web, whose two bindings
end on the boundary. -/
theorem thetaProduct_degree :
    (thetaProduct 1 1 Nat.one_pos Nat.one_pos).degree 2 = 0 ∧
      (thetaProduct 1 2 Nat.one_pos Nat.two_pos).degree 5 = 0 ∧
        (thetaProduct 2 3 Nat.two_pos (by decide)).degree 4 = 0 := by
  simp only [Foam.degree_fin]
  decide +kernel

/-- The septum foam: six facets, four interval bindings and two singular points. -/
theorem septum_degree : septumFoam.degree 3 = -6 ∧ septumFoam.degree 6 = -24 := by
  simp only [Foam.degree_fin]
  decide +kernel

/-- With its vertices, cyclic orders and thicknesses written out: the septum foam has degree `-6`
for three pigments. -/
theorem exists_septum_degree :
    ∃ (F : Foam (Fin 7)) (h : F.numTriangles = 14),
      (∀ t, F.vertex t = (![![6, 2, 1], ![5, 1, 2], ![0, 1, 2], ![6, 3, 2], ![5, 2, 3],
        ![0, 2, 3], ![6, 4, 3], ![5, 3, 4], ![0, 3, 4], ![6, 1, 4], ![5, 4, 1], ![0, 4, 1],
        ![0, 1, 5], ![0, 5, 3]] : Fin 14 → Fin 3 → Fin 7) (t.cast h)) ∧
      (∀ s, ((F.prev s).1.cast h, (F.prev s).2) =
        (![![(0, 0), (2, 1), (0, 2)], ![(12, 1), (0, 1), (1, 2)],
        ![(12, 0), (1, 1), (2, 2)], ![(3, 0), (5, 1), (3, 2)], ![(4, 0), (3, 1), (13, 1)],
        ![(5, 0), (4, 1), (13, 2)], ![(6, 0), (8, 1), (6, 2)], ![(4, 2), (6, 1), (7, 2)],
        ![(5, 2), (7, 1), (8, 2)], ![(9, 0), (11, 1), (9, 2)], ![(10, 0), (9, 1), (1, 0)],
        ![(11, 0), (10, 1), (2, 0)], ![(11, 2), (10, 2), (12, 2)], ![(13, 0), (7, 0), (8, 0)]] :
          Fin 14 → Fin 3 → Fin 14 × Fin 3) (s.1.cast h) s.2) ∧
      (∀ t, F.thickness (F.facet t) =
        (![3, 2, 1, 3, 2, 1, 3, 1, 2, 3, 1, 2, 1, 1] : Fin 14 → ℕ) (t.cast h)) ∧
      F.degree 3 = -6 :=
  ⟨septumFoam, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, septum_degree.1⟩

/-- Singular points of different thicknesses: a neighbourhood of a singular point has minus the
weight `ab + bc + cd + da + ac + bd`, `d = N - a - b - c`, of the point, here for `a`, `b`, `c`
equal to `1`, `2`, `3` and to `2`, `1`, `1`. -/
theorem singularCone_degree :
    (singularCone 1 2 3 Nat.one_pos Nat.two_pos (by decide)).degree 8 =
        -(1 * 2 + 2 * 3 + 3 * 2 + 2 * 1 + 1 * 3 + 2 * 2) ∧
      (singularCone 2 1 1 Nat.two_pos Nat.one_pos Nat.one_pos).degree 5 =
        -(2 * 1 + 1 * 1 + 1 * 1 + 1 * 2 + 2 * 1 + 1 * 1) :=
  Witness.singularCone_degree

/-- With its vertices, cyclic orders and thicknesses written out: a neighbourhood of the singular
point where facets of thicknesses `1`, `2`, `3`, `3`, `5`, `6` meet has degree `-23` for eight
pigments. -/
theorem exists_singularCone_degree :
    ∃ (F : Foam (Fin 5)) (h : F.numTriangles = 6),
      (∀ t, F.vertex t = (![![0, 1, 4], ![0, 1, 2], ![0, 3, 2], ![0, 3, 1], ![0, 2, 4],
        ![0, 4, 3]] : Fin 6 → Fin 3 → Fin 5) (t.cast h)) ∧
      (∀ s, ((F.prev s).1.cast h, (F.prev s).2) =
        (![![(3, 2), (0, 1), (5, 0)], ![(0, 0), (1, 1), (4, 0)], ![(3, 0), (2, 1), (1, 2)],
          ![(5, 2), (3, 1), (1, 0)], ![(2, 2), (4, 1), (0, 2)], ![(4, 2), (5, 1), (2, 0)]] :
            Fin 6 → Fin 3 → Fin 6 × Fin 3) (s.1.cast h) s.2) ∧
      (∀ t, F.thickness (F.facet t) = (![1, 2, 3, 3, 5, 6] : Fin 6 → ℕ) (t.cast h)) ∧
      F.degree 8 = -23 :=
  ⟨singularCone 1 2 3 Nat.one_pos Nat.two_pos (by decide), rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, singularCone_degree.1⟩

/-- A disc has minus the weight of its thickness, its boundary being counted in. -/
theorem disc_degree : FoamTest.disc.degree 2 = -1 ∧ FoamTest.disc.degree 5 = -4 := by
  simp only [Foam.degree_fin]
  decide +kernel

/-- With its vertices, cyclic order and thickness written out: a disc has degree `-1` for two
pigments. -/
theorem exists_disc_degree :
    ∃ (F : Foam (Fin 3)) (h : F.numTriangles = 1),
      (∀ t, F.vertex t = (fun _ k => k : Fin 1 → Fin 3 → Fin 3) (t.cast h)) ∧
      (∀ s, F.prev s = s) ∧ (∀ t, F.thickness (F.facet t) = 1) ∧ F.degree 2 = -1 :=
  ⟨FoamTest.disc, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, disc_degree.1⟩

open Checks.FoamDegree in
open scoped Classical in
/-- The degree of a closed foam by its strata: minus `a (N - a)` times the Euler characteristic for
every facet, plus `a b + (a + b) (N - a - b)` for every binding that is an interval, minus the six
products of two of `a`, `b`, `c` and `d = N - a - b - c` for every singular point.  The labels at
the bindings and at the singular points exist. -/
theorem degree_eq_sum_strata {α : Type} [DecidableEq α] (F : Foam α) (hF : F.IsClosed) (N : ℕ) :
    (∃ a b : Binding F → ℕ, ∀ s, HasThins s.1 (a (bindingOf s)) (b (bindingOf s))) ∧
      (∃ x y z : α → ℕ, ∀ v, IsSingular F v → HasLabels F v (x v) (y v) (z v)) ∧
      ∀ a b : Binding F → ℕ, (∀ s, HasThins s.1 (a (bindingOf s)) (b (bindingOf s))) →
        ∀ x y z : α → ℕ, (∀ v, IsSingular F v → HasLabels F v (x v) (y v) (z v)) →
          F.degree N = -(∑ᶠ f, ((F.thickness f : ℤ) * (N - F.thickness f)) * facetEuler F f) +
            ∑ᶠ i : {i : Binding F // IsInterval i},
              ((a i : ℤ) * b i + (a i + b i) * (N - a i - b i)) -
            ∑ v ∈ (points F.vertex).filter (IsSingular F),
              ((x v : ℤ) * y v + y v * z v + z v * (N - x v - y v - z v) +
                (N - x v - y v - z v) * x v + x v * z v + y v * (N - x v - y v - z v)) :=
  ⟨exists_bindingLabels hF, exists_singularLabels hF, fun _ _ h _ _ _ h' =>
    Checks.FoamDegree.degree_eq_sum_strata N hF h h'⟩

/-- The sphere of thickness `1` decorated by a polynomial in its one variable. -/
noncomputable def decoratedSphere (p : MvPolynomial (Fin 1) ℤ) : DecoratedFoam (Fin 4) :=
  { sphere 1 Nat.one_pos with
    decoration := fun _ => ⟨p, fun e => by
      change Equiv.Perm (Fin 1) at e
      show MvPolynomial.rename (⇑e) p = p
      rw [Subsingleton.elim e (Equiv.refl _)]
      exact MvPolynomial.rename_id_apply p⟩ }

/-- The sphere has one facet. -/
theorem sphere_facet (f : Facet sphereVertex) : f = facetOf sphereVertex 0 := by
  have key : ∀ t, t ∈ FiniteCheck.reach (RegularAdj sphereVertex) 3 0 := by decide +kernel
  induction f using Quot.ind with
  | _ t =>
    exact (Quot.eqvGen_sound
      (FiniteCheck.eqvGen_of_mem_reach (RegularAdj sphereVertex) (n := 3) (key t))).symm

/-- Powers of the variable are homogeneous, and so is zero. -/
theorem pow_isHomogeneous (k : ℕ) :
    (decoratedSphere (MvPolynomial.X 0 ^ k)).IsHomogeneous ∧
      (decoratedSphere 0).IsHomogeneous :=
  ⟨fun _ => ⟨k, MvPolynomial.isHomogeneous_X_pow _ _⟩,
    fun _ => ⟨0, MvPolynomial.isHomogeneous_zero _ _ _⟩⟩

/-- The sum `x + 1` is not homogeneous. -/
theorem not_isHomogeneous : ¬ (decoratedSphere (MvPolynomial.X 0 + 1)).IsHomogeneous := fun h => by
  obtain ⟨d, hd⟩ := h (facetOf sphereVertex 0)
  change (MvPolynomial.X (0 : Fin 1) + 1 : MvPolynomial (Fin 1) ℤ).IsHomogeneous d at hd
  have h1 := @hd (Finsupp.single 0 1)
    (by simp [MvPolynomial.coeff_X, MvPolynomial.coeff_one, eq_comm])
  have h0 := @hd 0 (by simp [MvPolynomial.coeff_X])
  simp [Finsupp.weight_apply] at h1 h0
  omega

/-- The decoration `x^k` raises the degree by `2 k`. -/
theorem pow_degree (k : ℕ) :
    (decoratedSphere (MvPolynomial.X 0 ^ k)).degree 2 = -2 + 2 * k := by
  rw [DecoratedFoam.degree]
  refine congrArg₂ (· + ·) sphere_degree.1 ?_
  show ∑ᶠ _f : Facet sphereVertex,
      2 * ((MvPolynomial.X (0 : Fin 1) ^ k : MvPolynomial (Fin 1) ℤ).totalDegree : ℤ) = 2 * k
  rw [finsum_eq_single _ (facetOf sphereVertex 0) fun f hf => absurd (sphere_facet f) hf]
  simp

/-- A dot on the sphere makes up for its degree, and there are decorations that are not
homogeneous. -/
theorem exists_decorated :
    (∃ F : DecoratedFoam (Fin 4), F.IsHomogeneous ∧ F.toFoam.degree 2 = -2 ∧ F.degree 2 = 0) ∧
      ∃ F : DecoratedFoam (Fin 4), ¬ F.IsHomogeneous :=
  ⟨⟨decoratedSphere (MvPolynomial.X 0 ^ 1), (pow_isHomogeneous 1).1, sphere_degree.1,
    (pow_degree 1).trans (by norm_num)⟩, ⟨_, not_isHomogeneous⟩⟩

/-- Elementary symmetric polynomials are homogeneous. -/
theorem esymm_isHomogeneous (l k : ℕ) :
    (MvPolynomial.esymm (Fin l) ℤ k).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht => ?_
  rw [← (Finset.mem_powersetCard.1 ht).2, Finset.card_eq_sum_ones]
  exact MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ i

/-- A homogeneous decoration need not be a monomial: the sum of the two variables, on a sphere of
thickness `2`. -/
theorem exists_isHomogeneous_not_monomial :
    ∃ F : DecoratedFoam (Fin 4), F.IsHomogeneous ∧
      ∃ f, 1 < (F.decoration f).1.support.card := by
  refine ⟨{ sphere 2 Nat.two_pos with
    decoration := fun _ =>
      ⟨MvPolynomial.esymm (Fin 2) ℤ 1, MvPolynomial.esymm_isSymmetric _ _ _⟩ },
    fun _ => ⟨1, esymm_isHomogeneous 2 1⟩, facetOf sphereVertex 0, ?_⟩
  change 1 < (MvPolynomial.esymm (Fin 2) ℤ 1).support.card
  rw [MvPolynomial.esymm_one, Fin.sum_univ_two]
  refine Finset.one_lt_card.2 ⟨Finsupp.single 0 1, ?_, Finsupp.single 1 1, ?_, fun h => ?_⟩
  · simp [MvPolynomial.coeff_X, Finsupp.single_left_inj]
  · simp [MvPolynomial.coeff_X, Finsupp.single_left_inj]
  · simp [Finsupp.single_left_inj] at h

/-- A foam whose decorations all vanish has the degree of the foam without them. -/
theorem degree_eq_of_decoration_eq_zero {α : Type} [DecidableEq α] (F : DecoratedFoam α)
    (h : ∀ f, (F.decoration f).1 = 0) (N : ℕ) : F.degree N = F.toFoam.degree N := by
  simp [DecoratedFoam.degree, h]

/-- A decoration that is not homogeneous counts with its greatest degree: `x + 1` makes up for the
degree of the sphere, as `x` does. -/
theorem not_isHomogeneous_degree :
    (decoratedSphere (MvPolynomial.X 0 + 1)).degree 2 = 0 := by
  rw [DecoratedFoam.degree]
  refine (congrArg₂ (· + ·) sphere_degree.1 ?_ : _ = (-2 : ℤ) + 2).trans (by norm_num)
  show ∑ᶠ _f : Facet sphereVertex,
      2 * ((MvPolynomial.X (0 : Fin 1) + 1 : MvPolynomial (Fin 1) ℤ).totalDegree : ℤ) = 2
  rw [finsum_eq_single _ (facetOf sphereVertex 0) fun f hf => absurd (sphere_facet f) hf,
    MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
  simp

/-- Homogeneous decorations that do not vanish add twice the sum of their degrees. -/
theorem degree_eq_add_sum {α : Type} [DecidableEq α] (F : DecoratedFoam α)
    (d : Facet F.vertex → ℕ) (h : ∀ f, (F.decoration f).1.IsHomogeneous (d f))
    (h0 : ∀ f, (F.decoration f).1 ≠ 0) (N : ℕ) :
    F.degree N = F.toFoam.degree N + ∑ᶠ f, 2 * (d f : ℤ) := by
  rw [DecoratedFoam.degree]
  exact congrArg _ (finsum_congr fun f => by rw [(h f).totalDegree (h0 f)])

/-- The degrees of the decorations of the theta foam: `1`, `2`, `0` on its three discs. -/
def thetaPower : Facet thetaVertex → ℕ :=
  Quot.lift (fun t => ![1, 2, 0] (thetaSheet t)) fun t t' h =>
    congrArg (![1, 2, 0] : Fin 3 → ℕ) ((by decide +kernel :
      ∀ t t', RegularAdj thetaVertex t t' → thetaSheet t = thetaSheet t') t t' h)

/-- The theta foam of thicknesses `1`, `2`, `3` decorated by `x`, `x₁ x₂` and `1`. -/
noncomputable def decoratedTheta : DecoratedFoam (Fin 6) :=
  { theta 1 2 Nat.one_pos Nat.two_pos with
    decoration := fun f =>
      ⟨MvPolynomial.esymm (Fin ((theta 1 2 Nat.one_pos Nat.two_pos).thickness f)) ℤ (thetaPower f),
        MvPolynomial.esymm_isSymmetric _ _ _⟩ }

/-- None of these decorations vanishes. -/
theorem decoratedTheta_ne_zero (f : Facet thetaVertex) :
    (decoratedTheta.decoration f).1 ≠ 0 := fun h => by
  induction f using Quot.ind with
  | _ t =>
    have hle : ![1, 2, 0] (thetaSheet t) ≤ thetaLabel 1 2 (thetaSheet t) :=
      (by decide : ∀ i, (![1, 2, 0] : Fin 3 → ℕ) i ≤ thetaLabel 1 2 i) _
    have e := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h
    change MvPolynomial.eval (fun _ => (1 : ℤ))
      (MvPolynomial.esymm (Fin (thetaLabel 1 2 (thetaSheet t))) ℤ (![1, 2, 0] (thetaSheet t))) =
        MvPolynomial.eval (fun _ => (1 : ℤ)) 0 at e
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, Finset.prod_const_one,
      map_zero, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at e
    exact (Nat.choose_pos hle).ne' e

/-- The three discs are the facets of the theta foam. -/
theorem finsum_theta {M : Type*} [AddCommMonoid M] (g : Facet thetaVertex → M) :
    ∑ᶠ f, g f = g (facetOf _ 0) + g (facetOf _ 3) + g (facetOf _ 6) := by
  classical
  have key : ∀ t, t ∈ reach (RegularAdj thetaVertex) 3 0 ∨ t ∈ reach (RegularAdj thetaVertex) 3 3 ∨
      t ∈ reach (RegularAdj thetaVertex) 3 6 := by decide +kernel
  have hall : ∀ f, f ∈ ({facetOf thetaVertex 0, facetOf thetaVertex 3, facetOf thetaVertex 6} :
      Finset (Facet thetaVertex)) := fun f => by
    induction f using Quot.ind with
    | _ t =>
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact (key t).imp (fun h => (Quot.eqvGen_sound (eqvGen_of_mem_reach _ (n := 3) h)).symm)
        (Or.imp (fun h => (Quot.eqvGen_sound (eqvGen_of_mem_reach _ (n := 3) h)).symm)
          fun h => (Quot.eqvGen_sound (eqvGen_of_mem_reach _ (n := 3) h)).symm)
  have hne : ∀ a b : Fin 9, thetaSheet a ≠ thetaSheet b →
      facetOf thetaVertex a ≠ facetOf thetaVertex b := fun a b h e =>
    h (congrArg (Quot.lift thetaSheet (by decide +kernel)) e)
  rw [finsum_eq_finsetSum_of_support_subset g (s := {facetOf thetaVertex 0, facetOf thetaVertex 3,
    facetOf thetaVertex 6}) fun f _ => hall f]
  rw [Finset.sum_insert (by simp [hne 0 3 (by decide), hne 0 6 (by decide)]),
    Finset.sum_pair (hne 3 6 (by decide)), add_assoc]

/-- Decorations of different degrees on different facets are homogeneous, and each counts: the
theta foam of degree `-16` gets `2 (1 + 2 + 0)` more. -/
theorem exists_decorated_theta :
    ∃ F : DecoratedFoam (Fin 6), F.IsHomogeneous ∧ F.toFoam.degree 5 = -16 ∧ F.degree 5 = -10 ∧
      ∃ f g, (F.decoration f).1.IsHomogeneous 1 ∧ (F.decoration f).1 ≠ 0 ∧
        (F.decoration g).1.IsHomogeneous 2 ∧ (F.decoration g).1 ≠ 0 := by
  refine ⟨decoratedTheta, fun f => ⟨_, esymm_isHomogeneous _ _⟩, theta_degree.2.1, ?_,
    facetOf _ (0 : Fin 9), facetOf _ (3 : Fin 9), esymm_isHomogeneous _ _,
    decoratedTheta_ne_zero _, esymm_isHomogeneous _ _, decoratedTheta_ne_zero _⟩
  rw [degree_eq_add_sum decoratedTheta thetaPower (fun f => esymm_isHomogeneous _ _)
    decoratedTheta_ne_zero]
  refine (congrArg₂ (· + ·) theta_degree.2.1 (finsum_theta _)).trans ?_
  have e : thetaSheet 0 = 0 ∧ thetaSheet 3 = 1 ∧ thetaSheet 6 = 2 := by decide
  norm_num [thetaPower, facetOf, e]
  rfl

end GlFoam.DegreeTest
