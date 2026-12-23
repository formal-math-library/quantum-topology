/-
Tests for the evaluation of foams.
-/
import Canon.LinkPoly.FoamEvaluation.Evaluation
import Canon.LinkPoly.FoamEvaluation.Witnesses.GenusTwo
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeClass
import Canon.Lemmas.LinkPoly.FoamEvaluation.Transposition
import Canon.Lemmas.LinkPoly.FoamEvaluation.Assembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeSign
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeHomogeneous
import Canon.Lemmas.LinkPoly.FoamEvaluation.NumeratorProduct
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleColourings

/-!
# Tests for the evaluation of foams

* Euler characteristics: nothing `0`, a triangle and a disc of three triangles `1`, the boundary of
  a tetrahedron and two triangles without common vertex `2`.
* The monochrome and bichrome surfaces of a coloured closed foam have even Euler characteristic,
  so the halved characteristics are integers.
* The empty foam has value `1` and a foam without colourings `0`.
* For `N = 1` a sphere of thickness `1` with decoration `xᵏ` has value `-x₁ᵏ`; for `N = 2` the plain
  sphere has value `0` and the sphere with one dot `-1`.
* For `N = 2` the theta foam of thicknesses `1`, `1`, `2` with one dot on the thin disc just before
  the thick one in the cyclic order has value `-1`; without dots it has value `0`.
* For `N = 3` the sphere has values `0`, `0`, `-1` with zero, one, two dots; for `N = 2` the sphere
  of thickness `2` decorated by `x + y` has value `-(x₁ + x₂)`, and the closed surface of genus two
  with one dot `-(x₁ - x₂)²`.
* For a closed foam: the Euler characteristics of the surfaces of two pigments obey Lemma 2.5 of
  the source; a Kempe move of neighbouring pigments changes the sign exponent by half the
  Euler characteristic of the part moved, modulo two; renaming pigments renames the variables of
  the numerator; the evaluation is a symmetric polynomial, homogeneous of half the degree of the
  foam when the decorations are homogeneous.
* The denominator has for exponents the halved `χ(Fᵢ) + χ(Fⱼ) - 2 χ(Fᵢ ∩ Fⱼ)`, and exchanging
  two neighbouring pigments exchanges its variables up to the expected sign.
* The order in which the variables of the pigments of a facet are put into its decoration does not
  matter.
* The numerator has one factor for each facet, not for each triangle, at the variables of the
  pigments of that facet: `x₁` for a dot on a sphere of four triangles, and `x₁ + x₃` for `x + y` on
  a sphere of thickness `2` with the first and third of three pigments.
-/

namespace GlFoam.EvaluationTest

open Triangulation Witness

/-- The Euler characteristic of nothing. -/
theorem eulerChar_empty : eulerChar sphereVertex ∅ = 0 := by decide +kernel

/-- The Euler characteristics of a triangle and of a disc. -/
theorem eulerChar_disc :
    eulerChar sphereVertex {0} = 1 ∧ eulerChar thetaVertex {0, 1, 2} = 1 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- The Euler characteristic of the boundary of a tetrahedron. -/
theorem eulerChar_sphere : eulerChar sphereVertex Finset.univ = 2 := by decide +kernel

/-- The Euler characteristic of two separate triangles. -/
theorem eulerChar_separate :
    eulerChar (fun t k => ((t, k) : Fin 2 × Fin 3)) Finset.univ = 2 := by decide +kernel

/-- The variable of the pigment `i` among rational functions. -/
noncomputable def var {N : ℕ} (i : Fin N) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) (MvPolynomial.X i)

theorem var_ne : (var 0 : FractionRing (MvPolynomial (Fin 2) ℤ)) - var 1 ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  exact absurd (MvPolynomial.X_injective (IsFractionRing.injective _ _ h)) (by decide)

/-- The empty foam. -/
def emptyFoam : Foam (Fin 1) where
  numTriangles := 0
  vertex := fun t => t.elim0
  prev := id
  vertex_injective t := t.elim0
  triangle_injective t := t.elim0
  sides_le s := s.1.elim0
  regular_opposite s := s.1.elim0
  prev_of_not_binding s := s.1.elim0
  prev_of_binding s := s.1.elim0
  exists_thick s := s.1.elim0
  thickness _ := 1
  thickness_pos _ := Nat.one_pos
  flow s := s.1.elim0
  link v h := absurd h (by simp [points])
  compatible v h := absurd h (by simp [points])

/-- The empty foam with its only decoration. -/
noncomputable def emptyDecorated : DecoratedFoam (Fin 1) :=
  { emptyFoam with decoration := fun _ => 1 }

/-- The empty foam is evaluated to `1`. -/
theorem empty_evaluation (N : ℕ) : emptyDecorated.evaluation N = 1 := by
  haveI : IsEmpty (Facet emptyDecorated.vertex) := ⟨by rintro ⟨t⟩; exact t.elim0⟩
  haveI : Unique (Colouring N emptyDecorated.toFoam) :=
    { default := ⟨fun f => isEmptyElim f, fun f => isEmptyElim f, fun s => s.1.elim0⟩
      uniq := fun c => Subtype.ext (funext fun f => isEmptyElim f) }
  rw [DecoratedFoam.evaluation, Fintype.sum_unique]
  have e : ∀ A : Finset (Fin 0), eulerChar (fun t : Fin 0 => (t.elim0 : Fin 3 → Fin 1)) A = 0 := by
    intro A
    rw [Subsingleton.elim A ∅]
    rfl
  have hcount : ∀ i j : Fin N, (default : Colouring N emptyDecorated.toFoam).positiveCircleCount
      i j = 0 := by
    intro i j
    refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
    rintro C ⟨⟨s, -⟩, -⟩
    exact s.1.elim0
  have hs : (default : Colouring N emptyDecorated.toFoam).sign = 0 := by
    rw [Colouring.sign, Finset.sum_eq_zero (s := Finset.univ.filter _) fun p _ => by rw [hcount]; rfl,
      add_zero]
    simp [e, emptyDecorated, emptyFoam]
  have hd : (default : Colouring N emptyDecorated.toFoam).denominator = 1 := by
    simp [Colouring.denominator, e, emptyDecorated, emptyFoam]
  have hn : emptyDecorated.numerator (default : Colouring N emptyDecorated.toFoam) = 1 := by
    unfold DecoratedFoam.numerator
    exact Finset.prod_eq_one fun f _ => isEmptyElim f
  simp [DecoratedFoam.colourValue, hs, hd, hn]

/-- A foam without colourings is evaluated to `0`: the theta foam by one pigment. -/
theorem no_colouring_evaluation :
    ({ unitTheta with decoration := fun _ => 1 } : DecoratedFoam (Fin 6)).evaluation 1 = 0 := by
  refine Finset.sum_eq_zero fun c _ => absurd (c.2.1 (facetOf thetaVertex 6)) ?_
  intro h'
  have := (c.1 (facetOf thetaVertex 6)).card_le_univ
  rw [h', Fintype.card_fin] at this
  exact absurd this (by show ¬ (1 + 1 ≤ 1); decide)

/-- The sphere decorated by the `k`th power of its variable. -/
noncomputable def dottedSphere (k : ℕ) : DecoratedFoam (Fin 4) :=
  { unitSphere with
    decoration := fun f =>
      ⟨MvPolynomial.psum (Fin (unitSphere.thickness f)) ℤ k, MvPolynomial.psum_isSymmetric _ _ _⟩ }

theorem sphere_numerator {N : ℕ} (k : ℕ) (i : Fin N) :
    (dottedSphere k).numerator (sphereColour i) = MvPolynomial.X i ^ k := by
  have : Subsingleton (Facet (dottedSphere k).vertex) := by
    refine ⟨?_⟩
    rintro ⟨a⟩ ⟨b⟩
    exact Quot.eqvGen_sound (FiniteCheck.eqvGen_of_mem_reach (RegularAdj sphereVertex) (n := 3)
      ((by decide +kernel :
        ∀ t t' : Fin 4, t' ∈ FiniteCheck.reach (RegularAdj sphereVertex) 3 t) a b))
  unfold DecoratedFoam.numerator
  refine (Finset.prod_eq_single (ι := Facet (dottedSphere k).vertex) (facetOf sphereVertex 0)
    (fun f _ hf => absurd (Subsingleton.elim _ _) hf)
    fun hf => (hf (@Finset.mem_univ _ (_) _)).elim).trans ?_
  change MvPolynomial.rename (({i} : Finset (Fin N)).orderEmbOfFin _)
    (MvPolynomial.psum (Fin 1) ℤ k) = _
  simp [MvPolynomial.psum, Finset.orderEmbOfFin_singleton]

theorem sphere_monochrome {N : ℕ} (i j : Fin N) :
    eulerChar sphereVertex ((sphereColour i).monochrome j) / 2 = if j = i then 1 else 0 := by
  by_cases h : j = i
  · have e : (sphereColour i).monochrome j = (Finset.univ : Finset (Fin 4)) :=
      Finset.filter_true_of_mem fun t _ => Finset.mem_singleton.2 h
    rw [e, eulerChar_sphere, if_pos h]
    rfl
  · have e : (sphereColour i).monochrome j = (∅ : Finset (Fin 4)) :=
      Finset.filter_false_of_mem fun t _ h' => h (Finset.mem_singleton.1 h')
    rw [e, eulerChar_empty, if_neg h]
    rfl

theorem sphere_sign {N : ℕ} (i : Fin N) :
    (sphereColour i).sign = (i : ℕ) + 1 := by
  have hcount : ∀ a b : Fin N, (sphereColour i).positiveCircleCount a b = 0 := by
    intro a b
    refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
    rintro C ⟨⟨s, hs, -⟩, -⟩
    exact (by decide +kernel : ∀ s, ¬ IsBinding sphereVertex s) s hs.1.1
  rw [Colouring.sign, Finset.sum_eq_zero (s := Finset.univ.filter _) fun p _ => by rw [hcount]; rfl,
    add_zero]
  show (∑ j : Fin N, ((j : ℕ) + 1 : ℤ) *
    (eulerChar sphereVertex ((sphereColour i).monochrome j) / 2)) = _
  simp_rw [sphere_monochrome, mul_ite, mul_one, mul_zero]
  simp

/-- For `N = 1` the sphere with decoration `xᵏ` has value `-x₁ᵏ`. -/
theorem sphere_evaluation_one (k : ℕ) :
    (dottedSphere k).evaluation 1 = - var 0 ^ k := by
  rw [DecoratedFoam.evaluation]
  refine (sum_sphereColourings _).trans ?_
  rw [Fin.sum_univ_one]
  show (-1 : FractionRing (MvPolynomial (Fin 1) ℤ)) ^ (sphereColour (0 : Fin 1)).sign *
    (algebraMap _ _ ((dottedSphere k).numerator (sphereColour 0)) /
      (sphereColour (0 : Fin 1)).denominator) = _
  have hd : (sphereColour (0 : Fin 1)).denominator = 1 :=
    Finset.prod_eq_one fun p hp => absurd (Finset.mem_filter.1 hp).2 (by omega)
  rw [sphere_sign, sphere_numerator, hd, div_one, map_pow]
  simp [var]

theorem pair_two :
    (Finset.univ.filter fun p : Fin 2 × Fin 2 => p.1 < p.2) = {((0 : Fin 2), (1 : Fin 2))} := by
  decide

theorem sphere_denominator (i : Fin 2) :
    (sphereColour i).denominator = var 0 - var 1 := by
  have e : (sphereColour i).bichrome 0 1 = (Finset.univ : Finset (Fin 4)) := by
    refine Finset.filter_true_of_mem fun t _ => ?_
    show ¬ ((0 : Fin 2) ∈ ({i} : Finset (Fin 2)) ↔ (1 : Fin 2) ∈ ({i} : Finset (Fin 2)))
    revert i
    decide
  rw [Colouring.denominator, pair_two, Finset.prod_singleton]
  show algebraMap _ _ _ ^ (eulerChar sphereVertex ((sphereColour i).bichrome 0 1) / 2) = _
  rw [e, eulerChar_sphere, map_sub]
  exact zpow_one _

/-- For `N = 2` the sphere without dots has value `0` and with one dot `-1`. -/
theorem sphere_evaluation_two :
    (dottedSphere 0).evaluation 2 = 0 ∧ (dottedSphere 1).evaluation 2 = -1 := by
  have key : ∀ k, (dottedSphere k).evaluation 2 =
      -(var 0 ^ k / (var 0 - var 1)) + var 1 ^ k / (var 0 - var 1) := by
    intro k
    rw [DecoratedFoam.evaluation]
    refine (sum_sphereColourings _).trans ?_
    rw [Fin.sum_univ_two]
    have hv : ∀ i : Fin 2, (dottedSphere k).colourValue (sphereColour i) =
        (-1) ^ (((i : ℕ) + 1 : ℕ) : ℤ) * (var i ^ k / (var 0 - var 1)) := by
      intro i
      show (-1) ^ (sphereColour i).sign * (algebraMap _ _ ((dottedSphere k).numerator
        (sphereColour i)) / (sphereColour i).denominator) = _
      rw [sphere_sign, sphere_numerator, sphere_denominator, map_pow]
      norm_num [var]
    rw [hv, hv]
    norm_num
  refine ⟨?_, ?_⟩ <;> rw [key]
  · ring
  · field_simp [var_ne]
    ring

/-- The theta foam with `k` dots on the thin disc that follows the thick one. -/
noncomputable def dottedTheta (k : ℕ) : DecoratedFoam (Fin 6) :=
  { unitTheta with
    decoration := fun f =>
      haveI := Classical.propDecidable (f = facetOf thetaVertex 0)
      if f = facetOf thetaVertex 0 then
        ⟨MvPolynomial.psum (Fin (unitTheta.thickness f)) ℤ k,
          MvPolynomial.psum_isSymmetric _ _ _⟩
      else 1 }

theorem theta_numerator (k : ℕ) (i : Fin 2) :
    (dottedTheta k).numerator (thetaColour i) = MvPolynomial.X i ^ k := by
  unfold DecoratedFoam.numerator
  refine (Finset.prod_eq_single (ι := Facet (dottedTheta k).vertex) (facetOf thetaVertex 0)
    ?_ ?_).trans ?_
  rotate_left 2
  · have e : (dottedTheta k).decoration (facetOf thetaVertex 0) =
        (⟨MvPolynomial.psum (Fin 1) ℤ k, MvPolynomial.psum_isSymmetric _ _ _⟩ :
          MvPolynomial.symmetricSubalgebra (Fin 1) ℤ) := dif_pos rfl
    rw [e]
    change MvPolynomial.rename (({i} : Finset (Fin 2)).orderEmbOfFin _)
      (MvPolynomial.psum (Fin 1) ℤ k) = _
    simp [MvPolynomial.psum, Finset.orderEmbOfFin_singleton]
  · intro f _ hf
    have e : (dottedTheta k).decoration f = 1 := if_neg hf
    rw [e]
    exact map_one _
  · exact fun hf => (hf (@Finset.mem_univ _ (_) _)).elim

theorem theta_count (i : Fin 2) :
    (thetaColour i).positiveCircleCount 0 1 = if i = 0 then 0 else 1 := by
  have mem : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
      (thetaColour i).IsCircleSide 0 1 s ∧
        ((thetaColour i).IsPositiveSide 0 1 s ↔ i ≠ 0) := by
    intro s hs
    refine ⟨⟨hs, ?_⟩, ?_⟩ <;> revert hs
    · show IsThick thetaVertex thetaNext s →
        ((0 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet (thetaNext s).1) ∧
            (1 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet (thetaNext (thetaNext s)).1)) ∨
          ((1 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet (thetaNext s).1) ∧
            (0 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet (thetaNext (thetaNext s)).1))
      revert s i
      decide +kernel
    · show IsThick thetaVertex thetaNext s →
        ((1 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet (thetaNext s).1) ∧
            (0 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet (thetaNext (thetaNext s)).1) ↔ i ≠ 0)
      revert s i
      decide +kernel
  have adj : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
      ((thetaColour i).circleGraph 0 1).Adj (tail thetaVertex s) (head thetaVertex s) := by
    intro s hs
    exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨s, (mem s hs).1, rfl⟩,
      (by decide +kernel : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
        tail thetaVertex s ≠ head thetaVertex s) s hs⟩
  have one : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
      ((thetaColour i).circleGraph 0 1).connectedComponentMk (tail thetaVertex s) =
        ((thetaColour i).circleGraph 0 1).connectedComponentMk 0 := by
    intro s hs
    have h6 := adj (6, 0) (by decide +kernel)
    have h8 := adj (8, 0) (by decide +kernel)
    obtain e | e | e := (by decide +kernel : ∀ s : Fin 9 × Fin 3,
      IsThick thetaVertex thetaNext s → tail thetaVertex s = 0 ∨ tail thetaVertex s = 1 ∨
        tail thetaVertex s = 2) s hs
    · rw [e]
    · rw [e]
      exact SimpleGraph.ConnectedComponent.sound h6.reachable
    · rw [e]
      exact (SimpleGraph.ConnectedComponent.sound h8.reachable).symm
  have t6 : IsThick thetaVertex thetaNext (6, 0) := by decide +kernel
  split_ifs with hi
  · refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
    rintro C ⟨⟨s, hs, rfl⟩, hC⟩
    exact (mem s hs.1).2.1 (hC s hs rfl) hi
  · rw [Colouring.positiveCircleCount, Set.ncard_eq_one]
    refine ⟨((thetaColour i).circleGraph 0 1).connectedComponentMk 0,
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨_, (mem _ t6).1, one _ t6⟩,
        fun s hs _ => (mem s hs.1).2.2 hi⟩, ?_⟩⟩
    rintro C ⟨⟨s, hs, rfl⟩, -⟩
    exact one s hs.1

theorem theta_sign (i : Fin 2) :
    (thetaColour i).sign = 3 + (if i = 0 then 0 else 1 : ℕ) := by
  have e : ∀ j : Fin 2, eulerChar thetaVertex
      (Finset.univ.filter fun t : Fin 9 => j ∈ thetaSet i (i + 1) (thetaSheet t)) / 2 = 1 := by
    revert i
    decide +kernel
  rw [Colouring.sign, pair_two, Finset.sum_singleton, theta_count, Fin.sum_univ_two]
  show ((0 : ℕ) + 1 : ℤ) * (eulerChar thetaVertex (Finset.univ.filter fun t : Fin 9 =>
      (0 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet t)) / 2) +
    ((1 : ℕ) + 1 : ℤ) * (eulerChar thetaVertex (Finset.univ.filter fun t : Fin 9 =>
      (1 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet t)) / 2) + _ = _
  rw [e, e]
  norm_num

theorem theta_denominator (i : Fin 2) : (thetaColour i).denominator = var 0 - var 1 := by
  have e : eulerChar thetaVertex (Finset.univ.filter fun t : Fin 9 =>
      ¬ ((0 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet t) ↔
        (1 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet t))) / 2 = 1 := by
    revert i
    decide +kernel
  rw [Colouring.denominator, pair_two, Finset.prod_singleton]
  show algebraMap _ _ _ ^ (eulerChar thetaVertex (Finset.univ.filter fun t : Fin 9 =>
      ¬ ((0 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet t) ↔
        (1 : Fin 2) ∈ thetaSet i (i + 1) (thetaSheet t))) / 2) = _
  rw [e, map_sub]
  exact zpow_one _

theorem theta_evaluation (k : ℕ) :
    (dottedTheta k).evaluation 2 =
      -((var 0 ^ k - var 1 ^ k) / (var 0 - var 1)) := by
  rw [DecoratedFoam.evaluation]
  refine (sum_thetaColourings _).trans ?_
  have hv : ∀ i : Fin 2, (dottedTheta k).colourValue (thetaColour i) =
      (-1) ^ ((3 + (if i = 0 then 0 else 1 : ℕ) : ℕ) : ℤ) *
        (var i ^ k / (var 0 - var 1)) := by
    intro i
    show (-1) ^ (thetaColour i).sign * (algebraMap _ _ ((dottedTheta k).numerator
      (thetaColour i)) / (thetaColour i).denominator) = _
    rw [theta_sign, theta_numerator, theta_denominator, map_pow]
    norm_num [var]
  rw [hv, hv]
  norm_num
  ring

/-- The theta foam without dots has value `0`; with one dot `-1`. -/
theorem theta_values :
    (dottedTheta 0).evaluation 2 = 0 ∧ (dottedTheta 1).evaluation 2 = -1 := by
  refine ⟨?_, ?_⟩ <;> rw [theta_evaluation]
  · simp
  · simp [div_self var_ne]

/-- The pigments of a facet may be put into its decoration in any order. -/
theorem numerator_any_order {α : Type} [DecidableEq α] {N : ℕ} (F : DecoratedFoam α)
    (c : Colouring N F.toFoam) (f : Facet F.vertex) (e : Fin (F.thickness f) → Fin N)
    (he : Function.Injective e) (hc : ∀ k, e k ∈ c.1 f) :
    MvPolynomial.rename e (F.decoration f).1 =
      MvPolynomial.rename ((c.1 f).orderEmbOfFin (c.2.1 f)) (F.decoration f).1 := by
  let o := (c.1 f).orderIsoOfFin (c.2.1 f)
  let p : Fin (F.thickness f) → Fin (F.thickness f) := fun k => o.symm ⟨e k, hc k⟩
  have hp : Function.Injective p := fun a b h => he (congrArg Subtype.val (o.symm.injective h))
  have key : e = (c.1 f).orderEmbOfFin (c.2.1 f) ∘ Equiv.ofBijective p
      (Finite.injective_iff_bijective.1 hp) := by
    funext k
    show e k = (o (o.symm ⟨e k, hc k⟩) : Fin N)
    rw [o.apply_symm_apply]
  rw [key, ← MvPolynomial.rename_rename]
  exact congrArg _ ((F.decoration f).2 _)

/-- A sphere coloured by its one pigment has the sign exponent `1`. -/
theorem exists_unit_sphere_sign : ∃ (F : Foam (Fin 4)) (h : F.numTriangles = 4)
    (c : Colouring 1 F), (∀ t, F.vertex t =
      (![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] : Fin 4 → Fin 3 → Fin 4) (t.cast h)) ∧
    c.sign = 1 :=
  ⟨unitSphere, rfl, sphereColour 0, fun _ => rfl, (sphere_sign 0).trans rfl⟩

/-- A sphere coloured by one of two pigments has a denominator other than `1`. -/
theorem exists_two_sphere_denominator : ∃ (F : Foam (Fin 4)) (h : F.numTriangles = 4)
    (c : Colouring 2 F), (∀ t, F.vertex t =
      (![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] : Fin 4 → Fin 3 → Fin 4) (t.cast h)) ∧
    c.denominator ≠ 1 := by
  refine ⟨unitSphere, rfl, sphereColour 0, fun _ => rfl, ?_⟩
  rw [sphere_denominator]
  intro h
  unfold var at h
  rw [← map_sub] at h
  have h := IsFractionRing.injective _ _
    (h.trans (map_one (algebraMap (MvPolynomial (Fin 2) ℤ) _)).symm)
  simpa using congrArg MvPolynomial.constantCoeff h

theorem plain_sphere_colourValue :
    ({ unitSphere with decoration := fun _ => 1 } : DecoratedFoam (Fin 4)).colourValue
      (sphereColour (0 : Fin 1)) = -1 := by
  have hn : ({ unitSphere with decoration := fun _ => 1 } : DecoratedFoam (Fin 4)).numerator
      (sphereColour (0 : Fin 1)) = 1 := by
    unfold DecoratedFoam.numerator
    exact Finset.prod_eq_one fun f _ => map_one _
  have hd : (sphereColour (0 : Fin 1)).denominator = 1 :=
    Finset.prod_eq_one fun p hp => absurd (Finset.mem_filter.1 hp).2 (by omega)
  show (-1) ^ (sphereColour (0 : Fin 1)).sign * (algebraMap _ _ (DecoratedFoam.numerator _ _) /
    (sphereColour (0 : Fin 1)).denominator) = _
  rw [sphere_sign, hn, hd]
  simp

/-- A plain sphere by one pigment has the value `-1` on its colouring. -/
theorem exists_unit_sphere_colourValue : ∃ (F : DecoratedFoam (Fin 4)) (h : F.numTriangles = 4)
    (c : Colouring 1 F.toFoam), (∀ t, F.vertex t =
      (![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] : Fin 4 → Fin 3 → Fin 4) (t.cast h)) ∧
    (∀ f, F.decoration f = 1) ∧ F.colourValue c = -1 :=
  ⟨{ unitSphere with decoration := fun _ => 1 }, rfl, sphereColour (0 : Fin 1), fun _ => rfl,
    fun _ => rfl, plain_sphere_colourValue⟩

/-- A plain sphere is evaluated to `-1` by one pigment, the value of its one colouring. -/
theorem exists_unit_sphere_evaluation : ∃ (F : DecoratedFoam (Fin 4)) (h : F.numTriangles = 4),
    (∀ t, F.vertex t =
      (![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] : Fin 4 → Fin 3 → Fin 4) (t.cast h)) ∧
    (∀ f, F.decoration f = 1) ∧ F.evaluation 1 = -1 :=
  ⟨{ unitSphere with decoration := fun _ => 1 }, rfl, fun _ => rfl, fun _ => rfl,
    (sum_sphereColourings _).trans ((Fin.sum_univ_one _).trans plain_sphere_colourValue)⟩

/-- A sphere with one dot by one pigment has the numerator `x₁`. -/
theorem exists_dotted_sphere_numerator : ∃ (F : DecoratedFoam (Fin 4)) (c : Colouring 1 F.toFoam),
    F.numerator c = MvPolynomial.X 0 :=
  ⟨dottedSphere 1, sphereColour 0, (sphere_numerator 1 0).trans (pow_one _)⟩

/-- A plain sphere by the first of two pigments has the value `-1 / (x₁ - x₂)`. -/
theorem exists_two_sphere_colourValue : ∃ (F : DecoratedFoam (Fin 4)) (h : F.numTriangles = 4)
    (c : Colouring 2 F.toFoam), (∀ t, F.vertex t =
      (![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] : Fin 4 → Fin 3 → Fin 4) (t.cast h)) ∧
    (∀ f, F.decoration f = 1) ∧
    F.colourValue c * algebraMap (MvPolynomial (Fin 2) ℤ)
      (FractionRing (MvPolynomial (Fin 2) ℤ)) (MvPolynomial.X 0 - MvPolynomial.X 1) = -1 := by
  refine ⟨{ unitSphere with decoration := fun _ => 1 }, rfl, sphereColour (0 : Fin 2),
    fun _ => rfl, fun _ => rfl, ?_⟩
  have hn : ({ unitSphere with decoration := fun _ => 1 } : DecoratedFoam (Fin 4)).numerator
      (sphereColour (0 : Fin 2)) = 1 := by
    unfold DecoratedFoam.numerator
    exact Finset.prod_eq_one fun f _ => map_one _
  show (-1) ^ (sphereColour (0 : Fin 2)).sign * (algebraMap _ _ (DecoratedFoam.numerator _ _) /
    (sphereColour (0 : Fin 2)).denominator) * _ = _
  rw [sphere_sign, hn, sphere_denominator, map_sub]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, zpow_one, map_one]
  show -1 * (1 / (var 0 - var 1)) * (var 0 - var 1) = -1
  field_simp [var_ne]

/-- The monochrome and bichrome surfaces of a coloured closed foam have even Euler
characteristic. -/
theorem even_eulerChar {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (hF : F.IsClosed)
    (c : Colouring N F) (i j : Fin N) :
    Even (eulerChar F.vertex (c.monochrome i)) ∧ Even (eulerChar F.vertex (c.bichrome i j)) :=
  ⟨c.even_eulerChar_monochrome hF i, c.even_eulerChar_bichrome hF i j⟩

/-- The theta foam with the second pigment on the disc just before the thick one has a positive
circle and so the sign exponent `4`. -/
theorem exists_theta_sign : ∃ (F : Foam (Fin 6)) (h : F.numTriangles = 9)
    (c : Colouring 2 F), (∀ t, F.vertex t = (![![0, 1, 3], ![1, 2, 3], ![2, 0, 3], ![0, 1, 4],
      ![1, 2, 4], ![2, 0, 4], ![1, 0, 5], ![2, 1, 5], ![0, 2, 5]] :
        Fin 9 → Fin 3 → Fin 6) (t.cast h)) ∧
    (∀ t k, F.prev (t, k) = if k = 0 then (((t.cast h) + 3).cast h.symm, 0) else (t, k)) ∧
    c.pigments ((0 : Fin 9).cast h.symm) = {1} ∧ c.sign = 4 := by
  refine ⟨unitTheta, rfl, thetaColour 1, fun _ => rfl, ?_, ?_, (theta_sign 1).trans rfl⟩
  · intro t k
    show thetaNext (t, k) = _
    by_cases hk : k = 0
    · rw [thetaNext, if_pos hk, if_pos hk]
      rfl
    · rw [thetaNext, if_neg hk, if_neg hk]
      rfl
  · show thetaSet 1 (1 + 1) (thetaSheet 0) = {1}
    decide +kernel

/-- Exchanging two neighbouring variables in the value on a colouring gives the value on the
colouring with the two pigments exchanged, so the evaluation is fixed by every permutation of the
variables. -/
theorem transposition {α : Type} [DecidableEq α] {n : ℕ} (F : DecoratedFoam α)
    (hF : F.toFoam.IsClosed) (c : Colouring (n + 1) F.toFoam) (k : Fin n)
    (π : Equiv.Perm (Fin (n + 1))) :
    LinkPoly.FoamEvaluation.permuteVars (Equiv.swap k.castSucc k.succ) (F.colourValue c) =
        F.colourValue (c.permute (Equiv.swap k.castSucc k.succ)) ∧
      LinkPoly.FoamEvaluation.permuteVars π (F.evaluation (n + 1)) =
        F.evaluation (n + 1) :=
  ⟨F.colourValue_permute_swap hF c k, F.permuteVars_evaluation hF π⟩

/-- A foam without colourings has the value of an empty sum. -/
theorem exists_no_colouring : ∃ F : DecoratedFoam (Fin 6), IsEmpty (Colouring 1 F.toFoam) ∧
    F.evaluation 1 = 0 :=
  ⟨{ unitTheta with decoration := fun _ => 1 }, ⟨fun c => by
    have h' : (c.1 (facetOf thetaVertex 6)).card = 2 := c.2.1 (facetOf thetaVertex 6)
    have := (c.1 (facetOf thetaVertex 6)).card_le_univ
    rw [h', Fintype.card_fin] at this
    exact absurd this (by decide)⟩, no_colouring_evaluation⟩

theorem triple_three :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2) =
      {((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)} := by
  decide

theorem sphere_bichrome {N : ℕ} (i : Fin N) {a b : Fin N} (hab : a ≠ b) :
    eulerChar sphereVertex ((sphereColour i).bichrome a b) / 2 =
      if a = i ∨ b = i then 1 else 0 := by
  by_cases h : a = i ∨ b = i
  · have e : (sphereColour i).bichrome a b = (Finset.univ : Finset (Fin 4)) := by
      refine Finset.filter_true_of_mem fun t _ => ?_
      show ¬ (a ∈ ({i} : Finset (Fin N)) ↔ b ∈ ({i} : Finset (Fin N)))
      simp only [Finset.mem_singleton]
      rintro h'
      rcases h with rfl | rfl
      · exact hab (h'.1 rfl).symm
      · exact hab (h'.2 rfl)
    rw [e, eulerChar_sphere, if_pos h]
    rfl
  · have e : (sphereColour i).bichrome a b = (∅ : Finset (Fin 4)) := by
      refine Finset.filter_false_of_mem fun t _ => ?_
      show ¬ ¬ (a ∈ ({i} : Finset (Fin N)) ↔ b ∈ ({i} : Finset (Fin N)))
      simp only [Finset.mem_singleton, not_not]
      exact iff_of_false (fun h' => h (Or.inl h')) fun h' => h (Or.inr h')
    rw [e, eulerChar_empty, if_neg h]
    rfl

theorem sphere_evaluation_sum_three (k : ℕ) :
    (dottedSphere k).evaluation 3 =
      -(var 0 ^ k / ((var 0 - var 1) * (var 0 - var 2))) +
        var 1 ^ k / ((var 0 - var 1) * (var 1 - var 2)) -
          var 2 ^ k / ((var 0 - var 2) * (var 1 - var 2)) := by
  have hden : ∀ i : Fin 3, (sphereColour i).denominator =
      ∏ p ∈ ({((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)),
        (var p.1 - var p.2) ^ (if p.1 = i ∨ p.2 = i then (1 : ℤ) else 0) := by
    intro i
    rw [Colouring.denominator, triple_three]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := by
      rw [← triple_three] at hp
      exact ne_of_lt (Finset.mem_filter.1 hp).2
    show algebraMap _ _ _ ^ (eulerChar sphereVertex ((sphereColour i).bichrome p.1 p.2) / 2) = _
    rw [sphere_bichrome i hne, map_sub]
    rfl
  rw [DecoratedFoam.evaluation]
  refine (sum_sphereColourings _).trans ?_
  rw [Fin.sum_univ_three]
  have hv : ∀ i : Fin 3, (dottedSphere k).colourValue (sphereColour i) =
      (-1) ^ (((i : ℕ) + 1 : ℕ) : ℤ) * (var i ^ k / (sphereColour i).denominator) := by
    intro i
    show (-1) ^ (sphereColour i).sign * (algebraMap _ _ ((dottedSphere k).numerator
      (sphereColour i)) / (sphereColour i).denominator) = _
    rw [sphere_sign, sphere_numerator, map_pow]
    norm_num [var]
  rw [hv, hv, hv, hden, hden, hden]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp [Fin.ext_iff, div_eq_mul_inv]
  ring

/-- For `N = 3` every pair of pigments counts: the sphere with fewer than two dots has value `0`,
with two dots `-1`. -/
theorem sphere_evaluation_three :
    (dottedSphere 0).evaluation 3 = 0 ∧ (dottedSphere 1).evaluation 3 = 0 ∧
      (dottedSphere 2).evaluation 3 = -1 := by
  have ne : ∀ a b : Fin 3, a ≠ b →
      (var a : FractionRing (MvPolynomial (Fin 3) ℤ)) - var b ≠ 0 := fun a b hab h' =>
    hab (MvPolynomial.X_injective (IsFractionRing.injective _ _ (sub_eq_zero.1 h')))
  have h01 := ne 0 1 (by decide)
  have h02 := ne 0 2 (by decide)
  have h12 := ne 1 2 (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> rw [sphere_evaluation_sum_three] <;> field_simp <;> ring

/-- The sphere of thickness `2`, decorated by the sum of its two variables. -/
noncomputable def doubleSphere : DecoratedFoam (Fin 4) :=
  { sphere 2 Nat.two_pos with
    decoration := fun f =>
      ⟨MvPolynomial.psum (Fin ((sphere 2 Nat.two_pos).thickness f)) ℤ 1,
        MvPolynomial.psum_isSymmetric _ _ _⟩ }

/-- The one colouring of the sphere of thickness `2` by two pigments. -/
def doubleColour : Colouring 2 doubleSphere.toFoam :=
  ⟨fun _ => Finset.univ, fun _ => rfl,
    fun s hs => absurd hs.1 ((by decide +kernel : ∀ s, ¬ IsBinding sphereVertex s) s)⟩

/-- On a facet with both pigments the bichrome surface is empty, so the denominator is `1`. -/
theorem double_sphere_denominator : doubleColour.denominator = 1 := by
  let c := doubleColour
  show c.denominator = 1
  rw [Colouring.denominator, pair_two, Finset.prod_singleton]
  have e : c.bichrome 0 1 = (∅ : Finset (Fin 4)) :=
    Finset.filter_false_of_mem fun t _ h' =>
      h' (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
  show algebraMap _ _ _ ^ (eulerChar sphereVertex (c.bichrome 0 1) / 2) = _
  rw [e, eulerChar_empty]
  exact zpow_zero _

/-- The decoration `x + y` is read at both pigments of its facet. -/
theorem double_sphere_numerator :
    doubleSphere.numerator doubleColour = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  have conn : Subsingleton (Facet sphereVertex) := by
    refine ⟨?_⟩
    rintro ⟨a⟩ ⟨b⟩
    exact Quot.eqvGen_sound (FiniteCheck.eqvGen_of_mem_reach (RegularAdj sphereVertex) (n := 3)
      ((by decide +kernel :
        ∀ t t' : Fin 4, t' ∈ FiniteCheck.reach (RegularAdj sphereVertex) 3 t) a b))
  let c := doubleColour
  show doubleSphere.numerator c = _
  unfold DecoratedFoam.numerator
  refine (Finset.prod_eq_single (ι := Facet sphereVertex) (facetOf sphereVertex 0)
    (fun f _ hf => absurd (Subsingleton.elim _ _) hf)
    fun hf => (hf (@Finset.mem_univ _ (_) _)).elim).trans ?_
  change MvPolynomial.rename ((Finset.univ : Finset (Fin 2)).orderEmbOfFin _)
    (MvPolynomial.psum (Fin 2) ℤ 1) = _
  have id2 : ∀ (hk : (Finset.univ : Finset (Fin 2)).card = 2) (k : Fin 2),
      (Finset.univ : Finset (Fin 2)).orderEmbOfFin hk k = k := fun hk k =>
    (congrFun (Finset.orderEmbOfFin_unique hk (f := id) (fun x => Finset.mem_univ x)
      strictMono_id) k).symm
  simp [MvPolynomial.psum, Fin.sum_univ_two]
  erw [id2, id2]

/-- A decoration is read at all pigments of its facet: for `N = 2` the sphere of thickness `2` with
decoration `x + y` has value `-(x₁ + x₂)`. -/
theorem double_sphere_evaluation :
    doubleSphere.evaluation 2 = -(var 0 + var 1) := by
  let c : Colouring 2 doubleSphere.toFoam := doubleColour
  have uniq : ∀ d : Colouring 2 doubleSphere.toFoam, d = c := fun d =>
    Subtype.ext (funext fun f => Finset.card_eq_iff_eq_univ _ |>.1 ((d.2.1 f).trans rfl))
  rw [DecoratedFoam.evaluation, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_univ c, fun d _ => uniq d⟩, Finset.sum_singleton]
  have hmono : ∀ i : Fin 2, eulerChar sphereVertex (c.monochrome i) / 2 = 1 := by
    intro i
    have e : c.monochrome i = (Finset.univ : Finset (Fin 4)) :=
      Finset.filter_true_of_mem fun t _ => Finset.mem_univ i
    rw [e, eulerChar_sphere]
    rfl
  have hs : c.sign = 3 := by
    have hcount : c.positiveCircleCount 0 1 = 0 := by
      refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
      rintro C ⟨⟨s, hs, -⟩, -⟩
      exact (by decide +kernel : ∀ s, ¬ IsBinding sphereVertex s) s hs.1.1
    rw [Colouring.sign, pair_two, Finset.sum_singleton, hcount, Fin.sum_univ_two]
    show ((0 : ℕ) + 1 : ℤ) * (eulerChar sphereVertex (c.monochrome 0) / 2) +
      ((1 : ℕ) + 1 : ℤ) * (eulerChar sphereVertex (c.monochrome 1) / 2) + ((0 : ℕ) : ℤ) = 3
    rw [hmono, hmono]
    norm_num
  have hd : c.denominator = 1 := double_sphere_denominator
  have hn : doubleSphere.numerator c = MvPolynomial.X 0 + MvPolynomial.X 1 := double_sphere_numerator
  simp [DecoratedFoam.colourValue, hs, hd, hn, var]
  ring

/-- With its vertices and thickness written out: a sphere of thickness two has the denominator
`1` and can have the numerator `x₁ + x₂`. -/
theorem exists_double_sphere_parts : ∃ (F : DecoratedFoam (Fin 4)) (h : F.numTriangles = 4)
    (c : Colouring 2 F.toFoam), (∀ t, F.vertex t =
      (![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] : Fin 4 → Fin 3 → Fin 4) (t.cast h)) ∧
    (∀ f, F.thickness f = 2) ∧ c.denominator = 1 ∧
    F.numerator c = MvPolynomial.X 0 + MvPolynomial.X 1 :=
  ⟨doubleSphere, rfl, doubleColour, fun _ => rfl, fun _ => rfl, double_sphere_denominator,
    double_sphere_numerator⟩

/-- The surface of genus two with one dot. -/
noncomputable def dottedGenusTwo : DecoratedFoam (Fin 11) :=
  { genusTwo with
    decoration := fun f =>
      ⟨MvPolynomial.psum (Fin (genusTwo.thickness f)) ℤ 1, MvPolynomial.psum_isSymmetric _ _ _⟩ }

/-- A negative Euler characteristic puts the difference of the variables above: for `N = 2` the
closed surface of genus two with one dot has value `-(x₁ - x₂)²`. -/
theorem genus_two_evaluation :
    dottedGenusTwo.evaluation 2 = -(var 0 - var 1) ^ 2 := by
  have conn : Subsingleton (Facet genusTwoVertex) := genusTwo_one_facet
  have : Subsingleton (Facet dottedGenusTwo.vertex) := conn
  have nb := genusTwo_not_binding
  let col : Fin 2 → Colouring 2 dottedGenusTwo.toFoam := fun i =>
    ⟨fun _ => {i}, fun _ => Finset.card_singleton i, fun s hs => absurd hs.1 (nb s)⟩
  have hsum : ∀ g : Colouring 2 dottedGenusTwo.toFoam → FractionRing (MvPolynomial (Fin 2) ℤ),
      ∑ c, g c = ∑ i, g (col i) := by
    intro g
    refine (Function.Bijective.sum_comp (e := col) ⟨fun i j hij => ?_, fun c => ?_⟩ g).symm
    · exact Finset.singleton_inj.1 (congrArg
        (fun c : Colouring 2 dottedGenusTwo.toFoam => c.1 (facetOf genusTwoVertex 0)) hij)
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (c.2.1 (facetOf genusTwoVertex 0))
      exact ⟨i, Subtype.ext (funext fun f =>
        ((congrArg c.1 (Subsingleton.elim f _)).trans hi).symm)⟩
  have chi : eulerChar genusTwoVertex Finset.univ / 2 = -1 ∧ eulerChar genusTwoVertex ∅ / 2 = 0 := by
    refine ⟨?_, ?_⟩ <;> decide +kernel
  have hmono : ∀ i j : Fin 2,
      eulerChar genusTwoVertex ((col i).monochrome j) / 2 = if j = i then -1 else 0 := by
    intro i j
    by_cases hji : j = i
    · have e : (col i).monochrome j = (Finset.univ : Finset (Fin 26)) :=
        Finset.filter_true_of_mem fun t _ => Finset.mem_singleton.2 hji
      rw [e, chi.1, if_pos hji]
    · have e : (col i).monochrome j = (∅ : Finset (Fin 26)) :=
        Finset.filter_false_of_mem fun t _ h' => hji (Finset.mem_singleton.1 h')
      rw [e, chi.2, if_neg hji]
  have hsign : ∀ i : Fin 2, (col i).sign = -(((i : ℕ) : ℤ) + 1) := by
    intro i
    have hcount : (col i).positiveCircleCount 0 1 = 0 := by
      refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
      rintro C ⟨⟨s, hs, -⟩, -⟩
      exact nb s hs.1.1
    rw [Colouring.sign, pair_two, Finset.sum_singleton, hcount]
    show (∑ j : Fin 2, ((j : ℕ) + 1 : ℤ) *
      (eulerChar genusTwoVertex ((col i).monochrome j) / 2)) + ((0 : ℕ) : ℤ) = _
    simp_rw [hmono, mul_ite, mul_zero]
    simp
  have hden : ∀ i : Fin 2, (col i).denominator = (var 0 - var 1)⁻¹ := by
    intro i
    have e : (col i).bichrome 0 1 = (Finset.univ : Finset (Fin 26)) := by
      refine Finset.filter_true_of_mem fun t _ => ?_
      show ¬ ((0 : Fin 2) ∈ ({i} : Finset (Fin 2)) ↔ (1 : Fin 2) ∈ ({i} : Finset (Fin 2)))
      revert i
      decide
    rw [Colouring.denominator, pair_two, Finset.prod_singleton]
    show algebraMap _ _ _ ^ (eulerChar genusTwoVertex ((col i).bichrome 0 1) / 2) = _
    rw [e, chi.1, map_sub]
    exact zpow_neg_one _
  have hnum : ∀ i : Fin 2, dottedGenusTwo.numerator (col i) = MvPolynomial.X i := by
    intro i
    unfold DecoratedFoam.numerator
    refine (Finset.prod_eq_single (ι := Facet genusTwoVertex) (facetOf genusTwoVertex 0)
      (fun f _ hf => absurd (Subsingleton.elim _ _) hf)
      fun hf => (hf (@Finset.mem_univ _ (_) _)).elim).trans ?_
    change MvPolynomial.rename (({i} : Finset (Fin 2)).orderEmbOfFin _)
      (MvPolynomial.psum (Fin 1) ℤ 1) = _
    simp [MvPolynomial.psum, Finset.orderEmbOfFin_singleton]
  rw [DecoratedFoam.evaluation]
  refine (hsum _).trans ?_
  simp only [Fin.sum_univ_two, DecoratedFoam.colourValue, hsign, hden, hnum, var, div_inv_eq_mul]
  norm_num
  ring

/-- The sign rule: a Kempe move of neighbouring pigments on a union `A` of components of their
bichrome surface changes the sign exponent by half the Euler characteristic of `A`, modulo two. -/
theorem kempe_sign {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (hF : F.IsClosed)
    (c : Colouring N F) {a b : Fin N} (hab : (a : ℕ) + 1 = b) {A : Finset (Fin F.numTriangles)}
    (hA : c.IsKempeClosed a b A) :
    Even ((c.kempe hA).sign - c.sign - eulerChar F.vertex A / 2) :=
  Colouring.even_sign_kempe hF (Fin.lt_def.2 (by omega))
    (fun k ha hb => by
      rw [Fin.lt_def, Fin.lt_def]
      simp only [ne_eq, Fin.ext_iff] at ha hb
      omega) hA

/-- Renaming the pigments renames the variables of the numerator, on thick facets as well. -/
theorem numerator_rename {α : Type} [DecidableEq α] {N : ℕ} (F : DecoratedFoam α)
    (c : Colouring N F.toFoam) (π : Equiv.Perm (Fin N)) :
    F.numerator (c.permute π) = MvPolynomial.rename π (F.numerator c) :=
  F.numerator_permute c π

/-- The evaluation of a closed foam is fixed by all permutations of the variables and is a
symmetric polynomial; with homogeneous decorations each of its terms has twice its polynomial
degree equal to the degree of the foam. -/
theorem symmetric_homogeneous_polynomial {α : Type} [DecidableEq α] (N : ℕ) (F : DecoratedFoam α)
    (hF : F.toFoam.IsClosed) :
    (∀ π : Equiv.Perm (Fin N),
      LinkPoly.FoamEvaluation.permuteVars π (F.evaluation N) = F.evaluation N) ∧
    ∃ p : MvPolynomial (Fin N) ℤ, p.IsSymmetric ∧
      algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p =
        F.evaluation N ∧
      (F.IsHomogeneous → ∀ d ∈ p.support, 2 * (d.degree : ℤ) = F.degree N) := by
  refine ⟨DecoratedFoam.permuteVars_evaluation_eq_self F hF N, ?_⟩
  obtain ⟨p, hp, he⟩ := F.exists_isSymmetric_of_kempeSign hF N
    fun _ _ hab hside _ _ hA => Colouring.even_sign_kempe hF hab hside hA
  exact ⟨p, hp, he, fun hh d hd => F.two_mul_degree_eq_of_mem_support hF hh he hd⟩

/-- Lemma 2.5 of the source: the Euler characteristic of a bichrome surface is that of the two
monochrome ones less twice that of their common part, and the latter has the parity of the number
of circles of the two pigments, positive or negative. -/
theorem surfaces_eulerChar {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (hF : F.IsClosed)
    (c : Colouring N F) (i j : Fin N) :
    eulerChar F.vertex (c.bichrome i j) =
        eulerChar F.vertex (c.monochrome i) + eulerChar F.vertex (c.monochrome j) -
          2 * eulerChar F.vertex (c.monochrome i ∩ c.monochrome j) ∧
      eulerChar F.vertex (c.monochrome i ∩ c.monochrome j) % 2 =
        ((c.positiveCircleCount i j + c.positiveCircleCount j i : ℕ) : ℤ) % 2 := by
  have e : c.common i j = c.monochrome i ∩ c.monochrome j := by
    ext t
    simp [Colouring.common, Colouring.monochrome]
  rw [← e]
  exact ⟨c.eulerChar_bichrome hF (c.circlesLocal hF i j),
    c.circles_eq_cycles_emod_two hF (c.circlesLocal hF i j)⟩

/-- The exponent of `xᵢ - xⱼ` in the denominator is read on the symmetric difference of the two
monochrome surfaces: it is half of `χ(Fᵢ) + χ(Fⱼ) - 2 χ(Fᵢ ∩ Fⱼ)`. -/
theorem denominator_eq_prod_monochrome {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (hF : F.IsClosed) (c : Colouring N F) :
    c.denominator = ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (var p.1 - var p.2) ^ ((eulerChar F.vertex (c.monochrome p.1) +
        eulerChar F.vertex (c.monochrome p.2) -
          2 * eulerChar F.vertex (c.monochrome p.1 ∩ c.monochrome p.2)) / 2) :=
  Finset.prod_congr rfl fun p _ => by
    rw [(surfaces_eulerChar hF c p.1 p.2).1, var, var, map_sub]

/-- The sign rule of the denominator: exchanging two neighbouring variables in it gives the
denominator of the colouring with the pigments exchanged up to the sign `-1` to the power of half
the Euler characteristic of their bichrome surface. -/
theorem denominator_transposition {α : Type} [DecidableEq α] {n : ℕ} {F : Foam α}
    (c : Colouring (n + 1) F) (k : Fin n) :
    LinkPoly.FoamEvaluation.permuteVars (Equiv.swap k.castSucc k.succ) c.denominator *
        (-1) ^ (eulerChar F.vertex (c.bichrome k.castSucc k.succ) / 2) =
      (c.permute (Equiv.swap k.castSucc k.succ)).denominator :=
  c.denominator_permute_swap k

/-- The theta foam with dots on one thin disc. -/
noncomputable def dotAt (g : Facet thetaVertex) (f : Facet unitTheta.vertex) :
    MvPolynomial.symmetricSubalgebra (Fin (unitTheta.thickness f)) ℤ :=
  haveI := Classical.propDecidable (f = g)
  if f = g then ⟨MvPolynomial.psum (Fin (unitTheta.thickness f)) ℤ 1,
    MvPolynomial.psum_isSymmetric _ _ _⟩ else 1

/-- A single dot on a thin disc puts the variable of its pigment above. -/
theorem dotAt_numerator (t : Fin 9) (i : Fin 2) (h : thetaSheet t ≠ 2) :
    (DecoratedFoam.mk unitTheta (dotAt (facetOf thetaVertex t))).numerator (thetaColour i) =
      MvPolynomial.X (if thetaSheet t = 0 then i else i + 1) := by
  unfold DecoratedFoam.numerator
  refine (Finset.prod_eq_single (ι := Facet thetaVertex) (facetOf thetaVertex t) ?_ ?_).trans ?_
  · intro f _ hf
    have e : dotAt (facetOf thetaVertex t) f = 1 := if_neg hf
    show MvPolynomial.rename _ (dotAt (facetOf thetaVertex t) f).1 = 1
    rw [e]
    exact map_one _
  · exact fun hf => (hf (@Finset.mem_univ _ (_) _)).elim
  · have e : (dotAt (facetOf thetaVertex t) (facetOf thetaVertex t)).1 =
        MvPolynomial.psum (Fin (unitTheta.thickness (facetOf thetaVertex t))) ℤ 1 :=
      congrArg Subtype.val (if_pos rfl)
    show MvPolynomial.rename _ (dotAt (facetOf thetaVertex t) (facetOf thetaVertex t)).1 = _
    rw [e]
    fin_cases t <;> first | exact absurd rfl h | skip
    all_goals
      change MvPolynomial.rename _ (MvPolynomial.psum (Fin 1) ℤ 1) = _
      simp [MvPolynomial.psum, thetaColour, thetaSet, thetaSheet, facetOf]
      erw [MvPolynomial.rename_X, Finset.orderEmbOfFin_singleton]

/-- Two facets with different decorations: the numerator is the product over all facets, `x₁ x₂` for
dots on both thin discs of the theta foam. -/
theorem two_dots (i : Fin 2) :
    (DecoratedFoam.mk unitTheta (dotAt (facetOf thetaVertex 0) * dotAt (facetOf thetaVertex 3))).numerator
      (thetaColour i) = MvPolynomial.X i * MvPolynomial.X (i + 1) := by
  rw [DecoratedFoam.numerator_mk_mul, dotAt_numerator 0 i (by decide), dotAt_numerator 3 i (by decide)]
  rfl

/-- A dot on a sphere of four triangles gives one factor, the variable of its pigment. -/
theorem exists_dotted_sphere_single_factor : ∃ (F : DecoratedFoam (Fin 4)) (h : F.numTriangles = 4)
    (c : Colouring 1 F.toFoam), (∀ t, F.vertex t =
      (![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] : Fin 4 → Fin 3 → Fin 4) (t.cast h)) ∧
    F.numerator c = MvPolynomial.X 0 :=
  ⟨dottedSphere 1, rfl, sphereColour 0, fun _ => rfl, (sphere_numerator 1 0).trans (pow_one _)⟩

/-- A decoration is read at the pigments of its facet, in any place among all pigments: `x + y` on
a sphere of thickness `2` with the first and third of three pigments gives `x₁ + x₃`. -/
theorem exists_outer_pigments_numerator : ∃ (F : DecoratedFoam (Fin 4)) (h : F.numTriangles = 4)
    (c : Colouring 3 F.toFoam), (∀ t, F.vertex t =
      (![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] : Fin 4 → Fin 3 → Fin 4) (t.cast h)) ∧
    (∀ f, F.thickness f = 2) ∧ (∀ f, c.1 f = {0, 2}) ∧
    F.numerator c = MvPolynomial.X 0 + MvPolynomial.X 2 := by
  let c : Colouring 3 doubleSphere.toFoam :=
    ⟨fun _ => {0, 2}, fun _ => rfl,
      fun s hs => absurd hs.1 ((by decide +kernel : ∀ s, ¬ IsBinding sphereVertex s) s)⟩
  refine ⟨doubleSphere, rfl, c, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  have conn : Subsingleton (Facet sphereVertex) := by
    refine ⟨?_⟩
    rintro ⟨a⟩ ⟨b⟩
    exact Quot.eqvGen_sound (FiniteCheck.eqvGen_of_mem_reach (RegularAdj sphereVertex) (n := 3)
      ((by decide +kernel :
        ∀ t t' : Fin 4, t' ∈ FiniteCheck.reach (RegularAdj sphereVertex) 3 t) a b))
  unfold DecoratedFoam.numerator
  refine (Finset.prod_eq_single (ι := Facet sphereVertex) (facetOf sphereVertex 0)
    (fun f _ hf => absurd (Subsingleton.elim _ _) hf)
    fun hf => (hf (@Finset.mem_univ _ (_) _)).elim).trans ?_
  change MvPolynomial.rename (({0, 2} : Finset (Fin 3)).orderEmbOfFin _)
    (MvPolynomial.psum (Fin 2) ℤ 1) = _
  have e : ∀ (hk : ({0, 2} : Finset (Fin 3)).card = 2) (k : Fin 2),
      ({0, 2} : Finset (Fin 3)).orderEmbOfFin hk k = (![0, 2] : Fin 2 → Fin 3) k := fun hk k =>
    (congrFun (Finset.orderEmbOfFin_unique hk (f := (![0, 2] : Fin 2 → Fin 3))
      (fun x => by fin_cases x <;> simp)
      (by intro a b h; fin_cases a <;> fin_cases b <;> first | decide | simp_all)) k).symm
  simp [MvPolynomial.psum, Fin.sum_univ_two]
  erw [e, e]
  rfl

end GlFoam.EvaluationTest

namespace Supplements.FoamEvaluation

open GlFoam GlFoam.Witness GlFoam.EvaluationTest

/-- The summands carry signs: with its vertices and decorations written out, the plain sphere of
thickness one has the value `-1` for one pigment, although its numerator and denominator are `1`. -/
theorem exists_plain_sphere_evaluation : ∃ (F : DecoratedFoam (Fin 4)) (h : F.numTriangles = 4),
    (∀ t, F.vertex t =
      (![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] : Fin 4 → Fin 3 → Fin 4) (t.cast h)) ∧
    (∀ f, F.decoration f = 1) ∧ F.evaluation 1 = -1 :=
  ⟨dottedSphere 0, rfl, fun _ => rfl, fun f => Subtype.ext <| by
    show MvPolynomial.psum (Fin 1) ℤ 0 = 1
    simp, (sphere_evaluation_one 0).trans (by simp)⟩

end Supplements.FoamEvaluation
