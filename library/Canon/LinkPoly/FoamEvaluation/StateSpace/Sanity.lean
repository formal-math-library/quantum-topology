/-
Tests for state spaces.
-/
import Canon.LinkPoly.FoamEvaluation.StateSpace
import Canon.LinkPoly.FoamEvaluation.FoamMap
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant.Sanity
import Canon.Lemmas.Checks.FoamScalars
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeHomogeneous
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.SphereFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.SpherePairing
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegreeDecorated
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackGluing

/-!
# Tests for state spaces

* Classes are equal exactly when no foam out of the web tells them apart.
* The class of the empty foam in the state space of the empty web pairs to `1` with the empty
  foam; it is not zero, and its multiples by different polynomials differ.
* Every class of the empty web is such a multiple, by the evaluation for a closed foam, so that this
  state space is free of rank one.
* It has degree `0`, and its multiple by a polynomial of degree `d` has degree `2 d`.
* Conversely such a multiple lies in the part of degree `j` only if every monomial of the
  polynomial has degree `j / 2`, so there is nothing of odd or negative degree among them.
* The parts are a grading: every class is in one way a sum of classes of different degrees.
* For `gl_3` the state space of a circle is free on three classes, of degrees `2`, `0` and `-2`,
  and none of these classes lies in the part of another degree.
* A foam without colourings has class zero; with no pigments the sphere in the slab is one.
* The kernel is the intersection of the kernels of the evaluations against the single foams out of
  the web, and the evaluation identifies the state space of the empty web with the scalars.
* A dot changes the class of a sphere, and composing with a foam respects equality of classes.
* With one pigment a pair of spheres has the class of the empty foam.
* With all polynomials as scalars, as in the source, the state space is the extension of scalars.
-/

namespace GlFoam.StateSpaceTest

set_option maxSynthPendingDepth 3

open Witness StateSpace

variable (N : ℕ) (k : Type) [CommRing k]

/-- Two classes are equal exactly when their foams pair alike with all foams out of the web. -/
theorem foamClass_eq_iff {Γ : PlaneWeb} (F F' : FoamBetween PlaneWeb.empty Γ) :
    foamClass N k F = foamClass N k F' ↔ ∀ G : FoamBetween Γ PlaneWeb.empty,
      (F.stack G).toDecoratedFoam.polynomialValue N k =
        (F'.stack G).toDecoratedFoam.polynomialValue N k := by
  rw [foamClass, foamClass, LinkPoly.UniversalConstruction.mk_eq_mk_iff]
  constructor
  · intro h G
    simpa [foamPairing] using h (Finsupp.single G 1)
  · intro h v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => rw [map_add, map_add, hv, hv']
    | single G b => simp [foamPairing, h G]

/-- The empty foam pairs to `1` with itself. -/
theorem pairing_empty :
    (emptyBetween.stack emptyBetween).toDecoratedFoam.polynomialValue N k = 1 := by
  refine Subtype.ext ?_
  show MvPolynomial.map (Int.castRingHom k) (DecoratedFoam.integralValue _ N).1 = 1
  rw [DecoratedFoam.integralValue_eq _ N (FoamBetween.isClosed_stack emptyBetween emptyBetween) 1
    ((map_one (algebraMap (MvPolynomial (Fin N) ℤ) _)).trans
      (evaluation_of_numTriangles_eq_zero _ rfl N).symm)]
  exact map_one _

/-- The multiples of the class of the empty foam by different polynomials differ. -/
theorem smul_empty_injective (p q : SymPoly N k)
    (h : p • foamClass N k emptyBetween = q • foamClass N k emptyBetween) : p = q := by
  rw [foamClass, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    LinkPoly.UniversalConstruction.mk_eq_mk_iff] at h
  have h' := h (Finsupp.single emptyBetween 1)
  simpa [foamPairing, pairing_empty] using h'

/-- The class of the empty foam is not zero. -/
theorem empty_ne_zero [Nontrivial k] : foamClass N k emptyBetween ≠ 0 := fun h =>
  one_ne_zero (smul_empty_injective N k 1 0 (by rw [h]; simp))

/-- Closed foams pair as the product of their pairings with the empty foam. -/
theorem pairing_closed (F G : FoamBetween PlaneWeb.empty PlaneWeb.empty) :
    (F.stack G).toDecoratedFoam.polynomialValue N k =
      (F.stack emptyBetween).toDecoratedFoam.polynomialValue N k *
        (emptyBetween.stack G).toDecoratedFoam.polynomialValue N k := by
  classical
  have : IsEmpty (Fin PlaneWeb.empty.numEdges) := ⟨fun e => e.elim0⟩
  have hev : (F.stack G).evaluation N =
      (F.stack emptyBetween).evaluation N * (emptyBetween.stack G).evaluation N := by
    have h1 := evaluation_of_numTriangles_eq_zero
      (emptyBetween.stack emptyBetween).toDecoratedFoam rfl N
    let γ₀ : Fin PlaneWeb.empty.numEdges → Finset (Fin N) := fun e => isEmptyElim e
    have hsum : ∀ f : (Fin PlaneWeb.empty.numEdges → Finset (Fin N)) →
        FractionRing (MvPolynomial (Fin N) ℤ), ∑ γ, f γ = f γ₀ := fun f =>
      Fintype.sum_eq_single γ₀ fun γ hγ => absurd (Subsingleton.elim γ γ₀) hγ
    simp only [FoamBetween.evaluation_stack_eq_sum, hsum] at h1 ⊢
    linear_combination -(FoamBetween.colourVector N F γ₀ *
      FoamBetween.colourCovector N G γ₀) * h1
  have h : (F.stack G).toDecoratedFoam.integralValue N =
      (F.stack emptyBetween).toDecoratedFoam.integralValue N *
        (emptyBetween.stack G).toDecoratedFoam.integralValue N :=
    DecoratedFoam.integralValue_eq _ N (FoamBetween.isClosed_stack F G) _ (by
      rw [MulMemClass.coe_mul, map_mul,
        DecoratedFoam.algebraMap_integralValue _ N (FoamBetween.isClosed_stack F emptyBetween),
        DecoratedFoam.algebraMap_integralValue _ N (FoamBetween.isClosed_stack emptyBetween G),
        hev])
  refine Subtype.ext ?_
  show MvPolynomial.map (Int.castRingHom k) ((F.stack G).toDecoratedFoam.integralValue N).1 =
    MvPolynomial.map (Int.castRingHom k)
        ((F.stack emptyBetween).toDecoratedFoam.integralValue N).1 *
      MvPolynomial.map (Int.castRingHom k)
        ((emptyBetween.stack G).toDecoratedFoam.integralValue N).1
  rw [h, MulMemClass.coe_mul, map_mul]

/-- A closed foam is its evaluation times the empty foam. -/
theorem foamClass_closed (F : FoamBetween PlaneWeb.empty PlaneWeb.empty) :
    foamClass N k F =
      (F.stack emptyBetween).toDecoratedFoam.polynomialValue N k • foamClass N k emptyBetween := by
  rw [foamClass, foamClass, ← Submodule.Quotient.mk_smul,
    LinkPoly.UniversalConstruction.mk_eq_mk_iff]
  intro v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => rw [map_add, map_add, hv, hv']
  | single G b =>
    simp [foamPairing, pairing_closed N k F G, mul_comm, mul_left_comm]

/-- Every class of the empty web is a multiple of that of the empty foam. -/
theorem empty_spans (x : StateSpace N k PlaneWeb.empty) :
    ∃ p : SymPoly N k, x = p • foamClass N k emptyBetween := by
  induction x using Submodule.Quotient.induction_on with
  | _ u =>
    induction u using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add u v hu hv =>
      obtain ⟨p, hp⟩ := hu
      obtain ⟨q, hq⟩ := hv
      exact ⟨p + q, by rw [Submodule.Quotient.mk_add, hp, hq, add_smul]⟩
    | single F a =>
      refine ⟨a * (F.stack emptyBetween).toDecoratedFoam.polynomialValue N k, ?_⟩
      rw [← smul_smul, ← foamClass_closed, foamClass, ← Submodule.Quotient.mk_smul,
        Finsupp.smul_single_one]

/-- The empty foam has degree `0`. -/
theorem degree_empty : emptyBetween.toDecoratedFoam.degree N = 0 := by
  have : IsEmpty (Triangulation.Facet emptyBetween.vertex) :=
    ⟨by rintro ⟨t⟩; exact t.elim0⟩
  have : IsEmpty (Fin emptyBetween.numTriangles) := ⟨fun t => t.elim0⟩
  simp [DecoratedFoam.degree, Foam.degree, Triangulation.points, finsum_of_isEmpty,
    Finset.univ_eq_empty]

/-- The multiple of the empty foam's class by a polynomial of degree `d` has degree `2 d`. -/
theorem smul_mem_part (p : SymPoly N k) (d : ℕ) (hp : p.1.IsHomogeneous d) :
    p • foamClass N k emptyBetween ∈ part N k PlaneWeb.empty (2 * d) :=
  Submodule.subset_span ⟨p, d, emptyBetween, hp, by rintro ⟨t⟩; exact t.elim0,
    by rw [degree_empty, add_zero], rfl⟩

/-- A foam without colourings has class zero. -/
theorem foamClass_of_no_colouring {Γ : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ)
    (hF : IsEmpty (Colouring N F.toFoam)) : foamClass N k F = 0 :=
  foamClass_eq_zero N k F fun c => isEmptyElim c

/-- Foams without colourings have one class. -/
theorem foamClass_eq_of_no_colouring {Γ : PlaneWeb} (F F' : FoamBetween PlaneWeb.empty Γ)
    (hF : IsEmpty (Colouring N F.toFoam)) (hF' : IsEmpty (Colouring N F'.toFoam)) :
    foamClass N k F = foamClass N k F' :=
  (foamClass_of_no_colouring N k F hF).trans (foamClass_of_no_colouring N k F' hF').symm

/-- With no pigments the sphere in the slab has class zero, and the empty foam has not. -/
theorem sphere_class_zero [Nontrivial k] :
    foamClass 0 k (sphereBetween 1 Nat.one_pos 1) = 0 ∧ foamClass 0 k emptyBetween ≠ 0 :=
  ⟨foamClass_of_no_colouring 0 k _ (isEmpty_colouring_sphereBetween 1 Nat.one_pos 1),
    empty_ne_zero 0 k⟩

/-- A multiple of the empty foam's class lies in the part of degree `j` only if every monomial of
the polynomial has degree `j / 2`. -/
theorem degree_of_mem_part (p : SymPoly N k) (j : ℤ)
    (h : p • foamClass N k emptyBetween ∈ part N k PlaneWeb.empty j) :
    ∀ e ∈ p.1.support, 2 * (e.degree : ℤ) = j := by
  have hle : LinearMap.ker (foamPairing N k PlaneWeb.empty) ≤ LinearMap.ker
      ((LinearMap.applyₗ (Finsupp.single emptyBetween (1 : SymPoly N k))).comp
        (foamPairing N k PlaneWeb.empty)) := LinearMap.ker_le_ker_comp _ _
  let φ : StateSpace N k PlaneWeb.empty →ₗ[SymPoly N k] SymPoly N k := Submodule.liftQ _ _ hle
  have hφ : ∀ F : FoamBetween PlaneWeb.empty PlaneWeb.empty, φ (foamClass N k F) =
      (F.stack emptyBetween).toDecoratedFoam.polynomialValue N k := fun F =>
    (Submodule.liftQ_apply _ _ _).trans (by simp [foamPairing])
  suffices key : ∀ x ∈ part N k PlaneWeb.empty j, ∀ e ∈ (φ x).1.support,
      2 * (e.degree : ℤ) = j by
    have hk := key _ h
    rw [map_smul, hφ, pairing_empty, smul_eq_mul, mul_one] at hk
    exact hk
  have : IsEmpty (Triangulation.Facet emptyBetween.vertex) :=
    ⟨by rintro ⟨t⟩; exact t.elim0⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, d, F, hq, hF, rfl, rfl⟩ := hx
    intro e he
    rw [map_smul, smul_eq_mul] at he
    by_cases hz : ∃ f, (F.decoration f).1 = 0
    · obtain ⟨f, hf⟩ := hz
      rw [foamClass_eq_zero N k F fun c => DecoratedFoam.numerator_eq_zero _ hf c] at he
      simp at he
    · rw [hφ] at he
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ he)
      have hb' := MvPolynomial.support_map_subset _ _ hb
      have hd := DecoratedFoam.two_mul_degree_eq_of_mem_support (N := N) _
        (FoamBetween.isClosed_stack F emptyBetween)
        (F.stack_isHomogeneous emptyBetween hF fun f => isEmptyElim f)
        (DecoratedFoam.algebraMap_integralValue _ N (FoamBetween.isClosed_stack F emptyBetween)) hb'
      rw [FoamBetween.stack_decoratedDegree F emptyBetween N (fun f hf => hz ⟨f, hf⟩)
        (fun f => isEmptyElim f), degree_empty, add_zero] at hd
      have hqa : a.degree = d := by
        have h1 := hq (MvPolynomial.mem_support_iff.1 ha)
        rw [Finsupp.degree_eq_weight_one]
        exact h1
      rw [map_add, Nat.cast_add, hqa]
      linarith
  | zero => simp
  | add x y _ _ hx hy =>
    intro e he
    rw [map_add] at he
    exact (Finset.mem_union.1 (MvPolynomial.support_add he)).elim (hx e) (hy e)
  | smul a x _ hx =>
    intro e he
    rw [LinearMap.map_smul_of_tower] at he
    exact hx e (MvPolynomial.support_smul he)

/-- A combination has class zero exactly when every foam out of the web sends it to zero under
the evaluation of composites. -/
theorem mk_eq_zero_iff {Γ : PlaneWeb} (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N k) :
    (Submodule.Quotient.mk u : StateSpace N k Γ) = 0 ↔ ∀ G : FoamBetween Γ PlaneWeb.empty,
      u.sum (fun F a => a * (F.stack G).toDecoratedFoam.polynomialValue N k) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  have key : ∀ G, foamPairing N k Γ u (Finsupp.single G 1) =
      u.sum (fun F a => a * (F.stack G).toDecoratedFoam.polynomialValue N k) := fun G => by
    rw [foamPairing, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
    simp [Finsupp.sum]
  constructor
  · intro h G
    rw [← key, h, LinearMap.zero_apply]
  · intro h
    refine Finsupp.lhom_ext fun G b => ?_
    rw [LinearMap.zero_apply, ← Finsupp.smul_single_one, map_smul, key, h, smul_zero]

/-- The state space of the empty web is the ring of scalars, the class of a foam going to its
evaluation. -/
theorem empty_equiv :
    ∃ e : StateSpace N k PlaneWeb.empty ≃ₗ[SymPoly N k] SymPoly N k,
      ∀ F : FoamBetween PlaneWeb.empty PlaneWeb.empty,
        e (foamClass N k F) = (F.stack emptyBetween).toDecoratedFoam.polynomialValue N k := by
  let f : SymPoly N k →ₗ[SymPoly N k] StateSpace N k PlaneWeb.empty :=
    LinearMap.toSpanSingleton _ _ (foamClass N k emptyBetween)
  have hf : Function.Bijective f := ⟨fun p q h => smul_empty_injective N k p q h,
    fun x => (empty_spans N k x).imp fun p hp => hp.symm⟩
  refine ⟨(LinearEquiv.ofBijective f hf).symm, fun F => ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  exact foamClass_closed N k F

/-- Composing with a foam respects equality of classes. -/
theorem foamClass_stack_eq {Γ Γ' : PlaneWeb} (F F' : FoamBetween PlaneWeb.empty Γ)
    (W : FoamBetween Γ Γ') (h : foamClass N k F = foamClass N k F') :
    foamClass N k (F.stack W) = foamClass N k (F'.stack W) := by
  rw [foamClass_eq_iff] at h ⊢
  intro G
  rw [polynomialValue_stack_assoc, polynomialValue_stack_assoc, h]

/-- With one pigment a dot on a sphere changes the class. -/
theorem dot_changes_class (h : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ∈
      MvPolynomial.symmetricSubalgebra (Fin 1) ℤ) :
    foamClass 1 ℤ (emptyBetween.stack (sphereBetween 1 Nat.one_pos ⟨MvPolynomial.X 0, h⟩)) ≠
      foamClass 1 ℤ (emptyBetween.stack (sphereBetween 1 Nat.one_pos 1)) := fun e =>
  sphere_value_ne h FoamBetween.isClosed_of_empty ((foamClass_eq_iff _ _ _ _).1 e emptyBetween)

/-- With one pigment a pair of spheres has the class of the empty foam: the value of a sphere is
`1` or `-1`. -/
theorem two_spheres_class :
    foamClass 1 ℤ ((emptyBetween.stack (sphereBetween 1 Nat.one_pos 1)).stack
      (sphereBetween 1 Nat.one_pos 1)) = foamClass 1 ℤ emptyBetween := by
  obtain ⟨n, u, -, hu, e⟩ := sphere_pairing 1 (FoamBetween.isClosed_of_empty _)
  rw [foamClass_closed, polynomialValue_stack_assoc, pairing_closed, ← polynomialValue_stack_assoc]
  have h1 : ((emptyBetween.stack (sphereBetween 1 Nat.one_pos 1)).stack
      emptyBetween).toDecoratedFoam.polynomialValue 1 ℤ *
        ((emptyBetween.stack (sphereBetween 1 Nat.one_pos 1)).stack
          emptyBetween).toDecoratedFoam.polynomialValue 1 ℤ = 1 :=
    Subtype.ext (by rw [MulMemClass.coe_mul, e]; rcases hu with rfl | rfl <;> simp)
  rw [h1, one_smul]

/-- The parts grade the state space. -/
theorem parts_isInternal (Γ : PlaneWeb) :
    DirectSum.IsInternal (part N k Γ) :=
  isInternal_part N k Γ

open DrawnDiagram LaurentPolynomial in
/-- For `gl_3` the state space of a circle of thickness one is free of rank three, on classes of
degrees `2`, `0` and `-2`, and none of them lies in the part of another degree. -/
theorem circle_basis :
    ∃ (Γ : PlaneWeb) (b : Module.Basis (Fin 3) (SymPoly 3 ℚ) (StateSpace 3 ℚ Γ)),
      0 < Γ.numEdges ∧ (∀ e, Γ.thickness e = 1) ∧
        ∀ a j, b a ∈ part 3 ℚ Γ j ↔ j = (![2, 0, -2] : Fin 3 → ℤ) a := by
  classical
  let D := circleDiagram 1 one_pos
  let r : D.State := fun c => c.elim0
  obtain ⟨n, b, deg, hb, -, hmoy⟩ :=
    (D.hasDualFamilies_resolution_of_moves 3 (isTraceInvariant_hasDualFamilies 3)
      (Brick.brickMoves_hasDualFamilies 3) r).hasHomogeneousBasis
  have hu : (Finset.univ : Finset D.State) = {r} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_univ _, fun x _ => funext fun c => c.elim0⟩
  have hval := ColouredInvariantSanity.circle_invariant_values.2
  change D.colouredMOYInvariant 3 = _ at hval
  rw [colouredMOYInvariant, hu, Finset.sum_singleton] at hval
  simp [stateDegree, stateShift, baseShift, D, hmoy] at hval
  have hsum : (∑ a, LaurentPolynomial.T (deg a) : LaurentPolynomial ℤ) =
      ∑ i, LaurentPolynomial.T ((![2, 0, -2] : Fin 3 → ℤ) i) := by
    simpa [Fin.sum_univ_three] using hval
  have hcount : ∀ j, (Finset.univ.filter fun a => deg a = j).card =
      (Finset.univ.filter fun i => (![2, 0, -2] : Fin 3 → ℤ) i = j).card := fun j => by
    have h := congrArg (fun p : LaurentPolynomial ℤ => p.coeff j) hsum
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finset.sum_apply', Finsupp.single_apply, Finset.sum_boole] at h
    exact_mod_cast h
  obtain ⟨e, he⟩ : ∃ e : Fin 3 ≃ Fin n, ∀ i, deg (e i) = (![2, 0, -2] : Fin 3 → ℤ) i := by
    have hj : ∀ i : Fin 3, ∃ a, deg a = (![2, 0, -2] : Fin 3 → ℤ) i := fun i => by
      have h : 0 < (Finset.univ.filter fun a => deg a = (![2, 0, -2] : Fin 3 → ℤ) i).card := by
        rw [hcount]
        exact Finset.card_pos.2 ⟨i, by simp⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.1 h
      exact ⟨a, (Finset.mem_filter.1 ha).2⟩
    choose f hf using hj
    have hn : n = 3 := by
      have := card_eq_of_sum_T_eq hsum
      simpa using this
    have hinj : Function.Injective f := fun i i' h => by
      have := (hf i).symm.trans ((congrArg deg h).trans (hf i'))
      revert this
      fin_cases i <;> fin_cases i' <;> simp
    exact ⟨Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [hn]⟩), hf⟩
  refine ⟨D.resolution r, b.reindex e.symm,
    (ResolutionSanity.circle_resolution 1 one_pos r).1 ▸ Nat.succ_pos 2,
    (ResolutionSanity.circle_resolution 1 one_pos r).2, fun a j => ?_⟩
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm, ← he]
    refine ⟨fun h => by_contra fun hne => b.ne_zero (e a) ?_, fun h => h ▸ hb (e a)⟩
    exact Submodule.disjoint_def.1
      ((iSupIndep_part 3 ℚ (D.resolution r)).pairwiseDisjoint hne) _ h (hb (e a))

open TensorProduct in
/-- The source divides the combinations of foams over all polynomials by the common kernel of the
evaluations against the foams out of the web: this is the extension of scalars of the state space
over the symmetric polynomials. -/
theorem exists_equiv_tensorProduct [IsDomain k] (Γ : PlaneWeb) :
    ∃ e : ((FoamBetween PlaneWeb.empty Γ →₀ MvPolynomial (Fin N) k) ⧸
          ⨅ G : FoamBetween Γ PlaneWeb.empty, LinearMap.ker
            (Finsupp.linearCombination (MvPolynomial (Fin N) k)
              fun F : FoamBetween PlaneWeb.empty Γ =>
                ((F.stack G).toDecoratedFoam.polynomialValue N k).1)) ≃ₗ[MvPolynomial (Fin N) k]
        MvPolynomial (Fin N) k ⊗[SymPoly N k] StateSpace N k Γ,
      ∀ F : FoamBetween PlaneWeb.empty Γ,
        e (Submodule.Quotient.mk (Finsupp.single F 1)) = 1 ⊗ₜ foamClass N k F :=
  (Checks.FoamScalars.exists_equiv_tensor N k).imp' (fun e => e Γ) fun _ h => h.1 Γ

end GlFoam.StateSpaceTest
