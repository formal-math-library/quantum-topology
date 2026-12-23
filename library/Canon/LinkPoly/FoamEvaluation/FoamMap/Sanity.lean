/-
Tests for the maps induced by foams.
-/
import Canon.LinkPoly.FoamEvaluation.FoamMap
import Canon.LinkPoly.FoamEvaluation.Membrane.Sanity
import Canon.Lemmas.LinkPoly.FoamEvaluation.SpherePairing
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackRegroup
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMaps
import Canon.LinkPoly.FoamEvaluation.StateSpace.Sanity

/-!
# Tests for the maps induced by foams

The class of a foam goes to that of the composite, and the map of a composite is the composite of
the maps.  The map of a cup into a square circle is not zero, and that of
a sphere depends on its dot.  The map of the empty foam between empty webs fixes the class of the
empty foam, so it is not zero, while with no pigments the map of the sphere in the slab kills it;
in general a closed foam multiplies the state space of the empty web by its evaluation.
For every web some foam from the web to itself, all of it over the web, acts bijectively.
Over all polynomials, the scalars of the source, the map is the extension of scalars.
-/

namespace GlFoam.FoamMapTest

set_option maxSynthPendingDepth 3

open Witness StateSpace

variable (N : ℕ) (k : Type) [CommRing k]

/-- The class of a foam goes to the class of the composite. -/
theorem map_class {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') (F : FoamBetween PlaneWeb.empty Γ) :
    foamMap N k W (foamClass N k F) = foamClass N k (F.stack W) :=
  foamMap_foamClass N k W F

/-- Its pairing is that of the composite. -/
theorem map_pairing {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') (F F' : FoamBetween PlaneWeb.empty Γ)
    (h : ∀ G : FoamBetween Γ' PlaneWeb.empty,
      (F.stack (W.stack G)).toDecoratedFoam.polynomialValue N k =
        (F'.stack (W.stack G)).toDecoratedFoam.polynomialValue N k) :
    foamMap N k W (foamClass N k F) = foamMap N k W (foamClass N k F') := by
  rw [map_class, map_class, StateSpaceTest.foamClass_eq_iff]
  intro G
  rw [polynomialValue_stack_assoc, polynomialValue_stack_assoc, h G]

/-- The map of the empty foam fixes the class of the empty foam. -/
theorem map_empty :
    foamMap N k emptyBetween (foamClass N k emptyBetween) = foamClass N k emptyBetween := by
  rw [map_class, eq_of_numTriangles_eq_zero (emptyBetween.stack emptyBetween) emptyBetween rfl rfl]

/-- The map of the empty foam is not zero. -/
theorem map_empty_ne_zero [Nontrivial k] : foamMap N k emptyBetween ≠ 0 := fun h =>
  StateSpaceTest.empty_ne_zero N k ((map_empty N k).symm.trans (by rw [h]; rfl))

/-- With no pigments the map of the sphere kills the class of the empty foam. -/
theorem map_sphere : foamMap 0 k (sphereBetween 1 Nat.one_pos 1)
    (foamClass 0 k emptyBetween) = 0 := by
  rw [map_class]
  have := isEmpty_colouring_sphereBetween 1 Nat.one_pos 1
  exact StateSpaceTest.foamClass_of_no_colouring 0 k _
    ⟨fun c => isEmptyElim (emptyBetween.upperColouring _ c)⟩

/-- A closed foam multiplies the state space of the empty web by its evaluation. -/
theorem map_closed (W : FoamBetween PlaneWeb.empty PlaneWeb.empty)
    (x : StateSpace N k PlaneWeb.empty) :
    foamMap N k W x =
      ((emptyBetween.stack W).stack emptyBetween).toDecoratedFoam.polynomialValue N k • x := by
  obtain ⟨p, rfl⟩ := StateSpaceTest.empty_spans N k x
  rw [map_smul, map_class, StateSpaceTest.foamClass_closed, smul_comm]

/-- The map of a composite is the composite of the maps. -/
theorem map_comp {Γ Γ' Γ'' : PlaneWeb} (W : FoamBetween Γ Γ') (W' : FoamBetween Γ' Γ'') :
    foamMap N k (W.stack W') = (foamMap N k W').comp (foamMap N k W) := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun F => LinearMap.ext_ring ?_)
  show foamMap N k (W.stack W') (foamClass N k F) = foamMap N k W' (foamMap N k W (foamClass N k F))
  rw [map_class, map_class, map_class, StateSpaceTest.foamClass_eq_iff]
  intro G
  have h : ((F.stack (W.stack W')).stack G).toDecoratedFoam.integralValue N =
      (((F.stack W).stack W').stack G).toDecoratedFoam.integralValue N :=
    DecoratedFoam.integralValue_eq _ N (FoamBetween.isClosed_stack _ G) _
      ((DecoratedFoam.algebraMap_integralValue _ N (FoamBetween.isClosed_stack _ G)).trans
        (FoamBetween.evaluation_stack_regroup G F W W' N).symm)
  exact Subtype.ext (congrArg (MvPolynomial.map (Int.castRingHom k)) (congrArg Subtype.val h))

/-- The cup and the cap on the square circle have one colouring with one pigment, and nonzero
evaluation. -/
theorem cup_cap_ne_zero :
    ((emptyBetween.stack MembraneTest.cup).stack
      (FoamBetween.membrane MembraneDataTest.isSquareStep_cap)).evaluation 1 ≠ 0 := by
  set C := FoamBetween.membrane MembraneDataTest.isSquareStep_cap
  set S := (emptyBetween.stack MembraneTest.cup).stack C
  have hcap : ∀ t, C.thickness (C.toFoam.facet t) = 1 := by
    intro t
    show membraneLabel squareCircle PlaneWeb.empty t = 1
    induction t using Fin.addCases with
    | left u =>
      show Fin.append _ _ (Fin.castAdd _ u) = 1
      rw [Fin.append_left]
      rfl
    | right u =>
      induction u using Fin.addCases with
      | left v => exact ((finProdFinEquiv.symm v).1 : Fin 0).elim0
      | right v => simp [membraneLabel]
  have hS : ∀ f, S.thickness f = 1 := by
    intro f
    induction f using Quot.ind with
    | _ t =>
      show (emptyBetween.stack MembraneTest.cup).stackLabel C t = 1
      rw [FoamBetween.stackLabel]
      induction t using Fin.addCases with
      | left a =>
        rw [Fin.append_left]
        show emptyBetween.stackLabel MembraneTest.cup a = 1
        rw [FoamBetween.stackLabel]
        induction a using Fin.addCases with
        | left b => exact b.elim0
        | right b => rw [Fin.append_right]; exact MembraneTest.cup_shape.2.1 b
      | right a => rw [Fin.append_right]; exact hcap a
  let c₀ : Colouring 1 S.toFoam :=
    ⟨fun _ => Finset.univ, fun f => by simp [hS f], fun _ _ => Finset.union_self _⟩
  have : Unique (Colouring 1 S.toFoam) :=
    { default := c₀
      uniq := fun c => Subtype.ext (funext fun f => (Finset.card_eq_iff_eq_univ _).1
        ((c.2.1 f).trans ((hS f).trans (Fintype.card_fin 1).symm))) }
  rw [DecoratedFoam.evaluation, Fintype.sum_unique, DecoratedFoam.colourValue_eq,
    FoamBetween.numerator_stack, FoamBetween.numerator_stack]
  have h0 : ∀ c : Colouring 1 emptyBetween.toFoam, emptyBetween.numerator c = 1 := fun c =>
    Finset.prod_eq_one fun f _ => by
      induction f using Quot.ind with
      | _ t => exact t.elim0
  have h1 : ∀ c : Colouring 1 MembraneTest.cup.toFoam, MembraneTest.cup.numerator c = 1 := fun c =>
    Finset.prod_eq_one fun f _ => by
      rw [MembraneTest.cup_shape.2.2 f]
      exact map_one _
  have h2 : ∀ c : Colouring 1 C.toFoam, C.numerator c = 1 := fun c =>
    Finset.prod_eq_one fun f _ => by
      rw [MembraneTest.decoration_eq_one]
      exact map_one _
  rw [h0, h1, h2, one_mul, one_mul, map_one, one_mul]
  exact Colouring.colourWeight_ne_zero _

/-- The map of the cup does not kill the class of the empty foam. -/
theorem map_cup_ne_zero : foamMap 1 ℤ MembraneTest.cup (foamClass 1 ℤ emptyBetween) ≠ 0 := by
  intro h
  set C := FoamBetween.membrane MembraneDataTest.isSquareStep_cap
  rw [map_class, foamClass, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at h
  have h0 := LinearMap.congr_fun h (Finsupp.single C 1)
  rw [foamPairing_single, LinearMap.zero_apply] at h0
  refine cup_cap_ne_zero ?_
  rw [← DecoratedFoam.algebraMap_integralValue _ 1 (FoamBetween.isClosed_stack _ C)]
  have h1 := congrArg Subtype.val h0
  change MvPolynomial.map (Int.castRingHom ℤ) (DecoratedFoam.integralValue _ 1).1 = 0 at h1
  rw [Int.castRingHom_int, MvPolynomial.map_id] at h1
  rw [h1, map_zero]

/-- With one pigment a dot on a sphere changes its map. -/
theorem map_dot :
    foamMap 1 ℤ (sphereBetween 1 Nat.one_pos ⟨MvPolynomial.X 0, fun e => by
        rw [Subsingleton.elim e 1]; simp⟩) (foamClass 1 ℤ emptyBetween) ≠
      foamMap 1 ℤ (sphereBetween 1 Nat.one_pos 1) (foamClass 1 ℤ emptyBetween) := by
  intro h
  rw [map_class, map_class, StateSpaceTest.foamClass_eq_iff] at h
  exact sphere_value_ne _ FoamBetween.isClosed_of_empty (h emptyBetween)

/-- The product of a web with the interval acts bijectively on the state space of the web. -/
theorem map_product_bijective (Γ : PlaneWeb) : ∃ W : FoamBetween Γ Γ,
    (∀ t j, ∃ e, (W.vertex t j).1 ∈ segment ℝ (Γ.tail e) (Γ.head e)) ∧
      Function.Bijective (foamMap N k W) := by
  refine ⟨(IsSubdivision.refl Γ).downFoam, fun t j => ?_,
    (IsSubdivision.refl Γ).stateSpaceEquiv.bijective⟩
  obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ).surjective t
  show ∃ e, (subdivisionVertex Γ Γ id false (subdivisionCell Γ Γ i) j).1 ∈ _
  rw [subdivisionVertex_cell]
  have hm : ∀ e, (2⁻¹ : ℝ) • Γ.tail e + (2⁻¹ : ℝ) • Γ.head e ∈
      segment ℝ (Γ.tail e) (Γ.head e) := fun e =>
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  rcases i with ⟨e, l⟩ | ⟨e, l⟩ | ⟨e, l⟩ | e <;> refine ⟨e, ?_⟩ <;> fin_cases j <;>
    try (fin_cases l)
  all_goals
    simp [cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish, PlaneWeb.segmentMiddle,
      left_mem_segment, right_mem_segment, hm]

open Checks.FoamScalars TensorProduct in
/-- Over all polynomials, as in the source, the state spaces are the extensions of scalars, the
class of a foam being the class of the foam, and the map of a foam is the extension of its map. -/
theorem exists_equiv_baseChange [IsDomain k] :
    ∃ e : ∀ Γ : PlaneWeb, FullStateSpace N k Γ ≃ₗ[MvPolynomial (Fin N) k]
        MvPolynomial (Fin N) k ⊗[SymPoly N k] StateSpace N k Γ,
      (∀ Γ (F : FoamBetween PlaneWeb.empty Γ),
        e Γ (Submodule.Quotient.mk (Finsupp.single F 1)) = 1 ⊗ₜ foamClass N k F) ∧
      ∀ Γ Γ' (W : FoamBetween Γ Γ') (F : FoamBetween PlaneWeb.empty Γ),
        (foamMap N k W).baseChange (MvPolynomial (Fin N) k)
            (e Γ (Submodule.Quotient.mk (Finsupp.single F 1))) =
          e Γ' (Submodule.Quotient.mk (Finsupp.single (F.stack W) 1)) := by
  obtain ⟨e, h, -⟩ := exists_equiv_tensor N k
  refine ⟨e, h, fun Γ Γ' W F => ?_⟩
  rw [h, h, LinearMap.baseChange_tmul, foamMap_foamClass]

end GlFoam.FoamMapTest
