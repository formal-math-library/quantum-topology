import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Vanishing
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum

/-!
# The wheels element under the wheeling map

If symmetrisation after the wheeling map carries the disjoint union to the connected sum, the
wheeling map fixes the wheels element, and doubling the legs turns its product by the exponential
of a quarter strut into its product by the exponential of a strut, after the wheeling map.

## Main results

* `Canon.FiniteType.wheelingMap_component_wheelsElement`
* `Canon.FiniteType.legScale_two_wheelingMap_strutProduct`
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram Finset

set_option synthInstance.maxSize 512

variable {R : Type*} [CommRing R] {C C' : Type*}

namespace OpenJacobiSpace

variable (R) in
/-- Recolouring, as a map of algebras. -/
def mapColourHom (g : C → C') : OpenJacobiSpace R C →ₐ[R] OpenJacobiSpace R C' :=
  AlgHom.ofLinearMap (mapColour R g
      : OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C') (mapColour_one_strands g)
    (mapColour_mul_strands g)

variable (R) in
/-- Spreading colours, as a map of algebras. -/
def pullColourHom [Fintype C] [DecidableEq C'] (f : C → C') : OpenJacobiSpace R C'
    →ₐ[R] OpenJacobiSpace R C :=
  AlgHom.ofLinearMap (pullColour R f
      : OpenJacobiSpace R C' →ₗ[R] OpenJacobiSpace R C) (pullColour_one f) (pullColour_mul f)

/-- Weighting by legs, as a map of algebras. -/
def legScaleHom (c : C → R) : OpenJacobiSpace R C →ₐ[R] OpenJacobiSpace R C :=
  AlgHom.ofLinearMap (legScale c
      : OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C) legScale_one legScale_mul

/-- Recolouring a strut recolours its ends. -/
theorem mapColourHom_strutClass (g : C → C') (x y : C) :
    mapColourHom R g (strutClass R x y) = strutClass R (g x) (g y) := by
  refine (mapColour_mk R g (struts x y 1) (hasNoClosedComponent_struts x y 1)).trans ?_
  refine JacobiModule.mk_eq_of_iso _ _ (Iso.ofParamRotate
    (D := (struts x y 1).mapColour g) (D' := struts (g x) (g y) 1)
    (Equiv.refl _) (fun _ => 0) rfl (Equiv.refl (Fin (1 + 1))) (fun j => ?_)
    (struts x y 1).mate id Function.surjective_id id (fun _ => rfl) (fun _ => rfl) ?_)
  · induction (j : Fin (1 + 1)) using Fin.addCases with
    | left i => exact (colour_struts_castAdd i).trans (congrArg g (colour_struts_castAdd i)).symm
    | right i => exact (colour_struts_natAdd i).trans (congrArg g (colour_struts_natAdd i)).symm
  · rintro (⟨v, i⟩ | ⟨z, p⟩ | j)
    · exact v.elim0
    · exact p.elim0
    · rfl

/-- Scaling the legs multiplies a strut by the factors of its two colours. -/
theorem legScaleHom_strutClass (c : C → R) (x y : C) :
    legScaleHom c (strutClass R x y) = (c x * c y) • strutClass R x y := by
  refine (legScale_mk c (struts x y 1) (hasNoClosedComponent_struts x y 1)).trans ?_
  congr 1
  exact (Fin.prod_univ_add _).trans (congrArg₂ (· * ·)
    ((Fin.prod_univ_one _).trans (congrArg c (colour_struts_castAdd _)))
    ((Fin.prod_univ_one _).trans (congrArg c (colour_struts_natAdd _))))

/-- A strut does not see the order of its ends. -/
theorem strutClass_comm (x y : C) : strutClass R x y = strutClass R y x := by
  refine JacobiModule.mk_eq_of_iso _ _ (Iso.ofParamRotate
    (D := struts x y 1) (D' := struts y x 1)
    (Equiv.refl _) (fun _ => 0) rfl
    (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)) (fun j => ?_)
    Sum.swap (strutsEnd 1) (strutsEnd_bijective 1).2 (fun z => strutsEnd 1 z.swap)
    (fun z => mate_struts z) (fun z => mate_struts z.swap) ?_)
  · obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := 1) (n := 1)).surjective j
    refine (congrArg (struts y x 1).colour
      (congrArg (finSumFinEquiv (m := 1) (n := 1))
        (congrArg (Equiv.sumComm _ _) (Equiv.symm_apply_apply _ z)))).trans ?_
    rcases z with z | z
    · exact (colour_struts_natAdd z).trans (colour_struts_castAdd z).symm
    · exact (colour_struts_castAdd z).trans (colour_struts_natAdd z).symm
  · rintro (i | i) <;>
      exact congrArg (fun j : Fin (1 + 1) => (legEnd j : (struts y x 1).Ends))
        (congrArg (finSumFinEquiv (m := 1) (n := 1))
          (congrArg (Equiv.sumComm _ _) (Equiv.symm_apply_apply _ _)))

/-- Spreading a strut spreads each of its ends. -/
theorem pullColourHom_strutClass [Fintype C] [DecidableEq C'] (f : C → C') (x y : C') :
    pullColourHom R f (strutClass R x y) =
      ∑ a with f a = x, ∑ b with f b = y, strutClass R a b := by
  refine (pullColour_mk f (struts x y 1) (hasNoClosedComponent_struts x y 1)).trans ?_
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun σ _ => (σ.1 (Fin.castAdd 1 (0 : Fin 1)), σ.1 (Fin.natAdd 1 (0 : Fin 1))))
    (fun p hp => ⟨Fin.append (fun _ : Fin 1 => p.1) (fun _ : Fin 1 => p.2), fun j => ?_⟩)
    (fun σ _ => ?_) (fun p hp => Finset.mem_univ _) (fun σ _ => ?_) (fun p hp => ?_) fun σ _ => ?_
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    induction (j : Fin (1 + 1)) using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hp.1.trans (colour_struts_castAdd i).symm
    | right i => rw [Fin.append_right]; exact hp.2.trans (colour_struts_natAdd i).symm
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(σ.2 _).trans (colour_struts_castAdd _), (σ.2 _).trans (colour_struts_natAdd _)⟩
  · refine Subtype.ext (funext fun j => ?_)
    induction (j : Fin (1 + 1)) using Fin.addCases with
    | left i =>
      obtain rfl := Subsingleton.elim i 0
      exact Fin.append_left (fun _ : Fin 1 => σ.1 (Fin.castAdd 1 (0 : Fin 1)))
        (fun _ : Fin 1 => σ.1 (Fin.natAdd 1 (0 : Fin 1))) 0
    | right i =>
      obtain rfl := Subsingleton.elim i 0
      exact Fin.append_right (fun _ : Fin 1 => σ.1 (Fin.castAdd 1 (0 : Fin 1)))
        (fun _ : Fin 1 => σ.1 (Fin.natAdd 1 (0 : Fin 1))) 0
  · exact Prod.ext (Fin.append_left (fun _ : Fin 1 => p.1) (fun _ : Fin 1 => p.2) 0)
      (Fin.append_right (fun _ : Fin 1 => p.1) (fun _ : Fin 1 => p.2) 0)
  · rw [JacobiSpace.cls_of (show ((struts x y 1).recolour σ.1).HasNoClosedComponent from
      hasNoClosedComponent_struts x y 1)]
    refine JacobiModule.mk_eq_of_iso _ _ (Iso.ofParamRotate
      (D := (struts x y 1).recolour σ.1) (D' := struts (σ.1 _) (σ.1 _) 1)
      (Equiv.refl _) (fun _ => 0) rfl (Equiv.refl (Fin (1 + 1))) (fun j => ?_)
      (struts x y 1).mate id Function.surjective_id id (fun _ => rfl) (fun _ => rfl) ?_)
    · induction (j : Fin (1 + 1)) using Fin.addCases with
      | left i => rw [Subsingleton.elim i 0]; exact colour_struts_castAdd _
      | right i => rw [Subsingleton.elim i 0]; exact colour_struts_natAdd _
    · rintro (⟨v, i⟩ | ⟨z, p⟩ | j)
      · exact v.elim0
      · exact p.elim0
      · rfl

/-- Spreading twice is spreading along the composite. -/
theorem pullColour_pullColour {C'' : Type*} [Fintype C] [Fintype C'] [DecidableEq C']
    [DecidableEq C''] (f : C → C') (g : C' → C'') (v : OpenJacobiSpace R C'') :
    pullColour R f (pullColour R g v) = pullColour R (g ∘ f) v := by
  refine LinearMap.congr_fun (f := pullColour R f ∘ₗ pullColour R g) (g := pullColour R (g ∘ f))
    (JacobiModule.linearMap_ext fun D hD => ?_) v
  simp only [LinearMap.comp_apply, pullColour_mk, colouringSum, map_sum]
  have h₁ : ∀ σ : Colourings g D, pullColour R f (JacobiSpace.cls R (D.recolour σ.1)) =
      ∑ τ : Colourings f (D.recolour σ.1), JacobiSpace.cls R ((D.recolour σ.1).recolour τ.1) :=
    fun σ => by
      have h : (D.recolour σ.1).HasNoClosedComponent := hD
      rw [JacobiSpace.cls_of h]
      exact pullColour_mk f _ h
  rw [Finset.sum_congr rfl fun σ _ => h₁ σ, Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2.1, fun j => (congrArg g (p.2.2 j)).trans (p.1.2 j)⟩)
    (fun τ _ => ⟨⟨f ∘ τ.1, τ.2⟩, ⟨τ.1, fun _ => rfl⟩⟩) (fun _ _ => mem_univ _)
    (fun _ _ => mem_sigma.2 ⟨mem_univ _, mem_univ _⟩) (fun p _ => ?_) (fun _ _ => rfl)
    fun _ _ => rfl
  obtain ⟨⟨σ, hσ⟩, τ, hτ⟩ := p
  change Fin D.numLegs → C at τ
  have : f ∘ τ = σ := funext hτ
  subst this
  rfl

end OpenJacobiSpace

variable [Algebra ℚ R]

section DividedPower

variable {A : Type*} [Ring A] [Algebra R A] {B : Type*} [Ring B] [Algebra R B]

variable (R) in
/-- The divided power `v ^ n / n!`. -/
def dividedPow (n : ℕ) (v : A) : A :=
  algebraMap ℚ R (1 / (n.factorial : ℚ)) • v ^ n

/-- Maps of algebras keep divided powers. -/
theorem map_dividedPow (φ : A →ₐ[R] B) (n : ℕ) (v : A) :
    φ (dividedPow R n v) = dividedPow R n (φ v) := by
  simp [dividedPow]

/-- The divided power of order zero is one. -/
theorem dividedPow_zero (v : A) : dividedPow R 0 v = 1 := by
  simp [dividedPow]

/-- The binomial theorem for divided powers in a commutative algebra. -/
theorem dividedPow_add {A : Type*} [CommRing A] [Algebra R A] (n : ℕ) (u v : A) :
    dividedPow R n (u + v) =
      ∑ q ∈ antidiagonal n, dividedPow R q.1 u * dividedPow R q.2 v := by
  rw [dividedPow, (Commute.all u v).add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [mem_antidiagonal] at hq
  subst hq
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, dividedPow, dividedPow, smul_mul_smul_comm,
    ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
  congr 2
  rw [← Nat.add_choose_mul_factorial_mul_factorial q.1 q.2, Nat.cast_mul, Nat.cast_mul,
    show (((q.1 + q.2).choose q.2 : ℕ) : ℚ) = (q.1 + q.2).choose q.1 by
      rw [Nat.choose_symm_add]]
  have := Nat.factorial_ne_zero q.1
  have := Nat.factorial_ne_zero q.2
  have := (Nat.choose_pos (Nat.le_add_right q.1 q.2)).ne'
  field_simp

end DividedPower

open OpenJacobiSpace

/-- The wheels element starts with the unit. -/
theorem component_zero_wheelsElement :
    (GradedCompletion.component 0 (wheelsElement R) : OpenJacobiSpace R Unit) = 1 := by
  rw [wheelsElement, GradedCompletion.exp, GradedCompletion.component_evalSeries,
    Finset.sum_range_one]
  simp [GradedCompletion.component_one]

variable [DecidableEq C]

omit [Algebra ℚ R] in
/-- Killing a colour is scaling its legs by zero. -/
theorem killColour_eq_legScaleHom (y : C) (v : OpenJacobiSpace R C) :
    (killColour y v) = legScaleHom (Function.update 1 y 0) v := rfl

omit [Algebra ℚ R] in
/-- Killing a third colour fixes a strut. -/
theorem killColour_strutClass_of_ne {x y z : C} (hx : x ≠ z) (hy : y ≠ z) :
    (killColour z (strutClass R x y)) = strutClass R x y := by
  rw [killColour_eq_legScaleHom, legScaleHom_strutClass, Function.update_of_ne hx,
    Function.update_of_ne hy]
  simp

/-- A divided power of an element fixed by killing a colour is fixed by it. -/
theorem killColour_dividedPow {z : C} (n : ℕ) {v : OpenJacobiSpace R C} (hv : (killColour z v)
    = v) :
    (killColour z (dividedPow R n v)) = dividedPow R n v := by
  rw [killColour_eq_legScaleHom, map_dividedPow, ← killColour_eq_legScaleHom, hv]

/-- A factor without the evaluated colour comes out of the evaluation. -/
theorem evalColour_mul_of_killColour {y : C} {a : OpenJacobiSpace R C} (ha : (killColour y a) = a)
    (b : OpenJacobiSpace R C) : (evalColour y (a * b)) = a * evalColour y b := by
  conv_lhs => rw [← ha]
  conv_rhs => rw [← ha]
  exact evalColour_killColour_mul a b

omit [DecidableEq C] [Algebra ℚ R] in
/-- Scaling all legs by one changes nothing. -/
theorem legScale_ones (v : OpenJacobiSpace R C) : legScale (fun _ => (1 : R)) v = v := by
  refine LinearMap.congr_fun (f := legScale fun _ : C => (1 : R)) (g := LinearMap.id)
    (JacobiModule.linearMap_ext fun D hD => ?_) v
  simp [legScale_mk, legWeight]

/-- An evaluation in the colour `y` is fixed by killing `y`. -/
theorem killColour_evalColour {y : C} (v : OpenJacobiSpace R C) :
    killColour y (evalColour y v) = evalColour y v :=
  killColour_killColour _

section Identity

/-- The strut between two of three colours. -/
private abbrev strut (R : Type*) [CommRing R] (i j : Fin 3) : OpenJacobiSpace R (Fin 3) :=
  strutClass R i j

variable [Invertible (2 : R)]
  (hmod : ∀ (b : OpenJacobiSpace R Unit) (u : OpenJacobiSpace R (Fin 2)),
    ∃ v, mixedSymmetrization R (finSuccEquiv 1)
      ((linkRelations R).mkQ
        (wheelingMap R 0 (OpenJacobiSpace.mapColour R (fun _ => (0 : Fin 2)) b * u))) =
      connectedSumAction R (chi R (wheelingMap R () b)) v)

include hmod in
/-- An element killed by killing its colour, moved to the colour `c` beside one free of `d`,
evaluates in `c` to zero. -/
theorem evalColour_mul_eq_zero {c d e : Fin 3} (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    {b : OpenJacobiSpace R Unit} (hb : (killColour () b) = 0) {u : OpenJacobiSpace R (Fin 3)}
    (hu : (killColour d u) = u) :
    (evalColour c (mapColourHom R (fun _ => c) b * u)) = 0 := by
  have hd : ∀ x : Fin 3, x ≠ d → ∃ i, ![c, e] i = x :=
    (by decide : ∀ c d e : Fin 3, c ≠ d → c ≠ e → d ≠ e → ∀ x, x ≠ d → ∃ i, ![c, e] i = x)
      c d e hcd hce hde
  have hj : Function.Injective ![c, e] := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h hce
    · exact absurd h.symm hce
    · rfl
  have hu' : (mapColour R ![c, e] (pullColour R ![c, e] u) : OpenJacobiSpace R (Fin 3)) = u :=
    ((congrArg (fun v => mapColour R ![c, e] (pullColour R ![c, e] v)) hu).symm.trans
      (mapColour_pullColour_killColour hj hd u)).trans hu
  exact (congrArg (fun v : OpenJacobiSpace R (Fin 3) =>
      (evalColour c (mapColourHom R (fun _ => c) b * v))) hu').symm.trans
    (evalColour_mapColour_mul_eq_zero hmod (j := ![c, e]) hj hcd (Ne.symm hde) hd hb
      (pullColour R ![c, e] u))

variable (R) in
/-- The colour `0` of three, read as the one colour of `B`. -/
abbrev zeroColourHom : OpenJacobiSpace R (Fin 3) →ₐ[R]
    OpenJacobiSpace R Unit :=
  pullColourHom R (fun _ : Unit => (0 : Fin 3))

omit [Algebra ℚ R] [Invertible (2 : R)] in
/-- An element moved to the colour `0` and read back is itself. -/
theorem pullColourHom_mapColourHom_zero (v : OpenJacobiSpace R Unit) :
    zeroColourHom R (mapColourHom R (fun _ : Unit => (0 : Fin 3)) v) = v :=
  pullColour_mapColour (fun _ _ _ => rfl) v

omit [Algebra ℚ R] [Invertible (2 : R)] in
/-- Killing another colour does not change what is read in the colour `0`. -/
theorem pullColourHom_killColour {z : Fin 3} (hz : z ≠ 0) (v : OpenJacobiSpace R (Fin 3)) :
    zeroColourHom R (killColour z v) = zeroColourHom R v := by
  refine (legScale_pullColour (fun _ : Unit => (0 : Fin 3)) (Function.update 1 z 0) v).symm.trans ?_
  rw [show (Function.update (1 : Fin 3 → R) z 0 ∘ fun _ : Unit => (0 : Fin 3)) = fun _ => 1 from
    funext fun _ => Function.update_of_ne hz.symm _ _]
  exact legScale_ones _

omit [Invertible (2 : R)] in
/-- The wheels element in the colour `0`, by degrees, is the evaluation of the divided powers of
the strut from `0` to `2`. -/
theorem mapColour_component_wheelsElement (m : ℕ) :
    mapColourHom R (fun _ : Unit => (0 : Fin 3)) (GradedCompletion.component m (wheelsElement R)) =
      (evalColour 2 (dividedPow R m (strut R 0 2))) :=
  (evalColour_strutTerm (by decide) m).symm

omit [Invertible (2 : R)] in
/-- The wheeling map of a part without the colours `1` and `2` is an evaluation. -/
theorem wheelingMap_pullColourHom_evalColour (U : OpenJacobiSpace R (Fin 3)) :
    (wheelingMap R () (zeroColourHom R (evalColour 2 U)) : OpenJacobiSpace R Unit) =
      zeroColourHom R (evalColour 1 (evalColour 2
          (pullColourHom R (Function.update id 1 0) U))) := by
  have h1 : (evalColour 2 (pullColourHom R (Function.update id 1 0) U)) =
      pullColour R (Function.update id 1 0) (evalColour 2 U) := by
    show evalColour (2 : Fin 3) (pullColour R (Function.update id 1 0) U) = _
    rw [evalColour_apply, evalColour_apply, wheelingMap_pullColour,
      show Function.update (id : Fin 3 → Fin 3) 1 0 2 = 2 from rfl, killColour,
      ← legScale_pullColour]
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h1]
  refine Eq.trans ?_ (congrArg (zeroColourHom R)
      (evalColour_pullColour (0 : Fin 3) (by decide) _).symm)
  rw [pullColourHom_killColour (by decide)]
  exact wheelingMap_pullColour (fun _ : Unit => (0 : Fin 3)) _

include hmod in
/-- The wheeling map fixes the wheels element. -/
theorem wheelingMap_component_wheelsElement (n : ℕ) :
    (wheelingMap R () (GradedCompletion.component n (wheelsElement R))) =
      GradedCompletion.component n (wheelsElement R) := by
  conv_lhs => rw [← pullColourHom_mapColourHom_zero
      (GradedCompletion.component n (wheelsElement R)),
    mapColour_component_wheelsElement, wheelingMap_pullColourHom_evalColour]
  have hP : pullColourHom R (Function.update id 1 0) (strut R 0 2) = strut R 0 2 + strut R 1 2 := by
    rw [pullColourHom_strutClass]
    have e0 : (univ : Finset (Fin 3)).filter (fun a => Function.update id 1 0 a = 0) = {0, 1} := by
      decide
    have e2 : (univ : Finset (Fin 3)).filter (fun a => Function.update id 1 0 a = 2) = {2} := by
      decide
    simp [e0, e2]
  rw [map_dividedPow, hP, evalColour_comm (by decide), dividedPow_add,
    show strut R 1 2 = strut R 2 1 from strutClass_comm _ _]
  let E1 : OpenJacobiSpace R (Fin 3) →ₗ[R] OpenJacobiSpace R (Fin 3) := evalColour 1
  let E2 : OpenJacobiSpace R (Fin 3) →ₗ[R] OpenJacobiSpace R (Fin 3) := evalColour 2
  show zeroColourHom R (E2 (E1 _)) = _
  have hterm : ∀ q : ℕ × ℕ, E1 (dividedPow R q.1 (strut R 0 2) * dividedPow R q.2 (strut R 2 1)) =
      mapColourHom R (fun _ => (2 : Fin 3)) (GradedCompletion.component q.2 (wheelsElement R)) *
        dividedPow R q.1 (strut R 0 2) := fun q => by
    rw [mul_comm (mapColourHom R _ _)]
    exact (evalColour_mul_of_killColour
      (killColour_dividedPow _ (killColour_strutClass_of_ne (by decide) (by decide))) _).trans
      (congrArg _ (evalColour_strutTerm (x := (2 : Fin 3)) (by decide) q.2))
  rw [map_sum, Finset.sum_congr rfl fun q _ => hterm q, map_sum, map_sum,
    Finset.sum_eq_single (n, 0)]
  · rw [component_zero_wheelsElement, map_one, one_mul]
    exact (congrArg (zeroColourHom R) (mapColour_component_wheelsElement n).symm).trans
      (pullColourHom_mapColourHom_zero _)
  · rintro ⟨i, j⟩ hq hne
    have hj : j ≠ 0 := by
      rintro rfl
      simp only [mem_antidiagonal, add_zero] at hq
      exact hne (by rw [hq])
    refine (congrArg (zeroColourHom R)
        (evalColour_mul_eq_zero hmod (c := 2) (d := 1) (e := 0) (by decide)
      (by decide) (by decide) (killColour_eq_zero_of_mem_degreePart hj
        (GradedCompletion.component_mem j _))
      (killColour_dividedPow _ (killColour_strutClass_of_ne (by decide) (by decide))))).trans
      (map_zero _)
  · simp

include hmod in
/-- Doubling the legs carries the wheeling map of `Ω` times the exponential of a quarter strut to
that of `Ω` times the exponential of a strut. -/
theorem legScale_two_wheelingMap_strutProduct (n : ℕ) :
    (legScale (fun _ : Unit => (2 : R))
      (wheelingMap R () (∑ q ∈ antidiagonal n,
        (GradedCompletion.component q.1 (wheelsElement R) : OpenJacobiSpace R Unit) *
          dividedPow R q.2 (algebraMap ℚ R (1 / 4) • strutClass R () ())))
              : OpenJacobiSpace R Unit) =
      wheelingMap R () (∑ q ∈ antidiagonal n,
        (GradedCompletion.component q.1 (wheelsElement R) : OpenJacobiSpace R Unit) *
          dividedPow R q.2 (strutClass R () ())) := by
  let E1 : OpenJacobiSpace R (Fin 3) →ₗ[R] OpenJacobiSpace R (Fin 3) := evalColour 1
  let E2 : OpenJacobiSpace R (Fin 3) →ₗ[R] OpenJacobiSpace R (Fin 3) := evalColour 2
  -- the value of the wheeling map, with the struts inside the colour `1` removed
  have hW : ∀ a : R, (wheelingMap R () (∑ q ∈ antidiagonal n,
      (GradedCompletion.component q.1 (wheelsElement R) : OpenJacobiSpace R Unit) *
        dividedPow R q.2 (a • strutClass R () ())) : OpenJacobiSpace R Unit) =
      zeroColourHom R (E1
          (E2 (dividedPow R n (strut R 0 2 + strut R 1 2 + a • strut R 0 0 + (2 * a) • strut R 0
              1)))) := by
    intro a
    have hin : (∑ q ∈ antidiagonal n,
        (GradedCompletion.component q.1 (wheelsElement R) : OpenJacobiSpace R Unit) *
          dividedPow R q.2 (a • strutClass R () ())) =
        zeroColourHom R (E2 (dividedPow R n (strut R 0 2 + a • strut R 0 0))) := by
      rw [dividedPow_add, map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm (dividedPow R q.1 (strut R 0 2))]
      refine Eq.trans ?_ (congrArg (zeroColourHom R) (evalColour_mul_of_killColour
        (killColour_dividedPow _ (by
          rw [killColour_eq_legScaleHom, map_smul, ← killColour_eq_legScaleHom,
            killColour_strutClass_of_ne (by decide) (by decide)])) _).symm)
      rw [← mapColour_component_wheelsElement, map_mul, pullColourHom_mapColourHom_zero, mul_comm,
        ← pullColourHom_mapColourHom_zero (dividedPow R q.2 (a • strutClass R () ())),
        map_dividedPow, map_smul, mapColourHom_strutClass]
    rw [hin]
    refine (wheelingMap_pullColourHom_evalColour _).trans ?_
    have hP : pullColourHom R (Function.update id 1 0) (strut R 0 2 + a • strut R 0 0) =
        strut R 0 2 + strut R 1 2 + a • strut R 0 0 + (2 * a) • strut R 0 1 + a • strut R 1 1 := by
      rw [map_add, map_smul, pullColourHom_strutClass, pullColourHom_strutClass]
      have e0 : (univ : Finset (Fin 3)).filter (fun a => Function.update id 1 0 a = 0) =
          {0, 1} := by decide
      have e2 : (univ : Finset (Fin 3)).filter (fun a => Function.update id 1 0 a = 2) = {2} := by
        decide
      simp [e0, e2, strutClass_comm (1 : Fin 3) 0]
      module
    rw [map_dividedPow, hP, dividedPow_add]
    show zeroColourHom R (E1 (E2 _)) = _
    rw [map_sum, map_sum, map_sum, Finset.sum_eq_single (n, 0)]
    · rw [dividedPow_zero, mul_one]
    · rintro ⟨i, j⟩ hq hne
      have hj : j ≠ 0 := by
        rintro rfl
        simp only [mem_antidiagonal, add_zero] at hq
        exact hne (by rw [hq])
      rw [show dividedPow R j (a • strut R 1 1) = mapColourHom R (fun _ => (1 : Fin 3))
          (dividedPow R j (a • strutClass R () ())) by
        rw [map_dividedPow, map_smul, mapColourHom_strutClass], mul_comm]
      refine (congrArg (fun v => zeroColourHom R (E1 v))
          (evalColour_mul_of_killColour ?_ _)).trans ?_
      · rw [map_dividedPow, map_smul, mapColourHom_strutClass]
        exact killColour_dividedPow _ (by
          rw [killColour_eq_legScaleHom, map_smul, ← killColour_eq_legScaleHom,
            killColour_strutClass_of_ne (by decide) (by decide)])
      refine (congrArg (zeroColourHom R)
          (evalColour_mul_eq_zero hmod (c := 1) (d := 2) (e := 0) (by decide)
        (by decide) (by decide) ?_ (killColour_evalColour _))).trans (map_zero _)
      rw [killColour_eq_legScaleHom, map_dividedPow, map_smul, ← killColour_eq_legScaleHom,
        killColour_strutClass]
      simp [dividedPow, zero_pow hj]
    · simp
  have hscale : ∀ v
      : OpenJacobiSpace R (Fin 3), (legScale (fun _ : Unit => (2 : R)) (zeroColourHom R v)
          : OpenJacobiSpace R Unit) =
      zeroColourHom R (legScaleHom (Function.update 1 0 2) v) := fun v => by
    refine Eq.trans ?_ (legScale_pullColour (fun _ : Unit => (0 : Fin 3))
      (Function.update 1 0 2) v)
    exact congrArg (fun c => legScale c (pullColour R (fun _ : Unit => (0 : Fin 3)) v))
      (funext fun _ => rfl)
  have hswap : ∀ v
      : OpenJacobiSpace R (Fin 3), zeroColourHom R (pullColourHom R (Equiv.swap (1 : Fin 3) 2) v)
          = zeroColourHom R v := fun v =>
    (pullColour_pullColour _ _ v).trans (congrArg (fun f => pullColour R f v)
      (funext fun _ => (by decide : Equiv.swap (1 : Fin 3) 2 0 = 0)))
  have hswapE : ∀ (y : Fin 3) (v : OpenJacobiSpace R (Fin 3)),
      pullColourHom R (Equiv.swap (1 : Fin 3) 2) (evalColour y v) =
        (evalColour (Equiv.swap (1 : Fin 3) 2 y) (pullColourHom R (Equiv.swap (1 : Fin 3) 2) v) :
          OpenJacobiSpace R (Fin 3)) := fun y v => by
    show pullColour R (Equiv.swap (1 : Fin 3) 2) (evalColour y v) =
      evalColour _ (pullColour R (Equiv.swap (1 : Fin 3) 2) v)
    rw [evalColour_apply, evalColour_apply, wheelingMap_pullColour, Equiv.swap_apply_self,
      killColour, killColour, ← legScale_pullColour]
    congr 2
    funext i
    simp [Function.update_apply, Equiv.swap_apply_eq_iff]
  have hM : ∀ (y : Fin 3) (_ : y ≠ 0) (v : OpenJacobiSpace R (Fin 3)),
      legScaleHom (Function.update 1 0 (2 : R)) (evalColour y v) =
        (evalColour y (legScaleHom (Function.update 1 0 (2 : R)) v : OpenJacobiSpace R (Fin 3))
            : OpenJacobiSpace R (Fin 3)) :=
    fun y hy v => legScale_evalColour (Function.update_of_ne hy _ _) v
  rw [hW, hscale, hM 1 (by decide), hM 2 (by decide), ← hswap, hswapE, hswapE]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, map_dividedPow]
  rw [evalColour_comm (by decide)]
  have h1 := hW 1
  rw [one_smul] at h1
  rw [h1]
  congr 4
  simp only [map_add, map_smul, legScaleHom_strutClass, pullColourHom_strutClass]
  have es : ∀ y : Fin 3, (univ : Finset (Fin 3)).filter (fun a => Equiv.swap (1 : Fin 3) 2 a = y) =
      {Equiv.swap (1 : Fin 3) 2 y} := by decide
  simp [es, Equiv.swap_apply_of_ne_of_ne, strutClass_comm (2 : Fin 3) 1, smul_smul]
  have h4 : algebraMap ℚ R 4⁻¹ * (2 * 2) = 1 := by
    rw [show (2 : R) = algebraMap ℚ R 2 from (map_ofNat _ 2).symm, ← map_mul, ← map_mul]
    norm_num
  rw [mul_comm 2 (algebraMap ℚ R 4⁻¹), mul_assoc, h4]
  module

end Identity

end Canon.FiniteType
