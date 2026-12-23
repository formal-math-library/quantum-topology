import Canon.Other.Proofs.Algebra.MoritaBicategory.Elements
import Canon.Other.Proofs.Category.AdjointEquivalence
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Algebra.Opposite

/-!
# Morita contexts

A Morita context is an adjoint equivalence `e` in `Alg2 k`. It amounts to two bimodules with the
pairings `Alg2.counitPairing e` and `Alg2.unitPairing e`, subject to the laws of associativity;
`Alg2.mkContext` builds a context from this description. The opposite algebra is an object of the
same bicategory.
-/

open CategoryTheory Bicategory MulOpposite

universe u

namespace Canon.Alg2

variable {k : Type u} [CommRing k] {A B : Alg2 k}

/-- The opposite algebra, as an object of the Morita bicategory. -/
def opp (A : Alg2 k) : Alg2 k := ⟨Aᵐᵒᵖ⟩

/-- The identity of an algebra, as an antimultiplicative linear bijection to its opposite. -/
noncomputable def opLin (A : Alg2 k) : A ≃ₗ[k] opp A := opLinearEquiv k

/-- `opLin` reverses products. -/
lemma opLin_mul (a a' : A) : opLin A (a * a') = opLin A a' * opLin A a := rfl

/-- The inverse of `opLin` reverses products. -/
lemma opLin_symm_mul (a a' : opp A) :
    (opLin A).symm (a * a') = (opLin A).symm a' * (opLin A).symm a := rfl

/-- An isomorphism of bimodules undoes its inverse on elements. -/
lemma app_hom_app_inv {M N : A ⟶ B} (η : M ≅ N) (x : space N) : app η.hom (app η.inv x) = x :=
  LinearMap.congr_fun (congrArg app η.inv_hom_id) x

/-- The inverse of an isomorphism of bimodules undoes it on elements. -/
lemma app_inv_app_hom {M N : A ⟶ B} (η : M ≅ N) (x : space M) : app η.inv (app η.hom x) = x :=
  LinearMap.congr_fun (congrArg app η.hom_inv_id) x

section Pairing

variable (e : A ≌ B)

/-- The pairing of the two bimodules of a Morita context into the target algebra, given by the
counit. -/
noncomputable def counitPairing : space e.hom →ₗ[k] space e.inv →ₗ[k] B :=
  (cmk e.inv e.hom).compr₂ (app e.counit.hom)

/-- The pairing of the two bimodules of a Morita context into the source algebra, given by the
inverse of the unit. -/
noncomputable def unitPairing : space e.inv →ₗ[k] space e.hom →ₗ[k] A :=
  (cmk e.hom e.inv).compr₂ (app e.unit.inv)

/-- The counit pairing is linear in the left action. -/
lemma counitPairing_lact (b : B) (m : space e.hom) (n : space e.inv) :
    counitPairing e (lact e.hom b m) n = b * counitPairing e m n :=
  (congrArg (app e.counit.hom) (lact_cmk e.inv e.hom b m n).symm).trans
    ((app_lact e.counit.hom b _).trans (lact_id b _))

/-- The counit pairing is linear in the right action. -/
lemma counitPairing_ract (m : space e.hom) (n : space e.inv) (b : B) :
    counitPairing e m (ract e.inv n b) = counitPairing e m n * b :=
  (congrArg (app e.counit.hom) (ract_cmk e.inv e.hom m n b).symm).trans
    ((app_ract e.counit.hom _ b).trans (ract_id _ b))

/-- The counit pairing is balanced over the source algebra. -/
lemma counitPairing_balance (m : space e.hom) (a : A) (n : space e.inv) :
    counitPairing e (ract e.hom m a) n = counitPairing e m (lact e.inv a n) :=
  congrArg (app e.counit.hom) (cmk_ract e.inv e.hom m a n)

/-- The unit pairing is linear in the left action. -/
lemma unitPairing_lact (a : A) (n : space e.inv) (m : space e.hom) :
    unitPairing e (lact e.inv a n) m = a * unitPairing e n m :=
  (congrArg (app e.unit.inv) (lact_cmk e.hom e.inv a n m).symm).trans
    ((app_lact e.unit.inv a _).trans (lact_id a _))

/-- The unit pairing is linear in the right action. -/
lemma unitPairing_ract (n : space e.inv) (m : space e.hom) (a : A) :
    unitPairing e n (ract e.hom m a) = unitPairing e n m * a :=
  (congrArg (app e.unit.inv) (ract_cmk e.hom e.inv n m a).symm).trans
    ((app_ract e.unit.inv _ a).trans (ract_id _ a))

/-- The unit pairing is balanced over the target algebra. -/
lemma unitPairing_balance (n : space e.inv) (b : B) (m : space e.hom) :
    unitPairing e (ract e.inv n b) m = unitPairing e n (lact e.hom b m) :=
  congrArg (app e.unit.inv) (cmk_ract e.hom e.inv n b m)

/-- The first law of associativity of the pairings, a form of the triangle identity. -/
lemma pairing_assoc (m : space e.hom) (n : space e.inv) (m' : space e.hom) :
    lact e.hom (counitPairing e m n) m' = ract e.hom m (unitPairing e n m') := by
  have hu : app e.unit.hom (unitPairing e n m') = cmk e.hom e.inv n m' :=
    app_hom_app_inv e.unit _
  have h : ∀ z : space (𝟙 A), app (Bicategory.leftUnitor e.hom).hom (cmk (𝟙 A) e.hom m z) =
      app (Bicategory.rightUnitor e.hom).hom (app (e.hom ◁ e.counit.hom)
        (app (α_ e.hom e.inv e.hom).hom (cmk (e.hom ≫ e.inv) e.hom m (app e.unit.hom z)))) :=
    fun z => by
      have h₁ := LinearMap.congr_fun (congrArg app e.left_triangle_hom) (cmk (𝟙 A) e.hom m z)
      simp [leftZigzag, bicategoricalComp] at h₁
      exact ((congrArg (app (Bicategory.rightUnitor e.hom).hom) h₁).trans
        ((app_rightUnitor_hom_cmk e.hom 1 _).trans (lact_one e.hom _))).symm
  refine Eq.trans ?_ ((h (unitPairing e n m')).symm.trans
    (app_leftUnitor_hom_cmk e.hom m (unitPairing e n m')))
  refine Eq.symm ((congrArg (fun z => app (Bicategory.rightUnitor e.hom).hom
    (app (e.hom ◁ e.counit.hom) (app (α_ e.hom e.inv e.hom).hom (cmk (e.hom ≫ e.inv) e.hom m z))))
      hu).trans ?_)
  rw [app_associator_hom_cmk, app_whiskerLeft_cmk]
  exact app_rightUnitor_hom_cmk e.hom (counitPairing e m n) m'

/-- Every element of the target algebra is a sum of values of the counit pairing. -/
lemma counitPairing_induction {motive : B → Prop} (b : B) (zero : motive 0)
    (pairing : ∀ m n, motive (counitPairing e m n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive b := by
  have h : ∀ x : space (e.inv ≫ e.hom), motive (app e.counit.hom x) := fun x => by
    induction x using cmk_induction with
    | zero => exact (map_zero (app e.counit.hom)).symm ▸ zero
    | tmul m n => exact pairing m n
    | add x y hx hy => exact (map_add (app e.counit.hom) x y).symm ▸ add _ _ hx hy
  have hb : app e.counit.hom (app e.counit.inv b) = b := app_hom_app_inv e.counit _
  exact hb ▸ h (app e.counit.inv b)

/-- Every element of the source algebra is a sum of values of the unit pairing. -/
lemma unitPairing_induction {motive : A → Prop} (a : A) (zero : motive 0)
    (pairing : ∀ n m, motive (unitPairing e n m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive a := by
  have h : ∀ x : space (e.hom ≫ e.inv), motive (app e.unit.inv x) := fun x => by
    induction x using cmk_induction with
    | zero => exact (map_zero (app e.unit.inv)).symm ▸ zero
    | tmul n m => exact pairing n m
    | add x y hx hy => exact (map_add (app e.unit.inv) x y).symm ▸ add _ _ hx hy
  have ha : app e.unit.inv (app e.unit.hom a) = a := app_inv_app_hom e.unit _
  exact ha ▸ h (app e.unit.hom a)

/-- The source algebra acts faithfully on the bimodule of the inverse. -/
lemma eq_of_lact_inv {a a' : A} (h : ∀ n, lact e.inv a n = lact e.inv a' n) : a = a' := by
  have key : ∀ x : A, a * x = a' * x := fun x => by
    induction x using unitPairing_induction e with
    | zero => simp
    | pairing n m => rw [← unitPairing_lact, ← unitPairing_lact, h]
    | add x y hx hy => rw [mul_add, mul_add, hx, hy]
  simpa using key 1

/-- The second law of associativity of the pairings. -/
lemma pairing_assoc' (n : space e.inv) (m : space e.hom) (n' : space e.inv) :
    lact e.inv (unitPairing e n m) n' = ract e.inv n (counitPairing e m n') := by
  have hu : app e.unit.hom (unitPairing e n m) = cmk e.hom e.inv n m :=
    app_hom_app_inv e.unit _
  have h : ∀ z : space (𝟙 A), app (Bicategory.rightUnitor e.inv).hom (cmk e.inv (𝟙 A) z n') =
      app (Bicategory.leftUnitor e.inv).hom (app (e.counit.hom ▷ e.inv)
        (app (α_ e.inv e.hom e.inv).inv (cmk e.inv (e.hom ≫ e.inv) (app e.unit.hom z) n'))) :=
    fun z => by
      have h₁ := LinearMap.congr_fun (congrArg app e.right_triangle_hom) (cmk e.inv (𝟙 A) z n')
      simp [rightZigzag, bicategoricalComp] at h₁
      exact ((congrArg (app (Bicategory.leftUnitor e.inv).hom) h₁).trans
        ((app_leftUnitor_hom_cmk e.inv _ 1).trans (ract_one e.inv _))).symm
  refine Eq.trans ((app_rightUnitor_hom_cmk e.inv (unitPairing e n m) n').symm.trans
    (h (unitPairing e n m))) ?_
  refine (congrArg (fun z => app (Bicategory.leftUnitor e.inv).hom (app (e.counit.hom ▷ e.inv)
    (app (α_ e.inv e.hom e.inv).inv (cmk e.inv (e.hom ≫ e.inv) z n')))) hu).trans ?_
  rw [app_associator_inv_cmk, app_whiskerRight_cmk]
  exact app_leftUnitor_hom_cmk e.inv n (counitPairing e m n')

end Pairing

/-- A Morita context from two bimodules and isomorphisms whose pairings satisfy the first law of
associativity. -/
noncomputable def mkContext (hom : A ⟶ B) (inv : B ⟶ A) (unit : 𝟙 A ≅ hom ≫ inv)
    (counit : inv ≫ hom ≅ 𝟙 B)
    (assoc : ∀ m n m', lact hom (app counit.hom (cmk inv hom m n) : B) m' =
      ract hom m (app unit.inv (cmk hom inv n m') : A)) : A ≌ B where
  hom := hom
  inv := inv
  unit := unit
  counit := counit
  left_triangle := Iso.ext <| by
    have key : ∀ (m : space hom) (x : space (hom ≫ inv)),
        app (Bicategory.rightUnitor hom).hom (app (hom ◁ counit.hom)
          (app (α_ hom inv hom).hom (cmk (hom ≫ inv) hom m x))) =
          ract hom m (app unit.inv x : A) := fun m x => by
      induction x using cmk_induction with
      | zero =>
        simp only [map_zero]
        exact (map_zero (ract hom m)).symm
      | tmul n m' =>
        rw [app_associator_hom_cmk, app_whiskerLeft_cmk]
        exact (app_rightUnitor_hom_cmk hom _ m').trans (assoc m n m')
      | add x y hx hy =>
        simp only [map_add, hx, hy]
        exact (map_add (ract hom m) _ _).symm
    refine hom₂_ext fun z => ?_
    induction z using cmk_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
    | tmul m a =>
      have ha : app unit.inv (app unit.hom a) = a := app_inv_app_hom unit _
      have h := key m (app unit.hom a)
      rw [ha] at h
      have h' := congrArg (app (Bicategory.rightUnitor hom).inv) h
      rw [app_inv_app_hom] at h'
      simp only [leftZigzagIso_hom]
      unfold leftZigzag
      simpa [bicategoricalComp] using h'.trans (congrArg _
        (app_leftUnitor_hom_cmk hom m a).symm)

end Canon.Alg2
