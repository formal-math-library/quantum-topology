import Canon.Lemmas.StatementNotions.Supercohomology.Involutions
import Canon.Lemmas.StatementNotions.Supercohomology.OddTensors

/-!
# Central objects that pass 1-morphisms up to a fermion

Let `Y` be a linear Gray category over a braided category with a fermion, with an endomorphism
`κ i` of order two of each object, which commutes with all morphisms between the objects.  A
*passage* of these endomorphisms consists of degrees and of 2-morphisms `f ⊗ κ ⟶ κ ⊗ f` for all
1-morphisms `f`, which are odd exactly if the ends of `f` have different degrees.

## Main definitions

* `StatementNotions.KappaPassage`: the passages.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open UniversalMonoid (word)

variable {ι : Type}

theorem add_cancel_middle (a b c : ZMod 2) : b + c + (a + b) = a + c := by
  rw [add_comm, add_assoc, ← add_assoc b, CharTwo.add_self_eq_zero, zero_add]

/-- The number `w` if both bits are one, and `1` otherwise. -/
def bitPhase (w : ℂ) (b c : ZMod 2) : ℂ := if b * c = 0 then 1 else w

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E]

/-- The line at an object depends on the object and the bit alone. -/
theorem word_lineAt_congr {Y : CentralCat.{0, u} ℂ ι E} (F : FermionLines E) {i j : ι}
    {x y : Y.toGrayCat.hom i j} (h : x = y) {r s : ZMod 2} (h' : r = s) :
    word (lineAt Y F x r) = word (lineAt Y F y s) := by
  subst h h'; rfl

/-- A passage of endomorphisms `κ i` of order two past all 1-morphisms of a linear Gray category,
up to a fermion. -/
structure KappaPassage (Y : CentralCat.{0, u} ℂ ι E) (F : FermionLines E) (w : ℂ) extends
    Involutions Y.toGrayCat where
  /-- The fermion passes them with a sign. -/
  half_kappa (i : ι) (s : ZMod 2) :
    half Y (F.line s) (kappa i) = cell (sign s • 𝟙 (lineAt Y F (kappa i) s))
  /-- The degrees of the objects. -/
  degree {i j : ι} (x : Y.toGrayCat.hom i j) : ZMod 2
  degree_kappa (i : ι) : degree (kappa i) = 1
  degree_tensor {i j l : ι} (x : Y.toGrayCat.hom i j) (y : Y.toGrayCat.hom j l) :
    degree (Y.toGrayCat.tensor x y) = degree x + degree y
  /-- The passage past a 1-morphism. -/
  pass {i j : ι} {x y : Y.toGrayCat.hom i j} (f : x ⟶ y) : toInvolutions.after f ⟶
    toInvolutions.before f ≫ lineAt Y F (Y.toGrayCat.tensor (kappa i) y) (degree x + degree y)
  /-- It is natural. -/
  pass_natural {i j : ι} {x y : Y.toGrayCat.hom i j} {f g : x ⟶ y} (θ : f ⟶ g) :
    tensorRight Y.toGrayCat (kappa j) (cell θ) * cell (pass g) =
      cell (pass f) * right (lineAt Y F (Y.toGrayCat.tensor (kappa i) y) (degree x + degree y))
        (tensorLeft Y.toGrayCat (kappa i) (cell θ))
  /-- The passage past a composite. -/
  pass_comp {i j : ι} {x y z : Y.toGrayCat.hom i j} (f : x ⟶ y) (g : y ⟶ z) :
    cell (pass (f ≫ g)) = right (toInvolutions.after g) (cell (pass f)) *
      left (toInvolutions.before f)
        (cell (linePass Y F (toInvolutions.after g) (degree x + degree y)).hom *
          (right (lineAt Y F (Y.toGrayCat.tensor (kappa i) z) (degree x + degree y))
              (cell (pass g)) *
            left (toInvolutions.before g)
              (cell (bitPhase w (degree x + degree y) (degree y + degree z) •
                lineMul Y F (Y.toGrayCat.tensor (kappa i) z)
                  (add_cancel_middle (degree x) (degree y) (degree z))))))
  /-- The passage past an endomorphism given by an object of the braided category. -/
  pass_central (i : ι) (e : E) : cell (pass ((Y.central.fn i).obj e)) =
    half Y e (kappa i) * left ((Y.toGrayCat.actLeft (kappa i)).obj ((Y.central.fn i).obj e))
      (cell (lineOne Y F (kappa i)))
  /-- The passage past a 1-morphism tensored with an object on its left. -/
  pass_left {i j l : ι} (a : Y.toGrayCat.hom i j) {x y : Y.toGrayCat.hom j l} (f : x ⟶ y) :
    cell (pass (((Y.toGrayCat.left a).map x y).obj f)) = tensorLeft Y.toGrayCat a (cell (pass f))
  /-- The passage past a 1-morphism tensored with an object on its right. -/
  pass_right {i j l : ι} {x y : Y.toGrayCat.hom i j} (f : x ⟶ y) (a : Y.toGrayCat.hom j l) :
    cell (pass (((Y.toGrayCat.right a).map x y).obj f)) =
      tensorRight Y.toGrayCat a (cell (pass f)) *
        left (((Y.toGrayCat.right a).map _ _).obj (toInvolutions.before f))
          (cell (sign ((degree x + degree y) * degree a) • (lineBraiding Y F
            (Y.toGrayCat.tensor (kappa i) y) a (degree x + degree y)).hom))
  /-- Passing twice changes nothing. -/
  pass_twice {i j : ι} {x y : Y.toGrayCat.hom i j} (f : x ⟶ y) :
    tensorRight Y.toGrayCat (kappa j) (cell (pass f)) *
        left (((Y.toGrayCat.right (kappa j)).map _ _).obj (toInvolutions.before f))
          (cell (lineBraiding Y F (Y.toGrayCat.tensor (kappa i) y) (kappa j)
            (degree x + degree y)).hom) *
        (right (lineAt Y F y (degree x + degree y))
          (tensorLeft Y.toGrayCat (kappa i) (cell (pass f))) *
            left f (cell (lineMul Y F y (CharTwo.add_self_eq_zero (degree x + degree y))))) =
      left f (cell (lineOne Y F y))

namespace KappaPassage

variable {Y : CentralCat.{0, u} ℂ ι E} {F : FermionLines E} {w : ℂ} (P : KappaPassage Y F w)
  {i j l : ι}

theorem degree_tensor_add (a : Y.toGrayCat.hom i j) (x y : Y.toGrayCat.hom j l) :
    P.degree (Y.toGrayCat.tensor a x) + P.degree (Y.toGrayCat.tensor a y) =
      P.degree x + P.degree y := by
  rw [P.degree_tensor, P.degree_tensor, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]

theorem degree_add_tensor (x y : Y.toGrayCat.hom i j) (a : Y.toGrayCat.hom j l) :
    P.degree (Y.toGrayCat.tensor x a) + P.degree (Y.toGrayCat.tensor y a) =
      P.degree x + P.degree y := by
  rw [P.degree_tensor, P.degree_tensor, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

theorem degree_unit (i : ι) : P.degree (Y.toGrayCat.unit i) = 0 := by
  have h := P.degree_tensor (Y.toGrayCat.unit i) (Y.toGrayCat.unit i)
  rw [Y.toGrayCat.unit_tensor] at h
  simpa using h

/-- The passage past a renamed endomorphism. -/
theorem cell_pass_castEnd {a b : Y.toGrayCat.hom i j} (h : a = b) (p : a ⟶ a) :
    cell (P.pass ((LinearTwoCat.castEnd h).obj p)) = cell (P.pass p) := by
  subst h; rfl

theorem bitPhase_zero_left (w : ℂ) (c : ZMod 2) : bitPhase w 0 c = 1 :=
  if_pos (zero_mul c)

theorem left_map_castEnd {B C : LinearTwoCat.{0, u} ℂ} {G : B → C} (Φ : LinearTwoFun B C G)
    {a b : B} (h : a = b) (p : a ⟶ a) : left ((Φ.map b b).obj ((LinearTwoCat.castEnd h).obj p)) =
      left ((Φ.map a a).obj p) := by
  subst h; rfl

/-- The passage past the action of an object of the braided category. -/
theorem cell_pass_act (x : Y.toGrayCat.hom i j) (e : E) : cell (P.pass (act Y x e)) =
    tensorRight Y.toGrayCat x (half Y e (P.kappa i)) *
      left (P.before (act Y x e)) (cell (lineOne Y F (Y.toGrayCat.tensor (P.kappa i) x))) := by
  have h0 : P.degree (Y.toGrayCat.unit i) + P.degree (Y.toGrayCat.unit i) = 0 :=
    CharTwo.add_self_eq_zero _
  have h : P.before (act Y x e) = ((Y.toGrayCat.right x).map _ _).obj
      ((Y.toGrayCat.actLeft (P.kappa i)).obj ((Y.central.fn i).obj e)) :=
    (Y.toGrayCat.act_middle (P.kappa i) x _).symm
  have h' : tensorLeft Y.toGrayCat (Y.toGrayCat.tensor (P.kappa i) (Y.toGrayCat.unit i))
      (half Y (F.line 0) x) = cell (lineBraiding Y F (P.kappa i) x 0).hom := by
    rw [Y.toGrayCat.tensor_unit, cell_lineBraiding]
  refine (P.cell_pass_castEnd _ _).trans ((P.pass_right _ x).trans ?_)
  rw [P.pass_central, h0, h, zero_mul, EmergentFermions.sign_zero, one_smul, cell_lineBraiding, h',
    map_mul, mapFun_left, ← mapFun_cell, mul_assoc, ← lineOne_lineBraiding, map_mul]
  exact congrArg (_ * ·) (congrArg (_ * ·) (DFunLike.congr_fun
    (left_map_castEnd (Y.toGrayCat.right x) _ _).symm _))

/-- The passage past a composite with the action of an object of the braided category. -/
theorem cell_pass_act_comp {x y : Y.toGrayCat.hom i j} (e : E) (f : x ⟶ y) :
    cell (P.pass (act Y x e ≫ f)) =
      right (P.after f) (tensorRight Y.toGrayCat x (half Y e (P.kappa i))) *
        left (P.before (act Y x e)) (cell (P.pass f)) := by
  have h0 : P.degree x + P.degree x = 0 := CharTwo.add_self_eq_zero _
  rw [P.pass_comp, P.cell_pass_act, map_mul, ← left_right_apply, mul_assoc, ← map_mul,
    ← mul_assoc (right _ _)]
  refine congrArg (_ * left _ ·) ?_
  have h (s : ZMod 2) (hs : s = 0) (h' : P.degree x + P.degree y + s = P.degree x + P.degree y) :
      right (P.after f) (cell (lineOne Y F (Y.toGrayCat.tensor (P.kappa i) x))) *
        cell (linePass Y F (P.after f) s).hom *
        (right (lineAt Y F (Y.toGrayCat.tensor (P.kappa i) y) s) (cell (P.pass f)) *
          left (P.before f) (cell (bitPhase w s (P.degree x + P.degree y) •
            lineMul Y F (Y.toGrayCat.tensor (P.kappa i) y) h'))) = cell (P.pass f) := by
    subst hs
    rw [linePass_lineOne, bitPhase_zero_left, one_smul]
    exact lineOne_comp h' (P.pass f)
  exact h _ h0 _

end KappaPassage

end StatementNotions
