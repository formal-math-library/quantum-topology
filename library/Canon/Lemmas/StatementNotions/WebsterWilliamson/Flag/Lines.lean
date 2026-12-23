import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Puncture
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Lines in vector bundles on quotient stacks

A representation of the group of a quotient stack is a vector bundle that is trivial on the space.
The lines in this vector bundle that come with a complement form a quotient stack: a line with a
complement is given by a vector and a linear form with the value one at this vector, up to scalars.
It is an affine bundle over the projective bundle of the lines.

## Main definitions

* `WebsterWilliamson.QuotientStack.VectorBundle S ι`: representations of the group.
* `WebsterWilliamson.LinePair ι A`: a vector and a linear form with the value one.
* `WebsterWilliamson.QuotientStack.VectorBundle.lines`: the stack of the lines with a complement.
* `WebsterWilliamson.QuotientStack.VectorBundle.projection`: its map to the quotient stack.
* `WebsterWilliamson.QuotientStack.VectorBundle.lineCharacter`: the tautological character.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

variable {ι : Type} [Fintype ι]

variable (ι) in
/-- A vector `v` and a linear form `f` with `f v = 1`. -/
@[ext]
structure LinePair (A : Type*) [CommRing A] where
  /-- The vector. -/
  vector : ι → A
  /-- The linear form. -/
  form : ι → A
  form_vector : form ⬝ᵥ vector = 1

namespace LinePair

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The image under a homomorphism of rings. -/
@[simps]
def map (f : A →+* B) (p : LinePair ι A) : LinePair ι B where
  vector := f ∘ p.vector
  form := f ∘ p.form
  form_vector := by rw [← f.map_dotProduct, p.form_vector, f.map_one]

variable [DecidableEq ι]

/-- An invertible matrix and a scalar `u` send the pair `(v, f)` to `(u g v, u⁻¹ f g⁻¹)`. -/
instance : MulAction (GL ι A × Aˣ) (LinePair ι A) where
  smul g p :=
    { vector := g.2 • (g.1.1 *ᵥ p.vector)
      form := g.2⁻¹ • (p.form ᵥ* (g.1⁻¹).1)
      form_vector := by
        rw [smul_dotProduct, dotProduct_smul, inv_smul_smul, dotProduct_mulVec, vecMul_vecMul,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one, p.form_vector] }
  one_smul p := LinePair.ext (by
    change (1 : Aˣ) • ((1 : GL ι A).1 *ᵥ p.vector) = _
    simp) (by
    change (1 : Aˣ)⁻¹ • (p.form ᵥ* ((1 : GL ι A)⁻¹).1) = _
    simp)
  mul_smul g h p := LinePair.ext (by
    change (g.2 * h.2) • ((g.1 * h.1).1 *ᵥ p.vector) = g.2 • (g.1.1 *ᵥ (h.2 • (h.1.1 *ᵥ p.vector)))
    rw [mulVec_smul, mul_smul, mulVec_mulVec, Units.val_mul]) (by
    change (g.2 * h.2)⁻¹ • (p.form ᵥ* ((g.1 * h.1)⁻¹).1) =
      g.2⁻¹ • ((h.2⁻¹ • (p.form ᵥ* (h.1⁻¹).1)) ᵥ* (g.1⁻¹).1)
    rw [smul_vecMul, vecMul_vecMul, ← Units.val_mul, smul_smul, mul_inv,
      _root_.mul_inv_rev])

theorem vector_smul (g : GL ι A × Aˣ) (p : LinePair ι A) :
    (g • p).vector = g.2 • (g.1.1 *ᵥ p.vector) := rfl

theorem form_smul (g : GL ι A × Aˣ) (p : LinePair ι A) :
    (g • p).form = g.2⁻¹ • (p.form ᵥ* (g.1⁻¹).1) := rfl

theorem smul_eq_iff {g : GL ι A} {u : Aˣ} {p q : LinePair ι A} : (g, u) • p = q ↔
    u • (g.1 *ᵥ p.vector) = q.vector ∧ u • (q.form ᵥ* g.1) = p.form := by
  rw [LinePair.ext_iff, vector_smul, form_smul, inv_smul_eq_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← smul_vecMul, ← h, vecMul_vecMul, Units.inv_mul, vecMul_one]
  · rw [← h, smul_vecMul, vecMul_vecMul, Units.mul_inv, vecMul_one]

theorem map_smul (f : A →+* B) (g : GL ι A × Aˣ) (p : LinePair ι A) :
    (g • p).map f = (GeneralLinearGroup.map f g.1, Units.map f.toMonoidHom g.2) • p.map f := by
  refine LinePair.ext (funext fun i ↦ (map_mul f _ _).trans ?_)
    (funext fun i ↦ (map_mul f _ _).trans ?_)
  · exact congrArg (f g.2 * ·) (f.map_mulVec ..)
  · rw [f.map_vecMul]
    exact congr(Units.map f.toMonoidHom g.2⁻¹ *
      (_ ᵥ* $(map_inv (GeneralLinearGroup.map f) g.1).1) i)

end LinePair

namespace QuotientStack

variable {k : Type} [CommRing k]

/-- A vector bundle on a quotient stack that is trivial on the space: a representation of the
group. -/
structure VectorBundle (S : QuotientStack k) (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The matrices of the elements of the group. -/
  value (A : Type) [CommRing A] [Algebra k A] : S.Group A →* GL ι A
  map_value {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (g : S.Group A) : GeneralLinearGroup.map f.toRingHom (value A g) = value B (mapGroup f g)

namespace VectorBundle

variable {S : QuotientStack k} [DecidableEq ι] (V : VectorBundle S ι)

/-- The stack of the lines in a vector bundle with a complement. -/
def lines : QuotientStack k :=
  QuotientStack.mk
    { obj A := .of (S.group.obj A × Aˣ)
      map f := GrpCat.ofHom ((S.group.map f).hom.prodMap (Units.map f.hom.toRingHom.toMonoidHom)) }
    { obj A := S.space.obj A × LinePair ι A
      map f := ↾Prod.map (S.space.map f) (LinePair.map f.hom.toRingHom) }
    (fun A ↦
      letI := S.2.2.2.1 A
      { smul g x := (g.1 • x.1, (V.value A g.1, g.2) • x.2)
        one_smul x := Prod.ext (one_smul _ _)
          ((congrArg (fun g ↦ (g, (1 : Aˣ)) • x.2) (map_one (V.value A))).trans (one_smul _ _))
        mul_smul g h x := Prod.ext (mul_smul _ _ _)
          ((congrArg (fun a ↦ (a, g.2 * h.2) • x.2) (map_mul (V.value A) g.1 h.1)).trans
            (mul_smul (V.value A g.1, g.2) (V.value A h.1, h.2) x.2)) })
    (fun f g x ↦ Prod.ext (S.space_map_smul f g.1 x.1)
      ((LinePair.map_smul f.hom.toRingHom _ x.2).trans
        (congrArg (fun a ↦ (a, _) • _) (V.map_value f.hom g.1))))

/-- The projection to the quotient stack. -/
def projection : Map V.lines S where
  onGroup A _ _ := MonoidHom.fst (S.Group A) Aˣ
  onPoints x := x.1
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

/-- The character of the tautological line. -/
def lineCharacter : Character V.lines where
  value A _ _ := MonoidHom.snd (S.Group A) Aˣ
  map_value _ _ := rfl

section Points

variable (A : Type) [CommRing A] [Algebra k A]

/-- The points are a point of the quotient stack and a line with a complement. -/
def points : V.lines.Points A ≃ S.Points A × LinePair ι A := .refl _

/-- The group is the product of the group of the quotient stack and the scalars. -/
def group : V.lines.Group A ≃* S.Group A × Aˣ := .refl _

variable {A}

theorem points_smul (g : V.lines.Group A) (x : V.lines.Points A) : V.points A (g • x) =
    ((V.group A g).1 • (V.points A x).1,
      (V.value A (V.group A g).1, (V.group A g).2) • (V.points A x).2) := rfl

theorem points_mapPoint {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (x : V.lines.Points A) : V.points B (mapPoint f x) =
      (mapPoint f (V.points A x).1, (V.points A x).2.map f.toRingHom) := rfl

theorem group_mapGroup {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (g : V.lines.Group A) : V.group B (mapGroup f g) =
      (mapGroup f (V.group A g).1, Units.map f.toRingHom.toMonoidHom (V.group A g).2) := rfl

end Points

end VectorBundle

end QuotientStack

end WebsterWilliamson
