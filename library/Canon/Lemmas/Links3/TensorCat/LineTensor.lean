/-
The products of the one-dimensional objects in the matrix model of graded vector spaces.
-/
import Canon.TensorCat.VecG

/-!
# Products of lines

The isomorphisms `δ_g ⊗ δ_h ≅ δ_{gh}` that carry the basis vector to a given multiple `s` of the
basis vector, and the scalars by which the associator and the left unitor differ from them.
-/

universe u v

namespace Published3.Links.TensorCat

open CategoryTheory MonoidalCategory _root_.TensorCat VecG groupCohomology

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

theorem degPreserving_lineTensor (g h : G) : Obj.DegPreserving (single k ω g ⊗ single k ω h)
    (single k ω (g * h)) (Equiv.prodPUnit PUnit) := fun _ => rfl

/-- The isomorphism `δ_g ⊗ δ_h ≅ δ_{gh}` with the factor `s`. -/
def lineTensor (s : kˣ) (g h : G) : single k ω g ⊗ single k ω h ≅ single k ω (g * h) :=
  monoIso (Equiv.prodPUnit PUnit) (degPreserving_lineTensor k ω g h) fun _ => s

theorem mat_lineTensor (s : kˣ) (g h : G) (i : PUnit × PUnit) (j : PUnit) :
    mat (lineTensor k ω s g h).hom i j = s := by
  unfold lineTensor
  rw [monoIso_hom, mat_mono_apply, if_pos rfl]

theorem mat_comp_lineTensor {W : VecG k ω} (s : kˣ) (g h : G)
    (f : W ⟶ single k ω g ⊗ single k ω h) (i : W.ι) (j : PUnit) :
    mat (f ≫ (lineTensor k ω s g h).hom) i j = mat f i (PUnit.unit, PUnit.unit) * s := by
  unfold lineTensor
  rw [monoIso_hom, mat_comp_mono]
  rfl

theorem mat_comp_eqToHom {W : VecG k ω} {g h : G} (e : g = h) (f : W ⟶ single k ω g) (i : W.ι)
    (j : PUnit) : mat (f ≫ eqToHom (congrArg (single k ω) e)) i j = mat f i PUnit.unit := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

theorem associator_hom_comp_lineTensor (s : kˣ) (g h m : G) :
    (α_ (single k ω g) (single k ω h) (single k ω m)).hom ≫
        single k ω g ◁ (lineTensor k ω s h m).hom ≫ (lineTensor k ω s g (h * m)).hom =
      (ω.1 g h m : k) • ((lineTensor k ω s g h).hom ▷ single k ω m ≫
        (lineTensor k ω s (g * h) m).hom ≫ eqToHom (congrArg (single k ω) (mul_assoc g h m))) := by
  refine hom_ext fun i j => ?_
  rw [mat_associator_hom_comp, mat_smul, Matrix.smul_apply, smul_eq_mul, mat_comp_lineTensor,
    ← Category.assoc, mat_comp_eqToHom k ω (mul_assoc g h m), mat_comp_lineTensor, mat_whiskerLeft, mat_whiskerRight,
    if_pos rfl, if_pos rfl, mat_lineTensor, mat_lineTensor]

theorem lineTensor_one_left (s : kˣ) (g : G) :
    (lineTensor k ω s 1 g).hom ≫ eqToHom (congrArg (single k ω) (one_mul g)) =
      (s * ω.1 1 1 g : k) • (λ_ (single k ω g)).hom := by
  refine hom_ext fun i j => ?_
  rw [mat_comp_eqToHom k ω (one_mul g), mat_lineTensor, mat_smul, Matrix.smul_apply, smul_eq_mul,
    mat_leftUnitor_hom, if_pos rfl, mul_assoc, Units.mul_inv, mul_one]

end Published3.Links.TensorCat
