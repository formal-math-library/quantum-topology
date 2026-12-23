import Canon.Lemmas.ShortProofs.FusionTwo.NonWhiskering
import Canon.Lemmas.ShortProofs.FusionTwo.TwistedLines

/-!
# Gray monoids whose two tensorings differ

The objects are the natural numbers under multiplication, any two of them are joined by the
natural numbers as 1-morphisms, and the rationals are the 2-morphisms between any two of these.
Tensoring on the left with `a` multiplies degrees by `l a` and tensoring on the right by `r a`,
for multiplicative `l` and `r`.  All interchanges are `1`.

Sending every object to `1` and fixing all degrees preserves units, tensor products of objects,
interchanges and one of the two tensorings, but not the other, so it is no strict functor.
-/

open CategoryTheory Bicategory HigherFusion
open ShortProofs.FusionTwo.NonWhiskering

namespace ShortProofs.FusionTwo.TwistedTensor

/-- The linear strict 2-category on the natural numbers as objects. -/
abbrev labels : LinearTwoCat.{0, 0} ℚ where Obj := Label

/-- A map of objects and a factor for the degrees, as a strict linear 2-functor. -/
def scaleFun (t : ℕ → ℕ) (n : ℕ) : LinearTwoFun labels labels (fun x => ⟨t x.num⟩) where
  map _ _ := scale n
  linear _ _ := ⟨{ map_add := rfl }, { map_smul := fun _ _ => rfl }⟩
  map_id _ := Line.ext (mul_zero n)
  map_comp p q := Line.ext (mul_add n (Line.deg p) (Line.deg q))
  map_whiskerLeft := @fun _ _ _ _ _ _ θ => val_ext (by
    change val θ = val (eqToHom _) * (val θ * val (eqToHom _))
    rw [val_eqToHom, val_eqToHom, one_mul, mul_one])
  map_whiskerRight := @fun _ _ _ _ _ η _ => val_ext (by
    change val η = val (eqToHom _) * (val η * val (eqToHom _))
    rw [val_eqToHom, val_eqToHom, one_mul, mul_one])

variable (l r : ℕ →* ℕ)

/-- The linear Gray monoid in which `a` multiplies degrees by `l a` from the left and by `r a`
from the right. -/
def gray : LinearGrayCat.{0, 0} ℚ (Fin 1) where
  hom _ _ := labels
  unit _ := ⟨1⟩
  tensor a b := ⟨a.num * b.num⟩
  tensor_assoc _ _ _ := congrArg Label.mk (mul_assoc _ _ _)
  unit_tensor _ := congrArg Label.mk (one_mul _)
  tensor_unit _ := congrArg Label.mk (mul_one _)
  left a := scaleFun (a.num * ·) (l a.num)
  right b := scaleFun (· * b.num) (r b.num)
  left_unit _ _ := heq_of_eq ((scale_congr l.map_one).trans scale_one)
  right_unit _ _ := heq_of_eq ((scale_congr r.map_one).trans scale_one)
  left_tensor _ _ _ _ := heq_of_eq ((scale_comp_scale _ _).trans
    (scale_congr (l.map_mul _ _).symm))
  right_tensor _ _ _ _ := heq_of_eq ((scale_comp_scale _ _).trans
    (scale_congr ((mul_comm _ _).trans (r.map_mul _ _).symm)))
  left_right _ _ _ _ := heq_of_eq ((scale_comp_scale _ _).trans
    ((scale_congr (mul_comm _ _)).trans (scale_comp_scale _ _).symm))
  interchange _ _ := oneIso _ _
  interchange_natural_left := @fun _ _ _ _ _ _ _ _ _ η _ => val_ext (mul_comm (val η) 1)
  interchange_natural_right := @fun _ _ _ _ _ _ _ _ _ _ θ => val_ext (mul_comm (val θ) 1)
  interchange_comp_left _ _ _ := val_ext (one_eq_prod (val_eqToHom _) (val_associator_hom _ _ _)
    rfl (val_associator_inv _ _ _) rfl (val_associator_hom _ _ _) (val_eqToHom _))
  interchange_comp_right _ _ _ := val_ext (one_eq_prod (val_eqToHom _) (val_associator_inv _ _ _)
    rfl (val_associator_hom _ _ _) rfl (val_associator_inv _ _ _) (val_eqToHom _))
  left_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => HEq.rfl
  right_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => HEq.rfl
  middle_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => HEq.rfl

/-- Tensoring on the right with `b`, on the 1-morphisms between two objects. -/
abbrev rightAt (b x y : ℕ) : Line ⥤ Line :=
  ((gray l r).right (i := 0) (j := 0) (l := 0) (⟨b⟩ : Label)).map ⟨x⟩ ⟨y⟩

/-- The collapse: every object goes to `1` and degrees and scalars are fixed. -/
abbrev collapse : LinearTwoFun labels labels (fun _ => ⟨1⟩) := scaleFun (fun _ => 1) 1

/-- The functor of the collapse on the 1-morphisms between two objects. -/
abbrev collapseAt (x y : ℕ) : Line ⥤ Line := collapse.map (⟨x⟩ : Label) ⟨y⟩

/-- If tensoring on the right does not move degrees, the collapse preserves tensor products of
objects, right tensoring and interchanges. -/
theorem collapse_laws :
    ((⟨1⟩ : Label) = (gray l 1).tensor (i := 0) (j := 0) (l := 0) ⟨1⟩ ⟨1⟩) ∧
      (∀ b x y : ℕ, rightAt l 1 b x y ⋙ collapseAt (x * b) (y * b) =
        collapseAt x y ⋙ rightAt l 1 1 1 1) ∧
      ∀ p q : Line, (scale 1).map (oneIso p q).hom = (oneIso _ _).hom :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The functor on 1-morphisms of a strict functor at two objects. -/
abbrev mapAt {l r : ℕ →* ℕ} (Φ : LinearGrayCat.Functor (gray l r) (gray l r)) (x y : ℕ) :
    Line ⥤ Line :=
  (Φ.fn 0 0).map ⟨x⟩ ⟨y⟩

/-- A strict functor preserves the tensorings, so none sends every object to `1` and fixes the
degrees when tensoring on the left moves them. -/
theorem not_exists_functor_left :
    ¬ ∃ Φ : LinearGrayCat.Functor (gray (MonoidHom.id ℕ) 1) (gray (MonoidHom.id ℕ) 1),
      (∀ x, Φ.obj 0 0 x = (⟨1⟩ : Label)) ∧
        ∀ (x y : ℕ) (p : Line), ((mapAt Φ x y).obj p).deg = p.deg := by
  rintro ⟨Φ, ho, hf⟩
  have h : scale 2 ⋙ mapAt Φ (2 * 1) (2 * 1) =
      mapAt Φ 1 1 ⋙ scale (Label.num (Φ.obj 0 0 ⟨2⟩)) :=
    eq_of_heq (Φ.fn_left (i := 0) (j := 0) (l := 0) (⟨2⟩ : Label) ⟨1⟩ ⟨1⟩)
  have h' := congrArg (fun F : Line ⥤ Line => (F.obj ⟨1⟩).deg) h
  rw [congrArg Label.num (ho ⟨2⟩)] at h'
  exact absurd ((hf _ _ _).symm.trans (h'.trans (congrArg (1 * ·) (hf _ _ _)))) (by decide)

/-- A strict functor preserves the tensorings, so none sends every object to `1` and fixes the
degrees when tensoring on the right moves them. -/
theorem not_exists_functor_right :
    ¬ ∃ Φ : LinearGrayCat.Functor (gray 1 (MonoidHom.id ℕ)) (gray 1 (MonoidHom.id ℕ)),
      (∀ x, Φ.obj 0 0 x = (⟨1⟩ : Label)) ∧
        ∀ (x y : ℕ) (p : Line), ((mapAt Φ x y).obj p).deg = p.deg := by
  rintro ⟨Φ, ho, hf⟩
  have h : scale 2 ⋙ mapAt Φ (1 * 2) (1 * 2) =
      mapAt Φ 1 1 ⋙ scale (Label.num (Φ.obj 0 0 ⟨2⟩)) :=
    eq_of_heq (Φ.fn_right (i := 0) (j := 0) (l := 0) (⟨2⟩ : Label) ⟨1⟩ ⟨1⟩)
  have h' := congrArg (fun F : Line ⥤ Line => (F.obj ⟨1⟩).deg) h
  rw [congrArg Label.num (ho ⟨2⟩)] at h'
  exact absurd ((hf _ _ _).symm.trans (h'.trans (congrArg (1 * ·) (hf _ _ _)))) (by decide)

/-- A strict functor preserves tensor products of objects, so none sends `4` elsewhere than to the
square of the image of `2`. -/
theorem obj_four {l r : ℕ →* ℕ} (Φ : LinearGrayCat.Functor (gray l r) (gray l r)) :
    Label.num (Φ.obj 0 0 ⟨4⟩) = Label.num (Φ.obj 0 0 ⟨2⟩) * Label.num (Φ.obj 0 0 ⟨2⟩) :=
  congrArg Label.num (Φ.obj_tensor (i := 0) (j := 0) (l := 0) ⟨2⟩ ⟨2⟩)

end ShortProofs.FusionTwo.TwistedTensor
