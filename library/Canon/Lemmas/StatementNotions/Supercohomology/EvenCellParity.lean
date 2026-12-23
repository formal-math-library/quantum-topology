import Canon.Lemmas.StatementNotions.Supercohomology.EvenCellScale
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Lines

/-!
# The parity on even cells

The parity of super vector spaces acts on a context.  It multiplies the associators of even cells by
the signs of their lines.

## Main results

* `StatementNotions.EvenCells.map_parity`: this statement.
-/

universe u

open CategoryTheory HigherFusion Bicategory TensorCat

namespace StatementNotions

open FurtherProofs Cells
open FurtherProofs.MultifusionClassification (signHom_neg)
open FurtherProofs.EmergentFermions (sign sign_zero sign_one bit_cases)

/-- The parity of a line is its sign. -/
theorem parity_line (s : ZMod 2) :
    (parity ℂ).natIso.hom.app (superLines.line s) = sign s • 𝟙 _ := by
  obtain rfl | rfl := bit_cases s
  · rw [sign_zero, one_smul]
    exact (parity ℂ).unit
  · rw [sign_one, neg_one_smul]
    exact (signHom_neg ℂ _).symm.trans (signHom_fermionLine ℂ)

theorem coe_neg_one_pow (s : ZMod 2) : (((-1) ^ s.val : ℂˣ) : ℂ) = sign s := by
  obtain rfl | rfl := bit_cases s
  · simp
  · simp [ZMod.val_one]

namespace EvenCells

variable {ι : Type} {X : CentralCat.{0, u} ℂ ι (SuperVec.{0} ℂ).1}

/-- Multiples of the identity of a line in the target of an associator. -/
theorem lineCell_smul (c : EvenCells X superLines.line) (a b d e : ι) (r : ℂ)
    (z : X.toGrayCat.EndUnit e) : c.lineCell a b d e (cell (r • 𝟙 z)) =
      cell (r • 𝟙 (((X.toGrayCat.left (c.obj a b)).map _ _).obj (c.mul b d e) ≫ c.mul a b e ≫
        (X.toGrayCat.actLeft (c.obj a e)).obj z)) := by
  have h : tensorLeft X.toGrayCat (c.obj a e) (cell (r • 𝟙 z)) =
      cell (r • 𝟙 ((X.toGrayCat.actLeft (c.obj a e)).obj z)) := by
    rw [← cell_actLeft]
    have : (X.toGrayCat.actLeft (c.obj a e)).Linear ℂ := inferInstance
    rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
  rw [lineCell, MonoidHom.comp_apply, MonoidHom.comp_apply, h, left_cell, left_cell]
  rw [LocallyLinear.whiskerLeft_smul, LocallyLinear.whiskerLeft_smul, Bicategory.whiskerLeft_id,
    Bicategory.whiskerLeft_id]

/-- Multiples of a 2-morphism are composites with multiples of an identity. -/
theorem cell_mul_smul_id {B : LinearTwoCat.{0, u} ℂ} {x x' y : B} {f : x ⟶ y} {h : x = x'}
    {g : x' ⟶ y} (η : f ⟶ eqToHom h ≫ g) (r : ℂ) :
    cell η * cell (r • 𝟙 g) = cell (r • η) := by
  rw [← left_eqToHom_cell h (r • 𝟙 g), left_cell, ← cell_comp, LocallyLinear.whiskerLeft_smul,
    Linear.comp_smul, Bicategory.whiskerLeft_id, Category.comp_id]

/-- The parity compares lines by their signs. -/
theorem compatIso_parity (e : ι) (s : ZMod 2) :
    (compatIso ((CentralCat.twist (HigherFusion.parity ℂ)).app X) e (superLines.line s)).hom =
      sign s • 𝟙 ((X.central.fn e).obj (superLines.line s)) := by
  refine (CentralCat.Hom.twist_app _ X e _).trans ?_
  have : (X.central.fn e).Linear ℂ := (X.central.linear e).2
  refine (congrArg (X.central.fn e).map (parity_line _)).trans ?_
  rw [CategoryTheory.Functor.map_smul]
  exact congrArg (_ • ·) ((X.central.fn e).map_id _)

/-- The parity multiplies the associators by the signs of their lines. -/
theorem map_parity (c : EvenCells X superLines.line) :
    c.map ((CentralCat.twist (HigherFusion.parity ℂ)).app X) =
      c.scale fun a b d e => (-1) ^ (c.parity a b d e).val := by
  refine ext' (fun _ _ => rfl) (fun a b d => c.word_map_mul _ a b d) (fun _ _ _ _ => rfl)
    fun a b d e => ?_
  rw [cell_map_assoc, compatIso_parity, lineCell_map]
  refine (congrArg (cell (c.assoc a b d e).hom * ·) (lineCell_smul c a b d e _ _)).trans ?_
  refine (cell_mul_smul_id (c.assoc a b d e).hom _).trans ?_
  exact congrArg (fun r : ℂ => cell (r • (c.assoc a b d e).hom)) (coe_neg_one_pow _).symm

end EvenCells

end StatementNotions
