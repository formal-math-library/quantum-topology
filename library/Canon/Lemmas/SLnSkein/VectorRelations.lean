/-
The relations between the turns and the twist of the category of coloured strands.
-/
import Canon.Lemmas.SLnSkein.VertexMorphism

/-!
# The turns with their ends the other way round

In the category of strands coloured by the vector representation the crossing followed by the
twist carries a turn to the turn of the opposite direction. A row of strands is reassociated
with its last strand apart.

## Main results

* `SLnSkein.VectorCat.braiding_gen`: the values of the braiding of two strands.
* `SLnSkein.VectorCat.cup_braiding`, `SLnSkein.VectorCat.braiding_cap`: the turns the other way
  round.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ}

namespace VectorCat

variable (v : Rˣ)

/-- The value of the braiding of two strands is the crossing. -/
theorem braiding_gen (x y : Bool) :
    (β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen y⟩).hom.1.1 = pairMat (crossWeight v x y) := rfl

/-- **A turn the other way round**: the crossing and the twist of one strand carry a turn with its
ends on the right to that of the opposite direction. -/
theorem cup_braiding (x : Bool) :
    (cup v x ≫ (β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen !x⟩).hom ≫
        (twist R n v).hom.app ⟨.gen !x⟩ ▷ (⟨.gen x⟩ : VectorCat R n v)).1.1 = cupMat v := by
  rw [twist_gen, MonoidalLinear.smul_whiskerRight]
  show (cupMat v : 𝟙_ (RMat R) ⟶ strandObj R n ⊗ strandObj R n) ≫ (crossing v x (!x)).hom ≫
    ((curlConst n v : R) • (𝟙 (strandObj R n) ▷ strandObj R n)) = cupMat v
  rw [id_whiskerRight, Linear.comp_smul, Category.comp_id, Linear.comp_smul, cupMat_crossing,
    smul_smul, Units.mul_inv, one_smul]

/-- **A turn the other way round**, with its ends on the left. -/
theorem braiding_cap (x : Bool) :
    ((β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen !x⟩).hom ≫
        (twist R n v).hom.app ⟨.gen !x⟩ ▷ (⟨.gen x⟩ : VectorCat R n v) ≫ cap v x).1.1 =
      capMat v := by
  rw [twist_gen, MonoidalLinear.smul_whiskerRight]
  show (crossing v x (!x)).hom ≫ ((curlConst n v : R) • (𝟙 (strandObj R n) ▷ strandObj R n)) ≫
    (capMat v : strandObj R n ⊗ strandObj R n ⟶ _) = capMat v
  rw [id_whiskerRight, Linear.smul_comp, Category.id_comp, Linear.comp_smul, crossing_capMat,
    smul_smul, Units.mul_inv, one_smul]

/-- Reassociation of `m + 1` strands with the last one apart. -/
def genPowSnoc (x : Bool) : ∀ m : ℕ, (⟨genPow x m⟩ : VectorCat R n v) ⊗ ⟨.gen x⟩ ≅
    ⟨genPow x (m + 1)⟩
  | 0 => λ_ (⟨.gen x⟩ : VectorCat R n v) ≪≫ (ρ_ _).symm
  | m + 1 => α_ (⟨.gen x⟩ : VectorCat R n v) ⟨genPow x m⟩ ⟨.gen x⟩ ≪≫
      whiskerLeftIso _ (genPowSnoc x m)

end VectorCat

end SLnSkein
