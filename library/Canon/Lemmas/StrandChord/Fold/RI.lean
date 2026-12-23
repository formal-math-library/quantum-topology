/-
The twisted zigzag: a generator of the braid representation between two associators, folded.
-/
import Canon.Lemmas.StrandChord.AssociatorIdentities
import Canon.Lemmas.StrandChord.BraidRepSymbol
import Canon.Lemmas.StrandChord.GlueChord
import Canon.Lemmas.StrandChord.Zigzag

/-!
# The twisted zigzag

Let `Φ` be an associator and `a` the image of the generator `σ` of the braid group on three
strands `A, x, s` that crosses `x` and `s`, or of its inverse, in the braid representation of
`Φ`.  On the four strands `A, x, s, z` consider the product
`Φ^{(Ax),s,z} * a * Φ^{z,x,(As)}` and glue the strands `s`, `z`, `x` end to end, in this order
from the bottom, with `z` turned upside down: the top of `s` is joined to the top of `z` by a
cap, the bottom of `z` to the bottom of `x` by a cup.  The result is the zigzag of `Φ` on the
glued strand, times the exponential of plus or minus half the chord with both end points on this
strand, and the strand `A` carries no chord (`StrandChord.glue_zigzag_gen`,
`StrandChord.glue_zigzag_gen_inv`).

The proof rewrites the product by two pentagons and a hexagon
(`StrandChord.IsBraidingPair.generator_four`) as
`Φ^{(sz),x,A} * R_{sz}^∓ * Φ^{x,z,s} * R_{s,(xz)}^± * Φ^{A,s,(xz)}`.  Under the gluing the first
factor is cabled along the cap and the last two along the cup, so they disappear; the factor
`R_{sz}^∓` on the cap becomes the exponential of the chord on the strand `s`, which is central and
comes out of the gluing; and `Φ^{x,z,s}` is glued to the zigzag.
-/

namespace StrandChord

open CompletedChordAlgebra Braid BraidGroup Diagram

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The generator of the braid representation on three strands, placed on the first three of
four strands. -/
theorem pull_left_braidRep_gen (h : IsAssociator R Φ) :
    pull R ![some 0, some 1, some 2, none]
        ((braidRep h 3 (σ (1 : Fin 2))).left : CompletedChordAlgebra R (Fin 3)) =
      ((pullU R ![some 0, some 1, some 2, none] h.unit)⁻¹ *
        pullU R ![none, some 1, some 0, none] (rMatrix R (0 : Fin 2) 1) *
        pullU R ![some 0, some 2, some 1, none] h.unit).val := by
  have e : (braidRep h 3 (σ (1 : Fin 2))).left =
      (pullU R (BraidRep.cab 3 1) h.unit)⁻¹ *
        pullU R (BraidRep.pair 3 1) (rMatrix R (0 : Fin 2) 1) *
        permAut R (Fin 3) (adjSwap 3 1) (pullU R (BraidRep.cab 3 1) h.unit) := by
    unfold braidRep
    rw [braidRepOfPair_σ]
    exact BraidRep.left_gen h.unit (rMatrix R (0 : Fin 2) 1) 3 1
  rw [e, ← val_pullU, map_mul, map_mul, map_inv,
    permAut_pullU_eq R (adjSwap 3 1) (BraidRep.cab 3 1) ![some 0, some 2, some 1] (by decide),
    pullU_pullU_eq R (BraidRep.cab 3 1) ![some 0, some 1, some 2, none]
      ![some 0, some 1, some 2, none] (by decide),
    pullU_pullU_eq R (BraidRep.pair 3 1) ![some 0, some 1, some 2, none]
      ![none, some 0, some 1, none] (by decide),
    pullU_pullU_eq R ![some 0, some 2, some 1] ![some 0, some 1, some 2, none]
      ![some 0, some 2, some 1, none] (by decide),
    h.isBraidingPair.pullU_swap ![none, some 0, some 1, none] ![none, some 1, some 0, none]
      (by decide)]

/-- The inverse of the generator of the braid representation on three strands, placed on the
first three of four strands. -/
theorem pull_left_braidRep_gen_inv (h : IsAssociator R Φ) :
    pull R ![some 0, some 1, some 2, none]
        ((braidRep h 3 (σ (1 : Fin 2))⁻¹).left : CompletedChordAlgebra R (Fin 3)) =
      ((pullU R ![some 0, some 1, some 2, none] h.unit)⁻¹ *
        pullU R ![none, some 1, some 0, none] (rMatrix R (0 : Fin 2) 1)⁻¹ *
        pullU R ![some 0, some 2, some 1, none] h.unit).val := by
  have e : (braidRep h 3 (σ (1 : Fin 2))⁻¹).left =
      (pullU R (BraidRep.cab 3 1) h.unit)⁻¹ *
        (pullU R (BraidRep.pair 3 1) (rMatrix R (0 : Fin 2) 1))⁻¹ *
        permAut R (Fin 3) (adjSwap 3 1) (pullU R (BraidRep.cab 3 1) h.unit) := by
    unfold braidRep
    rw [map_inv, braidRepOfPair_σ]
    exact BraidRep.left_gen_inv h.unit 3 h.isBraidingPair.symm 1
  rw [e, ← val_pullU, map_mul, map_mul, map_inv, map_inv,
    permAut_pullU_eq R (adjSwap 3 1) (BraidRep.cab 3 1) ![some 0, some 2, some 1] (by decide),
    pullU_pullU_eq R (BraidRep.cab 3 1) ![some 0, some 1, some 2, none]
      ![some 0, some 1, some 2, none] (by decide),
    pullU_pullU_eq R (BraidRep.pair 3 1) ![some 0, some 1, some 2, none]
      ![none, some 0, some 1, none] (by decide),
    pullU_pullU_eq R ![some 0, some 2, some 1] ![some 0, some 1, some 2, none]
      ![some 0, some 2, some 1, none] (by decide), map_inv,
    h.isBraidingPair.pullU_swap ![none, some 0, some 1, none] ![none, some 1, some 0, none]
      (by decide)]

/-- The gluing data of the strands `A, x, s, z = 0, 1, 2, 3` to `A` and `x = [s up, z down, x up]`
send different strands to different pieces. -/
theorem injective_zigzagGlue :
    Function.Injective (![((0 : Fin 2), 0), (1, 2), (1, 0), (1, 1)] : Fin 4 → Fin 2 × ℕ) := by
  decide

/-- In the gluing of `A, x, s, z` to `A` and `x = [s up, z down, x up]` the strands `s` and `z`
form a cap. -/
theorem isCap_zigzagGlue :
    IsCap (![((0 : Fin 2), 0), (1, 2), (1, 0), (1, 1)] : Fin 4 → Fin 2 × ℕ)
      ![false, false, false, true] 2 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- In the gluing of `A, x, s, z` to `A` and `x = [s up, z down, x up]` the strands `x` and `z`
form a cup. -/
theorem isCup_zigzagGlue :
    IsCup (![((0 : Fin 2), 0), (1, 2), (1, 0), (1, 1)] : Fin 4 → Fin 2 × ℕ)
      ![false, false, false, true] 1 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The folding of the right-hand side of `IsBraidingPair.generator_four`: the first factor dies
on the cap, the last two die on the cup. -/
theorem glue_generator_four (h : IsAssociator R Φ) (ρ : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hρ : pullU R ![none, none, some 0, none] ρ = 1) (c : CompletedChordAlgebra R (Fin 4)) :
    glue R ![((0 : Fin 2), 0), (1, 2), (1, 0), (1, 1)] ![false, false, false, true]
        (((pullU R ![some 0, some 1, some 2, some 2] h.unit)⁻¹).val * c *
          (pullU R ![none, some 0, some 2, some 1] h.unit).val *
          (pullU R ![none, some 1, some 0, some 1] ρ).val *
          (pullU R ![some 0, some 2, some 1, some 2] h.unit).val) =
      glue R ![((0 : Fin 2), 0), (1, 2), (1, 0), (1, 1)] ![false, false, false, true]
        (c * pull R ![none, some 0, some 2, some 1] Φ) := by
  -- the last factor dies on the cup
  have e3 : (fun a : Fin 4 => if a = 1 ∨ a = 3 then none
      else (![some 0, some 2, some 1, some 2] : Fin 4 → Option (Fin 3)) a) =
      ![some 0, none, some 1, none] := by decide
  have h3 : pull R ![some 0, none, some 1, none] Φ = 1 :=
    congrArg Units.val (h.pullU_eq_one ![some 0, none, some 1, none] 2 (by decide))
  -- the last but one factor dies on the cup
  have e2 : (fun a : Fin 4 => if a = 1 ∨ a = 3 then none
      else (![none, some 1, some 0, some 1] : Fin 4 → Option (Fin 2)) a) =
      ![none, none, some 0, none] := by decide
  -- the first factor dies on the cap
  have e1 : (fun a : Fin 4 => if a = 2 ∨ a = 3 then none
      else (![some 2, some 1, some 0, some 0] : Fin 4 → Option (Fin 3)) a) =
      ![some 2, some 1, none, none] := by decide
  have h1 : pull R ![some 2, some 1, none, none] Φ = 1 :=
    congrArg Units.val (h.pullU_eq_one ![some 2, some 1, none, none] 0 (by decide))
  rw [val_pullU, val_pullU, val_pullU, h.val_unit,
    glue_mul_pull_of_isCup R injective_zigzagGlue isCup_zigzagGlue (by rfl), e3, h3, mul_one,
    glue_mul_pull_of_isCup R injective_zigzagGlue isCup_zigzagGlue (by rfl), e2,
    ← val_pullU, hρ, Units.val_one, mul_one,
    ← h.pullU_skew ![some 0, some 1, some 2, some 2] ![some 2, some 1, some 0, some 0] (by decide),
    val_pullU, h.val_unit, mul_assoc,
    glue_pull_mul_of_isCap R injective_zigzagGlue isCap_zigzagGlue (by rfl), e1, h1, one_mul]

omit [Algebra ℚ R] in
/-- The zigzag placed on the second of two strands, as a gluing of four strands. -/
theorem glue_pull_eq_pull_zigzag (Φ : CompletedChordAlgebra R (Fin 3)) :
    glue R ![((0 : Fin 2), 0), (1, 2), (1, 0), (1, 1)] ![false, false, false, true]
        (pull R ![none, some 0, some 2, some 1] Φ) = pull R ![none, some 0] (zigzag R Φ) :=
  (pull_glue R (by decide) injective_zigzagGlue (by decide) (by decide) Φ).symm

/-- The twisted zigzag: on the strands `A, x, s, z = 0, 1, 2, 3`, the product
`Φ^{(Ax),s,z} * a * Φ^{z,x,(As)}`, where `a` is the image of the generator that crosses `x` and
`s` in the braid representation of the associator `Φ`, glued to the strands `A` and
`x = [s up, z down, x up]`, is the zigzag of `Φ` on the second strand times the element `R` of
this strand. -/
theorem glue_zigzag_gen (h : IsAssociator R Φ) :
    glue R ![((0 : Fin 2), 0), (1, 2), (1, 0), (1, 1)] ![false, false, false, true]
        (pull R ![some 0, some 0, some 1, some 2] Φ *
          pull R ![some 0, some 1, some 2, none]
            ((braidRep h 3 (σ (1 : Fin 2))).left : CompletedChordAlgebra R (Fin 3)) *
          pull R ![some 2, some 1, some 2, some 0] Φ) =
      (rMatrix R (1 : Fin 2) 1).val * pull R ![none, some 0] (zigzag R Φ) := by
  have hB : pull R ![some 2, some 1, some 2, some 0] Φ =
      ((pullU R ![some 0, some 1, some 0, some 2] h.unit)⁻¹).val := by
    rw [← h.pullU_skew ![some 0, some 1, some 0, some 2] ![some 2, some 1, some 2, some 0]
      (by decide)]
    rfl
  have hT : pull R ![some 0, some 0, some 1, some 2] Φ =
      (pullU R ![some 0, some 0, some 1, some 2] h.unit).val := rfl
  have hE : pull R ![some 0, some 0, some 1, some 2] Φ *
      pull R ![some 0, some 1, some 2, none]
        ((braidRep h 3 (σ (1 : Fin 2))).left : CompletedChordAlgebra R (Fin 3)) *
      pull R ![some 2, some 1, some 2, some 0] Φ =
      ((pullU R ![some 0, some 1, some 2, some 2] h.unit)⁻¹).val *
        ((pullU R ![none, none, some 0, some 1] (rMatrix R (0 : Fin 2) 1))⁻¹).val *
        (pullU R ![none, some 0, some 2, some 1] h.unit).val *
        (pullU R ![none, some 1, some 0, some 1] (rMatrix R (0 : Fin 2) 1)).val *
        (pullU R ![some 0, some 2, some 1, some 2] h.unit).val := by
    rw [hB, hT, pull_left_braidRep_gen h]
    simp only [← Units.val_mul]
    rw [← h.isBraidingPair.generator_four]
    simp only [mul_assoc]
  rw [hE, glue_generator_four h (rMatrix R 0 1)
      (pullU_rMatrix_eq_one R _ (Or.inr (by decide))),
    pullU_rMatrix_of_filter R ![none, none, some 0, some 1] (i := (0 : Fin 2)) (j := 1)
      (a := (2 : Fin 4)) (b := 3) (by decide) (by decide) (by decide),
    glue_rMatrix_inv_mul_of_isCap_of_first R injective_zigzagGlue isCap_zigzagGlue (by decide),
    glue_pull_eq_pull_zigzag]
  rfl

/-- The twisted zigzag for the inverse of the generator: the product
`Φ^{(Ax),s,z} * a * Φ^{z,x,(As)}`, where `a` is the image of the inverse of the generator that
crosses `x` and `s`, glued to the strands `A` and `x = [s up, z down, x up]`, is the zigzag of `Φ`
on the second strand times the inverse of the element `R` of this strand. -/
theorem glue_zigzag_gen_inv (h : IsAssociator R Φ) :
    glue R ![((0 : Fin 2), 0), (1, 2), (1, 0), (1, 1)] ![false, false, false, true]
        (pull R ![some 0, some 0, some 1, some 2] Φ *
          pull R ![some 0, some 1, some 2, none]
            ((braidRep h 3 (σ (1 : Fin 2))⁻¹).left : CompletedChordAlgebra R (Fin 3)) *
          pull R ![some 2, some 1, some 2, some 0] Φ) =
      ((rMatrix R (1 : Fin 2) 1)⁻¹).val * pull R ![none, some 0] (zigzag R Φ) := by
  have hB : pull R ![some 2, some 1, some 2, some 0] Φ =
      ((pullU R ![some 0, some 1, some 0, some 2] h.unit)⁻¹).val := by
    rw [← h.pullU_skew ![some 0, some 1, some 0, some 2] ![some 2, some 1, some 2, some 0]
      (by decide)]
    rfl
  have hT : pull R ![some 0, some 0, some 1, some 2] Φ =
      (pullU R ![some 0, some 0, some 1, some 2] h.unit).val := rfl
  have hE : pull R ![some 0, some 0, some 1, some 2] Φ *
      pull R ![some 0, some 1, some 2, none]
        ((braidRep h 3 (σ (1 : Fin 2))⁻¹).left : CompletedChordAlgebra R (Fin 3)) *
      pull R ![some 2, some 1, some 2, some 0] Φ =
      ((pullU R ![some 0, some 1, some 2, some 2] h.unit)⁻¹).val *
        ((pullU R ![none, none, some 0, some 1] (rMatrix R (0 : Fin 2) 1)⁻¹)⁻¹).val *
        (pullU R ![none, some 0, some 2, some 1] h.unit).val *
        (pullU R ![none, some 1, some 0, some 1] (rMatrix R (0 : Fin 2) 1)⁻¹).val *
        (pullU R ![some 0, some 2, some 1, some 2] h.unit).val := by
    rw [hB, hT, pull_left_braidRep_gen_inv h]
    simp only [← Units.val_mul]
    rw [← h.isBraidingPair_inv.generator_four]
    simp only [mul_assoc]
  rw [hE, glue_generator_four h (rMatrix R 0 1)⁻¹
      (by rw [map_inv, pullU_rMatrix_eq_one R _ (Or.inr (by decide)), inv_one]),
    map_inv, inv_inv,
    pullU_rMatrix_of_filter R ![none, none, some 0, some 1] (i := (0 : Fin 2)) (j := 1)
      (a := (2 : Fin 4)) (b := 3) (by decide) (by decide) (by decide),
    glue_rMatrix_mul_of_isCap_of_first R injective_zigzagGlue isCap_zigzagGlue (by decide),
    glue_pull_eq_pull_zigzag]
  rfl

end StrandChord
