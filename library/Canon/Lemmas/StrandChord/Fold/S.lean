/-
The symmetry of the folded product of two associators.
-/
import Canon.Lemmas.StrandChord.AssociatorIdentities
import Canon.Lemmas.StrandChord.GlueCabling
import Canon.Lemmas.StrandChord.GlueChord
import Canon.Lemmas.StrandChord.Zigzag

/-!
# The symmetry of the folded product of two associators

Let `Φ` be an associator.  On the four strands `a, u, y, z` consider the product
`E = Φ^{a,u,y} * Φ^{z,y,(au)}`, where `Φ^{i,j,k}` is `Φ` placed on the strands `i, j, k` and
`(au)` is the cable of `a` and `u`, and glue `z`, turned upside down, on top of `a` and `y`,
turned upside down, on top of `u`: the tops of `u` and `y` are joined by a cap, and so are the
tops of `a` and `z`.  The result `StrandChord.foldG Φ`, an element on the two strands `a` and
`u`, does not change when these two strands are exchanged (`StrandChord.foldG_symm`).

The exchange of the two glued strands is the exchange of `a` with `u` and of `y` with `z`
before the gluing, which turns `E` into `E' = Φ^{u,a,z} * Φ^{y,z,(au)}`.  By a hexagon and a
pentagon (`StrandChord.IsAssociator.swap_four`),
`E = R_{z,(auy)} * Φ^{z,a,(uy)} * Φ^{(za),u,y} * T⁻¹ * E' * R_{au} * R_{yz}⁻¹`,
with `T` the exponential of half the sum of the chords between `a`, `u` and `z`.  Under the
gluing the first two factors are cabled along the cap formed by `u` and `y`, so they may be
replaced by `R_{az}`; then `R_{az} * Φ^{(za),u,y} * T⁻¹` is cabled along the cap formed by `a`
and `z` and disappears; the factor `R_{au}` lies at the bottom of the first pieces and comes out
below, the factor `R_{yz}⁻¹` lies at the bottom of the turned pieces and comes out on top as
`R_{au}⁻¹`, and `R_{au}` is central on two strands.
-/

namespace StrandChord

open CompletedChordAlgebra

section Tools

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The exponential of half the sum of the three chords between three strands does not depend
on the order of the last two strands. -/
theorem tripleTwist_swap (a b c : κ) : tripleTwist R a b c = tripleTwist R a c b := by
  apply Units.ext
  show GradedCompletion.exp (halfChord R a b + halfChord R a c + halfChord R b c) =
    GradedCompletion.exp (halfChord R a c + halfChord R a b + halfChord R c b)
  rw [halfChord_comm R b c, add_comm (halfChord R a b)]

/-- The gluing of half a chord, when the chord is glued to a chord with the sign `+`. -/
theorem glue_halfChord {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool) {a b : ι}
    {c d : κ} (hD : (Diagram.chord a b).glue p r = Diagram.chord c d)
    (hs : (Diagram.chord a b).glueSign r = 1) :
    glue R p r (halfChord R a b) = halfChord R c d := by
  apply GradedCompletion.ext
  intro n
  rw [component_glue, component_halfChord, component_halfChord]
  split_ifs
  · rw [map_smul, ChordAlgebra.glue_of R hp, hD, hs, one_smul]
  · rw [map_zero]

/-- Half the chord between two strands is supported on these two strands. -/
theorem supportedOn_halfChord {a b : ι} (hab : a ≠ b) :
    SupportedOn R {a, b} (halfChord R a b) := by
  intro d
  rw [component_halfChord]
  split_ifs
  · refine Submodule.smul_mem _ _ (ChordAlgebra.of_mem_supportedOn fun c hc => ?_)
    rw [Diagram.count_chord hab] at hc
    by_contra hcS
    exact hc (if_neg hcS)
  · exact zero_mem _

end Tools

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- Under the gluing of `z`, turned, on top of `a` and of `y`, turned, on top of `u`, the lower
factors `R_{au}` and `R_{yz}⁻¹` cancel: the first comes out below, the second on top as
`R_{au}⁻¹`, and `R_{au}` is central on two strands. -/
theorem glue_mul_rMatrix_mul_rMatrix_inv (X : CompletedChordAlgebra R (Fin 4)) :
    glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
        (X * (rMatrix R (0 : Fin 4) 1).val * ((rMatrix R (2 : Fin 4) 3)⁻¹).val) =
      glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true] X := by
  have hp : Function.Injective
      (![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] : Fin 4 → Fin 2 × ℕ) := by decide
  -- the chord between `y` and `z` comes out on top, as the chord between `a` and `u`
  have h1 : ∀ Y : CompletedChordAlgebra R (Fin 4),
      glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
          (Y * halfChord R 2 3) =
        glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true] Y *
          halfChord R 0 1 := by
    intro Y
    rw [glue_mul_of_last_turned hp (S := {2, 3}) (by decide) Y
        (supportedOn_halfChord R (by decide)),
      glue_halfChord R hp _ (c := 1) (d := 0) (by decide) (by decide), halfChord_comm R 1 0]
    have hc := commute_halfChord_pull R (a := (0 : Fin 2)) (b := 1) (by decide) some
      (by decide)
      (glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true] Y)
    rw [pull_some] at hc
    exact hc.eq
  -- the chord between `a` and `u` comes out at the bottom
  have h2 : ∀ Y : CompletedChordAlgebra R (Fin 4),
      glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
          (Y * halfChord R 0 1) =
        glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true] Y *
          halfChord R 0 1 := by
    intro Y
    rw [glue_mul_of_first hp (S := {0, 1}) (by decide) Y (supportedOn_halfChord R (by decide)),
      glue_halfChord R hp _ (c := 0) (d := 1) (by decide) (by decide)]
  have e1 : ∀ Y : CompletedChordAlgebra R (Fin 4),
      glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
          (Y * (rMatrix R (2 : Fin 4) 3).val) =
        glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true] Y *
          (rMatrix R (0 : Fin 2) 1).val :=
    GradedCompletion.mapL_mul_exp _ _ (t := halfChord R (2 : Fin 4) 3)
      (s := halfChord R (0 : Fin 2) 1) (component_zero_halfChord R _ _)
      (component_zero_halfChord R _ _) h1
  have e2 : glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
        (X * (rMatrix R (0 : Fin 4) 1).val) =
      glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true] X *
        (rMatrix R (0 : Fin 2) 1).val :=
    GradedCompletion.mapL_mul_exp _ _ (t := halfChord R (0 : Fin 4) 1)
      (s := halfChord R (0 : Fin 2) 1) (component_zero_halfChord R _ _)
      (component_zero_halfChord R _ _) h2 _
  have e3 := e1 (X * (rMatrix R (0 : Fin 4) 1).val * ((rMatrix R (2 : Fin 4) 3)⁻¹).val)
  rw [Units.inv_mul_cancel_right, e2] at e3
  exact ((Units.mul_left_inj _).mp e3).symm

/-- Under the gluing of `z`, turned, on top of `a` and of `y`, turned, on top of `u`, the upper
factors `R_{z,(auy)}` and `Φ^{z,a,(uy)}` may be replaced by `R_{az}`: their product is cabled
along the cap formed by `u` and `y`. -/
theorem glue_rMatrix_mul_pullU_mul (h : IsAssociator R Φ) (X : CompletedChordAlgebra R (Fin 4)) :
    glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
        ((pullU R ![some 1, some 1, some 1, some 0] (rMatrix R (0 : Fin 2) 1)).val *
          (pullU R ![some 1, some 2, some 2, some 0] h.unit).val * X) =
      glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
        ((rMatrix R (0 : Fin 4) 3).val * X) := by
  have hp : Function.Injective
      (![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] : Fin 4 → Fin 2 × ℕ) := by decide
  have e : (pullU R ![some 1, some 1, some 1, some 0] (rMatrix R (0 : Fin 2) 1)).val *
      (pullU R ![some 1, some 2, some 2, some 0] h.unit).val =
      pull R ![some 1, some 2, some 2, some 0]
        (pullU R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1) * h.unit).val := by
    rw [← val_pullU, map_mul, pullU_pullU_eq R ![some 0, some 1, some 1]
      ![some 1, some 2, some 2, some 0] ![some 1, some 1, some 1, some 0] (by decide),
      Units.val_mul]
  have e' : pull R (fun a : Fin 4 => if a = 1 ∨ a = 2 then none
        else (![some 1, some 2, some 2, some 0] : Fin 4 → Option (Fin 3)) a)
      (pullU R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1) * h.unit).val =
      (rMatrix R (0 : Fin 4) 3).val := by
    rw [← val_pullU, map_mul, h.pullU_eq_one _ 2 (by decide), mul_one,
      pullU_pullU_eq R ![some 0, some 1, some 1] _ ![some 1, none, none, some 0] (by decide),
      pullU_rMatrix_of_filter R ![some 1, none, none, some 0] (i := (0 : Fin 2)) (j := 1)
        (a := (3 : Fin 4)) (b := 0) (by decide) (by decide) (by decide),
      rMatrix_comm R (by decide)]
  rw [e, glue_pull_mul_of_isCap R hp (u := 1) (y := 2)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide), e']

/-- Under the gluing of `z`, turned, on top of `a` and of `y`, turned, on top of `u`, the upper
factors `R_{az}`, `Φ^{(za),u,y}` and the inverse of the exponential of half the sum of the
chords between `a`, `u` and `z` disappear: their product is cabled along the cap formed by `a`
and `z`. -/
theorem glue_rMatrix_mul_pullU_mul_tripleTwist_inv_mul (h : IsAssociator R Φ)
    (X : CompletedChordAlgebra R (Fin 4)) :
    glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
        ((rMatrix R (0 : Fin 4) 3).val * (pullU R ![some 0, some 1, some 2, some 0] h.unit).val *
          ((tripleTwist R (0 : Fin 4) 1 3)⁻¹).val * X) =
      glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true] X := by
  have hp : Function.Injective
      (![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] : Fin 4 → Fin 2 × ℕ) := by decide
  have hR : pullU R ![some 0, none, none, some 1] (rMatrix R (0 : Fin 2) 1) =
      rMatrix R (0 : Fin 4) 3 :=
    pullU_rMatrix_of_filter R ![some 0, none, none, some 1] (i := (0 : Fin 2)) (j := 1)
      (a := (0 : Fin 4)) (b := 3) (by decide) (by decide) (by decide)
  have hT : tripleTwist R (0 : Fin 4) 1 3 = rMatrix R (0 : Fin 4) 3 *
      pullU R ![some 1, some 0, none, some 1] (rMatrix R (0 : Fin 2) 1) := by
    rw [tripleTwist_swap]
    exact tripleTwist_eq_mul (by decide) (by decide) (by decide) _ (by decide) (by decide)
  have C1 : Commute (pullU R ![some 0, some 1, some 2, some 0] h.unit)
      (rMatrix R (0 : Fin 4) 3) := by
    rw [← hR]
    exact commute_pullU_pullU_of_fibre R _ _ 0 (by decide) _ _
  have C2 : Commute (pullU R ![some 1, some 0, none, some 1] (rMatrix R (0 : Fin 2) 1))
      (rMatrix R (0 : Fin 4) 3) := by
    rw [← hR]
    exact commute_pullU_pullU_of_fibre R _ _ 1 (by decide) _ _
  -- the three factors are `Φ * R_{u,(az)}⁻¹` placed on `(za), u, y`
  have e : (rMatrix R (0 : Fin 4) 3).val * (pullU R ![some 0, some 1, some 2, some 0] h.unit).val *
      ((tripleTwist R (0 : Fin 4) 1 3)⁻¹).val =
      pull R ![some 0, some 1, some 2, some 0]
        (h.unit * (pullU R ![some 1, some 0, none] (rMatrix R (0 : Fin 2) 1))⁻¹).val := by
    rw [← val_pullU, map_mul, map_inv, pullU_pullU_eq R ![some 1, some 0, none]
      ![some 0, some 1, some 2, some 0] ![some 1, some 0, none, some 1] (by decide), hT,
      ← Units.val_mul, ← Units.val_mul]
    congr 1
    generalize rMatrix R (0 : Fin 4) 3 = Rz at *
    generalize pullU R ![some 0, some 1, some 2, some 0] h.unit = B at *
    generalize pullU R ![some 1, some 0, none, some 1] (rMatrix R (0 : Fin 2) 1) = Q at *
    calc Rz * B * (Rz * Q)⁻¹ = Rz * B * Q⁻¹ * Rz⁻¹ := by group
      _ = B * (Rz * Q⁻¹) * Rz⁻¹ := by rw [← C1.eq]; group
      _ = B * (Q⁻¹ * Rz) * Rz⁻¹ := by rw [C2.inv_left.eq]
      _ = B * Q⁻¹ := by group
  have e' : pull R (fun a : Fin 4 => if a = 0 ∨ a = 3 then none
        else (![some 0, some 1, some 2, some 0] : Fin 4 → Option (Fin 3)) a)
      (h.unit * (pullU R ![some 1, some 0, none] (rMatrix R (0 : Fin 2) 1))⁻¹).val = 1 := by
    rw [← val_pullU, map_mul, map_inv, h.pullU_eq_one _ 0 (by decide), one_mul,
      pullU_pullU_eq R ![some 1, some 0, none] _ ![none, some 0, none, none] (by decide),
      pullU_rMatrix_eq_one R _ (Or.inr (by decide)), inv_one, Units.val_one]
  rw [e, glue_pull_mul_of_isCap R hp (u := 0) (y := 3)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide), e', one_mul]

/-- The folded product `G` of two placed copies of an associator does not change when its two
strands are exchanged. -/
theorem foldG_symm (h : IsAssociator R Φ) : pull R ![some 1, some 0] (foldG Φ) = foldG Φ := by
  have hp : Function.Injective
      (![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] : Fin 4 → Fin 2 × ℕ) := by decide
  have hA : pull R ![some 2, some 2, some 1, some 0] Φ =
      ((pullU R ![some 0, some 0, some 1, some 2] h.unit)⁻¹).val :=
    congrArg Units.val (h.pullU_skew ![some 0, some 0, some 1, some 2]
      ![some 2, some 2, some 1, some 0] (by decide))
  have hB : pull R ![some 2, some 2, some 0, some 1] Φ =
      ((pullU R ![some 0, some 0, some 2, some 1] h.unit)⁻¹).val :=
    congrArg Units.val (h.pullU_skew ![some 0, some 0, some 2, some 1]
      ![some 2, some 2, some 0, some 1] (by decide))
  -- the exchange of the two strands is the gluing of the exchanged product
  have key2 : pull R ![some 1, some 0] (foldG Φ) =
      glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
        (pull R ![some 1, some 0, none, some 2] Φ *
          pull R ![some 2, some 2, some 0, some 1] Φ) := by
    unfold foldG
    rw [pull_glue R (r := ![false, false, true, true]) (r' := ![false, false, true, true])
      (f := ![some 1, some 0, some 3, some 2]) (g := ![some 1, some 0]) hp hp (by decide)
      (by decide), map_mul, pull_pull, pull_pull]
    exact congrArg₂ (fun f g => glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)]
      ![false, false, true, true] (pull R f Φ * pull R g Φ)) (by decide) (by decide)
  -- the gluing of the product is the gluing of the exchanged product
  have key : foldG Φ =
      glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
        (pull R ![some 1, some 0, none, some 2] Φ *
          pull R ![some 2, some 2, some 0, some 1] Φ) := by
    have hsw := congrArg Units.val h.swap_four
    simp only [Units.val_mul] at hsw
    unfold foldG
    rw [hA, hB]
    show glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
      ((pullU R ![some 0, some 1, some 2, none] h.unit).val *
        ((pullU R ![some 0, some 0, some 1, some 2] h.unit)⁻¹).val) = _
    rw [hsw, glue_mul_rMatrix_mul_rMatrix_inv, mul_assoc, mul_assoc,
      glue_rMatrix_mul_pullU_mul h, ← mul_assoc, ← mul_assoc,
      glue_rMatrix_mul_pullU_mul_tripleTwist_inv_mul h]
    rfl
  rw [key2, key]

end StrandChord
