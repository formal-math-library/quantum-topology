/-
The folds of two placed copies of an associator factor through the folds of one copy.
-/
import Canon.Lemmas.StrandChord.Zigzag
import Canon.Lemmas.StrandChord.AssociatorPull
import Canon.Lemmas.StrandChord.GlueSlide
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GlueCap

/-!
# The folds `G` and `φ` of an associator as products

The elements `G` and `φ` on two strands are glued from products of two placed copies of `Φ` on
four strands.  Sliding end points past a cabled block turns each of them into a product of two
glued elements.

* `StrandChord.foldG_eq`: `G = κ * ω`, for every `Φ`.
* `StrandChord.foldPhi_eq`: `φ = ω' * κ'`, for an associator `Φ`.  The pentagon and skew
  symmetry rewrite the product under the gluing as `Φ^{(au),y,z} * Φ^{y,u,a} * Φ^{z,(uy),a}`;
  the last factor is cabled along the strands `u`, `y` that the gluing joins by a cup and
  disappears, and the other two slide apart.
* `StrandChord.glue_capFold_pull_mul`: on elements cabled so that the strands `a`, `u` come
  from one strand and the strands `y`, `z` do not, the gluing of `G` reverses products.
-/

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

omit [Algebra ℚ R] in
/-- `G = κ * ω`: the factor `Φ^{z,y,(au)}`, cabled along the strands `a`, `u`, slides out of the
gluing of `Φ^{a,u,y} * Φ^{z,y,(au)}`. -/
theorem foldG_eq (Φ : CompletedChordAlgebra R (Fin 3)) :
    foldG Φ = foldKappa Φ * capFold R Φ := by
  have hp : Function.Injective
      (![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] : Fin 4 → Fin 2 × ℕ) := by decide
  have h1 : glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
      (pull R ![some 0, some 1, some 2, none] Φ) = capFold R Φ := by
    have e1 : (fun s : Fin 3 => (![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] :
        Fin 4 → Fin 2 × ℕ) s.castSucc) = ![((0 : Fin 2), 0), (1, 0), (1, 1)] := by
      funext s
      fin_cases s <;> rfl
    have e2 : (fun s : Fin 3 => (![false, false, true, true] : Fin 4 → Bool) s.castSucc) =
        ![false, false, true] := by
      funext s
      fin_cases s <;> rfl
    rw [glue_pull_of_injective (e := Fin.castSucc) (by decide) hp, e1, e2]
    rfl
  unfold foldG foldKappa
  rw [← h1]
  refine glue_mul_of_cable_first hp (C := {0, 1}) (S := {0, 1, 2}) (U := {2, 3})
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · refine (supportedOn_pull _ Φ).mono ?_
    intro a ha
    fin_cases a <;> simp_all
  · refine (supportedOn_pull _ Φ).mono ?_
    intro a ha
    fin_cases a <;> simp
  · have h := commutesOn_pull (R := R)
      (![some 2, some 2, some 1, some 0] : Fin 4 → Option (Fin 3)) 2 Φ
    convert h using 1
    ext a
    fin_cases a <;> simp

/-- `φ = ω' * κ'` for an associator: by the pentagon and skew symmetry the product under the
gluing is `Φ^{(au),y,z} * Φ^{y,u,a} * Φ^{z,(uy),a}`, whose last factor disappears at the cup
that joins `u` and `y`, and whose first factor slides out. -/
theorem foldPhi_eq (h : IsAssociator R Φ) : foldPhi Φ = cupFold R Φ * foldKappa' Φ := by
  have hp : Function.Injective
      (![((0 : Fin 2), 1), (1, 1), (1, 0), (0, 0)] : Fin 4 → Fin 2 × ℕ) := by decide
  have hpent := h.pull_pentagon (κ := Fin 4) (fun c => some c)
    (f₁ := ![none, some 0, some 1, some 2]) (f₂ := ![some 0, some 1, some 1, some 2])
    (f₃ := ![some 0, some 1, some 2, none]) (f₄ := ![some 0, some 1, some 2, some 2])
    (f₅ := ![some 0, some 0, some 1, some 2]) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hA1 : pull R ![some 2, some 1, some 0, some 0] Φ *
      pull R ![some 0, some 1, some 2, some 2] Φ = 1 := h.pull_swap_mul (by decide)
  have hP3 : pull R ![some 0, some 1, some 2, none] Φ *
      pull R ![some 2, some 1, some 0, none] Φ = 1 := h.mul_pull_swap (by decide)
  have hP2 : pull R ![some 0, some 1, some 1, some 2] Φ *
      pull R ![some 2, some 1, some 1, some 0] Φ = 1 := h.mul_pull_swap (by decide)
  have key : pull R ![some 2, some 1, some 0, some 0] Φ *
      pull R ![none, some 0, some 1, some 2] Φ =
      pull R ![some 0, some 0, some 1, some 2] Φ * pull R ![some 2, some 1, some 0, none] Φ *
        pull R ![some 2, some 1, some 1, some 0] Φ := by
    calc pull R ![some 2, some 1, some 0, some 0] Φ * pull R ![none, some 0, some 1, some 2] Φ
        = pull R ![some 2, some 1, some 0, some 0] Φ * (pull R ![none, some 0, some 1, some 2] Φ *
            (pull R ![some 0, some 1, some 1, some 2] Φ *
              (pull R ![some 0, some 1, some 2, none] Φ *
                pull R ![some 2, some 1, some 0, none] Φ) *
              pull R ![some 2, some 1, some 1, some 0] Φ)) := by
          rw [hP3, mul_one, hP2, mul_one]
      _ = pull R ![some 2, some 1, some 0, some 0] Φ * (pull R ![none, some 0, some 1, some 2] Φ *
            pull R ![some 0, some 1, some 1, some 2] Φ *
              pull R ![some 0, some 1, some 2, none] Φ) *
            pull R ![some 2, some 1, some 0, none] Φ *
              pull R ![some 2, some 1, some 1, some 0] Φ := by
          simp only [mul_assoc]
      _ = pull R ![some 0, some 0, some 1, some 2] Φ * pull R ![some 2, some 1, some 0, none] Φ *
            pull R ![some 2, some 1, some 1, some 0] Φ := by
          rw [hpent, ← mul_assoc (pull R ![some 2, some 1, some 0, some 0] Φ), hA1, one_mul]
  have hc : Diagram.IsCup (![((0 : Fin 2), 1), (1, 1), (1, 0), (0, 0)] : Fin 4 → Fin 2 × ℕ)
      ![false, false, true, true] 1 2 :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have h1 : glue R ![((0 : Fin 2), 1), (1, 1), (1, 0), (0, 0)] ![false, false, true, true]
      (pull R ![some 2, some 1, some 0, none] Φ) = cupFold R Φ := by
    have e1 : (fun s : Fin 3 => (![((0 : Fin 2), 1), (1, 1), (1, 0), (0, 0)] :
        Fin 4 → Fin 2 × ℕ) ((![2, 1, 0] : Fin 3 → Fin 4) s)) =
        ![((1 : Fin 2), 0), (1, 1), (0, 1)] := by
      funext s
      fin_cases s <;> rfl
    have e2 : (fun s : Fin 3 => (![false, false, true, true] : Fin 4 → Bool)
        ((![2, 1, 0] : Fin 3 → Fin 4) s)) = ![true, false, false] := by
      funext s
      fin_cases s <;> rfl
    have e3 : (fun s : Fin 3 => (![((0 : Fin 2), 0), (1, 1), (1, 0)] : Fin 3 → Fin 2 × ℕ)
        (Equiv.swap (0 : Fin 3) 2 s)) = ![((1 : Fin 2), 0), (1, 1), (0, 0)] := by
      funext s
      fin_cases s <;> rfl
    have e4 : (fun s : Fin 3 => (![false, false, true] : Fin 3 → Bool)
        (Equiv.swap (0 : Fin 3) 2 s)) = ![true, false, false] := by
      funext s
      fin_cases s <;> rfl
    unfold cupFold permute
    rw [glue_pull_of_injective (e := (![2, 1, 0] : Fin 3 → Fin 4)) (by decide) hp, e1, e2,
      glue_pull_of_injective (e := (Equiv.swap (0 : Fin 3) 2 : Fin 3 → Fin 3))
        (f := fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) (by decide) (by decide), e3, e4]
    exact glue_congr_of_supportedOn (by decide) (by decide) (S := Set.univ) (by decide)
      (by decide) (by decide) fun d => ChordAlgebra.mem_supportedOn_univ _
  unfold foldPhi foldKappa'
  rw [key, glue_mul_pull_of_isCup R hp hc (f := ![some 2, some 1, some 1, some 0]) rfl,
    h.pull_eq_one (fun a : Fin 4 => if a = 1 ∨ a = 2 then none
      else (![some 2, some 1, some 1, some 0] : Fin 4 → Option (Fin 3)) a) 1 (by decide),
    mul_one, ← h1]
  refine glue_mul_of_cable_last hp (C := {0, 1}) (S := {0, 1, 2}) (U := {2, 3})
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · refine (supportedOn_pull _ Φ).mono ?_
    intro a ha
    fin_cases a <;> simp_all
  · refine (supportedOn_pull _ Φ).mono ?_
    intro a ha
    fin_cases a <;> simp
  · have h := commutesOn_pull (R := R)
      (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) 0 Φ
    convert h using 1
    ext a
    fin_cases a <;> simp

section Anti

variable {ι₀ : Type*} [DecidableEq ι₀]

omit [Algebra ℚ R] in
/-- The gluing of `foldG`, on elements cabled so that the first two of the four strands come
from one strand and the last two do not, reverses products. -/
theorem glue_capFold_pull_mul (f : Fin 4 → Option ι₀) (c : ι₀) (h0 : f 0 = some c)
    (h1 : f 1 = some c) (h2 : f 2 ≠ some c) (h3 : f 3 ≠ some c)
    (x y : CompletedChordAlgebra R ι₀) :
    glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
        (pull R f (x * y)) =
      glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true] (pull R f y) *
        glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
          (pull R f x) := by
  have hp : Function.Injective
      (![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] : Fin 4 → Fin 2 × ℕ) := by decide
  rw [map_mul]
  refine glue_mul_of_cable_first hp (C := {0, 1}) (S := Set.univ) (U := {2, 3})
    (by decide) (by decide) (by decide) (by decide)
    (fun d => ChordAlgebra.mem_supportedOn_univ _)
    (fun d => ChordAlgebra.supportedOn_mono (fun a _ => by fin_cases a <;> simp)
      (ChordAlgebra.mem_supportedOn_univ _)) ?_
  have h := commutesOn_pull (R := R) f c y
  convert h using 1
  ext a
  fin_cases a <;> simp [h0, h1, h2, h3]

end Anti

end StrandChord
