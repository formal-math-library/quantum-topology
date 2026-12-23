import Canon.Lemmas.TemperleyLieb.GramNondegenerate
import Canon.Lemmas.TemperleyLieb.IdealTop
import Canon.Lemmas.TemperleyLieb.TensorHom
import Canon.Lemmas.TemperleyLieb.TensorUnit
import Canon.Lemmas.TemperleyLieb.GeneratorAlgebra

/-!
# The fusion step for the Jones–Wenzl elements

Wenzl's recursion splits the Jones–Wenzl element on `t + 1` strands with a strand added on its
right, `J`, into two orthogonal idempotents: the Jones–Wenzl element on `t + 2` strands and the
subtracted term `(Δ t / Δ (t + 1)) • (J * e * J)`, where `e` is the last generator. The second
idempotent factors through the Jones–Wenzl element on `t` strands, by a cap and a cup. This is
the decomposition `V (t + 1) ⊗ V 1 = V (t + 2) ⊕ V t` behind the fusion rules.

* `Diagram.cap`, `Diagram.bend_id`, `Diagram.bend_id_flip`, `Diagram.id_tensor_cap_comp_cup`:
  the cap diagram, the bent identity diagram as a cup next to vertical strands, and a cup
  stacked on a cap as the diagram of the last generator;
* `compose_cup_tensorLin_cap`: closing the last strand between a cup and a cap is the partial
  trace;
* `wenzlSummand`, `addStrand_jonesWenzl_eq_add`, `wenzlSummand_mul_jonesWenzl`,
  `jonesWenzl_mul_wenzlSummand`: the two orthogonal summands;
* `ptrace_jonesWenzl_succ`: the partial trace of the Jones–Wenzl element on `t + 1` strands is
  `Δ (t + 1) / Δ t` times the one on `t` strands;
* `fusionCup`, `fusionCap`, `fusionCup_comp_fusionCap`, `fusionCap_comp_fusionCup`: the two
  morphisms between `t` and `t + 2` strands, whose composites are the Jones–Wenzl element on `t`
  strands and the subtracted term.
-/

namespace TemperleyLiebB

open CategoryTheory

section diagram

variable {t : ℕ}

/-- The cap diagram: two bottom points joined to each other, and no top point. -/
def Diagram.cap : Diagram 2 0 :=
  Diagram.cup.flip

/-- The bent identity diagram is a cup to the right of vertical strands. -/
theorem Diagram.bend_id (t : ℕ) :
    (Diagram.id (t + 1)).bend = (Diagram.id t).tensor Diagram.cup := by
  have h := Diagram.comp_tensor_cup (Diagram.id (t + 1))
  rw [Diagram.tensor_id, Diagram.comp_id] at h
  exact h.symm

/-- The reflected bent identity diagram is a cap to the right of vertical strands. -/
theorem Diagram.bend_id_flip (t : ℕ) :
    (Diagram.id (t + 1)).bend.flip = (Diagram.id t).tensor Diagram.cap := by
  rw [Diagram.bend_id, Diagram.flip_tensor, Diagram.flip_id]
  rfl

/-- A cup stacked on a cap, to the right of `t` vertical strands, is the diagram of the last
generator on `t + 2` strands. -/
theorem Diagram.id_tensor_cap_comp_cup (t : ℕ) :
    ((Diagram.id t).tensor Diagram.cap).comp ((Diagram.id t).tensor Diagram.cup) =
      Diagram.cupCap t (Nat.lt_succ_self (t + 1)) := by
  have h1 : Diagram.cap.comp Diagram.cup = ⟨capCup, by decide⟩ := Subtype.ext (by decide)
  rw [Diagram.tensor_comp, Diagram.id_comp, h1]
  apply Subtype.ext
  exact IsCupCapAt.eq (isPairing_tensorPartner (isPairing_idPartner t) isPairing_capCup)
    (isPairing_cupCapPartner t _) (isCupCapAt_capCup.idPartner_tensorPartner t)
    (isCupCapAt_cupCapPartner t _)

/-- Stacking a cup on a cap, to the right of vertical strands, closes no loop. -/
theorem Diagram.id_tensor_cap_loops_cup (t : ℕ) :
    ((Diagram.id t).tensor Diagram.cap).loops ((Diagram.id t).tensor Diagram.cup) = 0 := by
  have h2 : Diagram.cap.loops Diagram.cup = 0 := by decide
  rw [Diagram.loops_tensor, Diagram.loops_id_left, h2]

end diagram

section linear

variable {k : Type*} [CommRing k] {t : ℕ}

/-- Placing a cup to the right of a combination of diagrams is composing it with the bent
identity diagram. -/
theorem tensorLin_single_cup (δ : k) (x : Diagram t t →₀ k) :
    tensorLin x (Finsupp.single Diagram.cup 1) =
      compose δ x (Finsupp.single (Diagram.id (t + 1)).bend 1) := by
  have h := compose_tensorLin δ x (Finsupp.single (Diagram.id t) 1)
    (Finsupp.single (Diagram.id 0) 1) (Finsupp.single Diagram.cup 1)
  rw [compose_id_right, compose_id_left, tensorLin_id_zero, tensorLin_single_single, mul_one,
    ← Diagram.bend_id] at h
  exact h.symm

/-- Placing a cap to the right of a combination of diagrams is composing the reflected bent
identity diagram with it. -/
theorem tensorLin_single_cap (δ : k) (x : Diagram t t →₀ k) :
    tensorLin x (Finsupp.single Diagram.cap 1) =
      compose δ (Finsupp.single (Diagram.id (t + 1)).bend.flip 1) x := by
  have h := compose_tensorLin δ (Finsupp.single (Diagram.id t) 1) x
    (Finsupp.single Diagram.cap 1) (Finsupp.single (Diagram.id 0) 1)
  rw [compose_id_left, compose_id_right, tensorLin_id_zero, tensorLin_single_single, mul_one,
    ← Diagram.bend_id_flip] at h
  exact h.symm

/-- A cap followed by a cup, to the right of vertical strands, is the last generator. -/
theorem compose_bend_id_flip_bend_id (δ : k) (t : ℕ) :
    compose δ (Finsupp.single (Diagram.id (t + 1)).bend.flip (1 : k))
        (Finsupp.single (Diagram.id (t + 1)).bend 1) =
      Finsupp.single (Diagram.cupCap t (Nat.lt_succ_self (t + 1))) 1 := by
  rw [compose_single_single, Diagram.bend_id_flip, Diagram.bend_id,
    Diagram.id_tensor_cap_comp_cup, Diagram.id_tensor_cap_loops_cup, pow_zero, mul_one, mul_one]

/-- Closing a combination of diagrams with a strand added on its right between a cup and a cap
is the partial trace. -/
theorem compose_cup_tensorLin_cap (δ : k) (x y : Diagram t t →₀ k)
    (z : Diagram (t + 1) (t + 1) →₀ k) :
    compose δ (tensorLin x (Finsupp.single Diagram.cup 1))
        (compose δ (tensorLin z (Finsupp.single (Diagram.id 1) 1))
          (tensorLin y (Finsupp.single Diagram.cap 1))) =
      compose δ x (compose δ (ptrace δ t z) y) := by
  rw [tensorLin_single_cup δ, tensorLin_single_cap δ, ptrace_eq_compose, compose_assoc,
    compose_assoc, compose_assoc]

/-- A cap followed by a cup, between two combinations of diagrams with these to their right, is
the last generator on the composite with two strands added. -/
theorem compose_tensorLin_cap_cup (δ : k) (x y : Diagram t t →₀ k) :
    compose δ (tensorLin x (Finsupp.single Diagram.cap 1))
        (tensorLin y (Finsupp.single Diagram.cup 1)) =
      compose δ (Finsupp.single (Diagram.cupCap t (Nat.lt_succ_self (t + 1))) 1)
        (tensorLin (tensorLin (compose δ x y) (Finsupp.single (Diagram.id 1) 1))
          (Finsupp.single (Diagram.id 1) 1)) := by
  rw [tensorLin_single_cap δ, tensorLin_single_cup δ, compose_assoc, ← compose_assoc δ x,
    ← compose_bend_id_tensorLin, ← compose_assoc, compose_bend_id_flip_bend_id]

/-- The composite of a cup morphism and a cap morphism through an idempotent `Z` on `t + 1`
strands with a strand added, for an idempotent `w` on `t` strands that is, up to a unit, the
partial trace of `Z`. -/
theorem compose_cup_cap_eq (δ : k) {w : Diagram t t →₀ k} {Z : Diagram (t + 1) (t + 1) →₀ k}
    (hw : compose δ w w = w) (hZ : compose δ Z Z = Z) {c r : k} (hcr : c * r = 1)
    (hpt : ptrace δ t Z = r • w) :
    compose δ
        (compose δ (tensorLin w (Finsupp.single Diagram.cup 1))
          (tensorLin Z (Finsupp.single (Diagram.id 1) 1)))
        (c • compose δ (tensorLin Z (Finsupp.single (Diagram.id 1) 1))
          (tensorLin w (Finsupp.single Diagram.cap 1))) = w := by
  rw [map_smul, compose_assoc,
    ← compose_assoc δ (tensorLin Z (Finsupp.single (Diagram.id 1) 1)),
    compose_tensorLin, hZ, compose_id_left, compose_cup_tensorLin_cap, hpt,
    LinearMap.map_smul₂, map_smul, hw, hw, smul_smul, hcr, one_smul]

/-- The composite of a cap morphism and a cup morphism through an idempotent `w` on `t`
strands, for `Z` on `t + 1` strands that absorbs `w` with a strand added. -/
theorem compose_cap_cup_eq (δ : k) {w : Diagram t t →₀ k} {Z : Diagram (t + 1) (t + 1) →₀ k}
    (hw : compose δ w w = w)
    (hwZ : compose δ (tensorLin w (Finsupp.single (Diagram.id 1) 1)) Z = Z) (c : k) :
    compose δ
        (c • compose δ (tensorLin Z (Finsupp.single (Diagram.id 1) 1))
          (tensorLin w (Finsupp.single Diagram.cap 1)))
        (compose δ (tensorLin w (Finsupp.single Diagram.cup 1))
          (tensorLin Z (Finsupp.single (Diagram.id 1) 1))) =
      c • compose δ (tensorLin Z (Finsupp.single (Diagram.id 1) 1))
        (compose δ (Finsupp.single (Diagram.cupCap t (Nat.lt_succ_self (t + 1))) 1)
          (tensorLin Z (Finsupp.single (Diagram.id 1) 1))) := by
  rw [LinearMap.map_smul₂, compose_assoc,
    ← compose_assoc δ (tensorLin w (Finsupp.single Diagram.cap 1)),
    compose_tensorLin_cap_cup, hw,
    compose_assoc δ (Finsupp.single (Diagram.cupCap t (Nat.lt_succ_self (t + 1))) 1),
    compose_tensorLin δ (tensorLin w (Finsupp.single (Diagram.id 1) 1)) Z
      (Finsupp.single (Diagram.id 1) 1) (Finsupp.single (Diagram.id 1) 1), hwZ,
    compose_id_left]

/-- A cup morphism built on an idempotent `w` begins with `w`. -/
theorem compose_tensorLin_cup_of_idem (δ : k) {w : Diagram t t →₀ k} (hw : compose δ w w = w)
    (Z : Diagram (t + 2) (t + 2) →₀ k) :
    compose δ w (compose δ (tensorLin w (Finsupp.single Diagram.cup 1)) Z) =
      compose δ (tensorLin w (Finsupp.single Diagram.cup 1)) Z := by
  rw [tensorLin_single_cup δ, ← compose_assoc, ← compose_assoc, hw]

/-- A cap morphism built on an idempotent `w` ends with `w`. -/
theorem compose_tensorLin_cap_of_idem (δ : k) {w : Diagram t t →₀ k} (hw : compose δ w w = w)
    (Z : Diagram (t + 2) (t + 2) →₀ k) (c : k) :
    compose δ (c • compose δ Z (tensorLin w (Finsupp.single Diagram.cap 1))) w =
      c • compose δ Z (tensorLin w (Finsupp.single Diagram.cap 1)) := by
  rw [LinearMap.map_smul₂, tensorLin_single_cap δ, compose_assoc, compose_assoc, hw]

end linear

section algebra

universe u

variable {k : Type u} [CommRing k] {δ : k} {t : ℕ}

variable (k δ) in
/-- The term subtracted in Wenzl's recursion: `(Δ t / Δ (t + 1)) • (J * e * J)`, where `J` is the
Jones–Wenzl element on `t + 1` strands with a strand added on its right and `e` is the last
generator on `t + 2` strands. -/
noncomputable def wenzlSummand (t : ℕ) : TL k δ (t + 2) :=
  ((Polynomial.Chebyshev.S k t).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S k (t + 1)).eval δ)) •
    (TL.addStrand k δ (t + 1) (jonesWenzl k δ (t + 1)) *
      TL.gen k δ t (Nat.lt_succ_self (t + 1)) *
      TL.addStrand k δ (t + 1) (jonesWenzl k δ (t + 1)))

/-- Wenzl's recursion as a decomposition: the Jones–Wenzl element on `t + 1` strands with a
strand added is the Jones–Wenzl element on `t + 2` strands plus the subtracted term. -/
theorem addStrand_jonesWenzl_eq_add (δ : k) (t : ℕ) :
    TL.addStrand k δ (t + 1) (jonesWenzl k δ (t + 1)) =
      jonesWenzl k δ (t + 2) + wenzlSummand k δ t :=
  (sub_add_cancel _ _).symm

/-- The subtracted term of Wenzl's recursion as a difference. -/
theorem wenzlSummand_eq_sub (δ : k) (t : ℕ) :
    wenzlSummand k δ t =
      TL.addStrand k δ (t + 1) (jonesWenzl k δ (t + 1)) - jonesWenzl k δ (t + 2) :=
  (sub_sub_cancel _ _).symm

/-- The Jones–Wenzl element absorbs, on the right, the previous one with a strand added. -/
theorem jonesWenzl_mul_addStrand_jonesWenzl {n : ℕ}
    (hΔ : ∀ j : ℕ, j < n + 1 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    jonesWenzl k δ (n + 1) * TL.addStrand k δ n (jonesWenzl k δ n) = jonesWenzl k δ (n + 1) := by
  rw [jonesWenzl_mul hΔ, TL.eps_addStrand, eps_jonesWenzl, one_smul]

/-- The Jones–Wenzl element absorbs, on the left, the previous one with a strand added. -/
theorem addStrand_jonesWenzl_mul_jonesWenzl {n : ℕ}
    (hΔ : ∀ j : ℕ, j < n + 1 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    TL.addStrand k δ n (jonesWenzl k δ n) * jonesWenzl k δ (n + 1) = jonesWenzl k δ (n + 1) := by
  rw [mul_jonesWenzl hΔ, TL.eps_addStrand, eps_jonesWenzl, one_smul]

/-- The Jones–Wenzl element with a strand added is an idempotent. -/
theorem addStrand_jonesWenzl_mul_self {n : ℕ}
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    TL.addStrand k δ n (jonesWenzl k δ n) * TL.addStrand k δ n (jonesWenzl k δ n) =
      TL.addStrand k δ n (jonesWenzl k δ n) := by
  rw [← TL.addStrand_mul, jonesWenzl_mul_self hΔ]

section Invertible

variable (hΔ : ∀ j : ℕ, j < t + 2 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ))

include hΔ

/-- The subtracted term of Wenzl's recursion is orthogonal to the Jones–Wenzl element. -/
theorem wenzlSummand_mul_jonesWenzl : wenzlSummand k δ t * jonesWenzl k δ (t + 2) = 0 := by
  rw [wenzlSummand_eq_sub, sub_mul, addStrand_jonesWenzl_mul_jonesWenzl hΔ,
    jonesWenzl_mul_self hΔ, sub_self]

/-- The Jones–Wenzl element is orthogonal to the subtracted term of Wenzl's recursion. -/
theorem jonesWenzl_mul_wenzlSummand : jonesWenzl k δ (t + 2) * wenzlSummand k δ t = 0 := by
  rw [wenzlSummand_eq_sub, mul_sub, jonesWenzl_mul_addStrand_jonesWenzl hΔ,
    jonesWenzl_mul_self hΔ, sub_self]

end Invertible

end algebra

section morphisms

universe u

variable {k : Type u} [CommRing k] {δ : k} {t : ℕ}

/-- The partial trace of the Jones–Wenzl element on `t + 1` strands is `Δ (t + 1) / Δ t` times
the Jones–Wenzl element on `t` strands. -/
theorem ptrace_jonesWenzl_succ
    (hΔ : ∀ j : ℕ, j < t + 1 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    ptrace δ t (jonesWenzl k δ (t + 1)) =
      ((Polynomial.Chebyshev.S k (t + 1)).eval δ *
        Ring.inverse ((Polynomial.Chebyshev.S k t).eval δ)) • jonesWenzl k δ t := by
  cases t with
  | zero =>
    have h := ptrace_tensorLin_id δ (Finsupp.single (Diagram.id 0) (1 : k))
    rw [tensorLin_id_id] at h
    refine h.trans ?_
    simp only [Nat.cast_zero, zero_add, Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_one,
      Polynomial.eval_X, Polynomial.eval_one, Ring.inverse_one, mul_one]
    rfl
  | succ t =>
    rw [ptrace_jonesWenzl (fun j hj => hΔ j (by omega))]
    congr 1
    have hu := hΔ (t + 1) (by omega)
    push_cast at hu ⊢
    rw [add_assoc (t : ℤ) 1 1, one_add_one_eq_two, Polynomial.Chebyshev.S_add_two,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, sub_mul, mul_assoc,
      Ring.mul_inverse_cancel _ hu, mul_one]

variable (k δ) in
/-- The morphism from `t` to `t + 2` strands of the fusion step: a cup placed to the right of
the Jones–Wenzl element on `t` strands, followed by the Jones–Wenzl element on `t + 1` strands
with a strand added. -/
noncomputable def fusionCup (t : ℕ) : TLCat.obj k δ t ⟶ TLCat.obj k δ (t + 2) :=
  compose δ
    (tensorLin (jonesWenzl k δ t : Diagram t t →₀ k) (Finsupp.single Diagram.cup 1))
    (tensorLin (jonesWenzl k δ (t + 1) : Diagram (t + 1) (t + 1) →₀ k)
      (Finsupp.single (Diagram.id 1) 1))

variable (k δ) in
/-- The morphism from `t + 2` to `t` strands of the fusion step: `Δ t / Δ (t + 1)` times the
Jones–Wenzl element on `t + 1` strands with a strand added, followed by a cap placed to the
right of the Jones–Wenzl element on `t` strands. -/
noncomputable def fusionCap (t : ℕ) : TLCat.obj k δ (t + 2) ⟶ TLCat.obj k δ t :=
  ((Polynomial.Chebyshev.S k t).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S k (t + 1)).eval δ)) •
    compose δ
      (tensorLin (jonesWenzl k δ (t + 1) : Diagram (t + 1) (t + 1) →₀ k)
        (Finsupp.single (Diagram.id 1) 1))
      (tensorLin (jonesWenzl k δ t : Diagram t t →₀ k) (Finsupp.single Diagram.cap 1))

section Invertible

variable (hΔ : ∀ j : ℕ, j < t + 2 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ))

include hΔ

/-- The cup morphism followed by the cap morphism of the fusion step is the Jones–Wenzl element
on `t` strands. -/
theorem fusionCup_comp_fusionCap :
    fusionCup k δ t ≫ fusionCap k δ t =
      (jonesWenzl k δ t : TLCat.obj k δ t ⟶ TLCat.obj k δ t) := by
  have hu0 := hΔ t (by omega)
  have hu1 := hΔ (t + 1) (by omega)
  refine compose_cup_cap_eq δ (jonesWenzl_mul_self (n := t) (fun j hj => hΔ j (by omega)))
    (jonesWenzl_mul_self (n := t + 1) (fun j hj => hΔ j (by omega)))
    (r := (Polynomial.Chebyshev.S k (t + 1)).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S k t).eval δ)) ?_
    (ptrace_jonesWenzl_succ (t := t) (fun j hj => hΔ j (by omega)))
  push_cast at hu1
  rw [mul_assoc, ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ hu1, one_mul,
    Ring.mul_inverse_cancel _ hu0]

/-- The cap morphism followed by the cup morphism of the fusion step is the subtracted term of
Wenzl's recursion. -/
theorem fusionCap_comp_fusionCup :
    fusionCap k δ t ≫ fusionCup k δ t =
      (wenzlSummand k δ t : TLCat.obj k δ (t + 2) ⟶ TLCat.obj k δ (t + 2)) :=
  compose_cap_cup_eq δ (jonesWenzl_mul_self (n := t) (fun j hj => hΔ j (by omega)))
    (jonesWenzl_mul_addStrand_jonesWenzl (n := t) (fun j hj => hΔ j (by omega))) _

/-- The cup morphism of the fusion step begins with the Jones–Wenzl element on `t` strands. -/
theorem jonesWenzl_comp_fusionCup :
    (jonesWenzl k δ t : TLCat.obj k δ t ⟶ TLCat.obj k δ t) ≫ fusionCup k δ t =
      fusionCup k δ t :=
  compose_tensorLin_cup_of_idem δ (jonesWenzl_mul_self (n := t) (fun j hj => hΔ j (by omega))) _

/-- The cap morphism of the fusion step ends with the Jones–Wenzl element on `t` strands. -/
theorem fusionCap_comp_jonesWenzl :
    fusionCap k δ t ≫ (jonesWenzl k δ t : TLCat.obj k δ t ⟶ TLCat.obj k δ t) =
      fusionCap k δ t :=
  compose_tensorLin_cap_of_idem δ (jonesWenzl_mul_self (n := t) (fun j hj => hΔ j (by omega)))
    _ _

end Invertible

end morphisms

end TemperleyLiebB
