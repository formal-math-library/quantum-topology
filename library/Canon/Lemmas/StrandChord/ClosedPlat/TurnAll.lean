/-
Turning all strands of chord diagrams upside down, and the braid representation of an associator.
-/
import Canon.Lemmas.StrandChord.AllChords
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.ClosuresChords
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.GlueCabling
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.TurnLine
import Canon.Lemmas.StrandChord.ZigzagUnit

/-!
# Turning all strands upside down

Gluing each strand as the only piece of itself, turned, turns a chord diagram upside down with
the sign `-1` to the number of its end points.

* `CompletedChordAlgebra.glue_turnAll_mul`: it is an anti-homomorphism;
  `CompletedChordAlgebra.glue_turnAll_pull`: it commutes with cabling;
  `CompletedChordAlgebra.glue_turnAll_rMatrix`: it fixes the element `R`.
* For associators `Φ`, `Φ₂` such that it sends `Φ` to the inverse of `Φ₂`, `glue_turnAll_zigzag`:
  it sends the zigzag of `Φ` to that of `Φ₂`, `glue_turnAll_left_braidRep`: it sends the image of
  a braid word under `Φ` to the image of the word read backwards under `Φ₂`, with the strands
  moved by the permutation of the braid.
-/

namespace StrandChord

open Diagram

namespace CompletedChordAlgebra

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Turning all strands is an anti-homomorphism. -/
theorem glue_turnAll_mul (x y : CompletedChordAlgebra R ι) :
    glue R (fun a => (a, 0)) (fun _ => true) (x * y) =
      glue R (fun a => (a, 0)) (fun _ => true) y * glue R (fun a => (a, 0)) (fun _ => true) x :=
  glue_mul_of_last_turned (S := Set.univ) (fun _ _ h => (Prod.mk.inj h).1)
    (fun _ _ => ⟨rfl, fun _ hab h => absurd h hab⟩) x
    fun _ => ChordAlgebra.mem_supportedOn_univ _

/-- Turning all strands keeps the unit. -/
theorem glue_turnAll_one :
    glue R (fun a : ι => (a, 0)) (fun _ => true) (1 : CompletedChordAlgebra R ι) = 1 :=
  glue_one (fun _ _ h => (Prod.mk.inj h).1) _

/-- Turning all strands turns powers into powers. -/
theorem glue_turnAll_pow (x : CompletedChordAlgebra R ι) (n : ℕ) :
    glue R (fun a => (a, 0)) (fun _ => true) (x ^ n) =
      glue R (fun a => (a, 0)) (fun _ => true) x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, glue_turnAll_one]
  | succ n ih => rw [pow_succ, glue_turnAll_mul, ih, ← pow_succ']

/-- Turning all strands commutes with cabling. -/
theorem glue_turnAll_pull [Fintype κ] (f : κ → Option ι) (x : CompletedChordAlgebra R ι) :
    glue R (fun a => (a, 0)) (fun _ => true) (pull R f x) =
      pull R f (glue R (fun a => (a, 0)) (fun _ => true) x) :=
  (pull_glue R (fun _ _ h => (Prod.mk.inj h).1) (fun _ _ h => (Prod.mk.inj h).1)
    (fun _ _ h => ⟨h, rfl, rfl⟩) (fun _ k h => ⟨k, h, rfl⟩) x).symm

/-- Turning all strands of a unit and of its inverse gives inverse elements. -/
theorem glue_turnAll_inverse {x : CompletedChordAlgebra R ι} (hx : IsUnit x) :
    glue R (fun a => (a, 0)) (fun _ => true) (Ring.inverse x) =
      Ring.inverse (glue R (fun a => (a, 0)) (fun _ => true) x) := by
  obtain ⟨u, rfl⟩ := hx
  have h1 := congrArg (glue R (fun a => (a, 0)) (fun _ => true)) u.inv_mul
  have h2 := congrArg (glue R (fun a => (a, 0)) (fun _ => true)) u.mul_inv
  rw [glue_turnAll_mul, glue_turnAll_one] at h1 h2
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.mk _ _ h1 h2)).symm

variable [Algebra ℚ R]

/-- Turning all strands fixes half a chord between two different strands. -/
theorem glue_turnAll_halfChord {i j : ι} (hij : i ≠ j) :
    glue R (fun a => (a, 0)) (fun _ => true) (halfChord R i j) = halfChord R i j := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_glue, component_halfChord]
  split_ifs
  · rw [map_smul, ChordAlgebra.glue_of R (fun _ _ h => (Prod.mk.inj h).1),
      glueSign_chord_true hij, one_smul, glue_self_eq_ofRaw, chords_chord hij,
      Finset.image_singleton, Sym2.map_mk, if_pos rfl, if_pos rfl, count_chord hij,
      count_chord hij, if_pos (Or.inl rfl), if_pos (Or.inr rfl), chord_eq_ofRaw hij]
    rfl
  · exact map_zero _

/-- Turning all strands fixes the element `R` between two different strands. -/
theorem glue_turnAll_rMatrix {i j : ι} (hij : i ≠ j) :
    glue R (fun a => (a, 0)) (fun _ => true) (rMatrix R i j).val = (rMatrix R i j).val := by
  show glue R _ _ (GradedCompletion.exp (halfChord R i j)) =
    GradedCompletion.exp (halfChord R i j)
  refine GradedCompletion.ext fun d => ?_
  rw [component_glue, GradedCompletion.component_exp, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, ← component_glue, glue_turnAll_pow, glue_turnAll_halfChord hij]

end CompletedChordAlgebra

open CompletedChordAlgebra SemidirectProduct Braid

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ Φ₂ : CompletedChordAlgebra R (Fin 3)}

/-- When turning all strands sends an associator to the inverse of a second one, it sends the
zigzag of the first to that of the second. -/
theorem glue_turnAll_zigzag (h₂ : IsAssociator R Φ₂)
    (hturn : glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) Φ = Ring.inverse Φ₂) :
    glue R (fun a : Fin 1 => (a, 0)) (fun _ => true) (zigzag R Φ) = zigzag R Φ₂ := by
  have hinv :
      Ring.inverse Φ₂ = pull R (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) Φ₂ := by
    rw [← h₂.val_unit, Ring.inverse_unit]
    rfl
  set q : Fin 3 → Fin 1 × ℕ := ![(0, 0), (0, 1), (0, 2)] with hq
  have e1 : glue R (fun a : Fin 1 => (a, 0)) (fun _ => true) (zigzag R Φ) =
      glue R q ![true, false, true] Φ :=
    CompletedChordAlgebra.glue_glue R (by decide) (fun _ _ h => (Prod.mk.inj h).1) _ _ (by decide)
      (fun _ => Subsingleton.elim _ _)
      (by rw [hq]; decide) (by decide) Φ
  have e2 : glue R q ![false, true, false]
        (glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) Φ) =
      glue R q ![true, false, true] Φ :=
    CompletedChordAlgebra.glue_glue R (fun _ _ h => (Prod.mk.inj h).1) (by decide) _ _ (by decide)
      (fun _ => rfl) (fun _ _ _ hlt => Or.inl hlt) (by decide) Φ
  rw [e1, ← e2, hturn, hinv,
    CompletedChordAlgebra.glue_pull_of_injective (e := Equiv.swap (0 : Fin 3) 2)
      (fun k i => by rw [Option.some_inj, Equiv.symm_apply_eq]; exact eq_comm)
      (by decide)]
  unfold zigzag
  congr 1
  · congr 1 <;> funext s <;> revert s <;> (try rw [hq]) <;> decide

/-- A unit with all its strands turned upside down. -/
noncomputable def turnUnit {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (x : (CompletedChordAlgebra R ι)ˣ) : (CompletedChordAlgebra R ι)ˣ where
  val := glue R (fun a => (a, 0)) (fun _ => true) x.val
  inv := glue R (fun a => (a, 0)) (fun _ => true) x.inv
  val_inv := by rw [← glue_turnAll_mul, x.inv_val, glue_turnAll_one]
  inv_val := by rw [← glue_turnAll_mul, x.val_inv, glue_turnAll_one]

section Braid

variable {n : ℕ}

/-- Turning all strands and moving them back by the permutation, as an anti-homomorphism of the
semidirect product in which the braid representation takes values. -/
noncomputable def turnBraidHom (R : Type*) [CommRing R] (n : ℕ) :
    (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n) →*
      ((CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))ᵐᵒᵖ where
  toFun g := MulOpposite.op ⟨permAut R (Fin n) g.right⁻¹ (turnUnit g.left), g.right⁻¹⟩
  map_one' := by
    refine congrArg MulOpposite.op (SemidirectProduct.ext ?_ (inv_one))
    show permAut R (Fin n) 1⁻¹ (turnUnit 1) = 1
    rw [inv_one, map_one, MulAut.one_apply]
    exact Units.ext glue_turnAll_one
  map_mul' g k := by
    refine congrArg MulOpposite.op (SemidirectProduct.ext ?_ (mul_inv_rev _ _))
    show permAut R (Fin n) (g.right * k.right)⁻¹
        (turnUnit (g.left * permAut R (Fin n) g.right k.left)) =
      permAut R (Fin n) k.right⁻¹ (turnUnit k.left) *
        permAut R (Fin n) k.right⁻¹ (permAut R (Fin n) g.right⁻¹ (turnUnit g.left))
    have e : turnUnit (g.left * permAut R (Fin n) g.right k.left) =
        permAut R (Fin n) g.right (turnUnit k.left) * turnUnit g.left := by
      refine Units.ext ((glue_turnAll_mul _ _).trans ?_)
      exact congrArg (· * _) (glue_turnAll_pull _ _)
    rw [e, map_mul, mul_inv_rev, map_mul, MulAut.mul_apply, MulAut.mul_apply, map_inv _ g.right,
      MulAut.inv_apply_self]

/-- When turning all strands sends an associator to the inverse of a second one, turning sends
the image of a generator of the braid group under the first to the one under the second. -/
theorem turnBraidHom_gen (h : IsAssociator R Φ) (h₂ : IsAssociator R Φ₂)
    (hturn : glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) Φ = Ring.inverse Φ₂)
    (i : Fin (n - 1)) :
    turnBraidHom R n (BraidRep.gen h.unit (rMatrix R (0 : Fin 2) 1) n i) =
      MulOpposite.op (BraidRep.gen h₂.unit (rMatrix R (0 : Fin 2) 1) n i) := by
  set A := pullU R (BraidRep.cab n i.val) h.unit with hA
  set A₂ := pullU R (BraidRep.cab n i.val) h₂.unit with hA₂
  set r := pullU R (BraidRep.pair n i.val) (rMatrix R (0 : Fin 2) 1) with hr
  set s := BraidGroup.adjSwap n i with hs
  have ha : ∀ x, turnBraidHom R n (inl x) = MulOpposite.op (inl (turnUnit x)) := fun x =>
    congrArg MulOpposite.op (SemidirectProduct.ext (by simp) (by simp))
  have hΦ : turnUnit h.unit = h₂.unit⁻¹ :=
    Units.ext (hturn.trans (Ring.inverse_unit h₂.unit))
  have hAt : turnUnit A = A₂⁻¹ := by
    rw [hA, hA₂, ← map_inv, ← hΦ]
    exact Units.ext (glue_turnAll_pull _ _)
  have hrt : turnUnit r = r := by
    rw [hr]
    refine Units.ext ((glue_turnAll_pull _ _).trans ?_)
    rw [glue_turnAll_rMatrix (by decide)]
    rfl
  have hss : s⁻¹ = s := Equiv.swap_inv _ _
  have hsr : permAut R (Fin n) s r = r := by
    conv_rhs => rw [hr, ← h.isBraidingPair.symm]
    rw [hr, permAut_pullU, pullU_pullU]
    refine congrArg (fun f => pullU R f _) (funext fun c => ?_)
    unfold BraidRep.pair
    rw [hs, BraidRep.adjSwap_symm_apply]
    split_ifs <;> first | omega | rfl
  have hmid : turnBraidHom R n (inl r * inr s) = MulOpposite.op (inl r * inr s) := by
    refine congrArg MulOpposite.op (SemidirectProduct.ext ?_ ?_)
    · simp [hrt, hss, hsr]
    · simp [hss]
  unfold BraidRep.gen
  rw [← hA, ← hA₂, ← hr, ← hs, map_mul, map_mul, map_inv, ha, hAt, hmid, ← MulOpposite.op_inv,
    ← MulOpposite.op_mul, ← MulOpposite.op_mul, map_inv, inv_inv, ← mul_assoc]

/-- When turning all strands sends an associator to the inverse of a second one, the turned image
of a braid word under the first is the image of the word read backwards under the second. -/
theorem turnBraidHom_braidRep (h : IsAssociator R Φ) (h₂ : IsAssociator R Φ₂)
    (hturn : glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) Φ = Ring.inverse Φ₂)
    (w : List (Fin (n - 1) × Bool)) :
    turnBraidHom R n (braidRep h n (BraidGroup.mk n (FreeGroup.mk w))) =
      MulOpposite.op (braidRep h₂ n (BraidGroup.mk n (FreeGroup.mk w.reverse))) := by
  induction w with
  | nil =>
    rw [List.reverse_nil, ← FreeGroup.one_eq_mk, map_one, map_one, map_one, map_one,
      MulOpposite.op_one]
  | cons a w ih =>
    have e1 : FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := rfl
    have e2 : FreeGroup.mk (a :: w).reverse = FreeGroup.mk w.reverse * FreeGroup.mk [a] := by
      rw [List.reverse_cons, FreeGroup.mul_mk]
    have hσ : turnBraidHom R n (braidRep h n (BraidGroup.σ a.1)) =
        MulOpposite.op (braidRep h₂ n (BraidGroup.σ a.1)) := by
      unfold braidRep
      rw [braidRepOfPair_σ, braidRepOfPair_σ]
      exact turnBraidHom_gen h h₂ hturn a.1
    have ha : turnBraidHom R n (braidRep h n (BraidGroup.mk n (FreeGroup.mk [a]))) =
        MulOpposite.op (braidRep h₂ n (BraidGroup.mk n (FreeGroup.mk [a]))) := by
      obtain ⟨i, b⟩ := a
      cases b with
      | true => exact hσ
      | false =>
        rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv, map_inv,
          map_inv, map_inv, MulOpposite.op_inv]
        exact congrArg Inv.inv hσ
    rw [e1, e2, map_mul, map_mul, map_mul, map_mul, map_mul, ha, ih, MulOpposite.op_mul]

/-- **Turning all strands of a braid's image.** When turning all strands sends an associator to
the inverse of a second one, it sends the image of a braid word under the first to that of the
word read backwards under the second, with the strands moved by the permutation of the word. -/
theorem glue_turnAll_left_braidRep (h : IsAssociator R Φ) (h₂ : IsAssociator R Φ₂)
    (hturn : glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) Φ = Ring.inverse Φ₂)
    (w : List (Fin (n - 1) × Bool)) :
    glue R (fun a => (a, 0)) (fun _ => true)
        (braidRep h n (BraidGroup.mk n (FreeGroup.mk w))).left.val =
      pull R (fun a => some ((BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))).symm a))
        (braidRep h₂ n (BraidGroup.mk n (FreeGroup.mk w.reverse))).left.val := by
  have e := congrArg (fun g => g.unop.left) (turnBraidHom_braidRep h h₂ hturn w)
  simp only [turnBraidHom, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op] at e
  rw [map_inv, MulAut.inv_def, MulEquiv.symm_apply_eq] at e
  have hp : (braidRep h n (BraidGroup.mk n (FreeGroup.mk w))).right =
      BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) := right_braidRepOfPair _ _ _
  rw [← hp]
  exact congrArg Units.val e

end Braid

end StrandChord
