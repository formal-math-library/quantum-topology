import Canon.Other.Proofs.DiagramAlgebra.Stendhal

/-!
# The relations in the algebras of Stendhal diagrams

The defining relations, written for the generators of `T̃^lam`, and the basic properties of the
quotient map to `T^lam`.
-/

noncomputable section

namespace Canon.StendhalAlgebra

universe u v

open Stendhal KLR

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) {ν : I →₀ ℕ}

lemma mk_surjective : Function.Surjective (mk P lam ν) := RingQuot.mkAlgHom_surjective k _

/-- The vertical strands of different triples are orthogonal idempotents. -/
lemma e_mul_e [DecidableEq (Triple ν ℓ)] (w z : Triple ν ℓ) :
    e P lam w * e P lam z = if w = z then e P lam w else 0 := by
  have h := mk_rel P lam ν (Rel.e_mul_e (P := P) (lam := lam) w z)
  rw [map_mul] at h
  split_ifs with hwz
  · exact h.trans (congrArg _ (if_pos hwz))
  · exact h.trans ((congrArg _ (if_neg hwz)).trans (map_zero _))

/-- The vertical strands of a triple form an idempotent. -/
lemma e_mul_self (w : Triple ν ℓ) : e P lam w * e P lam w = e P lam w := by
  classical rw [e_mul_e, if_pos rfl]

/-- The vertical strands of two different triples multiply to zero. -/
lemma e_mul_of_ne {w z : Triple ν ℓ} (h : w ≠ z) : e P lam w * e P lam z = 0 := by
  classical rw [e_mul_e, if_neg h]

/-- The vertical strands of all triples add up to one. -/
lemma sum_e : ∑ w : Triple ν ℓ, e P lam w = 1 := by
  rw [← map_one (mk P lam ν), ← mk_rel P lam ν (Rel.sum_e (P := P) (lam := lam) (ν := ν)), map_sum]
  rfl

/-- There are no dots outside the strands. -/
lemma x_out {a : ℕ} (h : size ν + ℓ ≤ a) : x P lam ν a = 0 :=
  (mk_rel P lam ν (.x_out a h)).trans (map_zero _)

/-- There are no crossings outside the strands. -/
lemma tau_out {a : ℕ} (h : size ν + ℓ ≤ a + 1) : tau P lam ν a = 0 :=
  (mk_rel P lam ν (.tau_out a h)).trans (map_zero _)

/-- A dot keeps the triple. -/
lemma x_mul_e (a : ℕ) (w : Triple ν ℓ) :
    x P lam ν a * e P lam w = e P lam w * x P lam ν a := by
  simpa [x, e] using mk_rel P lam ν (Rel.x_mul_e (P := P) (lam := lam) a w)

/-- A crossing exchanges two neighbouring strands. -/
lemma tau_mul_e (a : ℕ) (w : Triple ν ℓ) :
    tau P lam ν a * e P lam w = e P lam (w.swap a) * tau P lam ν a := by
  simpa [tau, e] using mk_rel P lam ν (Rel.tau_mul_e (P := P) (lam := lam) a w)

/-- Red strands carry no dots. -/
lemma x_red {a : ℕ} {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} (hw : w.1 = l₁ ++ none :: l₂)
    (ha : a = l₁.length) : x P lam ν a * e P lam w = 0 := by
  subst ha
  simpa [x, e] using mk_rel P lam ν (Rel.x_red (P := P) (lam := lam) w l₁ l₂ hw)

/-- Red strands do not cross. -/
lemma tau_red {a : ℕ} {w : Triple ν ℓ} {l₁ l₂ : List (Option I)}
    (hw : w.1 = l₁ ++ none :: none :: l₂) (ha : a = l₁.length) :
    tau P lam ν a * e P lam w = 0 := by
  subst ha
  simpa [tau, e] using mk_rel P lam ν (Rel.tau_red (P := P) (lam := lam) w l₁ l₂ hw)

/-- Dots commute. -/
lemma x_mul_x (a b : ℕ) : x P lam ν a * x P lam ν b = x P lam ν b * x P lam ν a := by
  simpa [x] using mk_rel P lam ν (Rel.x_mul_x (P := P) (lam := lam) (ν := ν) a b)

/-- Distant crossings commute. -/
lemma tau_mul_tau {a b : ℕ} (h : a + 1 < b) :
    tau P lam ν a * tau P lam ν b = tau P lam ν b * tau P lam ν a := by
  simpa [tau] using mk_rel P lam ν (Rel.tau_mul_tau (P := P) (lam := lam) (ν := ν) a b h)

/-- Crossings commute with dots away from them. -/
lemma tau_mul_x {a b : ℕ} (h : b ≠ a) (h' : b ≠ a + 1) :
    tau P lam ν a * x P lam ν b = x P lam ν b * tau P lam ν a := by
  simpa [tau, x] using mk_rel P lam ν (Rel.tau_mul_x (P := P) (lam := lam) (ν := ν) a b h h')

section local_relations

open scoped Classical

variable {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {a : ℕ}

/-- A dot slides up through a crossing from its left foot. -/
lemma tau_mul_x_left {p q : Option I} (hw : w.1 = l₁ ++ p :: q :: l₂) (ha : a = l₁.length) :
    (tau P lam ν a * x P lam ν a - x P lam ν (a + 1) * tau P lam ν a) * e P lam w =
      if p = q ∧ p ≠ none then e P lam w else 0 := by
  subst ha
  simpa [tau, x, e, apply_ite (mk P lam ν)] using
    mk_rel P lam ν (Rel.tau_mul_x_left (P := P) (lam := lam) w l₁ l₂ p q hw)

/-- A dot slides up through a crossing from its right foot. -/
lemma x_mul_tau_left {p q : Option I} (hw : w.1 = l₁ ++ p :: q :: l₂) (ha : a = l₁.length) :
    (x P lam ν a * tau P lam ν a - tau P lam ν a * x P lam ν (a + 1)) * e P lam w =
      if p = q ∧ p ≠ none then e P lam w else 0 := by
  subst ha
  simpa [tau, x, e, apply_ite (mk P lam ν)] using
    mk_rel P lam ν (Rel.x_mul_tau_left (P := P) (lam := lam) w l₁ l₂ p q hw)

/-- Two black strands crossed twice. -/
lemma tau_sq_black {i j : I} (hw : w.1 = l₁ ++ some i :: some j :: l₂) (ha : a = l₁.length) :
    tau P lam ν a * tau P lam ν a * e P lam w =
      evalPair (P.Q i j) (x P lam ν a) (x P lam ν (a + 1)) * e P lam w := by
  subst ha
  simpa [tau, x, e] using
    mk_rel P lam ν (Rel.tau_sq_black (P := P) (lam := lam) w l₁ l₂ i j hw)

/-- A black strand crossed twice with a red one on its right. -/
lemma tau_sq_black_red {i : I} {m : Fin ℓ} (hw : w.1 = l₁ ++ some i :: none :: l₂)
    (hm : redCount l₁ = m) (ha : a = l₁.length) :
    tau P lam ν a * tau P lam ν a * e P lam w = x P lam ν a ^ lam m i * e P lam w := by
  subst ha
  simpa [tau, x, e] using
    mk_rel P lam ν (Rel.tau_sq_black_red (P := P) (lam := lam) w l₁ l₂ i m hw hm)

/-- A black strand crossed twice with a red one on its left. -/
lemma tau_sq_red_black {i : I} {m : Fin ℓ} (hw : w.1 = l₁ ++ none :: some i :: l₂)
    (hm : redCount l₁ = m) (ha : a = l₁.length) :
    tau P lam ν a * tau P lam ν a * e P lam w = x P lam ν (a + 1) ^ lam m i * e P lam w := by
  subst ha
  simpa [tau, x, e] using
    mk_rel P lam ν (Rel.tau_sq_red_black (P := P) (lam := lam) w l₁ l₂ i m hw hm)

/-- The braid relation of three black strands. -/
lemma braid_black {i j l : I} (hw : w.1 = l₁ ++ some i :: some j :: some l :: l₂)
    (ha : a = l₁.length) :
    (tau P lam ν a * tau P lam ν (a + 1) * tau P lam ν a -
        tau P lam ν (a + 1) * tau P lam ν a * tau P lam ν (a + 1)) * e P lam w =
      if i = l then dividedDiff (P.Q i j) (x P lam ν a) (x P lam ν (a + 1)) (x P lam ν (a + 2)) *
        e P lam w else 0 := by
  subst ha
  simpa [tau, x, e, apply_ite (mk P lam ν)] using
    mk_rel P lam ν (Rel.braid_black (P := P) (lam := lam) w l₁ l₂ i j l hw)

/-- The braid relation of two black strands with a red one between them. -/
lemma braid_red_middle {i l : I} {m : Fin ℓ} (hw : w.1 = l₁ ++ some i :: none :: some l :: l₂)
    (hm : redCount l₁ = m) (ha : a = l₁.length) :
    (tau P lam ν a * tau P lam ν (a + 1) * tau P lam ν a -
        tau P lam ν (a + 1) * tau P lam ν a * tau P lam ν (a + 1)) * e P lam w =
      if i = l then (∑ c ∈ Finset.range (lam m i), x P lam ν a ^ c *
        x P lam ν (a + 2) ^ (lam m i - 1 - c)) * e P lam w else 0 := by
  subst ha
  simpa [tau, x, e, apply_ite (mk P lam ν)] using
    mk_rel P lam ν (Rel.braid_red_middle (P := P) (lam := lam) w l₁ l₂ i l m hw hm)

/-- The braid relation with a red strand on one side. -/
lemma braid_red_outer {p q r : Option I} (hw : w.1 = l₁ ++ p :: q :: r :: l₂)
    (h : p = none ∨ r = none) (ha : a = l₁.length) :
    (tau P lam ν a * tau P lam ν (a + 1) * tau P lam ν a -
        tau P lam ν (a + 1) * tau P lam ν a * tau P lam ν (a + 1)) * e P lam w = 0 := by
  subst ha
  simpa [tau, e] using
    mk_rel P lam ν (Rel.braid_red_outer (P := P) (lam := lam) w l₁ l₂ p q r hw h)

end local_relations

/-- Everything is made from the generators by sums and products. -/
lemma induction {motive : StendhalAlgebra P lam ν → Prop}
    (algebraMap : ∀ r, motive (algebraMap k (StendhalAlgebra P lam ν) r))
    (e : ∀ w, motive (e P lam w)) (x : ∀ a, motive (x P lam ν a))
    (tau : ∀ a, motive (tau P lam ν a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) (r : StendhalAlgebra P lam ν) :
    motive r := by
  obtain ⟨c, rfl⟩ := mk_surjective P lam r
  induction c using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap r
  | grade1 g => match g with
    | .e w => exact e w
    | .x a => exact x a
    | .tau a => exact tau a
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

end Canon.StendhalAlgebra

namespace Canon.TensorProductAlgebra

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) {ν : I →₀ ℕ}

/-- Every element of `T^lam` comes from `T̃^lam`. -/
lemma ofStendhal_surjective : Function.Surjective (ofStendhal P lam ν) :=
  RingQuot.mkAlgHom_surjective k _

variable {P lam}

/-- An algebra map on `T̃^lam` that kills the violated triples descends to `T^lam`. -/
def descend {A : Type*} [Semiring A] [Algebra k A] (f : StendhalAlgebra P lam ν →ₐ[k] A)
    (hf : ∀ w : Stendhal.Triple ν ℓ, w.IsViolated → f (StendhalAlgebra.e P lam w) = 0) :
    TensorProductAlgebra P lam ν →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨f, by rintro _ _ ⟨w, hw, rfl, rfl⟩; rw [hf w hw, map_zero]⟩

@[simp] lemma descend_ofStendhal {A : Type*} [Semiring A] [Algebra k A]
    (f : StendhalAlgebra P lam ν →ₐ[k] A)
    (hf : ∀ w : Stendhal.Triple ν ℓ, w.IsViolated → f (StendhalAlgebra.e P lam w) = 0)
    (r : StendhalAlgebra P lam ν) : descend f hf (ofStendhal P lam ν r) = f r :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _

end Canon.TensorProductAlgebra

end
