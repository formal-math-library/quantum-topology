import Mathlib.Algebra.PresentedMonoid.Basic

/-!
# Complemented presentations

In a monoid presented by relations `a * θ a b = b * θ b a` that preserve the length and satisfy
the cube condition, an equality `a * X = b * Y` comes from the relation of `a` and `b`.
-/

namespace Canon.Garside

open PresentedMonoid

variable {α : Type*} {rels : FreeMonoid α → FreeMonoid α → Prop}

/-- Common multiples of two generators of length at most `n` factor through the complements. -/
def AtomCancel (rels : FreeMonoid α → FreeMonoid α → Prop) (θ : α → α → PresentedMonoid rels)
    (ℓ : PresentedMonoid rels → ℕ) (n : ℕ) : Prop :=
  ∀ a b X Y, ℓ X < n → of rels a * X = of rels b * Y → ∃ W, X = θ a b * W ∧ Y = θ b a * W

/-- Below the bound a generator cancels on the left. -/
theorem AtomCancel.cancel {θ : α → α → PresentedMonoid rels} {ℓ : PresentedMonoid rels → ℕ}
    {n : ℕ} (h : AtomCancel rels θ ℓ n) {a : α}
    {X Y : PresentedMonoid rels} (hn : ℓ X < n) (e : of rels a * X = of rels a * Y) : X = Y := by
  obtain ⟨W, rfl, rfl⟩ := h a a X Y hn e
  rfl

/-- A word is either empty or begins with a letter. -/
theorem freeMonoid_cases (w : FreeMonoid α) : w = 1 ∨ ∃ a u, w = .of a * u := by
  induction w using FreeMonoid.casesOn with
  | one => exact .inl rfl
  | of_mul a u => exact .inr ⟨a, u, rfl⟩

/-- Equal words have equal first letters and equal remainders. -/
theorem freeMonoid_head {a b : α} {u v : FreeMonoid α} (h : FreeMonoid.of a * u = .of b * v) :
    a = b ∧ u = v := by
  have := congrArg FreeMonoid.toList h
  simpa using this

/-- In a complemented presentation with the cube condition, every common multiple of two
generators factors through their complements; in particular one can cancel a generator on the
left. -/
theorem atom_cancel (θ : α → α → FreeMonoid α)
    (hself : ∀ a, θ a a = 1)
    (hrels : ∀ u v, rels u v → ∃ a b, u = .of a * θ a b ∧ v = .of b * θ b a)
    (ℓ : PresentedMonoid rels → ℕ) (hℓ : ∀ w, ℓ (mk rels w) = w.length)
    (hcube : ∀ n, AtomCancel rels (fun a b => mk rels (θ a b)) ℓ n → ∀ s t u V Z,
      ℓ (mk rels (θ u s) * V) ≤ n → mk rels (θ u s) * V = mk rels (θ u t) * Z →
      ∃ W, mk rels (θ s u) * V = mk rels (θ s t) * W ∧
        mk rels (θ t u) * Z = mk rels (θ t s) * W)
    (n : ℕ) : AtomCancel rels (fun a b => mk rels (θ a b)) ℓ n := by
  induction n with
  | zero => exact fun a b X Y hn => absurd hn (Nat.not_lt_zero _)
  | succ n IH =>
    let Q : FreeMonoid α → FreeMonoid α → Prop := fun w w' =>
      mk rels w = mk rels w' ∧ (w.length ≤ n + 1 → ∀ a b X Y, w = .of a * X → w' = .of b * Y →
        ∃ W, mk rels X = mk rels (θ a b) * W ∧ mk rels Y = mk rels (θ b a) * W)
    have len_eq : ∀ {w w'}, mk rels w = mk rels w' → w.length = w'.length := fun h => by
      simpa [hℓ] using congrArg ℓ h
    have key : ∀ w w', ConGen.Rel rels w w' → Q w w' := by
      intro w w' h
      induction h with
      | of u v h =>
        refine ⟨mk_eq_mk_of_rel h, fun _ a b X Y hu hv => ?_⟩
        obtain ⟨a', b', rfl, rfl⟩ := hrels u v h
        obtain ⟨rfl, rfl⟩ := freeMonoid_head hu
        obtain ⟨rfl, rfl⟩ := freeMonoid_head hv
        exact ⟨1, by simp, by simp⟩
      | refl w =>
        refine ⟨rfl, fun _ a b X Y hu hv => ?_⟩
        obtain ⟨rfl, rfl⟩ := freeMonoid_head (hu.symm.trans hv)
        exact ⟨mk rels X, by simp [hself], by simp [hself]⟩
      | symm _ ih =>
        refine ⟨ih.1.symm, fun hn a b X Y hu hv => ?_⟩
        obtain ⟨W, hW, hW'⟩ := ih.2 (len_eq ih.1 ▸ hn) b a Y X hv hu
        exact ⟨W, hW', hW⟩
      | @trans p q r _ _ ih₁ ih₂ =>
        refine ⟨ih₁.1.trans ih₂.1, fun hn a b X Y hu hv => ?_⟩
        obtain rfl | ⟨c, U, rfl⟩ := freeMonoid_cases q
        · have := len_eq ih₁.1
          simp [hu] at this
        obtain ⟨V, hV, hV'⟩ := ih₁.2 hn a c X U hu rfl
        obtain ⟨Z, hZ, hZ'⟩ := ih₂.2 (len_eq ih₁.1 ▸ hn) c b U Y rfl hv
        have hU : ℓ (mk rels (θ c a) * V) ≤ n := by
          have := len_eq ih₁.1
          rw [← hV', hℓ]
          simp only [FreeMonoid.length_mul, FreeMonoid.length_of] at this
          omega
        obtain ⟨W, h₁, h₂⟩ := hcube n IH a b c V Z hU (hV'.symm.trans hZ)
        exact ⟨W, hV.trans h₁, hZ'.trans h₂⟩
      | @mul p q r s _ _ ih₁ ih₂ =>
        refine ⟨by rw [map_mul, map_mul, ih₁.1, ih₂.1], fun hn a b X Y hu hv => ?_⟩
        have hlen₁ := len_eq ih₁.1
        obtain rfl | ⟨a', U, rfl⟩ := freeMonoid_cases p
        · obtain rfl | ⟨b', V, rfl⟩ := freeMonoid_cases q
          · exact ih₂.2 (by simpa using hn) a b X Y (by simpa using hu) (by simpa using hv)
          · simp at hlen₁; omega
        obtain rfl | ⟨b', V, rfl⟩ := freeMonoid_cases q
        · simp at hlen₁
        rw [mul_assoc] at hu hv
        obtain ⟨rfl, rfl⟩ := freeMonoid_head hu
        obtain ⟨rfl, rfl⟩ := freeMonoid_head hv
        simp only [FreeMonoid.length_mul, FreeMonoid.length_of] at hn
        obtain ⟨W, hW, hW'⟩ := ih₁.2 (by simp; omega) a' b' U V rfl rfl
        exact ⟨W * mk rels r, by rw [map_mul, hW, mul_assoc],
          by rw [map_mul, hW', ih₂.1, mul_assoc]⟩
    intro a b X Y hn h
    induction X with | _ X => ?_
    induction Y with | _ Y => ?_
    rw [of, of, ← map_mul, ← map_mul, mk_eq_mk_iff] at h
    exact (key _ _ h).2 (by rw [hℓ] at hn; simp; omega) a b X Y rfl rfl

end Canon.Garside
