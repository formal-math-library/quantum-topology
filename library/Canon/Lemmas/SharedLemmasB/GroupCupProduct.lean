import Canon.AlgebraicTopology.CochainCup
import Canon.FurtherTheory.GroupCup
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Cup products of group cochains and of the nerve

An `n`-cochain of a group is a function of `n` elements of the group, hence a function on the
`n`-simplices of the nerve of the group. When the group acts trivially on the second module of
coefficients, the cup product of group cochains is the cup product of these cochains of the nerve,
up to Brown's sign.
-/

open CategoryTheory Simplicial AlgebraicTopology TensorProduct

namespace SharedLemmasB

variable {Γ : Type} [Group Γ]

/-- The group elements along the edges of a simplex of the nerve of a group. -/
def nerveEdges {n : ℕ} (s : nerve (SingleObj Γ) _⦋n⦌) (i : Fin n) : Γ :=
  s.map (homOfLE i.castSucc_le_succ)

/-- The edges of the image of a simplex under an operator are the elements that the simplex has
between the images of the vertices. -/
theorem nerveEdges_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : nerve (SingleObj Γ) _⦋n⦌) (i : Fin m)
    (j : Fin n) (h₀ : f i.castSucc = j.castSucc) (h₁ : f i.succ = j.succ) :
    nerveEdges ((nerve (SingleObj Γ)).map f.op s) i = nerveEdges s j := by
  have key : ∀ {a b a' b' : Fin (n + 1)} (u : a ⟶ b) (v : a' ⟶ b'), a = a' → b = b' →
      (s.map u : Γ) = s.map v := by
    rintro a b _ _ u v rfl rfl
    exact congrArg (fun w : a ⟶ b => (s.map w : Γ)) (Subsingleton.elim u v)
  exact key _ _ h₀ h₁

/-- The cup product of the cochains of the nerve that two group cochains give is `(-1) ^ (p * q)`
times the cochain that their cup product gives, when the group acts trivially on the coefficients
of the second one. -/
theorem cochainCup_nerveEdges {k : Type} [CommRing k] (A B : Rep k Γ) (hB : ∀ g, B.ρ g = 1)
    {p q : ℕ} (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B) (s : nerve (SingleObj Γ) _⦋p + q⦌) :
    cochainCup (TensorProduct.mk k A B) p q (fun t => u (nerveEdges t)) (fun t => v (nerveEdges t))
        s = (-1 : k) ^ (p * q) • FurtherTheory.groupCup A B u v (nerveEdges s) := by
  have h₁ : nerveEdges ((nerve (SingleObj Γ)).map (frontFace p (p + q)).op s) =
      fun i => nerveEdges s (Fin.castAdd q i) :=
    funext fun i => nerveEdges_map _ s i _
      (Fin.ext (min_eq_left (by simp; omega))) (Fin.ext (min_eq_left (by simp; omega)))
  have h₂ : nerveEdges ((nerve (SingleObj Γ)).map (backFace q (p + q)).op s) =
      fun j => nerveEdges s (Fin.natAdd p j) :=
    funext fun j => nerveEdges_map _ s j _
      (Fin.ext (show p + q - (q - j) = p + j by omega))
      (Fin.ext (show p + q - (q - (j + 1)) = p + j + 1 by omega))
  rw [FurtherTheory.groupCup, hB, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul,
    ← h₁, Module.End.one_apply, ← h₂]
  rfl

end SharedLemmasB
