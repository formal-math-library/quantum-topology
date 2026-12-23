/-
Coloured braids and straight strands added on the left: a braid drawn on the last letters of a
word, beside vertical strands on the first letters.
-/
import Canon.Lemmas.Tangle.ColouredBraidStab
import Canon.Lemmas.Braid.GammaGroup.Shift

/-!
# Coloured braids on a block of strands

A braid on `n` strands, performed on the strands after the first `s` strands of a braid on more
strands, acts on a morphism that begins with vertical strands on `s` letters as it acts on the
second part of the morphism (`TangleB.FT.braidAction_prepend`). So a pure braid moved `s` places
to the right and drawn on a word is the braid drawn on the last letters of the word beside the
straight strands on the first `s` letters (`TangleB.FT.colouredBraid_shiftHom`).
-/

open CategoryTheory MonoidalCategory

namespace TangleB.FT

/-- Whiskering `g` on the left by the word `x` and then by the letter `a` is whiskering `g` on the
left by the word `a :: x`. -/
theorem whiskerLeft_whiskerLeft_cons (a : Bool) (x : List Bool) {v w : List Bool}
    (g : of v ⟶ of w) :
    (of [a] ◁ (of x ◁ g) : of (a :: (x ++ v)) ⟶ of (a :: (x ++ w))) = of (a :: x) ◁ g :=
  ((tensor_whiskerLeft (of [a]) (of x) g).trans
    ((Category.id_comp _).trans (Category.comp_id _))).symm

/-- The crossing of two neighbouring strands of the word `v`, in a longer word `x ++ v`, is the
crossing in `v` beside the vertical strands on `x`. -/
theorem crossAt_prepend (p : Bool) : ∀ (x : List Bool) (i : ℕ) (v : List Bool),
    (⟨swapAt (i + x.length) (x ++ v), crossAt p (i + x.length) (x ++ v)⟩ :
        Σ w : List Bool, (of (x ++ v) ⟶ of w)) =
      ⟨x ++ swapAt i v, (of x ◁ crossAt p i v : of (x ++ v) ⟶ of (x ++ swapAt i v))⟩
  | [], i, v => by
    refine congrArg (Sigma.mk (swapAt i v)) ?_
    exact ((id_whiskerLeft (crossAt p i v)).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  | a :: x, i, v => by
    have h' := congrArg (consOut a) (crossAt_prepend p x i v)
    refine h'.trans ?_
    refine congrArg (Sigma.mk (a :: (x ++ swapAt i v))) ?_
    exact whiskerLeft_whiskerLeft_cons a x (crossAt p i v)

/-- A morphism into a word of `n` letters, beside the vertical strands on the word `x` on its
left. -/
noncomputable def WordHom.prepend {u : FT} {n N : ℕ} (x : List Bool) (h : n + x.length = N)
    (y : WordHom u n) : WordHom (of x ⊗ u) N :=
  ⟨⟨x ++ y.1.1, by rw [List.length_append, y.1.2, Nat.add_comm, h]⟩,
    (of x ◁ y.2 : of x ⊗ u ⟶ of (x ++ y.1.1))⟩

variable {u : FT} {n N : ℕ}

/-- A braid read on more strands, by a homomorphism that raises the index of every generator by
the length of the word `x`, acts on a morphism beside vertical strands on `x` on its left as the
braid acts on the morphism. -/
theorem braidAction_prepend (φ : Braid.BraidGroup n →* Braid.BraidGroup N) (x : List Bool)
    (hφ : ∀ i : Fin (n - 1), ∃ h : i.val + x.length < N - 1, φ (Braid.BraidGroup.σ i) =
      Braid.BraidGroup.σ ⟨i.val + x.length, h⟩)
    (h : n + x.length = N) (β : Braid.BraidGroup n) (y : WordHom u n) :
    braidAction (of x ⊗ u) N (φ β) (y.prepend x h) = (braidAction u n β y).prepend x h := by
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction generalizing y with
  | mem b hb =>
    obtain ⟨i, rfl⟩ := hb
    obtain ⟨hi, hσ⟩ := hφ i
    rw [hσ, braidAction_σ, braidAction_σ]
    refine WordHom.ext_of_eq ?_
    have h1 := congrArg (fun z : Σ w : List Bool, (of (x ++ y.1.1) ⟶ of w) =>
      (⟨z.1, (of x ◁ y.2 : of x ⊗ u ⟶ of (x ++ y.1.1)) ≫ z.2⟩ :
        Σ w : List Bool, (of x ⊗ u ⟶ of w)))
      (crossAt_prepend true x i.val y.1.1)
    refine h1.trans ?_
    exact congrArg (Sigma.mk (x ++ swapAt i.val y.1.1))
      (MonoidalCategory.whiskerLeft_comp (of x) y.2 (crossAt true i.val y.1.1)).symm
  | one => simp
  | mul a b _ _ iha ihb =>
    rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihb, iha]
  | inv a _ iha =>
    apply (braidAction (of x ⊗ u) N (φ a)).injective
    rw [iha, map_inv, map_inv, map_inv]
    simp

/-- A pure braid performed on the strands after the first strands, drawn on a word that begins
with the letters `x`, is the braid drawn on the last letters beside the straight strands on
`x`. -/
theorem colouredBraid_shiftHom (x v : List Bool) (hv : v.length = n) (hx : (x ++ v).length = N)
    (hN : x.length + n ≤ N) (β : ↥(Braid.PureBraidGroup n)) :
    colouredBraid (x ++ v) hx ⟨Braid.BraidGroup.shiftHom x.length hN β.1,
        Braid.shiftHom_mem_pureBraidGroup x.length hN β.2⟩ =
      (of x ◁ colouredBraid v hv β : of (x ++ v) ⟶ of (x ++ v)) := by
  refine colouredBraid_eq (x ++ v) hx _ ?_
  have hN' : n + x.length = N := by
    rw [← hv, Nat.add_comm, ← List.length_append]
    exact hx
  have h1 := braidAction_prepend (u := of v) (Braid.BraidGroup.shiftHom x.length hN) x
    (fun i => ⟨by have := i.isLt; omega, by
      rw [Braid.BraidGroup.shiftHom_σ]
      exact congrArg Braid.BraidGroup.σ (Fin.ext (Nat.add_comm _ _))⟩) hN' β.1
    ⟨⟨v, hv⟩, 𝟙 (of v)⟩
  rw [braidAction_id] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · refine congrArg (fun z => braidAction (of (x ++ v)) N
      (Braid.BraidGroup.shiftHom x.length hN β.1) z) ?_
    exact WordHom.ext_of_eq (congrArg (Sigma.mk (x ++ v))
      (MonoidalCategory.whiskerLeft_id (of x) (of v)).symm)
  · rfl

end TangleB.FT
