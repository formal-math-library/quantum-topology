/-
On a word whose letters are all `true`, the pure braids drawn in the category of framed tangles
are the images of the braids under the braid group representation on the tensor powers of the
one-letter word.
-/
import Canon.Lemmas.Tangle.ColouredBraid
import Canon.BraidRep.Basic

/-!
# Coloured braids on a one-coloured word

In the category `TangleB.FT` of framed tangles the tensor power `BraidRep.tensorPow (of [true]) n`
of the one-letter word `[true]` is the word of `n` letters `true`. On this word the crossing of
the strands in the places `i` and `i + 1` is the generator `BraidRep.gen (of [true]) _ i` of the
braid group representation, so the action of a braid on the morphisms into the word is
composition with its image under `BraidRep.rep`, and a pure braid drawn on the word is that
image.

## Main results

* `TangleB.FT.braidAction_tensorPow`: every braid acts on the morphisms into the tensor power of
  `[true]` by composition with its image under the braid group representation.
* `TangleB.FT.colouredBraid_replicate_eq_rep`: a pure braid drawn on the word of `n` letters
  `true` is its image under the braid group representation.
-/

open CategoryTheory MonoidalCategory

namespace BraidRep

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The first generator braids the first two tensor factors. -/
theorem gen_zero (X : C) (n : ℕ) : gen X (n + 1) 0 = braidFirst X (tensorPow X n) :=
  rfl

/-- The later generators are the generators of the tensor power with one factor less, beside the
first factor. -/
theorem gen_succ (X : C) (n : ℕ) (j : Fin n) :
    gen X (n + 1) j.succ = whiskerLeftIso X (gen X n j) :=
  rfl

end BraidRep

namespace TangleB.FT

/-- On the tensor power of the one-letter word `[true]`, the crossing of the strands in the
places `i` and `i + 1` keeps the word and is the generator `i` of the braid group
representation. -/
theorem swapAt_crossAt_tensorPow : ∀ (m : ℕ) (i : Fin m),
    (⟨swapAt i.val (BraidRep.tensorPow (C := FT) (of [true]) (m + 1)),
        crossAt true i.val (BraidRep.tensorPow (C := FT) (of [true]) (m + 1))⟩ :
      Σ w : List Bool, (of (BraidRep.tensorPow (C := FT) (of [true]) (m + 1)) ⟶ of w)) =
      ⟨BraidRep.tensorPow (C := FT) (of [true]) (m + 1), (BraidRep.gen (of [true]) m i).hom⟩
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.cases with
    | zero =>
      rw [BraidRep.gen_zero, BraidRep.braidFirst_hom]
      refine congrArg (Sigma.mk (true :: true :: BraidRep.tensorPow (C := FT) (of [true]) m)) ?_
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | succ j =>
      rw [BraidRep.gen_succ]
      exact congrArg (consOut true) (swapAt_crossAt_tensorPow m j)

/-- Every braid acts on the morphisms into the tensor power of the one-letter word `[true]` by
composition with its image under the braid group representation. -/
theorem braidAction_tensorPow (u : FT) (n : ℕ)
    (h : (BraidRep.tensorPow (C := FT) (of [true]) n : List Bool).length = n)
    (b : Braid.BraidGroup n) (f : u ⟶ of (BraidRep.tensorPow (C := FT) (of [true]) n)) :
    braidAction u n b ⟨⟨BraidRep.tensorPow (C := FT) (of [true]) n, h⟩, f⟩ =
      ⟨⟨BraidRep.tensorPow (C := FT) (of [true]) n, h⟩,
        f ≫ (BraidRep.rep (of [true]) n b).hom⟩ := by
  have hb : b ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top b
  induction hb using Subgroup.closure_induction generalizing f with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [braidAction_σ]
    cases n with
    | zero => exact i.elim0
    | succ m =>
      have hrep : BraidRep.rep (of [true]) (m + 1) (Braid.BraidGroup.σ i) =
          BraidRep.gen (of [true]) m i :=
        Braid.BraidGroup.lift_σ (n := m + 1) (BraidRep.gen (of [true]) m)
          (BraidRep.gen_comm (of [true]) m) (BraidRep.gen_braid (of [true]) m) i
      rw [hrep]
      refine WordHom.ext_of_eq ?_
      exact congrArg
        (fun z : Σ w : List Bool, (of (BraidRep.tensorPow (C := FT) (of [true]) (m + 1)) ⟶ of w) =>
          (⟨z.1, f ≫ z.2⟩ : Σ w : List Bool, (u ⟶ of w))) (swapAt_crossAt_tensorPow m i)
  | one =>
    rw [map_one, map_one]
    exact congrArg (Sigma.mk _) (Category.comp_id f).symm
  | mul a b _ _ iha ihb =>
    rw [map_mul, Equiv.Perm.mul_apply, ihb, iha, map_mul]
    exact congrArg (Sigma.mk _) (Category.assoc _ _ _)
  | inv a _ iha =>
    apply (braidAction u n a).injective
    rw [iha, map_inv, map_inv]
    refine (Equiv.apply_symm_apply (braidAction u n a) _).trans ?_
    refine congrArg (Sigma.mk _) ?_
    rw [Category.assoc]
    exact ((congrArg (fun g => f ≫ g) (Iso.inv_hom_id _)).trans (Category.comp_id f)).symm

/-- A pure braid drawn on the tensor power of the one-letter word `[true]` is its image under the
braid group representation. -/
theorem colouredBraid_tensorPow (n : ℕ)
    (h : (BraidRep.tensorPow (C := FT) (of [true]) n : List Bool).length = n)
    (β : ↥(Braid.PureBraidGroup n)) :
    colouredBraid (BraidRep.tensorPow (C := FT) (of [true]) n) h β =
      (BraidRep.rep (of [true]) n β.1).hom :=
  colouredBraid_eq _ h β ((braidAction_tensorPow _ n h β.1 (𝟙 _)).trans
    (congrArg (Sigma.mk _) (Category.id_comp _)))

/-- On a word whose letters are all `true`, a pure braid drawn on the word is its image under the
braid group representation on the tensor power of the one-letter word `[true]`. -/
theorem colouredBraid_replicate_eq_rep (n : ℕ) (h : (List.replicate n true).length = n)
    (e : BraidRep.tensorPow (of [true]) n = of (List.replicate n true))
    (β : ↥(Braid.PureBraidGroup n)) :
    colouredBraid (List.replicate n true) h β =
      eqToHom e.symm ≫ (BraidRep.rep (of [true]) n β.1).hom ≫ eqToHom e := by
  have key : ∀ (v : FT) (e : BraidRep.tensorPow (of [true]) n = v)
      (h : List.length (v : List Bool) = n), colouredBraid v h β =
        eqToHom e.symm ≫ (BraidRep.rep (of [true]) n β.1).hom ≫ eqToHom e := by
    intro v e h
    subst e
    rw [colouredBraid_tensorPow]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact key _ e h

end TangleB.FT
