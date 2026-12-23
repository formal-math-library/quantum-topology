import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.ThirteenPair

/-!
# Braid relations for the modular category of `ℤ/3`

The circulant matrix in one factor of `F ⊗ F` satisfies the braid relation with the twists of the
strands that meet this factor, which are diagonal.

## Main results

* `StatementNotions.circulant_braid_fst`, `StatementNotions.circulant_braid_snd`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat VecG Lyubashenko.Graded BraidRep

attribute [local instance] fact_prime_thirteen

namespace StatementNotions

/-- The basis of two factors. -/
private abbrev Basis := Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × PUnit.{1}

/-- The braid relation of a diagonal automorphism and another one, from their entries. -/
private theorem diagonal_braid {s : ZMod 3 → ZMod 3 → ZMod 3}
    {f : tensorPow thirteenCoend 2 ≅ tensorPow thirteenCoend 2} {M : Basis → Basis → ZMod 13}
    {w : Basis → ZMod 13} (hf : ∀ p q : Basis, mat f.hom p q = M p q)
    (hw : ∀ p : Basis, 3 ^ (s p.1.toAdd p.2.1.toAdd).val = w p)
    (hM : ∀ p q, w p * (M p q * w q) = ∑ r, M p r * (w r * M r q)) :
    diagonalThirteen s ≪≫ f ≪≫ diagonalThirteen s = f ≪≫ diagonalThirteen s ≪≫ f := by
  have hw' (p : Basis) :
      ((cubeRootThirteen ^ (s p.1.toAdd p.2.1.toAdd).val : (ZMod 13)ˣ) : ZMod 13) = w p :=
    (Units.val_pow_eq_pow_val _ _).trans (hw p)
  have h1 (g : tensorPow thirteenCoend 2 ⟶ tensorPow thirteenCoend 2) (p q : Basis) :
      mat ((diagonalThirteen s).hom ≫ g) p q = w p * mat g p q :=
    (mat_mono_comp _ (Obj.DegPreserving.refl _) _ _ _ _).trans (congrArg (· * _) (hw' p))
  have h2 (p q : Basis) : mat (f.hom ≫ (diagonalThirteen s).hom) p q = M p q * w q :=
    (mat_comp_mono _ _ (Obj.DegPreserving.refl _) _ _ _).trans (congrArg₂ (· * ·) (hf p q) (hw' q))
  ext1
  apply hom_ext
  intro (p : Basis) (q : Basis)
  have h3 := (h1 _ p q).trans (congrArg (w p * ·) (h2 p q))
  have h4 : ∑ r, M p r * (w r * M r q) =
      ∑ r : Basis, mat f.hom p r * mat ((diagonalThirteen s).hom ≫ f.hom) r q :=
    Finset.sum_congr rfl fun r _ => (congrArg₂ (· * ·) (hf p r)
      ((h1 _ r q).trans (congrArg (w r * ·) (hf r q)))).symm
  have h5 := mat_comp_apply f.hom ((diagonalThirteen s).hom ≫ f.hom) p q
  exact h3.trans ((hM p q).trans (h4.trans h5.symm))

/-- The twists of the first factor and of the inner strands. -/
theorem circulant_braid_fst {s : ZMod 3 → ZMod 3 → ZMod 3}
    (hs : s = (fun x _ => x ^ 2) ∨ s = fun x y => (x - y) ^ 2) :
    diagonalThirteen s ≪≫ circulantThirteen ▷ᵢ (thirteenCoend ⊗ 𝟙_ _) ≪≫ diagonalThirteen s =
      circulantThirteen ▷ᵢ (thirteenCoend ⊗ 𝟙_ _) ≪≫ diagonalThirteen s ≪≫
        circulantThirteen ▷ᵢ (thirteenCoend ⊗ 𝟙_ _) := by
  refine diagonal_braid (M := fun p q => if p.2 = q.2 then if p.1 = q.1 then 11 else 8 else 0)
    (fun p q => mat_whiskerRight _ _ _ _) (fun _ => rfl) ?_
  obtain rfl | rfl := hs <;> decide

/-- The twists of the second factor and of the inner strands. -/
theorem circulant_braid_snd {s : ZMod 3 → ZMod 3 → ZMod 3}
    (hs : s = (fun _ y => y ^ 2) ∨ s = fun x y => (x - y) ^ 2) :
    diagonalThirteen s ≪≫ thirteenCoend ◁ᵢ (circulantThirteen ▷ᵢ 𝟙_ _) ≪≫ diagonalThirteen s =
      thirteenCoend ◁ᵢ (circulantThirteen ▷ᵢ 𝟙_ _) ≪≫ diagonalThirteen s ≪≫
        thirteenCoend ◁ᵢ (circulantThirteen ▷ᵢ 𝟙_ _) := by
  refine diagonal_braid (M := fun p q => if p.1 = q.1 then if p.2.1 = q.2.1 then 11 else 8 else 0)
    (fun p q => ?_) (fun _ => rfl) ?_
  · exact (mat_whiskerLeft thirteenCoend (circulantThirteen.hom ▷ 𝟙_ _) p q).trans
      (if_congr Iff.rfl ((mat_whiskerRight _ _ _ _).trans
        (if_pos (Subsingleton.elim (α := PUnit.{1}) _ _))) rfl)
  · obtain rfl | rfl := hs <;> decide

end StatementNotions

end
