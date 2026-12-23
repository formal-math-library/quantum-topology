import Canon.Other.Proofs.Lemmas.Algebra.Homology.ThreeTermComplex

/-!
# Cancellation in a square that splits at both ends

A complex `X → A ⊞ W → Y` in degrees `-1`, `0`, `1` is `B` alone in degree `0` up to homotopy
if `X → A` splits with complement `G`, if `W` is a sum of a part `Z` and of `B`, and if `G` and
`Z` map isomorphically onto `Y`. This is the shape of the cube of an antiparallel bigon.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.ThreeTermComplex

variable {C : Type*} [Category C] [Preadditive C]

/-- Cancellation in the square with middle terms `A` and `W`: `X ⟶ A` has the retraction `H` with
complement `i : G ⟶ A`, `W` is the sum of `Z` and of the term `B` of `L`, and `uG`, `uZ` invert
the map of `G` and `Z` to `Y`. -/
theorem nonempty_homotopyEquiv_of_square {K L : CochainComplex C ℤ}
    (hK : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → i ≠ 1 → IsZero (K.X i))
    (hL : ∀ i : ℤ, i ≠ 0 → IsZero (L.X i))
    {A W G Z : C} (inA : A ⟶ K.X 0) (prA : K.X 0 ⟶ A) (inW : W ⟶ K.X 0) (prW : K.X 0 ⟶ W)
    (hA : inA ≫ prA = 𝟙 _) (hW : inW ≫ prW = 𝟙 _) (hAW : inA ≫ prW = 0)
    (hWA : inW ≫ prA = 0) (htotal : prA ≫ inA + prW ≫ inW = 𝟙 _)
    (H : A ⟶ K.X (-1)) (i : G ⟶ A) (ev : A ⟶ G) (hH : (K.d (-1) 0 ≫ prA) ≫ H = 𝟙 _)
    (hiH : i ≫ H = 0) (hsplit : H ≫ K.d (-1) 0 ≫ prA + ev ≫ i = 𝟙 _)
    (al : Z ⟶ W) (pa : W ⟶ Z) (ps : L.X 0 ⟶ W) (pp : W ⟶ L.X 0) (halp : al ≫ pp = 0)
    (hps : ps ≫ pp = 𝟙 _) (hsum : pa ≫ al + pp ≫ ps = 𝟙 _)
    (uG : K.X 1 ⟶ G) (uZ : K.X 1 ⟶ Z)
    (hGG : (i ≫ inA ≫ K.d 0 1) ≫ uG = 𝟙 _) (hGZ : (i ≫ inA ≫ K.d 0 1) ≫ uZ = 0)
    (hZG : (al ≫ inW ≫ K.d 0 1) ≫ uG = 0) (hZZ : (al ≫ inW ≫ K.d 0 1) ≫ uZ = 𝟙 _)
    (hu : uG ≫ i ≫ inA ≫ K.d 0 1 + uZ ≫ al ≫ inW ≫ K.d 0 1 = 𝟙 _) :
    Nonempty (HomotopyEquiv K L) := by
  simp only [Category.assoc] at hH hGG hGZ hZG hZZ
  let s : K.X 1 ⟶ K.X 0 := uG ≫ i ≫ inA + uZ ≫ al ≫ inW
  let dW := K.d (-1) 0 ≫ prW
  let l : K.X 0 ⟶ L.X 0 := prW ≫ pp - prA ≫ H ≫ dW ≫ pp
  let t : K.X 0 ⟶ K.X 1 := prA ≫ ev ≫ i ≫ inA ≫ K.d 0 1 +
    (prW - prA ≫ H ≫ dW) ≫ pa ≫ al ≫ inW ≫ K.d 0 1
  have : IsIso (s ≫ K.d 0 1) := by
    rw [show s ≫ K.d 0 1 = 𝟙 _ by
      simp only [s, Preadditive.add_comp, Category.assoc, hu]]
    infer_instance
  refine nonempty_homotopyEquiv hK hL (prA ≫ H) t s l (ps ≫ inW) hH ?_ ?_ ?_ ?_
  · simp only [l, dW, Preadditive.comp_sub, Category.assoc]
    rw [reassoc_of% hH, sub_self]
  · simp only [s, l, dW, Preadditive.add_comp, Preadditive.comp_sub, Category.assoc,
      reassoc_of% hA, reassoc_of% hW, reassoc_of% hAW, reassoc_of% hWA, zero_comp, comp_zero,
      reassoc_of% hiH, halp, sub_self, add_zero]
  · simp only [l, Preadditive.comp_sub, Category.assoc, reassoc_of% hW, reassoc_of% hWA,
      zero_comp, comp_zero, sub_zero, hps]
  · have ht : t ≫ s =
        prA ≫ ev ≫ i ≫ inA + (prW - prA ≫ H ≫ dW) ≫ pa ≫ al ≫ inW := by
      simp only [t, s, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        reassoc_of% hGG, reassoc_of% hGZ, reassoc_of% hZG, reassoc_of% hZZ, zero_comp, comp_zero,
        add_zero, zero_add]
    have hd : (prA ≫ H) ≫ K.d (-1) 0 =
        prA ≫ H ≫ K.d (-1) 0 ≫ prA ≫ inA + prA ≫ H ≫ dW ≫ inW := by
      simp only [dW, Category.assoc, ← Preadditive.comp_add, htotal, Category.comp_id]
    rw [ht]
    calc (prA ≫ H) ≫ K.d (-1) 0 +
          (prA ≫ ev ≫ i ≫ inA + (prW - prA ≫ H ≫ dW) ≫ pa ≫ al ≫ inW) + l ≫ ps ≫ inW
        = prA ≫ (H ≫ K.d (-1) 0 ≫ prA + ev ≫ i) ≫ inA + prA ≫ H ≫ dW ≫ inW +
            (prW - prA ≫ H ≫ dW) ≫ (pa ≫ al + pp ≫ ps) ≫ inW := by
          rw [hd]
          simp only [l, Preadditive.comp_add, Preadditive.add_comp, Preadditive.sub_comp,
            Category.assoc]
          abel
      _ = prA ≫ inA + prW ≫ inW := by
          rw [hsplit, hsum]
          simp only [Category.id_comp, Preadditive.sub_comp, Category.assoc]
          abel
      _ = 𝟙 _ := htotal

end Canon.ThreeTermComplex
