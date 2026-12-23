import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Cancelling the two ends of a three-term complex

In a preadditive category let `K` be a complex in degrees `-1`, `0`, `1` whose middle term is the
sum of the image of the first term, of a part `s : K 1 ⟶ K 0` that the differential maps
isomorphically to the last term, and of a further object `B`. Then `K` is homotopy equivalent to
a complex with `B` alone in degree `0`. This is Gaussian elimination done at both ends at once.
-/

open CategoryTheory Limits

namespace Canon.ThreeTermComplex

variable {C : Type*} [Category C] [Preadditive C] (K L : CochainComplex C ℤ)

/-- The contracting components in degrees `0` and `1` as a family of maps. -/
def threeTermHomotopy (h₀ : K.X 0 ⟶ K.X (-1)) (h₁ : K.X 1 ⟶ K.X 0) (i j : ℤ) : K.X i ⟶ K.X j :=
  if h : i = 0 ∧ j = -1 then eqToHom (congrArg K.X h.1) ≫ h₀ ≫ eqToHom (congrArg K.X h.2).symm
  else if h : i = 1 ∧ j = 0 then
    eqToHom (congrArg K.X h.1) ≫ h₁ ≫ eqToHom (congrArg K.X h.2).symm
  else 0

/-- A family of maps that is zero outside degree `0` and is `f` there. -/
def degreeZeroMap (f : K.X 0 ⟶ L.X 0) (i : ℤ) : K.X i ⟶ L.X i :=
  if h : i = 0 then eqToHom (congrArg K.X h) ≫ f ≫ eqToHom (congrArg L.X h).symm else 0

variable {K L}

lemma degreeZeroMap_zero (f : K.X 0 ⟶ L.X 0) : degreeZeroMap K L f 0 = f := by
  simp [degreeZeroMap]

lemma degreeZeroMap_of_ne (f : K.X 0 ⟶ L.X 0) {i : ℤ} (h : i ≠ 0) : degreeZeroMap K L f i = 0 := by
  simp [degreeZeroMap, h]

/-- Cancellation of both ends: if in degree `0` a three-term complex has the decomposition
`r ≫ d + t ≫ s + l ≫ c = 𝟙` into the first term, a part `s` over the last term on which `d` is an
isomorphism, and `B`, then it is homotopy equivalent to any complex with `B` alone in degree
`0`. -/
theorem nonempty_homotopyEquiv
    (hK : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → i ≠ 1 → IsZero (K.X i))
    (hL : ∀ i : ℤ, i ≠ 0 → IsZero (L.X i))
    (r : K.X 0 ⟶ K.X (-1)) (t : K.X 0 ⟶ K.X 1) (s : K.X 1 ⟶ K.X 0)
    (l : K.X 0 ⟶ L.X 0) (c : L.X 0 ⟶ K.X 0) [IsIso (s ≫ K.d 0 1)]
    (h₁ : K.d (-1) 0 ≫ r = 𝟙 _) (h₂ : K.d (-1) 0 ≫ l = 0) (h₄ : s ≫ l = 0) (h₆ : c ≫ l = 𝟙 _)
    (hid : r ≫ K.d (-1) 0 + t ≫ s + l ≫ c = 𝟙 _) :
    Nonempty (HomotopyEquiv K L) := by
  have hd : K.d (-1) 0 ≫ K.d 0 1 = 0 := K.d_comp_d _ _ _
  let h' : K.X 1 ⟶ K.X 0 := inv (s ≫ K.d 0 1) ≫ s
  let u : L.X 0 ⟶ K.X 0 := c - c ≫ K.d 0 1 ≫ h'
  have hh' : h' ≫ K.d 0 1 = 𝟙 _ := by simp [h']
  have hu : u ≫ K.d 0 1 = 0 := by
    simp only [u, Preadditive.sub_comp, Category.assoc, hh', Category.comp_id, sub_self]
  have hh'l : h' ≫ l = 0 := by simp [h', h₄]
  have huv : u ≫ l = 𝟙 _ := by
    simp [u, Preadditive.sub_comp, hh'l, h₆]
  have hmid : l ≫ u + r ≫ K.d (-1) 0 + K.d 0 1 ≫ h' = 𝟙 _ := by
    have key : K.d 0 1 - l ≫ c ≫ K.d 0 1 = t ≫ s ≫ K.d 0 1 := by
      have := congrArg (· ≫ K.d 0 1) hid
      simp only [Preadditive.add_comp, Category.assoc, hd, comp_zero, zero_add,
        Category.id_comp] at this
      exact sub_eq_of_eq_add this.symm
    have hts : t ≫ s = t ≫ (s ≫ K.d 0 1) ≫ h' := by simp [h']
    calc l ≫ u + r ≫ K.d (-1) 0 + K.d 0 1 ≫ h'
        = r ≫ K.d (-1) 0 + (K.d 0 1 - l ≫ c ≫ K.d 0 1) ≫ h' + l ≫ c := by
          simp only [u, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
          abel
      _ = r ≫ K.d (-1) 0 + t ≫ s + l ≫ c := by rw [key, hts]; simp only [Category.assoc]
      _ = 𝟙 _ := hid
  let F : K ⟶ L :=
    { f := degreeZeroMap K L l
      comm' := fun i j hij => by
        by_cases hj : j = 0
        · obtain rfl : i = -1 := by change i + 1 = j at hij; omega
          subst hj
          rw [degreeZeroMap_zero, h₂, degreeZeroMap_of_ne _ (by decide), zero_comp]
        · exact (hL j hj).eq_of_tgt _ _ }
  let G : L ⟶ K :=
    { f := degreeZeroMap L K u
      comm' := fun i j hij => by
        by_cases hi : i = 0
        · obtain rfl : j = 1 := by change i + 1 = j at hij; omega
          subst hi
          rw [degreeZeroMap_zero, hu, degreeZeroMap_of_ne _ (by decide), comp_zero]
        · exact (hL i hi).eq_of_src _ _ }
  let H : Homotopy (F ≫ G) (𝟙 K) :=
    { hom := fun i j => -threeTermHomotopy K r h' i j
      zero := fun i j hij => by
        change ¬ (j + 1 = i) at hij
        rw [threeTermHomotopy, dif_neg (by omega), dif_neg (by omega), neg_zero]
      comm := fun i => by
        have hnext : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
        have hprev : (ComplexShape.up ℤ).Rel (i - 1) i := sub_add_cancel i 1
        rw [dNext_eq _ hnext, prevD_eq _ hprev]
        by_cases h0 : i = 0
        · subst h0
          change degreeZeroMap K L l 0 ≫ degreeZeroMap L K u 0 = K.d 0 1 ≫
            (-threeTermHomotopy K r h' 1 0) + (-threeTermHomotopy K r h' 0 (-1)) ≫ K.d (-1) 0 + 𝟙 _
          rw [degreeZeroMap_zero, degreeZeroMap_zero, threeTermHomotopy, dif_neg (by decide),
            dif_pos ⟨rfl, rfl⟩, threeTermHomotopy, dif_pos ⟨rfl, rfl⟩]
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Preadditive.comp_neg,
            Preadditive.neg_comp]
          rw [← hmid]
          abel
        · by_cases hm : i = -1
          · subst hm
            change degreeZeroMap K L l (-1) ≫ degreeZeroMap L K u (-1) = K.d (-1) 0 ≫
              (-threeTermHomotopy K r h' 0 (-1)) + (-threeTermHomotopy K r h' (-1) (-2)) ≫
                K.d (-2) (-1) + 𝟙 _
            rw [degreeZeroMap_of_ne _ (by decide), zero_comp, threeTermHomotopy,
              dif_pos ⟨rfl, rfl⟩, threeTermHomotopy, dif_neg (by decide), dif_neg (by decide)]
            simp [h₁]
          · by_cases hp : i = 1
            · subst hp
              change degreeZeroMap K L l 1 ≫ degreeZeroMap L K u 1 = K.d 1 2 ≫
                (-threeTermHomotopy K r h' 2 1) + (-threeTermHomotopy K r h' 1 0) ≫ K.d 0 1 + 𝟙 _
              rw [degreeZeroMap_of_ne _ (by decide), zero_comp, threeTermHomotopy,
                dif_neg (by decide), dif_neg (by decide), threeTermHomotopy, dif_neg (by decide),
                dif_pos ⟨rfl, rfl⟩]
              simp [hh']
            · exact (hK i hm h0 hp).eq_of_src _ _ }
  have hGF : G ≫ F = 𝟙 L := by
    ext i
    by_cases h0 : i = 0
    · subst h0
      simp [F, G, degreeZeroMap_zero, huv]
    · exact (hL i h0).eq_of_src _ _
  exact ⟨⟨F, G, H, Homotopy.ofEq hGF⟩⟩

end Canon.ThreeTermComplex
