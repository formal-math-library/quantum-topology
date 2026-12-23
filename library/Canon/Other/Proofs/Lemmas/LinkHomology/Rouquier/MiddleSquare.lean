import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Crossing

/-!
# Cancelling a square of complexes around its middle

A commutative square `P → Q`, `P → S`, `Q → T`, `S → T` with `P` in degree `-1`, `Q` and `S` in
degree `0` and `T` in degree `1` is homotopy equivalent to `S` as soon as `Q` splits as
`P ⊕ T` compatibly.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ}
  {P Q S T : CochainComplex (GradedBimodule k n) ℤ}

/-- The total complex of the square: in degree `l` it is `(P^{l+1} ⊕ Q^l) ⊕ (S^l ⊕ T^{l-1})`, with
differential `(p, q, s, t) ↦ (-dp, up + dq, vp + ds, gq - ws - dt)`. -/
abbrev middleSquare (u : P ⟶ Q) (v : P ⟶ S) (g : Q ⟶ T) (w : S ⟶ T) (h : u ≫ g = v ≫ w) :
    CochainComplex (GradedBimodule k n) ℤ :=
  CochainComplex.of (fun l ↦ ((P.X (l + 1)).prod (Q.X l)).prod ((S.X l).prod (T.X (l - 1))))
    (fun l ↦ prodLift
      (prodLift (-(fst _ _ ≫ fst _ _ ≫ P.d (l + 1) (l + 1 + 1)))
        (fst _ _ ≫ fst _ _ ≫ u.f (l + 1) + fst _ _ ≫ snd _ _ ≫ Q.d l (l + 1)))
      (prodLift (fst _ _ ≫ fst _ _ ≫ v.f (l + 1) + snd _ _ ≫ fst _ _ ≫ S.d l (l + 1))
        (fst _ _ ≫ snd _ _ ≫ g.f l ≫ (T.XIsoOfEq (add_sub_cancel_right l 1).symm).hom -
          snd _ _ ≫ fst _ _ ≫ w.f l ≫ (T.XIsoOfEq (add_sub_cancel_right l 1).symm).hom -
          snd _ _ ≫ snd _ _ ≫ T.d (l - 1) (l + 1 - 1))))
    (fun l ↦ by
      have hh : ∀ i, u.f i ≫ g.f i = v.f i ≫ w.f i := fun i ↦ by
        simpa using congrArg (fun φ ↦ φ.f i) h
      refine prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_)
      · simp
      · simp [Preadditive.comp_add]
      · simp [Preadditive.comp_add]
      · simp [Preadditive.comp_sub, f_comp_XIsoOfEq, f_comp_XIsoOfEq_assoc, hh])

section

variable (u : P ⟶ Q) (v : P ⟶ S) (g : Q ⟶ T) (w : S ⟶ T) (h : u ≫ g = v ≫ w)

theorem middleSquare_d {i j : ℤ} (hij : i + 1 = j) :
    (middleSquare u v g w h).d i j = prodLift
      (prodLift (-(fst _ _ ≫ fst _ _ ≫ P.d (i + 1) (j + 1)))
        (fst _ _ ≫ fst _ _ ≫ u.f (i + 1) ≫ (Q.XIsoOfEq hij).hom + fst _ _ ≫ snd _ _ ≫ Q.d i j))
      (prodLift
        (fst _ _ ≫ fst _ _ ≫ v.f (i + 1) ≫ (S.XIsoOfEq hij).hom + snd _ _ ≫ fst _ _ ≫ S.d i j)
        (fst _ _ ≫ snd _ _ ≫ g.f i ≫ (T.XIsoOfEq (show i = j - 1 by omega)).hom -
          snd _ _ ≫ fst _ _ ≫ w.f i ≫ (T.XIsoOfEq (show i = j - 1 by omega)).hom -
          snd _ _ ≫ snd _ _ ≫ T.d (i - 1) (j - 1))) := by
  subst hij
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  exact CochainComplex.of_d
    (fun l ↦ ((P.X (l + 1)).prod (Q.X l)).prod ((S.X l).prod (T.X (l - 1))))
    (fun l ↦ prodLift
      (prodLift (-(fst _ _ ≫ fst ((P.X (l + 1))) (Q.X l) ≫ P.d (l + 1) (l + 1 + 1)))
        (fst _ _ ≫ fst _ _ ≫ u.f (l + 1) + fst _ _ ≫ snd _ _ ≫ Q.d l (l + 1)))
      (prodLift (fst _ _ ≫ fst _ _ ≫ v.f (l + 1) + snd _ _ ≫ fst _ _ ≫ S.d l (l + 1))
        (fst _ _ ≫ snd _ _ ≫ g.f l ≫ (T.XIsoOfEq (add_sub_cancel_right l 1).symm).hom -
          snd _ _ ≫ fst _ _ ≫ w.f l ≫ (T.XIsoOfEq (add_sub_cancel_right l 1).symm).hom -
          snd _ _ ≫ snd _ _ ≫ T.d (l - 1) (l + 1 - 1)))) i

variable (r : Q ⟶ P) (sec : T ⟶ Q)

/-- The inclusion of `S`, corrected by the section. -/
def middleSquareIncl (hs : sec ≫ g = 𝟙 T) : S ⟶ middleSquare u v g w h where
  f l := prodLift (prodLift 0 (w.f l ≫ sec.f l)) (prodLift (𝟙 _) 0)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hsg : ∀ l, sec.f l ≫ g.f l = 𝟙 _ := fun l ↦ by
      simpa using congrArg (fun φ ↦ φ.f l) hs
    rw [middleSquare_d u v g w h rfl]
    refine prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_) <;>
      simp [Preadditive.comp_add, Preadditive.comp_sub, reassoc_of% (hsg i)]

/-- The projection to `S`, corrected by the retraction. -/
def middleSquareProj (hr : u ≫ r = 𝟙 P) : middleSquare u v g w h ⟶ S where
  f l := snd _ _ ≫ fst _ _ - fst _ _ ≫ snd _ _ ≫ r.f l ≫ v.f l
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hur : ∀ l, u.f l ≫ r.f l = 𝟙 _ := fun l ↦ by
      simpa using congrArg (fun φ ↦ φ.f l) hr
    rw [middleSquare_d u v g w h rfl]
    change ((snd _ _ ≫ fst _ _ - fst _ _ ≫ snd _ _ ≫ r.f i ≫ v.f i :
        ((P.X (i + 1)).prod (Q.X i)).prod ((S.X i).prod (T.X (i - 1))) ⟶ S.X i)) ≫ S.d i (i + 1) =
      _ ≫ (snd ((P.X (i + 1 + 1)).prod (Q.X (i + 1))) ((S.X (i + 1)).prod (T.X (i + 1 - 1))) ≫
        fst _ _ - fst _ _ ≫ snd _ _ ≫ r.f (i + 1) ≫ v.f (i + 1))
    simp [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp,
      reassoc_of% (hur (i + 1))]

theorem middleSquareIncl_proj (hr : u ≫ r = 𝟙 P) (hs : sec ≫ g = 𝟙 T) (hrs : sec ≫ r = 0) :
    middleSquareIncl u v g w h sec hs ≫ middleSquareProj u v g w h r hr = 𝟙 S := by
  ext l : 1
  have h0 : sec.f l ≫ r.f l = 0 := by simpa using congrArg (fun φ ↦ φ.f l) hrs
  change prodLift (prodLift (0 : S.X l ⟶ P.X (l + 1)) (w.f l ≫ sec.f l))
    (prodLift (𝟙 _) (0 : S.X l ⟶ T.X (l - 1))) ≫
      (snd _ _ ≫ fst _ _ - fst _ _ ≫ snd _ _ ≫ r.f l ≫ v.f l) = 𝟙 _
  simp [Preadditive.comp_sub, reassoc_of% h0]

/-- The homotopy from the composite the other way round to the identity. -/
def middleSquareHomotopy (hr : u ≫ r = 𝟙 P) (hs : sec ≫ g = 𝟙 T) (hrs : sec ≫ r = 0)
    (hsplit : r ≫ u + (𝟙 Q - r ≫ u) ≫ g ≫ sec = 𝟙 Q) :
    Homotopy (𝟙 (middleSquare u v g w h))
      (middleSquareProj u v g w h r hr ≫ middleSquareIncl u v g w h sec hs) where
  hom i j := if hji : j + 1 = i then
      prodLift
        (prodLift (fst _ _ ≫ snd _ _ ≫ r.f i ≫ (P.XIsoOfEq hji.symm).hom)
          (snd _ _ ≫ snd _ _ ≫ sec.f (i - 1) ≫ (Q.XIsoOfEq (show i - 1 = j by omega)).hom))
        0
    else 0
  zero i j hji := dif_neg hji
  comm l := by
    have hur : ∀ i, u.f i ≫ r.f i = 𝟙 _ := fun i ↦ by
      simpa using congrArg (fun φ ↦ φ.f i) hr
    have hsg : ∀ i, sec.f i ≫ g.f i = 𝟙 _ := fun i ↦ by
      simpa using congrArg (fun φ ↦ φ.f i) hs
    have hsr : ∀ i, sec.f i ≫ r.f i = 0 := fun i ↦ by
      simpa using congrArg (fun φ ↦ φ.f i) hrs
    have hsp : r.f l ≫ u.f l + g.f l ≫ sec.f l - r.f l ≫ v.f l ≫ w.f l ≫ sec.f l = 𝟙 _ := by
      have e : u.f l ≫ g.f l = v.f l ≫ w.f l := by simpa using congrArg (fun φ ↦ φ.f l) h
      have := congrArg (fun φ ↦ φ.f l) hsplit
      simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
        HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, Preadditive.sub_comp,
        Category.id_comp, Category.assoc, reassoc_of% e] at this
      rw [add_sub_assoc]
      exact this
    have key : 𝟙 (((P.X (l + 1)).prod (Q.X l)).prod ((S.X l).prod (T.X (l - 1)))) =
        prodLift
            (prodLift (-(fst _ _ ≫ fst _ _ ≫ P.d (l + 1) (l + 1 + 1)))
              (fst _ _ ≫ fst _ _ ≫ u.f (l + 1) + fst _ _ ≫ snd _ _ ≫ Q.d l (l + 1)))
            (prodLift (fst _ _ ≫ fst _ _ ≫ v.f (l + 1) + snd _ _ ≫ fst _ _ ≫ S.d l (l + 1))
              (fst _ _ ≫ snd _ _ ≫ g.f l ≫ (T.XIsoOfEq (show l = l + 1 - 1 by omega)).hom -
                snd _ _ ≫ fst _ _ ≫ w.f l ≫ (T.XIsoOfEq (show l = l + 1 - 1 by omega)).hom -
                snd _ _ ≫ snd _ _ ≫ T.d (l - 1) (l + 1 - 1))) ≫
          prodLift
            (prodLift (fst _ _ ≫ snd _ _ ≫ r.f (l + 1))
              (snd _ _ ≫ snd _ _ ≫ sec.f (l + 1 - 1) ≫
                (Q.XIsoOfEq (add_sub_cancel_right l 1)).hom))
            (0 : _ ⟶ (S.X l).prod (T.X (l - 1))) +
        prodLift
            (prodLift (fst _ _ ≫ snd _ _ ≫ r.f l ≫ (P.XIsoOfEq (sub_add_cancel l 1).symm).hom)
              (snd _ _ ≫ snd _ _ ≫ sec.f (l - 1)))
            (0 : _ ⟶ (S.X (l - 1)).prod (T.X (l - 1 - 1))) ≫
          prodLift
            (prodLift (-(fst _ _ ≫ fst _ _ ≫ P.d (l - 1 + 1) (l + 1)))
              (fst _ _ ≫ fst _ _ ≫ u.f (l - 1 + 1) ≫ (Q.XIsoOfEq (sub_add_cancel l 1)).hom +
                fst _ _ ≫ snd _ _ ≫ Q.d (l - 1) l))
            (prodLift
              (fst _ _ ≫ fst _ _ ≫ v.f (l - 1 + 1) ≫ (S.XIsoOfEq (sub_add_cancel l 1)).hom +
                snd _ _ ≫ fst _ _ ≫ S.d (l - 1) l)
              (fst _ _ ≫ snd _ _ ≫ g.f (l - 1) - snd _ _ ≫ fst _ _ ≫ w.f (l - 1) -
                snd _ _ ≫ snd _ _ ≫ T.d (l - 1 - 1) (l - 1))) +
        (snd _ _ ≫ fst _ _ - fst _ _ ≫ snd _ _ ≫ r.f l ≫ v.f l) ≫
          prodLift (prodLift 0 (w.f l ≫ sec.f l)) (prodLift (𝟙 _) 0) := by
      refine prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_)
      · simp [Preadditive.add_comp, f_comp_XIsoOfEq, hur]
      · have := congrArg (fun φ ↦ fst _ ((S.X l).prod (T.X (l - 1))) ≫
          snd (P.X (l + 1)) (Q.X l) ≫ φ) hsp
        simp only [Preadditive.comp_sub, Preadditive.comp_add, Category.comp_id] at this
        simp [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
          f_comp_XIsoOfEq, f_comp_XIsoOfEq_assoc]
        rw [← this]
        abel
      · simp [Preadditive.add_comp, f_comp_XIsoOfEq, f_comp_XIsoOfEq_assoc]
      · simp [Preadditive.add_comp, Preadditive.comp_sub, f_comp_XIsoOfEq,
          hsg]
    erw [dNext_eq (C := middleSquare u v g w h) (D := middleSquare u v g w h) _
        (show (ComplexShape.up ℤ).Rel l (l + 1) from rfl),
      prevD_eq (C := middleSquare u v g w h) (D := middleSquare u v g w h) _
        (show (ComplexShape.up ℤ).Rel (l - 1) l from sub_add_cancel l 1),
      dif_pos rfl, dif_pos (sub_add_cancel l 1),
      middleSquare_d u v g w h rfl, middleSquare_d u v g w h (sub_add_cancel l 1)]
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    exact key

/-- A square that splits around its middle is homotopy equivalent to `S`. -/
def middleSquareEquiv (hr : u ≫ r = 𝟙 P) (hs : sec ≫ g = 𝟙 T) (hrs : sec ≫ r = 0)
    (hsplit : r ≫ u + (𝟙 Q - r ≫ u) ≫ g ≫ sec = 𝟙 Q) :
    HomotopyEquiv (middleSquare u v g w h) S where
  hom := middleSquareProj u v g w h r hr
  inv := middleSquareIncl u v g w h sec hs
  homotopyHomInvId := (middleSquareHomotopy u v g w h r sec hr hs hrs hsplit).symm
  homotopyInvHomId := Homotopy.ofEq (middleSquareIncl_proj u v g w h r sec hr hs hrs)

end

end Canon.Lemmas.LinkHomology
