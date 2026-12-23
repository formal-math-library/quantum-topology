import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Crossing

/-!
# Sums of complexes and homotopies of fibres along a map back

The termwise sum of two complexes, the lift of a map into a fibre, and the homotopy of
endomorphisms of a fibre given by a map back across it.  Together these totalise a finite
sequence of complexes, and a homotopy of such sequences.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ} {A B C W : CochainComplex (GradedBimodule k n) ℤ}

/-- The termwise sum of two complexes. -/
abbrev prodComplex (A B : CochainComplex (GradedBimodule k n) ℤ) :
    CochainComplex (GradedBimodule k n) ℤ where
  X l := (A.X l).prod (B.X l)
  d a b := prodLift (fst _ _ ≫ A.d a b) (snd _ _ ≫ B.d a b)
  shape a b h := by
    refine prod_hom_ext ?_ ?_ <;> simp [A.shape a b h, B.shape a b h]
  d_comp_d' a b c _ _ := by
    refine prod_hom_ext ?_ ?_ <;> simp

/-- The first projection of a sum of complexes. -/
def prodFst (A B : CochainComplex (GradedBimodule k n) ℤ) : prodComplex A B ⟶ A where
  f l := fst _ _
  comm' a b _ := by simp

/-- The second projection of a sum of complexes. -/
def prodSnd (A B : CochainComplex (GradedBimodule k n) ℤ) : prodComplex A B ⟶ B where
  f l := snd _ _
  comm' a b _ := by simp

/-- The map into a sum of complexes with given components. -/
def prodComplexLift (a : W ⟶ A) (b : W ⟶ B) : W ⟶ prodComplex A B where
  f l := prodLift (a.f l) (b.f l)
  comm' p q _ := by refine prod_hom_ext ?_ ?_ <;> simp

@[reassoc (attr := simp)]
theorem prodComplexLift_fst (a : W ⟶ A) (b : W ⟶ B) :
    prodComplexLift a b ≫ prodFst A B = a := by
  ext l : 1
  exact prodLift_fst _ _

@[reassoc (attr := simp)]
theorem prodComplexLift_snd (a : W ⟶ A) (b : W ⟶ B) :
    prodComplexLift a b ≫ prodSnd A B = b := by
  ext l : 1
  exact prodLift_snd _ _

theorem prodComplex_hom_ext {φ ψ : W ⟶ prodComplex A B} (h₁ : φ ≫ prodFst A B = ψ ≫ prodFst A B)
    (h₂ : φ ≫ prodSnd A B = ψ ≫ prodSnd A B) : φ = ψ := by
  ext l : 1
  exact prod_hom_ext (congrArg (fun θ ↦ θ.f l) h₁) (congrArg (fun θ ↦ θ.f l) h₂)

variable {g : A ⟶ B}

/-- The projection of a fibre to the source of its map. -/
def fiberFst (g : A ⟶ B) : fiber g ⟶ A where
  f l := fst _ _
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [fiber_d g rfl]
    exact (prodLift_fst _ _).symm

/-- A map killed by `g`, as a map to the fibre of `g`. -/
def fiberLift (a : W ⟶ A) (h : a ≫ g = 0) : W ⟶ fiber g where
  f l := prodLift (a.f l) 0
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hl : a.f i ≫ g.f i = 0 := by simpa using congrArg (fun φ ↦ φ.f i) h
    rw [fiber_d g rfl]
    refine prod_hom_ext ?_ ?_ <;> simp [Preadditive.comp_sub, reassoc_of% hl]

@[reassoc (attr := simp)]
theorem fiberLift_fst (a : W ⟶ A) (h : a ≫ g = 0) : fiberLift a h ≫ fiberFst g = a := by
  ext l : 1
  exact prodLift_fst _ _

theorem fiberLift_fiberMap {A' B' : CochainComplex (GradedBimodule k n) ℤ} {g' : A' ⟶ B'}
    (a : W ⟶ A) (h : a ≫ g = 0) (α : A ⟶ A') (β : B ⟶ B') (hαβ : g ≫ β = α ≫ g') :
    fiberLift a h ≫ fiberMap α β hαβ =
      fiberLift (a ≫ α) (by rw [Category.assoc, ← hαβ, reassoc_of% h, Limits.zero_comp]) := by
  ext l : 1
  refine prod_hom_ext ?_ ?_ <;>
    simp [fiberLift]

theorem comp_fiberLift {V : CochainComplex (GradedBimodule k n) ℤ} (φ : V ⟶ W) (a : W ⟶ A)
    (h : a ≫ g = 0) :
    φ ≫ fiberLift a h = fiberLift (φ ≫ a) (by rw [Category.assoc, h, Limits.comp_zero]) := by
  ext l : 1
  refine prod_hom_ext ?_ ?_ <;> simp [fiberLift]

/-- Endomorphisms of a fibre that differ by a map back across it, and on the target by a
homotopy besides, are homotopic. -/
def fiberBackHomotopy {f : A ⟶ B} {α α' : A ⟶ A} {β β' : B ⟶ B} (h : f ≫ β = α ≫ f)
    (h' : f ≫ β' = α' ≫ f) (s : B ⟶ A) (hα : α = f ≫ s + α')
    (hβ : Homotopy β (s ≫ f + β')) (hc : ∀ i j, f.f i ≫ hβ.hom i j = 0) :
    Homotopy (fiberMap α β h) (fiberMap α' β' h') where
  hom i j := if hji : j + 1 = i then
      prodLift (snd _ _ ≫ s.f (i - 1) ≫ (A.XIsoOfEq (show i - 1 = j by omega)).hom)
        (-(snd _ _ ≫ hβ.hom (i - 1) (j - 1)))
    else 0
  zero i j hji := dif_neg hji
  comm l := by
    have eα : α.f l = f.f l ≫ s.f l + α'.f l := by
      simpa using congrArg (fun φ ↦ φ.f l) hα
    have eβ := hβ.comm (l - 1)
    rw [dNext_eq hβ.hom (show (ComplexShape.up ℤ).Rel (l - 1) l from sub_add_cancel l 1),
      prevD_eq hβ.hom (show (ComplexShape.up ℤ).Rel (l - 1 - 1) (l - 1) from sub_add_cancel _ 1),
      HomologicalComplex.add_f_apply, HomologicalComplex.comp_f] at eβ
    have key : prodLift (fst (A.X l) (B.X (l - 1)) ≫ α.f l)
        (snd (A.X l) (B.X (l - 1)) ≫ β.f (l - 1)) =
        prodLift (fst _ _ ≫ A.d l (l + 1))
            (fst _ _ ≫ f.f l ≫ (B.XIsoOfEq (show l = l + 1 - 1 by omega)).hom -
              snd _ _ ≫ B.d (l - 1) (l + 1 - 1)) ≫
          prodLift (snd _ _ ≫ s.f (l + 1 - 1) ≫ (A.XIsoOfEq (add_sub_cancel_right l 1)).hom)
            (-(snd _ _ ≫ hβ.hom (l + 1 - 1) (l - 1))) +
        prodLift (snd _ _ ≫ s.f (l - 1)) (-(snd _ _ ≫ hβ.hom (l - 1) (l - 1 - 1))) ≫
          prodLift (fst _ _ ≫ A.d (l - 1) l)
            (fst _ _ ≫ f.f (l - 1) - snd _ _ ≫ B.d (l - 1 - 1) (l - 1)) +
        prodLift (fst (A.X l) (B.X (l - 1)) ≫ α'.f l)
          (snd (A.X l) (B.X (l - 1)) ≫ β'.f (l - 1)) := by
      refine prod_hom_ext ?_ ?_
      · simp [eα, Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add,
          f_comp_XIsoOfEq, f_comp_XIsoOfEq_assoc]
      · simp only [Preadditive.add_comp, prodLift_snd, Category.assoc, Preadditive.comp_neg,
          Preadditive.neg_comp, Preadditive.comp_sub, Preadditive.sub_comp, prodLift_fst_assoc,
          prodLift_snd_assoc, homotopy_hom_congr, hc, eβ, Preadditive.comp_add,
          Limits.comp_zero, d_comp_hom_congr hβ (add_sub_cancel_right l 1)]
        abel
    erw [dNext_eq (C := fiber f) (D := fiber f) _
        (show (ComplexShape.up ℤ).Rel l (l + 1) from rfl),
      prevD_eq (C := fiber f) (D := fiber f) _
        (show (ComplexShape.up ℤ).Rel (l - 1) l from sub_add_cancel l 1),
      dif_pos rfl, dif_pos (sub_add_cancel l 1), fiber_d f rfl, fiber_d f (sub_add_cancel l 1)]
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    exact key

theorem lift_fiberBackHomotopy {f : A ⟶ B} {α α' : A ⟶ A} {β β' : B ⟶ B} (h : f ≫ β = α ≫ f)
    (h' : f ≫ β' = α' ≫ f) (s : B ⟶ A) (hα : α = f ≫ s + α')
    (hβ : Homotopy β (s ≫ f + β')) (hc : ∀ i j, f.f i ≫ hβ.hom i j = 0) (φ : W ⟶ A)
    (hφ : φ ≫ f = 0) (i j : ℤ) :
    (fiberLift φ hφ).f i ≫ (fiberBackHomotopy h h' s hα hβ hc).hom i j = 0 := by
  dsimp only [fiberBackHomotopy]
  split
  · refine prod_hom_ext ?_ ?_ <;> simp [fiberLift]
  · exact Limits.comp_zero

end Canon.Lemmas.LinkHomology
