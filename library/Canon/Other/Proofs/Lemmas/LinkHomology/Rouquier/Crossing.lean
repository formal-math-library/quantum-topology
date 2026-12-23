import Canon.Other.Proofs.LinkHomology.Soergel.Rouquier
import Mathlib.Algebra.Homology.Homotopy

/-!
# The crossing functors on complexes

`F(σ_m) ⊗ X` is the fibre of the multiplication map `B_m ⊗ X → X{-1}` and `F(σ_m⁻¹) ⊗ X` the
cofibre of the unit map `X{1} → B_m ⊗ X`.  Both preserve homotopy equivalences.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ}
  {A B A' B' A'' B'' : CochainComplex (GradedBimodule k n) ℤ}

@[reassoc]
theorem f_comp_XIsoOfEq (f : A ⟶ B) {a b : ℤ} (h : a = b) :
    f.f a ≫ (B.XIsoOfEq h).hom = (A.XIsoOfEq h).hom ≫ f.f b := by
  subst h; simp

/-- The fibre of a map of complexes: `A^l ⊕ B^{l-1}` with `d(a, b) = (da, f a - db)`. -/
abbrev fiber (f : A ⟶ B) : CochainComplex (GradedBimodule k n) ℤ :=
  CochainComplex.of (fun l ↦ (A.X l).prod (B.X (l - 1)))
    (fun l ↦ prodLift (fst _ _ ≫ A.d l (l + 1))
      (fst _ _ ≫ f.f l ≫ (B.XIsoOfEq (add_sub_cancel_right l 1).symm).hom -
        snd _ _ ≫ B.d (l - 1) (l + 1 - 1)))
    (fun l ↦ by
      refine prod_hom_ext ?_ ?_
      · simp
      · simp [Preadditive.comp_sub, f_comp_XIsoOfEq])

@[simp]
theorem fiber_X (f : A ⟶ B) (l : ℤ) : (fiber f).X l = (A.X l).prod (B.X (l - 1)) := rfl

theorem fiber_d (f : A ⟶ B) {i j : ℤ} (h : i + 1 = j) :
    (fiber f).d i j = prodLift (fst _ _ ≫ A.d i j)
      (fst _ _ ≫ f.f i ≫ (B.XIsoOfEq (show i = j - 1 by omega)).hom -
        snd _ _ ≫ B.d (i - 1) (j - 1)) := by
  subst h
  exact (CochainComplex.of_d (fun l ↦ (A.X l).prod (B.X (l - 1)))
    (fun l ↦ prodLift (fst _ _ ≫ A.d l (l + 1))
      (fst _ _ ≫ f.f l ≫ (B.XIsoOfEq (add_sub_cancel_right l 1).symm).hom -
        snd _ _ ≫ B.d (l - 1) (l + 1 - 1))) i)

/-- The map of fibres of a commutative square. -/
def fiberMap {f : A ⟶ B} {f' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B') (h : f ≫ β = α ≫ f') :
    fiber f ⟶ fiber f' where
  f l := prodLift (fst _ _ ≫ α.f l) (snd _ _ ≫ β.f (l - 1))
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hl : ∀ l, f.f l ≫ β.f l = α.f l ≫ f'.f l := fun l ↦ by
      simpa using congrArg (fun φ ↦ φ.f l) h
    rw [fiber_d f rfl, fiber_d f' rfl]
    refine prod_hom_ext ?_ ?_
    · dsimp [fiber]; simp
    · have hc : f.f i ≫ (B.XIsoOfEq (show i = i + 1 - 1 by omega)).hom ≫ β.f (i + 1 - 1) =
          α.f i ≫ f'.f i ≫ (B'.XIsoOfEq (show i = i + 1 - 1 by omega)).hom := by
        rw [← f_comp_XIsoOfEq β, reassoc_of% (hl i)]
      dsimp [fiber]
      simp [Preadditive.comp_sub, Preadditive.sub_comp, hc]

@[simp]
theorem fiberMap_f {f : A ⟶ B} {f' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B') (h : f ≫ β = α ≫ f')
    (l : ℤ) : (fiberMap α β h).f l = prodLift (fst _ _ ≫ α.f l) (snd _ _ ≫ β.f (l - 1)) := rfl

theorem fiberMap_comp {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (α : A ⟶ A') (β : B ⟶ B')
    (h : f ≫ β = α ≫ f') (α' : A' ⟶ A'') (β' : B' ⟶ B'') (h' : f' ≫ β' = α' ≫ f'') :
    fiberMap α β h ≫ fiberMap α' β' h' = fiberMap (α ≫ α') (β ≫ β')
      (by rw [reassoc_of% h, h', Category.assoc]) := by
  ext l : 1
  refine prod_hom_ext ?_ ?_ <;> (dsimp [fiber]; simp)

theorem fiberMap_id (f : A ⟶ B) : fiberMap (f := f) (f' := f) (𝟙 A) (𝟙 B) (by simp) = 𝟙 _ := by
  ext l : 1
  change _ = 𝟙 ((A.X l).prod (B.X (l - 1)))
  refine prod_hom_ext ?_ ?_ <;> (dsimp [fiber]; simp)

theorem homotopy_hom_congr {g g' : A ⟶ B} (h : Homotopy g g') {a b c : ℤ} (e : a = b) :
    (A.XIsoOfEq e).hom ≫ h.hom b c = h.hom a c := by
  subst e; simp

theorem d_comp_hom_congr {g g' : A ⟶ B} (h : Homotopy g g') {a b b' c : ℤ} (e : b = b') :
    A.d a b ≫ h.hom b c = A.d a b' ≫ h.hom b' c := by
  subst e; rfl

/-- Commuting homotopies induce a homotopy between maps of fibres. -/
def fiberHomotopy {f : A ⟶ B} {f' : A' ⟶ B'} {α α' : A ⟶ A'} {β β' : B ⟶ B'}
    (h : f ≫ β = α ≫ f') (h' : f ≫ β' = α' ≫ f') (hα : Homotopy α α') (hβ : Homotopy β β')
    (hc : ∀ i j, hα.hom i j ≫ f'.f j = f.f i ≫ hβ.hom i j) :
    Homotopy (fiberMap α β h) (fiberMap α' β' h') where
  hom i j := prodLift (fst _ _ ≫ hα.hom i j) (-(snd _ _ ≫ hβ.hom (i - 1) (j - 1)))
  zero i j w := by
    have w' : ¬ (ComplexShape.up ℤ).Rel (j - 1) (i - 1) := by
      simp only [ComplexShape.up_Rel] at w ⊢
      omega
    change _ = (0 : (A.X i).prod (B.X (i - 1)) ⟶ (A'.X j).prod (B'.X (j - 1)))
    refine prod_hom_ext ?_ ?_
    · simp [hα.zero i j w]
    · simp [hβ.zero _ _ w']
  comm l := by
    have eα := hα.comm l
    have eβ := hβ.comm (l - 1)
    rw [dNext_eq hα.hom (show (ComplexShape.up ℤ).Rel l (l + 1) from rfl),
      prevD_eq hα.hom (show (ComplexShape.up ℤ).Rel (l - 1) l from sub_add_cancel l 1)] at eα
    rw [dNext_eq hβ.hom (show (ComplexShape.up ℤ).Rel (l - 1) l from sub_add_cancel l 1),
      prevD_eq hβ.hom (show (ComplexShape.up ℤ).Rel (l - 1 - 1) (l - 1) from sub_add_cancel _ 1)]
      at eβ
    have key : prodLift (fst (A.X l) (B.X (l - 1)) ≫ α.f l)
        (snd (A.X l) (B.X (l - 1)) ≫ β.f (l - 1)) =
        prodLift (fst _ _ ≫ A.d l (l + 1))
            (fst _ _ ≫ f.f l ≫ (B.XIsoOfEq (show l = l + 1 - 1 by omega)).hom -
              snd _ _ ≫ B.d (l - 1) (l + 1 - 1)) ≫
          prodLift (fst _ _ ≫ hα.hom (l + 1) l) (-(snd _ _ ≫ hβ.hom (l + 1 - 1) (l - 1))) +
        prodLift (fst _ _ ≫ hα.hom l (l - 1)) (-(snd _ _ ≫ hβ.hom (l - 1) (l - 1 - 1))) ≫
          prodLift (fst _ _ ≫ A'.d (l - 1) l)
            (fst _ _ ≫ f'.f (l - 1) - snd _ _ ≫ B'.d (l - 1 - 1) (l - 1)) +
        prodLift (fst (A.X l) (B.X (l - 1)) ≫ α'.f l)
          (snd (A.X l) (B.X (l - 1)) ≫ β'.f (l - 1)) := by
      refine prod_hom_ext ?_ ?_
      · simp [eα]
      · simp only [Preadditive.add_comp, prodLift_snd, Category.assoc,
          Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_sub, Preadditive.sub_comp,
          prodLift_fst_assoc, prodLift_snd_assoc, homotopy_hom_congr, hc, eβ,
          Preadditive.comp_add, d_comp_hom_congr hβ (add_sub_cancel_right l 1)]
        abel
    erw [dNext_eq (C := fiber f) (D := fiber f') _
        (show (ComplexShape.up ℤ).Rel l (l + 1) from rfl),
      prevD_eq (C := fiber f) (D := fiber f') _
        (show (ComplexShape.up ℤ).Rel (l - 1) l from sub_add_cancel l 1),
      fiber_d f rfl, fiber_d f' (sub_add_cancel l 1)]
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    exact key

/-- Commuting homotopy equivalences induce one of fibres. -/
def fiberHomotopyEquiv {f : A ⟶ B} {f' : A' ⟶ B'} (eA : HomotopyEquiv A A')
    (eB : HomotopyEquiv B B') (h : f ≫ eB.hom = eA.hom ≫ f') (h' : f' ≫ eB.inv = eA.inv ≫ f)
    (hc : ∀ i j, eA.homotopyHomInvId.hom i j ≫ f.f j = f.f i ≫ eB.homotopyHomInvId.hom i j)
    (hc' : ∀ i j, eA.homotopyInvHomId.hom i j ≫ f'.f j = f'.f i ≫ eB.homotopyInvHomId.hom i j) :
    HomotopyEquiv (fiber f) (fiber f') where
  hom := fiberMap eA.hom eB.hom h
  inv := fiberMap eA.inv eB.inv h'
  homotopyHomInvId :=
    (Homotopy.ofEq (fiberMap_comp _ _ _ _ _ _)).trans
      ((fiberHomotopy _ (by simp) eA.homotopyHomInvId eB.homotopyHomInvId hc).trans
        (Homotopy.ofEq (fiberMap_id f)))
  homotopyInvHomId :=
    (Homotopy.ofEq (fiberMap_comp _ _ _ _ _ _)).trans
      ((fiberHomotopy _ (by simp) eA.homotopyInvHomId eB.homotopyInvHomId hc').trans
        (Homotopy.ofEq (fiberMap_id f')))

/-- Isomorphic maps have isomorphic fibres. -/
def fiberIso {f : A ⟶ B} {f' : A' ⟶ B'} (eA : A ≅ A') (eB : B ≅ B')
    (h : f ≫ eB.hom = eA.hom ≫ f') : fiber f ≅ fiber f' where
  hom := fiberMap eA.hom eB.hom h
  inv := fiberMap eA.inv eB.inv
    (by rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id])
  hom_inv_id := by
    rw [fiberMap_comp]
    simp only [Iso.hom_inv_id, fiberMap_id]
  inv_hom_id := by
    rw [fiberMap_comp]
    simp only [Iso.inv_hom_id, fiberMap_id]

/-- The cofibre of a map of complexes: `A^{l+1} ⊕ B^l` with `d(a, b) = (-da, f a + db)`. -/
abbrev cofiber (f : A ⟶ B) : CochainComplex (GradedBimodule k n) ℤ :=
  CochainComplex.of (fun l ↦ (A.X (l + 1)).prod (B.X l))
    (fun l ↦ prodLift (-(fst _ _ ≫ A.d (l + 1) (l + 1 + 1)))
      (fst _ _ ≫ f.f (l + 1) + snd _ _ ≫ B.d l (l + 1)))
    (fun l ↦ by
      refine prod_hom_ext ?_ ?_
      · simp
      · simp [Preadditive.comp_add])

theorem cofiber_d (f : A ⟶ B) {i j : ℤ} (h : i + 1 = j) :
    (cofiber f).d i j = prodLift (-(fst _ _ ≫ A.d (i + 1) (j + 1)))
      (fst _ _ ≫ f.f (i + 1) ≫ (B.XIsoOfEq h).hom + snd _ _ ≫ B.d i j) := by
  subst h
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  exact (CochainComplex.of_d (fun l ↦ (A.X (l + 1)).prod (B.X l))
    (fun l ↦ prodLift (-(fst _ _ ≫ A.d (l + 1) (l + 1 + 1)))
      (fst _ _ ≫ f.f (l + 1) + snd _ _ ≫ B.d l (l + 1))) i)

@[simp]
theorem cofiber_X (f : A ⟶ B) (l : ℤ) : (cofiber f).X l = (A.X (l + 1)).prod (B.X l) := rfl

/-- The map of cofibres of a commutative square. -/
def cofiberMap {f : A ⟶ B} {f' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B') (h : f ≫ β = α ≫ f') :
    cofiber f ⟶ cofiber f' where
  f l := prodLift (fst _ _ ≫ α.f (l + 1)) (snd _ _ ≫ β.f l)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hl : ∀ l, f.f l ≫ β.f l = α.f l ≫ f'.f l := fun l ↦ by
      simpa using congrArg (fun φ ↦ φ.f l) h
    rw [cofiber_d f rfl, cofiber_d f' rfl]
    refine prod_hom_ext ?_ ?_
    · dsimp [cofiber]; simp
    · dsimp [cofiber]; simp [Preadditive.comp_add, Preadditive.add_comp, hl]

@[simp]
theorem cofiberMap_f {f : A ⟶ B} {f' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B')
    (h : f ≫ β = α ≫ f') (l : ℤ) :
    (cofiberMap α β h).f l = prodLift (fst _ _ ≫ α.f (l + 1)) (snd _ _ ≫ β.f l) := rfl

theorem cofiberMap_comp {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (α : A ⟶ A') (β : B ⟶ B')
    (h : f ≫ β = α ≫ f') (α' : A' ⟶ A'') (β' : B' ⟶ B'') (h' : f' ≫ β' = α' ≫ f'') :
    cofiberMap α β h ≫ cofiberMap α' β' h' = cofiberMap (α ≫ α') (β ≫ β')
      (by rw [reassoc_of% h, h', Category.assoc]) := by
  ext l : 1
  refine prod_hom_ext ?_ ?_ <;> (dsimp [fiber, cofiber]; simp)

theorem cofiberMap_id (f : A ⟶ B) :
    cofiberMap (f := f) (f' := f) (𝟙 A) (𝟙 B) (by simp) = 𝟙 _ := by
  ext l : 1
  change _ = 𝟙 ((A.X (l + 1)).prod (B.X l))
  refine prod_hom_ext ?_ ?_ <;> (dsimp [fiber, cofiber]; simp)

/-- Commuting homotopies induce a homotopy between maps of cofibres. -/
def cofiberHomotopy {f : A ⟶ B} {f' : A' ⟶ B'} {α α' : A ⟶ A'} {β β' : B ⟶ B'}
    (h : f ≫ β = α ≫ f') (h' : f ≫ β' = α' ≫ f') (hα : Homotopy α α') (hβ : Homotopy β β')
    (hc : ∀ i j, hα.hom i j ≫ f'.f j = f.f i ≫ hβ.hom i j) :
    Homotopy (cofiberMap α β h) (cofiberMap α' β' h') where
  hom i j := prodLift (-(fst _ _ ≫ hα.hom (i + 1) (j + 1))) (snd _ _ ≫ hβ.hom i j)
  zero i j w := by
    have w' : ¬ (ComplexShape.up ℤ).Rel (j + 1) (i + 1) := by
      simp only [ComplexShape.up_Rel] at w ⊢
      omega
    change _ = (0 : (A.X (i + 1)).prod (B.X i) ⟶ (A'.X (j + 1)).prod (B'.X j))
    refine prod_hom_ext ?_ ?_
    · simp [hα.zero _ _ w']
    · simp [hβ.zero i j w]
  comm l := by
    have eα := hα.comm (l + 1)
    have eβ := hβ.comm l
    rw [dNext_eq hα.hom (show (ComplexShape.up ℤ).Rel (l + 1) (l + 1 + 1) from rfl),
      prevD_eq hα.hom (show (ComplexShape.up ℤ).Rel (l - 1 + 1) (l + 1) by simp)] at eα
    rw [dNext_eq hβ.hom (show (ComplexShape.up ℤ).Rel l (l + 1) from rfl),
      prevD_eq hβ.hom (show (ComplexShape.up ℤ).Rel (l - 1) l from sub_add_cancel l 1)] at eβ
    have hcast : hβ.hom (l + 1) (l - 1 + 1) ≫ (B'.XIsoOfEq (sub_add_cancel l 1)).hom =
        hβ.hom (l + 1) l := by
      generalize sub_add_cancel l 1 = e
      generalize l - 1 + 1 = p at e ⊢
      subst e
      simp
    have key : prodLift (fst (A.X (l + 1)) (B.X l) ≫ α.f (l + 1))
        (snd (A.X (l + 1)) (B.X l) ≫ β.f l) =
        prodLift (-(fst _ _ ≫ A.d (l + 1) (l + 1 + 1)))
            (fst _ _ ≫ f.f (l + 1) + snd _ _ ≫ B.d l (l + 1)) ≫
          prodLift (-(fst _ _ ≫ hα.hom (l + 1 + 1) (l + 1))) (snd _ _ ≫ hβ.hom (l + 1) l) +
        prodLift (-(fst _ _ ≫ hα.hom (l + 1) (l - 1 + 1))) (snd _ _ ≫ hβ.hom l (l - 1)) ≫
          prodLift (-(fst _ _ ≫ A'.d (l - 1 + 1) (l + 1)))
            (fst _ _ ≫ f'.f (l - 1 + 1) ≫ (B'.XIsoOfEq (sub_add_cancel l 1)).hom +
              snd _ _ ≫ B'.d (l - 1) l) +
        prodLift (fst (A.X (l + 1)) (B.X l) ≫ α'.f (l + 1))
          (snd (A.X (l + 1)) (B.X l) ≫ β'.f l) := by
      refine prod_hom_ext ?_ ?_
      · simp [eα]
      · simp only [Preadditive.add_comp, prodLift_snd, Category.assoc,
          Preadditive.neg_comp, prodLift_fst_assoc, prodLift_snd_assoc, reassoc_of% hc, eβ,
          Preadditive.comp_add, hcast]
        abel
    erw [dNext_eq (C := cofiber f) (D := cofiber f') _
        (show (ComplexShape.up ℤ).Rel l (l + 1) from rfl),
      prevD_eq (C := cofiber f) (D := cofiber f') _
        (show (ComplexShape.up ℤ).Rel (l - 1) l from sub_add_cancel l 1),
      cofiber_d f rfl, cofiber_d f' (sub_add_cancel l 1)]
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    exact key

/-- Commuting homotopy equivalences induce one of cofibres. -/
def cofiberHomotopyEquiv {f : A ⟶ B} {f' : A' ⟶ B'} (eA : HomotopyEquiv A A')
    (eB : HomotopyEquiv B B') (h : f ≫ eB.hom = eA.hom ≫ f') (h' : f' ≫ eB.inv = eA.inv ≫ f)
    (hc : ∀ i j, eA.homotopyHomInvId.hom i j ≫ f.f j = f.f i ≫ eB.homotopyHomInvId.hom i j)
    (hc' : ∀ i j, eA.homotopyInvHomId.hom i j ≫ f'.f j = f'.f i ≫ eB.homotopyInvHomId.hom i j) :
    HomotopyEquiv (cofiber f) (cofiber f') where
  hom := cofiberMap eA.hom eB.hom h
  inv := cofiberMap eA.inv eB.inv h'
  homotopyHomInvId :=
    (Homotopy.ofEq (cofiberMap_comp _ _ _ _ _ _)).trans
      ((cofiberHomotopy _ (by simp) eA.homotopyHomInvId eB.homotopyHomInvId hc).trans
        (Homotopy.ofEq (cofiberMap_id f)))
  homotopyInvHomId :=
    (Homotopy.ofEq (cofiberMap_comp _ _ _ _ _ _)).trans
      ((cofiberHomotopy _ (by simp) eA.homotopyInvHomId eB.homotopyInvHomId hc').trans
        (Homotopy.ofEq (cofiberMap_id f')))

/-- Isomorphic maps have isomorphic cofibres. -/
def cofiberIso {f : A ⟶ B} {f' : A' ⟶ B'} (eA : A ≅ A') (eB : B ≅ B')
    (h : f ≫ eB.hom = eA.hom ≫ f') : cofiber f ≅ cofiber f' where
  hom := cofiberMap eA.hom eB.hom h
  inv := cofiberMap eA.inv eB.inv
    (by rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id])
  hom_inv_id := by
    rw [cofiberMap_comp]
    simp only [Iso.hom_inv_id, cofiberMap_id]
  inv_hom_id := by
    rw [cofiberMap_comp]
    simp only [Iso.inv_hom_id, cofiberMap_id]

variable (m : Fin (n - 1)) (X Y : CochainComplex (GradedBimodule k n) ℤ)

/-- `B_m ⊗ X`, term by term. -/
abbrev tensorComplex : CochainComplex (GradedBimodule k n) ℤ :=
  ((soergelTensorFunctor k n m).mapHomologicalComplex _).obj X

/-- `X{s}`, term by term. -/
abbrev shiftComplex (s : ℤ) : CochainComplex (GradedBimodule k n) ℤ :=
  ((GradedBimodule.shiftFunctor (k := k) (n := n) s).mapHomologicalComplex _).obj X

/-- Multiplication `B_m ⊗ X → X{-1}`, term by term. -/
def mulHom : tensorComplex m X ⟶ shiftComplex X (-1) where
  f l := soergelMul (X.X l) m
  comm' i j _ := (soergelMul_naturality m (X.d i j)).symm

/-- The unit map `X{1} → B_m ⊗ X`, term by term. -/
def unitHom : shiftComplex X 1 ⟶ tensorComplex m X where
  f l := soergelUnitMap (X.X l) m
  comm' i j _ := (soergelUnitMap_naturality m (X.d i j)).symm

theorem shiftMap_XIsoOfEq (s : ℤ) {a b : ℤ} (h : a = b) :
    shiftMap (X.XIsoOfEq h).hom s = ((shiftComplex X s).XIsoOfEq h).hom := by
  subst h; rfl

theorem tensorPositiveCrossing_d (i : ℤ) :
    (tensorPositiveCrossing m X).d i (i + 1) =
      prodLift (fst _ _ ≫ soergelTensorMap m (X.d i (i + 1)))
        (fst _ _ ≫ soergelMul (X.X i) m ≫
            shiftMap (X.XIsoOfEq (add_sub_cancel_right i 1).symm).hom (-1) -
          snd _ _ ≫ shiftMap (X.d (i - 1) (i + 1 - 1)) (-1)) :=
  CochainComplex.of_d (fun l ↦ ((X.X l).soergelTensor m).prod ((X.X (l - 1)).shift (-1)))
    (fun l ↦ prodLift
      (fst ((X.X l).soergelTensor m) ((X.X (l - 1)).shift (-1)) ≫
        soergelTensorMap m (X.d l (l + 1)))
      (fst ((X.X l).soergelTensor m) ((X.X (l - 1)).shift (-1)) ≫ soergelMul (X.X l) m ≫
          shiftMap (X.XIsoOfEq (add_sub_cancel_right l 1).symm).hom (-1) -
        snd ((X.X l).soergelTensor m) ((X.X (l - 1)).shift (-1)) ≫
          shiftMap (X.d (l - 1) (l + 1 - 1)) (-1))) i

theorem tensorNegativeCrossing_d (i : ℤ) :
    (tensorNegativeCrossing m X).d i (i + 1) =
      prodLift (-(fst _ _ ≫ shiftMap (X.d (i + 1) (i + 1 + 1)) 1))
        (fst _ _ ≫ soergelUnitMap (X.X (i + 1)) m +
          snd _ _ ≫ soergelTensorMap m (X.d i (i + 1))) :=
  CochainComplex.of_d (fun l ↦ ((X.X (l + 1)).shift 1).prod ((X.X l).soergelTensor m))
    (fun l ↦ prodLift
      (-(fst ((X.X (l + 1)).shift 1) ((X.X l).soergelTensor m) ≫
        shiftMap (X.d (l + 1) (l + 1 + 1)) 1))
      (fst ((X.X (l + 1)).shift 1) ((X.X l).soergelTensor m) ≫ soergelUnitMap (X.X (l + 1)) m +
        snd ((X.X (l + 1)).shift 1) ((X.X l).soergelTensor m) ≫
          soergelTensorMap m (X.d l (l + 1)))) i

/-- `F(σ_m) ⊗ X` is the fibre of multiplication. -/
def positiveCrossingIso : tensorPositiveCrossing m X ≅ fiber (mulHom m X) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j hij ↦ by
    obtain rfl : i + 1 = j := hij
    rw [fiber_d _ rfl, tensorPositiveCrossing_d, shiftMap_XIsoOfEq]
    erw [Category.id_comp]

/-- `F(σ_m⁻¹) ⊗ X` is the cofibre of the unit map. -/
def negativeCrossingIso : tensorNegativeCrossing m X ≅ cofiber (unitHom m X) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j hij ↦ by
    obtain rfl : i + 1 = j := hij
    rw [cofiber_d _ rfl, tensorNegativeCrossing_d]
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    erw [Category.id_comp]

variable {X Y}

/-- An additive functor applied to a homotopy equivalence, with homotopies the images of those
given. -/
def mapEquiv (F : GradedBimodule k n ⥤ GradedBimodule k n) [F.Additive] (e : HomotopyEquiv X Y) :
    HomotopyEquiv ((F.mapHomologicalComplex _).obj X) ((F.mapHomologicalComplex _).obj Y) where
  hom := (F.mapHomologicalComplex _).map e.hom
  inv := (F.mapHomologicalComplex _).map e.inv
  homotopyHomInvId :=
    { hom := fun i j ↦ F.map (e.homotopyHomInvId.hom i j)
      zero := fun i j w ↦ by rw [e.homotopyHomInvId.zero i j w, Functor.map_zero]; rfl
      comm := fun i ↦ by
        rw [← (F.mapHomologicalComplex _).map_comp, ← (F.mapHomologicalComplex _).map_id]
        exact (F.mapHomotopy e.homotopyHomInvId).comm i }
  homotopyInvHomId :=
    { hom := fun i j ↦ F.map (e.homotopyInvHomId.hom i j)
      zero := fun i j w ↦ by rw [e.homotopyInvHomId.zero i j w, Functor.map_zero]; rfl
      comm := fun i ↦ by
        rw [← (F.mapHomologicalComplex _).map_comp, ← (F.mapHomologicalComplex _).map_id]
        exact (F.mapHomotopy e.homotopyInvHomId).comm i }

/-- `F(σ_m) ⊗ -` preserves homotopy equivalences. -/
def positiveCrossingEquiv (e : HomotopyEquiv X Y) :
    HomotopyEquiv (tensorPositiveCrossing m X) (tensorPositiveCrossing m Y) :=
  (HomotopyEquiv.ofIso (positiveCrossingIso m X)).trans <|
    (fiberHomotopyEquiv (mapEquiv (soergelTensorFunctor k n m) e)
      (mapEquiv (GradedBimodule.shiftFunctor (k := k) (n := n) (-1)) e)
      (by ext l : 1; exact (soergelMul_naturality m (e.hom.f l)).symm)
      (by ext l : 1; exact (soergelMul_naturality m (e.inv.f l)).symm)
      (fun i j ↦ soergelMul_naturality m (e.homotopyHomInvId.hom i j))
      (fun i j ↦ soergelMul_naturality m (e.homotopyInvHomId.hom i j))).trans
    (HomotopyEquiv.ofIso (positiveCrossingIso m Y).symm)

/-- `F(σ_m⁻¹) ⊗ -` preserves homotopy equivalences. -/
def negativeCrossingEquiv (e : HomotopyEquiv X Y) :
    HomotopyEquiv (tensorNegativeCrossing m X) (tensorNegativeCrossing m Y) :=
  (HomotopyEquiv.ofIso (negativeCrossingIso m X)).trans <|
    (cofiberHomotopyEquiv (mapEquiv (GradedBimodule.shiftFunctor (k := k) (n := n) 1) e)
      (mapEquiv (soergelTensorFunctor k n m) e)
      (by ext l : 1; exact (soergelUnitMap_naturality m (e.hom.f l)).symm)
      (by ext l : 1; exact (soergelUnitMap_naturality m (e.inv.f l)).symm)
      (fun i j ↦ soergelUnitMap_naturality m (e.homotopyHomInvId.hom i j))
      (fun i j ↦ soergelUnitMap_naturality m (e.homotopyInvHomId.hom i j))).trans
    (HomotopyEquiv.ofIso (negativeCrossingIso m Y).symm)

end Canon.Lemmas.LinkHomology
