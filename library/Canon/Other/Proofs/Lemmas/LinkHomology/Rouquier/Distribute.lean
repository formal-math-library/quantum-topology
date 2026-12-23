import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.MiddleSquare

/-!
# Additive functors and fibres

An additive functor commutes with fibres and cofibres, naturally in the functor; this computes the
crossing functors applied to a fibre or a cofibre.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The inclusion of the first summand. -/
def inl (M N : GradedBimodule k n) : M ⟶ M.prod N := prodLift (𝟙 M) 0

/-- The inclusion of the second summand. -/
def inr (M N : GradedBimodule k n) : N ⟶ M.prod N := prodLift 0 (𝟙 N)

@[reassoc (attr := simp)]
theorem inl_fst (M N : GradedBimodule k n) : inl M N ≫ fst M N = 𝟙 M := prodLift_fst _ _

@[reassoc (attr := simp)]
theorem inl_snd (M N : GradedBimodule k n) : inl M N ≫ snd M N = 0 := prodLift_snd _ _

@[reassoc (attr := simp)]
theorem inr_fst (M N : GradedBimodule k n) : inr M N ≫ fst M N = 0 := prodLift_fst _ _

@[reassoc (attr := simp)]
theorem inr_snd (M N : GradedBimodule k n) : inr M N ≫ snd M N = 𝟙 N := prodLift_snd _ _

theorem fst_inl_add_snd_inr (M N : GradedBimodule k n) :
    fst M N ≫ inl M N + snd M N ≫ inr M N = 𝟙 (M.prod N) := by
  refine prod_hom_ext ?_ ?_ <;> simp [Preadditive.add_comp]

variable {n' : ℕ} (G : GradedBimodule k n ⥤ GradedBimodule k n') [G.Additive]

/-- An additive functor takes `M ⊕ N` to the sum of its values. -/
def mapProdIso (M N : GradedBimodule k n) : G.obj (M.prod N) ≅ (G.obj M).prod (G.obj N) where
  hom := prodLift (G.map (fst M N)) (G.map (snd M N))
  inv := fst _ _ ≫ G.map (inl M N) + snd _ _ ≫ G.map (inr M N)
  hom_inv_id := by
    simp [Preadditive.comp_add, ← G.map_comp, -Functor.map_comp, ← G.map_add, -Functor.map_add,
      fst_inl_add_snd_inr]
  inv_hom_id := by
    refine prod_hom_ext ?_ ?_ <;> simp [Preadditive.add_comp, ← G.map_comp, -Functor.map_comp]

theorem mapProdIso_comm {M N M' N' : GradedBimodule k n} (a : M ⟶ M') (b : M ⟶ N') (c : N ⟶ N') :
    prodLift (G.map (fst M N)) (G.map (snd M N)) ≫
        prodLift (fst (G.obj M) (G.obj N) ≫ G.map a)
          (fst (G.obj M) (G.obj N) ≫ G.map b + snd (G.obj M) (G.obj N) ≫ G.map c) =
      G.map (prodLift (fst M N ≫ a) (fst M N ≫ b + snd M N ≫ c)) ≫
        prodLift (G.map (fst M' N')) (G.map (snd M' N')) := by
  refine prod_hom_ext ?_ ?_ <;>
    simp [← G.map_comp, -Functor.map_comp, ← G.map_add, -Functor.map_add,
      Preadditive.comp_add]

theorem map_XIsoOfEq (A : CochainComplex (GradedBimodule k n) ℤ) {a b : ℤ} (h : a = b) :
    G.map (A.XIsoOfEq h).hom =
      (((G.mapHomologicalComplex _).obj A).XIsoOfEq h).hom := by
  subst h; simp; rfl

variable {A B : CochainComplex (GradedBimodule k n) ℤ}

/-- An additive functor commutes with fibres. -/
def mapFiberIso (f : A ⟶ B) :
    (G.mapHomologicalComplex _).obj (fiber f) ≅ fiber ((G.mapHomologicalComplex _).map f) :=
  HomologicalComplex.Hom.isoOfComponents (fun l ↦ mapProdIso G (A.X l) (B.X (l - 1)))
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      rw [fiber_d _ rfl]
      change prodLift (G.map (fst (A.X i) (B.X (i - 1)))) (G.map (snd (A.X i) (B.X (i - 1)))) ≫ _ =
        G.map ((fiber f).d i (i + 1)) ≫
          prodLift (G.map (fst (A.X (i + 1)) (B.X (i + 1 - 1))))
            (G.map (snd (A.X (i + 1)) (B.X (i + 1 - 1))))
      rw [fiber_d f rfl, ← map_XIsoOfEq]
      have key := mapProdIso_comm G (A.d i (i + 1))
        (f.f i ≫ (B.XIsoOfEq (show i = i + 1 - 1 by omega)).hom) (-B.d (i - 1) (i + 1 - 1))
      simp only [G.map_neg, Preadditive.comp_neg, ← sub_eq_add_neg, G.map_comp] at key
      exact key

/-- An additive functor commutes with cofibres. -/
def mapCofiberIso (f : A ⟶ B) :
    (G.mapHomologicalComplex _).obj (cofiber f) ≅ cofiber ((G.mapHomologicalComplex _).map f) :=
  HomologicalComplex.Hom.isoOfComponents (fun l ↦ mapProdIso G (A.X (l + 1)) (B.X l))
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      rw [cofiber_d _ rfl]
      change prodLift (G.map (fst (A.X (i + 1)) (B.X i))) (G.map (snd (A.X (i + 1)) (B.X i))) ≫ _ =
        G.map ((cofiber f).d i (i + 1)) ≫
          prodLift (G.map (fst (A.X (i + 1 + 1)) (B.X (i + 1))))
            (G.map (snd (A.X (i + 1 + 1)) (B.X (i + 1))))
      rw [cofiber_d f rfl]
      simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
      have key := mapProdIso_comm G (-A.d (i + 1) (i + 1 + 1)) (f.f (i + 1)) (B.d i (i + 1))
      simp only [G.map_neg, Preadditive.comp_neg] at key
      exact key

variable (m : Fin (n - 1))

theorem mulHom_naturality {C D : CochainComplex (GradedBimodule k n) ℤ} (f : C ⟶ D) :
    ((soergelTensorFunctor k n m).mapHomologicalComplex _).map f ≫ mulHom m D =
      mulHom m C ≫
        ((GradedBimodule.shiftFunctor (k := k) (n := n) (-1)).mapHomologicalComplex _).map f := by
  ext l : 1
  exact soergelMul_naturality m (f.f l)

theorem unitHom_naturality {C D : CochainComplex (GradedBimodule k n) ℤ} (f : C ⟶ D) :
    ((GradedBimodule.shiftFunctor (k := k) (n := n) 1).mapHomologicalComplex _).map f ≫
      unitHom m D =
      unitHom m C ≫ ((soergelTensorFunctor k n m).mapHomologicalComplex _).map f := by
  ext l : 1
  exact soergelUnitMap_naturality m (f.f l)

theorem mulHom_fiber (f : A ⟶ B) :
    mulHom m (fiber f) ≫
        (mapFiberIso (GradedBimodule.shiftFunctor (k := k) (n := n) (-1)) f).hom =
      (mapFiberIso (soergelTensorFunctor k n m) f).hom ≫
        fiberMap (mulHom m A) (mulHom m B) (mulHom_naturality m f) := by
  ext l : 1
  refine prod_hom_ext ?_ ?_
  · exact (soergelMul_naturality m (fst (A.X l) (B.X (l - 1)))).symm
  · exact (soergelMul_naturality m (snd (A.X l) (B.X (l - 1)))).symm

/-- `F(σ_m) ⊗ fib(f)` as a fibre of fibres. -/
def positiveCrossingFiberIso (f : A ⟶ B) :
    tensorPositiveCrossing m (fiber f) ≅
      fiber (fiberMap (mulHom m A) (mulHom m B) (mulHom_naturality m f)) :=
  positiveCrossingIso m (fiber f) ≪≫
    fiberIso (mapFiberIso (soergelTensorFunctor k n m) f)
      (mapFiberIso (GradedBimodule.shiftFunctor (k := k) (n := n) (-1)) f) (mulHom_fiber m f)

/-- `F(σ_m) ⊗ cofib(f)` as a fibre of cofibres. -/
def positiveCrossingCofiberIso (f : A ⟶ B) :
    tensorPositiveCrossing m (cofiber f) ≅
      fiber (cofiberMap (mulHom m A) (mulHom m B) (mulHom_naturality m f)) :=
  positiveCrossingIso m (cofiber f) ≪≫
    fiberIso (mapCofiberIso (soergelTensorFunctor k n m) f)
      (mapCofiberIso (GradedBimodule.shiftFunctor (k := k) (n := n) (-1)) f) (by
        ext l : 1
        refine prod_hom_ext ?_ ?_
        · exact (soergelMul_naturality m (fst (A.X (l + 1)) (B.X l))).symm
        · exact (soergelMul_naturality m (snd (A.X (l + 1)) (B.X l))).symm)

/-- `F(σ_m⁻¹) ⊗ fib(f)` as a cofibre of fibres. -/
def negativeCrossingFiberIso (f : A ⟶ B) :
    tensorNegativeCrossing m (fiber f) ≅
      cofiber (fiberMap (unitHom m A) (unitHom m B) (unitHom_naturality m f)) :=
  negativeCrossingIso m (fiber f) ≪≫
    cofiberIso (mapFiberIso (GradedBimodule.shiftFunctor (k := k) (n := n) 1) f)
      (mapFiberIso (soergelTensorFunctor k n m) f) (by
        ext l : 1
        refine prod_hom_ext ?_ ?_
        · exact (soergelUnitMap_naturality m (fst (A.X l) (B.X (l - 1)))).symm
        · exact (soergelUnitMap_naturality m (snd (A.X l) (B.X (l - 1)))).symm)

variable {P Q S T : CochainComplex (GradedBimodule k n) ℤ}
  {u : P ⟶ Q} {v : P ⟶ S} {g : Q ⟶ T} {w : S ⟶ T}

/-- A fibre of cofibres as a square around its middle. -/
def fiberCofiberIso (h : u ≫ g = v ≫ w) :
    fiber (cofiberMap v g h) ≅ middleSquare u v g w h :=
  HomologicalComplex.Hom.isoOfComponents
    (fun l ↦
      { hom := prodLift (fst ((P.X (l + 1)).prod (Q.X l)) ((S.X (l - 1 + 1)).prod (T.X (l - 1))))
          (snd _ _ ≫ prodLift (fst _ _ ≫ (S.XIsoOfEq (sub_add_cancel l 1)).hom) (snd _ _))
        inv := prodLift (fst ((P.X (l + 1)).prod (Q.X l)) ((S.X l).prod (T.X (l - 1))))
          (snd _ _ ≫ prodLift (fst _ _ ≫ (S.XIsoOfEq (sub_add_cancel l 1)).inv) (snd _ _))
        hom_inv_id := by
          change _ = 𝟙 (((P.X (l + 1)).prod (Q.X l)).prod ((S.X (l - 1 + 1)).prod (T.X (l - 1))))
          refine prod_hom_ext ?_ (prod_hom_ext ?_ ?_) <;> simp
        inv_hom_id := by
          change _ = 𝟙 (((P.X (l + 1)).prod (Q.X l)).prod ((S.X l).prod (T.X (l - 1))))
          refine prod_hom_ext ?_ (prod_hom_ext ?_ ?_) <;> simp })
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      rw [middleSquare_d u v g w h rfl, fiber_d (cofiberMap v g h) rfl]
      have hi : (cofiber w).d (i - 1) (i + 1 - 1) =
          prodLift (-(fst _ _ ≫ S.d (i - 1 + 1) (i + 1 - 1 + 1)))
            (fst _ _ ≫ w.f (i - 1 + 1) ≫ (T.XIsoOfEq (show i - 1 + 1 = i + 1 - 1 by omega)).hom +
              snd _ _ ≫ T.d (i - 1) (i + 1 - 1)) := cofiber_d w (by omega)
      have hc : ((cofiber w).XIsoOfEq (show i = i + 1 - 1 by omega)).hom =
          prodLift (fst _ _ ≫ (S.XIsoOfEq (show i + 1 = i + 1 - 1 + 1 by omega)).hom)
            (snd _ _ ≫ (T.XIsoOfEq (show i = i + 1 - 1 by omega)).hom) := by
        generalize show i = i + 1 - 1 by omega = e
        generalize show i + 1 = i + 1 - 1 + 1 by omega = e'
        generalize i + 1 - 1 = p at e e' ⊢
        subst e
        simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
        rfl
      rw [hi, hc, cofiber_d u rfl]
      refine prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_) <;>
        simp [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.sub_comp,
          f_comp_XIsoOfEq]
      all_goals abel

/-- `(P ⊕ S) ⊕ (Q ⊕ T) ≅ (P ⊕ Q) ⊕ (S' ⊕ T)`, with a change of sign on `S`. -/
def swapMiddleIso {P S Q T S' : GradedBimodule k n} (e : S ≅ S') :
    (P.prod S).prod (Q.prod T) ≅ (P.prod Q).prod (S'.prod T) where
  hom := prodLift (prodLift (fst (P.prod S) (Q.prod T) ≫ fst P S) (snd _ _ ≫ fst Q T))
    (prodLift (-(fst _ _ ≫ snd P S ≫ e.hom)) (snd _ _ ≫ snd Q T))
  inv := prodLift (prodLift (fst (P.prod Q) (S'.prod T) ≫ fst P Q)
      (-(snd _ _ ≫ fst S' T ≫ e.inv)))
    (prodLift (fst _ _ ≫ snd P Q) (snd _ _ ≫ snd S' T))
  hom_inv_id := by
    refine prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_) <;> simp
  inv_hom_id := by
    refine prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_) <;> simp

/-- A cofibre of fibres as a square around its middle; the sign of `S` changes. -/
def cofiberFiberIso (h : u ≫ g = v ≫ w) :
    cofiber (fiberMap u w h.symm) ≅ middleSquare u v g w h :=
  HomologicalComplex.Hom.isoOfComponents
    (fun l ↦ swapMiddleIso (S.XIsoOfEq (add_sub_cancel_right l 1)))
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      rw [middleSquare_d u v g w h rfl, cofiber_d (fiberMap u w h.symm) rfl, fiber_d v rfl,
        fiber_d g rfl]
      dsimp only [swapMiddleIso]
      refine prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_) <;>
        simp [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
          Preadditive.sub_comp, f_comp_XIsoOfEq] <;> abel

end Canon.Lemmas.LinkHomology
