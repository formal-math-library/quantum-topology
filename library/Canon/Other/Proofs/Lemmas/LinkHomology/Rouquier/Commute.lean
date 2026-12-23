import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Exchange
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Inverse

/-!
# Crossings at distant positions commute

For `i` and `j` at distance at least two, `F(σ_i) ⊗ F(σ_j) ⊗ X` and `F(σ_j) ⊗ F(σ_i) ⊗ X` are
fibres of fibres of the same square, read along its two directions.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ}

/-- `(A ⊕ B) ⊕ (C ⊕ D) ≅ (A ⊕ C) ⊕ (B ⊕ D)`, with a change of sign on `D`. -/
def transposeProdIso (A B C D : GradedBimodule k n) :
    (A.prod B).prod (C.prod D) ≅ (A.prod C).prod (B.prod D) where
  hom := prodLift (prodLift (fst (A.prod B) (C.prod D) ≫ fst A B) (snd _ _ ≫ fst C D))
    (prodLift (fst _ _ ≫ snd A B) (-(snd _ _ ≫ snd C D)))
  inv := prodLift (prodLift (fst (A.prod C) (B.prod D) ≫ fst A C) (snd _ _ ≫ fst B D))
    (prodLift (fst _ _ ≫ snd A C) (-(snd _ _ ≫ snd B D)))
  hom_inv_id := by
    refine prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_) <;> simp
  inv_hom_id := by
    refine prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_) <;> simp

variable {A B C D : CochainComplex (GradedBimodule k n) ℤ}

theorem fiber_XIsoOfEq (f : A ⟶ B) {a b : ℤ} (h : a = b) :
    ((fiber f).XIsoOfEq h).hom = prodLift (fst _ _ ≫ (A.XIsoOfEq h).hom)
      (snd _ _ ≫ (B.XIsoOfEq (show a - 1 = b - 1 by rw [h])).hom) := by
  subst h
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  rfl

/-- A fibre of fibres may be formed along either direction of its square. -/
def transposeIso (f : A ⟶ B) (g : C ⟶ D) (α : A ⟶ C) (β : B ⟶ D) (h : f ≫ β = α ≫ g) :
    fiber (fiberMap α β h) ≅ fiber (fiberMap f g h.symm) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun l ↦ transposeProdIso (A.X l) (B.X (l - 1)) (C.X (l - 1)) (D.X (l - 1 - 1)))
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      have e : i - 1 + 1 = i + 1 - 1 := by omega
      rw [fiber_d (fiberMap α β h) rfl, fiber_d (fiberMap f g h.symm) rfl, fiber_d f rfl,
        fiber_d α rfl, fiber_d g e, fiber_d β e, fiber_XIsoOfEq, fiber_XIsoOfEq]
      dsimp only [transposeProdIso]
      refine prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_) <;>
        simp [Preadditive.comp_sub, Preadditive.sub_comp, f_comp_XIsoOfEq]
      abel

variable {i j : Fin (n - 1)} (X : CochainComplex (GradedBimodule k n) ℤ) (h : Distant i j)

/-- The exchange, term by term. -/
def exchangeChain :
    tensorComplex i (tensorComplex j X) ≅ tensorComplex j (tensorComplex i X) :=
  HomologicalComplex.Hom.isoOfComponents (fun l ↦ exchangeIso (X.X l) h)
    fun a b _ ↦ (exchangeHom_naturality h (X.d a b)).symm

/-- The fibre along `i` over the term `B_j ⊗ X`. -/
def innerExchangeIso :
    fiber (mulHom i (tensorComplex j X)) ≅
      fiber (((soergelTensorFunctor k n j).mapHomologicalComplex _).map (mulHom i X)) :=
  fiberIso (exchangeChain X h) (tensorShiftChain j X (-1)).symm (by
    ext l : 1
    change soergelMul ((X.X l).soergelTensor j) i ≫ shiftTensorHom (X.X l) j (-1) =
      exchangeHom (X.X l) h ≫ soergelTensorMap j (soergelMul (X.X l) i)
    have key := map_mul_exchange (X.X l) h.symm
    calc soergelMul ((X.X l).soergelTensor j) i ≫ shiftTensorHom (X.X l) j (-1)
        = (exchangeHom (X.X l) h ≫ exchangeHom (X.X l) h.symm) ≫
            soergelMul ((X.X l).soergelTensor j) i ≫ shiftTensorHom (X.X l) j (-1) := by
          rw [exchangeHom_exchangeHom, Category.id_comp]
      _ = exchangeHom (X.X l) h ≫ soergelTensorMap j (soergelMul (X.X l) i) ≫
            tensorShiftHom (X.X l) j (-1) ≫ shiftTensorHom (X.X l) j (-1) := by
          rw [Category.assoc, reassoc_of% key]
      _ = _ := congrArg (_ ≫ ·) (Category.comp_id _))

/-- The fibre along `i` over the term `X{-1}`. -/
def outerExchangeIso :
    fiber (mulHom i (shiftComplex X (-1))) ≅
      fiber (((GradedBimodule.shiftFunctor (k := k) (n := n) (-1)).mapHomologicalComplex _).map
        (mulHom i X)) :=
  fiberIso (tensorShiftChain i X (-1)) (Iso.refl _) (by ext l : 1; rfl)

/-- The square over the first term: multiplication at `j` commutes with the exchanges. -/
theorem map_mulHom_exchange :
    ((soergelTensorFunctor k n i).mapHomologicalComplex _).map (mulHom j X) ≫
        (tensorShiftChain i X (-1)).hom =
      (exchangeChain X h).hom ≫ mulHom j (tensorComplex i X) := by
  ext l : 1
  exact map_mul_exchange (X.X l) h

/-- The two fibres along `j` are matched by the exchanges. -/
theorem exchange_square :
    fiberMap (((soergelTensorFunctor k n i).mapHomologicalComplex _).map (mulHom j X))
          (((GradedBimodule.shiftFunctor (k := k) (n := n) (-1)).mapHomologicalComplex _).map
            (mulHom j X)) (mulHom_naturality i (mulHom j X)).symm ≫
        (outerExchangeIso X).hom =
      (innerExchangeIso X h).hom ≫
        fiberMap (mulHom j (tensorComplex i X)) (mulHom j (shiftComplex X (-1)))
          (mulHom_naturality j (mulHom i X)) := by
  dsimp only [outerExchangeIso, innerExchangeIso, fiberIso]
  rw [fiberMap_comp, fiberMap_comp]
  congr 1
  exact map_mulHom_exchange X h

/-- `F(σ_i) ⊗ F(σ_j) ⊗ X ≃ F(σ_j) ⊗ F(σ_i) ⊗ X` for distant `i` and `j`. -/
def commuteEquiv :
    HomotopyEquiv (tensorPositiveCrossing i (tensorPositiveCrossing j X))
      (tensorPositiveCrossing j (tensorPositiveCrossing i X)) :=
  ((positiveCrossingEquiv i (HomotopyEquiv.ofIso (positiveCrossingIso j X))).trans
    (HomotopyEquiv.ofIso
      (positiveCrossingFiberIso i (mulHom j X) ≪≫ transposeIso _ _ _ _ _ ≪≫
        fiberIso (innerExchangeIso X h) (outerExchangeIso X) (exchange_square X h) ≪≫
        (positiveCrossingFiberIso j (mulHom i X)).symm))).trans
    (positiveCrossingEquiv j (HomotopyEquiv.ofIso (positiveCrossingIso i X))).symm

end Canon.Lemmas.LinkHomology
