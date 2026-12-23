import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.CubeFiber

/-!
# The cube of three crossings `σ_a σ_b σ_a`

`F(σ_a) ⊗ F(σ_b) ⊗ F(σ_a) ⊗ X` is the total complex of the cube that has `B_a B_b B_a ⊗ X` in the
first corner and multiplications as edges.  The cubes for `(a, b)` and `(b, a)` have the same
corners except for the first and the middle one.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ}

section

variable (G : GradedBimodule k n ⥤ GradedBimodule k n) [G.Additive]
  {A B C D : CochainComplex (GradedBimodule k n) ℤ}

theorem mapFiberIso_naturality {f : A ⟶ B} {g : C ⟶ D} (α : A ⟶ C) (β : B ⟶ D)
    (h : f ≫ β = α ≫ g) :
    (G.mapHomologicalComplex _).map (fiberMap α β h) ≫ (mapFiberIso G g).hom =
      (mapFiberIso G f).hom ≫
        fiberMap ((G.mapHomologicalComplex _).map α) ((G.mapHomologicalComplex _).map β)
          (by rw [← Functor.map_comp, ← Functor.map_comp, h]) := by
  ext l : 1
  change G.map (prodLift (fst (A.X l) (B.X (l - 1)) ≫ α.f l)
      (snd (A.X l) (B.X (l - 1)) ≫ β.f (l - 1))) ≫
        prodLift (G.map (fst (C.X l) (D.X (l - 1)))) (G.map (snd (C.X l) (D.X (l - 1)))) =
    prodLift (G.map (fst (A.X l) (B.X (l - 1)))) (G.map (snd (A.X l) (B.X (l - 1)))) ≫
      prodLift (fst (G.obj (A.X l)) (G.obj (B.X (l - 1))) ≫ G.map (α.f l))
        (snd _ _ ≫ G.map (β.f (l - 1)))
  refine prod_hom_ext ?_ ?_ <;> simp [← G.map_comp, -Functor.map_comp]

/-- An additive functor applied to a map of fibres, as a map of fibres. -/
def mapFiberMapIso {f : A ⟶ B} {g : C ⟶ D} (α : A ⟶ C) (β : B ⟶ D) (h : f ≫ β = α ≫ g) :
    fiber ((G.mapHomologicalComplex _).map (fiberMap α β h)) ≅
      fiber (fiberMap (f := (G.mapHomologicalComplex _).map f)
        (f' := (G.mapHomologicalComplex _).map g) ((G.mapHomologicalComplex _).map α)
        ((G.mapHomologicalComplex _).map β)
          (by rw [← Functor.map_comp, ← Functor.map_comp, h])) :=
  fiberIso (mapFiberIso G f) (mapFiberIso G g) (mapFiberIso_naturality G α β h)

end

section

variable {A B A₁ B₁ A₂ B₂ A₃ B₃ : CochainComplex (GradedBimodule k n) ℤ}
  {f : A ⟶ B} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
  (eA : A ≅ A₂) (eB : B ≅ B₂) (he : f ≫ eB.hom = eA.hom ≫ f₂)
  {α : A ⟶ A₁} {β : B ⟶ B₁} {h : f ≫ β = α ≫ f₁}

/-- A square of maps of fibres whose vertical maps come from isomorphisms. -/
theorem fiberIso_square (eA' : A₁ ≅ A₃) (eB' : B₁ ≅ B₃) (he' : f₁ ≫ eB'.hom = eA'.hom ≫ f₃)
    {γ : A₂ ⟶ A₃} {δ : B₂ ⟶ B₃} {g : f₂ ≫ δ = γ ≫ f₃}
    (hA : α ≫ eA'.hom = eA.hom ≫ γ) (hB : β ≫ eB'.hom = eB.hom ≫ δ) :
    fiberMap α β h ≫ (fiberIso eA' eB' he').hom =
      (fiberIso eA eB he).hom ≫ fiberMap γ δ g := by
  dsimp only [fiberIso]
  rw [fiberMap_comp, fiberMap_comp]
  simp only [hA, hB]

/-- A square of maps of fibres with one vertical side the identity. -/
theorem fiberIso_square_refl {γ : A₂ ⟶ A₁} {δ : B₂ ⟶ B₁} {g : f₂ ≫ δ = γ ≫ f₁}
    (hA : α = eA.hom ≫ γ) (hB : β = eB.hom ≫ δ) :
    fiberMap α β h ≫ (Iso.refl (fiber f₁)).hom =
      (fiberIso eA eB he).hom ≫ fiberMap γ δ g := by
  dsimp only [fiberIso, Iso.refl_hom]
  rw [Category.comp_id, fiberMap_comp]
  simp only [hA, hB]

end

/-- `B_m ⊗ -` applied to a map of complexes. -/
abbrev tensorMap {X Y : CochainComplex (GradedBimodule k n) ℤ} (m : Fin (n - 1)) (f : X ⟶ Y) :
    tensorComplex m X ⟶ tensorComplex m Y :=
  ((soergelTensorFunctor k n m).mapHomologicalComplex _).map f

/-- The shift by `-1` applied to a map of complexes. -/
abbrev shiftHom {X Y : CochainComplex (GradedBimodule k n) ℤ} (f : X ⟶ Y) :
    shiftComplex X (-1) ⟶ shiftComplex Y (-1) :=
  ((GradedBimodule.shiftFunctor (k := k) (n := n) (-1)).mapHomologicalComplex _).map f

/-- `F(σ_m)` applied to the fibre of a square. -/
def positiveCrossingSquareIso (m : Fin (n - 1)) {A B C D : CochainComplex (GradedBimodule k n) ℤ}
    {f : A ⟶ B} {g : C ⟶ D} (α : A ⟶ C) (β : B ⟶ D) (h : f ≫ β = α ≫ g) :
    tensorPositiveCrossing m (fiber (fiberMap α β h)) ≅
      fiber (fiberMap
        (f := fiberMap (f := tensorMap m f) (f' := tensorMap m g) (tensorMap m α) (tensorMap m β)
          (by rw [← Functor.map_comp, ← Functor.map_comp, h]))
        (f' := fiberMap (f := shiftHom f) (f' := shiftHom g) (shiftHom α) (shiftHom β)
          (by rw [← Functor.map_comp, ← Functor.map_comp, h]))
        (fiberMap (mulHom m A) (mulHom m B) (mulHom_naturality m f))
        (fiberMap (mulHom m C) (mulHom m D) (mulHom_naturality m g))
        (by
          rw [fiberMap_comp, fiberMap_comp]
          congr 1
          · exact mulHom_naturality m α
          · exact mulHom_naturality m β)) :=
  positiveCrossingFiberIso m (fiberMap α β h) ≪≫
    fiberIso (mapFiberMapIso (soergelTensorFunctor k n m) α β h)
      (mapFiberMapIso (GradedBimodule.shiftFunctor (k := k) (n := n) (-1)) α β h)
      (by
        dsimp only [mapFiberMapIso, fiberIso]
        rw [fiberMap_comp, fiberMap_comp]
        congr 1
        · exact mulHom_fiber m f
        · exact mulHom_fiber m g)

variable (X : CochainComplex (GradedBimodule k n) ℤ) (a b : Fin (n - 1))

/-- `B_a B_b ⊗ X → B_a ⊗ X{-1}`, multiplication at `b`. -/
def innerMul : tensorComplex a (tensorComplex b X) ⟶ shiftComplex (tensorComplex a X) (-1) :=
  tensorMap a (mulHom b X) ≫ (tensorShiftChain a X (-1)).hom

theorem mulHom_shift : mulHom a (shiftComplex X (-1)) =
    (tensorShiftChain a X (-1)).hom ≫ shiftHom (mulHom a X) := by
  ext l : 1
  rfl

theorem tensorShiftChain_naturality {Y : CochainComplex (GradedBimodule k n) ℤ} (f : X ⟶ Y) :
    tensorMap a (shiftHom f) ≫ (tensorShiftChain a Y (-1)).hom =
      (tensorShiftChain a X (-1)).hom ≫ shiftHom (tensorMap a f) := by
  ext l : 1
  exact tensorShiftHom_naturality (f.f l) (-1)

theorem innerMul_mul : innerMul X a b ≫ shiftHom (mulHom a X) =
    mulHom a (tensorComplex b X) ≫ shiftHom (mulHom b X) := by
  rw [innerMul, Category.assoc, ← mulHom_shift]
  exact mulHom_naturality a (mulHom b X)

theorem map_innerMul {Y : CochainComplex (GradedBimodule k n) ℤ}
    (f : Y ⟶ shiftComplex (tensorComplex b X) (-1)) :
    (tensorMap a f ≫ (tensorShiftChain a (tensorComplex b X) (-1)).hom) ≫
        shiftHom (innerMul X a b) =
      tensorMap a (f ≫ shiftHom (mulHom b X)) ≫
        (tensorShiftChain a (shiftComplex X (-1)) (-1)).hom ≫
          shiftHom (tensorShiftChain a X (-1)).hom := by
  rw [innerMul, shiftHom, Functor.map_comp, Category.assoc,
    ← reassoc_of% tensorShiftChain_naturality (tensorComplex b X) a (mulHom b X)]
  simp only [tensorMap, shiftHom, Functor.map_comp, Category.assoc]

/-- `B_a B_b B_a ⊗ X → B_a B_b ⊗ X{-1}`, multiplication on the right. -/
def crossingMulHom : tensorComplex a (tensorComplex b (tensorComplex a X)) ⟶
    shiftComplex (tensorComplex a (tensorComplex b X)) (-1) :=
  tensorMap a (innerMul X b a) ≫ (tensorShiftChain a (tensorComplex b X) (-1)).hom

/-- The corners shared by the cubes of `σ_a σ_b σ_a` and `σ_b σ_a σ_b`. -/
abbrev crossingCorners : Corners k n where
  U := shiftComplex (tensorComplex a (tensorComplex b X)) (-1)
  V := shiftComplex (tensorComplex b (tensorComplex a X)) (-1)
  S := shiftComplex (shiftComplex (tensorComplex a X) (-1)) (-1)
  T := shiftComplex (shiftComplex (tensorComplex b X) (-1)) (-1)
  E := shiftComplex (shiftComplex (shiftComplex X (-1)) (-1)) (-1)
  us := shiftHom (innerMul X a b)
  ut := shiftHom (mulHom a (tensorComplex b X))
  vs := shiftHom (mulHom b (tensorComplex a X))
  vt := shiftHom (innerMul X b a)
  es := shiftHom (shiftHom (mulHom a X))
  et := shiftHom (shiftHom (mulHom b X))
  hu := by rw [← Functor.map_comp, ← Functor.map_comp, innerMul_mul]
  hv := by rw [← Functor.map_comp, ← Functor.map_comp, innerMul_mul]

/-- The cube of `σ_a σ_b σ_a`. -/
abbrev crossingSide : Side (crossingCorners X a b) where
  A := tensorComplex a (tensorComplex b (tensorComplex a X))
  M := shiftComplex (tensorComplex a (tensorComplex a X)) (-1)
  aU := crossingMulHom X a b
  aM := innerMul (tensorComplex a X) a b
  aV := mulHom a (tensorComplex b (tensorComplex a X))
  m₁ := shiftHom (innerMul X a a)
  m₃ := shiftHom (mulHom a (tensorComplex a X))
  aM_m₁ := by
    rw [crossingMulHom, map_innerMul, innerMul, map_innerMul, innerMul_mul]
  aV_vt := by
    rw [crossingMulHom, Category.assoc, ← mulHom_shift]
    exact (mulHom_naturality a (innerMul X b a)).symm
  aM_m₃ := innerMul_mul (tensorComplex a X) a b
  m_es := by rw [← Functor.map_comp, ← Functor.map_comp, innerMul_mul]

/-- `B_a B_b ⊗ X{-1} ≅ B_a B_b ⊗ X` shifted. -/
def cornerIsoU : tensorComplex a (tensorComplex b (shiftComplex X (-1))) ≅
    shiftComplex (tensorComplex a (tensorComplex b X)) (-1) :=
  ((soergelTensorFunctor k n a).mapHomologicalComplex _).mapIso (tensorShiftChain b X (-1)) ≪≫
    tensorShiftChain a (tensorComplex b X) (-1)

/-- `B_a ⊗ X{-1}{-1} ≅ B_a ⊗ X` shifted twice. -/
def cornerIsoS : tensorComplex a (shiftComplex (shiftComplex X (-1)) (-1)) ≅
    shiftComplex (shiftComplex (tensorComplex a X) (-1)) (-1) :=
  tensorShiftChain a (shiftComplex X (-1)) (-1) ≪≫
    ((GradedBimodule.shiftFunctor (k := k) (n := n) (-1)).mapHomologicalComplex _).mapIso
      (tensorShiftChain a X (-1))

/-- The inner pair over `B_a B_b`. -/
abbrev innerIsoAU : fiber (tensorMap a (tensorMap b (mulHom a X))) ≅
    fiber (crossingSide X a b).aU :=
  fiberIso (Iso.refl _) (cornerIsoU X a b) (by
    simp [crossingSide, crossingMulHom, innerMul, cornerIsoU, tensorMap, Functor.map_comp])

/-- The inner pair over `B_a`. -/
abbrev innerIsoMS : fiber (tensorMap a (shiftHom (mulHom a X))) ≅
    fiber (crossingSide X a b).m₁ :=
  fiberIso (tensorShiftChain a (tensorComplex a X) (-1)) (cornerIsoS X a) (by
    dsimp only [crossingSide, innerMul, cornerIsoS, Iso.trans_hom, Functor.mapIso_hom]
    rw [reassoc_of% tensorShiftChain_naturality (tensorComplex a X) a (mulHom a X)]
    simp only [shiftHom, Functor.map_comp])

/-- The inner pair over `B_b`. -/
abbrev innerIsoVT : fiber (shiftHom (tensorMap b (mulHom a X))) ≅
    fiber (crossingCorners X a b).vt :=
  fiberIso (Iso.refl _)
    (((GradedBimodule.shiftFunctor (k := k) (n := n) (-1)).mapHomologicalComplex _).mapIso
      (tensorShiftChain b X (-1)))
    (by simp [innerMul, shiftHom, Functor.map_comp])

theorem mulHom_cornerIsoU : mulHom a (tensorComplex b (shiftComplex X (-1))) ≫
      shiftHom (tensorShiftChain b X (-1)).hom =
    (cornerIsoU X a b).hom ≫ shiftHom (mulHom a (tensorComplex b X)) := by
  rw [cornerIsoU, Iso.trans_hom, Category.assoc, ← mulHom_shift]
  exact (mulHom_naturality a (tensorShiftChain b X (-1)).hom).symm

theorem tensorMap_mulHom_cornerIso : tensorMap a (mulHom b (shiftComplex X (-1))) ≫
      (cornerIsoS X a).hom = (cornerIsoU X a b).hom ≫ shiftHom (innerMul X a b) := by
  rw [mulHom_shift X b, cornerIsoU, Iso.trans_hom, Functor.mapIso_hom, innerMul, cornerIsoS,
    Iso.trans_hom, Functor.mapIso_hom, tensorMap, Functor.map_comp, Category.assoc, Category.assoc,
    reassoc_of% tensorShiftChain_naturality (tensorComplex b X) a (mulHom b X)]
  simp only [shiftHom, Functor.map_comp]

theorem mulHom_cornerIsoS : mulHom a (shiftComplex (shiftComplex X (-1)) (-1)) =
    (cornerIsoS X a).hom ≫ shiftHom (shiftHom (mulHom a X)) := by
  rw [mulHom_shift, mulHom_shift, cornerIsoS, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  simp only [shiftHom, Functor.map_comp]

/-- `F(σ_a) ⊗ F(σ_b) ⊗ F(σ_a) ⊗ X` is the total complex of its cube. -/
def tripleCrossingEquiv :
    HomotopyEquiv
      (tensorPositiveCrossing a (tensorPositiveCrossing b (tensorPositiveCrossing a X)))
      (crossingSide X a b).total :=
  ((positiveCrossingEquiv a (positiveCrossingEquiv b
      (HomotopyEquiv.ofIso (positiveCrossingIso a X)))).trans
    (positiveCrossingEquiv a (HomotopyEquiv.ofIso (positiveCrossingFiberIso b (mulHom a X))))).trans
  (HomotopyEquiv.ofIso
    (positiveCrossingSquareIso a (mulHom b (tensorComplex a X)) (mulHom b (shiftComplex X (-1)))
        (mulHom_naturality b (mulHom a X)) ≪≫
      fiberIso
        (fiberIso (innerIsoAU X a b) (innerIsoMS X a b)
          (fiberIso_square _ _ _ _ _ _ (Category.id_comp _).symm
            (tensorMap_mulHom_cornerIso X a b)))
        (fiberIso (innerIsoVT X a b) (Iso.refl _)
          (fiberIso_square_refl _ _ _ (Category.id_comp _).symm (by
            simp [mulHom_shift X b, shiftHom, Functor.map_comp])))
        (fiberIso_square _ _ _ _ _ _
          (fiberIso_square _ _ _ _ _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
            (mulHom_cornerIsoU X a b))
          (fiberIso_square_refl _ _ _ (mulHom_shift (tensorComplex a X) a)
            (mulHom_cornerIsoS X a))) ≪≫
      (crossingSide X a b).nestedIso))

end Canon.Lemmas.LinkHomology
