import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeStep
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeTransport
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Cones of natural maps between functors to complexes of modules

A functor that is isomorphic to the functor of mapping cones of a natural map is a cone in terms of
elements.
-/

open CategoryTheory Limits

universe w v u

noncomputable section

namespace StatementNotions.WebsterWilliamson

open _root_.WebsterWilliamson CochainComplex.mappingCone

section Map

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
  (comm : φ₁ ≫ b = a ≫ φ₂)

theorem inr_map : inr φ₁ ≫ map φ₁ φ₂ a b comm = b ≫ inr φ₂ := by
  simp [map]

theorem inl_v_map_f (p q : ℤ) (h : p + (-1) = q) :
    (inl φ₁).v p q h ≫ (map φ₁ φ₂ a b comm).f q = a.f p ≫ (inl φ₂).v p q h := by
  simp [map]

end Map

section Inclusions

variable {C D : Type*} [Category* C] [Category* D] [Preadditive D] [HasBinaryBiproducts D]
  {A B : C ⥤ CochainComplex D ℤ} (τ : A ⟶ B)

/-- The inclusion of the target of a natural map into the functor of its mapping cones. -/
def coneInr : B ⟶ coneFunctor τ where
  app E := inr (τ.app E)
  naturality _ _ f := (inr_map _ _ _ _ (τ.naturality f).symm).symm

/-- The inclusion of the source of a natural map into the functor of its mapping cones. -/
def coneInl (E : C) {c c' : ℤ} (h : c + 1 = c') :
    (A.obj E).X c' ⟶ ((coneFunctor τ).obj E).X c :=
  (inl (τ.app E)).v c' c (by lia)

theorem coneInl_naturality {E F : C} (f : E ⟶ F) {c c' : ℤ} (h : c + 1 = c') :
    coneInl τ E h ≫ ((coneFunctor τ).map f).f c = (A.map f).f c' ≫ coneInl τ F h :=
  inl_v_map_f _ _ _ _ (τ.naturality f).symm c' c (by lia)

theorem coneInl_d (E : C) {c c' c'' : ℤ} (h : c + 1 = c') (h' : c' + 1 = c'') :
    coneInl τ E h ≫ ((coneFunctor τ).obj E).d c c' =
      (τ.app E).f c' ≫ ((coneInr τ).app E).f c' - (A.obj E).d c' c'' ≫ coneInl τ E h' :=
  inl_v_d (τ.app E) c' c c'' (by lia) (by lia)

theorem coneInl_comp_XIsoOfEq (E : C) {c c₁ c' : ℤ} (h : c + 1 = c') (h₁ : c₁ + 1 = c')
    (e : c = c₁) : coneInl τ E h ≫ (((coneFunctor τ).obj E).XIsoOfEq e).hom = coneInl τ E h₁ := by
  subst e
  simp

theorem coneInl_d_sub_one (E : C) {c c' : ℤ} (h : c + 1 = c') :
    coneInl τ E (neg_add_cancel_right c 1) ≫ ((coneFunctor τ).obj E).d (c + -1) (c' + -1) =
      (τ.app E).f c ≫ ((coneInr τ).app E).f c ≫
        (((coneFunctor τ).obj E).XIsoOfEq (by lia : c = c' + -1)).hom -
      (A.obj E).d c c' ≫ coneInl τ E (neg_add_cancel_right c' 1) := by
  rw [← HomologicalComplex.d_comp_XIsoOfEq_hom _ (by lia : c = c' + -1), ← Category.assoc,
    coneInl_d τ E (neg_add_cancel_right c 1) h, Preadditive.sub_comp, Category.assoc,
    Category.assoc, coneInl_comp_XIsoOfEq τ E h (neg_add_cancel_right c' 1)]

theorem coneInr_d_sub_one (E : C) {c c' c'' : ℤ} (h : c + 1 = c') (h' : c' + 1 = c'') :
    (((coneInr τ).app E).f c ≫ (((coneFunctor τ).obj E).XIsoOfEq (by lia : c = c' + -1)).hom) ≫
      ((coneFunctor τ).obj E).d (c' + -1) (c'' + -1) =
    (B.obj E).d c c' ≫ ((coneInr τ).app E).f c' ≫
      (((coneFunctor τ).obj E).XIsoOfEq (by lia : c' = c'' + -1)).hom := by
  rw [Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d,
    ← HomologicalComplex.d_comp_XIsoOfEq_hom _ (by lia : c' = c'' + -1), ← Category.assoc,
    ((coneInr τ).app E).comm, Category.assoc]

theorem coneInr_naturality_sub_one {E F : C} (f : E ⟶ F) {c c' : ℤ} (h : c + 1 = c') :
    (((coneInr τ).app E).f c ≫ (((coneFunctor τ).obj E).XIsoOfEq (by lia : c = c' + -1)).hom) ≫
      ((coneFunctor τ).map f).f (c' + -1) =
    (B.map f).f c ≫ ((coneInr τ).app F).f c ≫
      (((coneFunctor τ).obj F).XIsoOfEq (by lia : c = c' + -1)).hom := by
  have h₁ : ((coneInr τ).app E).f c ≫ ((coneFunctor τ).map f).f c =
      (B.map f).f c ≫ ((coneInr τ).app F).f c :=
    (congrArg (fun φ => φ.f c) ((coneInr τ).naturality f)).symm
  rw [Category.assoc, ← HomologicalComplex.XIsoOfEq_hom_naturality, ← Category.assoc, h₁,
    Category.assoc]

section Shift

variable {N : C ⥤ CochainComplex D ℤ} (ε : coneFunctor τ ⋙ shiftFunctor _ (-1 : ℤ) ⟶ N)

/-- The components of a natural map out of the functor of mapping cones shifted by minus one. -/
def coconeApp (E : C) (c : ℤ) : ((coneFunctor τ).obj E).X (c + -1) ⟶ (N.obj E).X c :=
  (ε.app E).f c

theorem coconeApp_naturality {E F : C} (f : E ⟶ F) (c : ℤ) :
    coconeApp τ ε E c ≫ (N.map f).f c = ((coneFunctor τ).map f).f (c + -1) ≫ coconeApp τ ε F c :=
  (congrArg (fun φ => φ.f c) (ε.naturality f)).symm

theorem coconeApp_d (E : C) (c c' : ℤ) : coconeApp τ ε E c ≫ (N.obj E).d c c' =
    -(((coneFunctor τ).obj E).d (c + -1) (c' + -1) ≫ coconeApp τ ε E c') := by
  have h : (((coneFunctor τ).obj E)⟦(-1 : ℤ)⟧).d c c' =
      -((coneFunctor τ).obj E).d (c + -1) (c' + -1) :=
    (CochainComplex.shiftFunctor_obj_d' _ _ _ _).trans (by simp [Int.negOnePow_neg])
  exact ((ε.app E).comm c c').trans ((congrArg (· ≫ (ε.app E).f c') h).trans
    (Preadditive.neg_comp _ _))

/-- The inclusion of the source of a natural map into a functor with a map from the shifted
functor of mapping cones. -/
def coconeInl (E : C) (c : ℤ) : (A.obj E).X c ⟶ (N.obj E).X c :=
  coneInl τ E (neg_add_cancel_right c 1) ≫ coconeApp τ ε E c

/-- The inclusion of the target of a natural map into a functor with a map from the shifted
functor of mapping cones. -/
def coconeInr (E : C) {c c' : ℤ} (h : c + 1 = c') : (B.obj E).X c ⟶ (N.obj E).X c' :=
  -((((coneInr τ).app E).f c ≫ (((coneFunctor τ).obj E).XIsoOfEq (by lia : c = c' + -1)).hom) ≫
    coconeApp τ ε E c')

theorem coconeInl_naturality {E F : C} (f : E ⟶ F) (c : ℤ) :
    coconeInl τ ε E c ≫ (N.map f).f c = (A.map f).f c ≫ coconeInl τ ε F c := by
  rw [coconeInl, Category.assoc, coconeApp_naturality, ← Category.assoc, coneInl_naturality,
    Category.assoc, coconeInl]

theorem coconeInr_naturality {E F : C} (f : E ⟶ F) {c c' : ℤ} (h : c + 1 = c') :
    coconeInr τ ε E h ≫ (N.map f).f c' = (B.map f).f c ≫ coconeInr τ ε F h := by
  rw [coconeInr, Preadditive.neg_comp, Category.assoc, coconeApp_naturality, ← Category.assoc,
    coneInr_naturality_sub_one τ f h, coconeInr, Preadditive.comp_neg, Category.assoc]

theorem coconeInl_d (E : C) {c c' : ℤ} (h : c + 1 = c') :
    coconeInl τ ε E c ≫ (N.obj E).d c c' =
      (A.obj E).d c c' ≫ coconeInl τ ε E c' + (τ.app E).f c ≫ coconeInr τ ε E h := by
  rw [coconeInl, Category.assoc, coconeApp_d, Preadditive.comp_neg, ← Category.assoc,
    coneInl_d_sub_one τ E h, coconeInr, coconeInl, Preadditive.comp_neg, Preadditive.sub_comp]
  simp only [Category.assoc]
  abel

theorem coconeInr_d (E : C) {c c' c'' : ℤ} (h : c + 1 = c') (h' : c' + 1 = c'') :
    coconeInr τ ε E h ≫ (N.obj E).d c' c'' = -((B.obj E).d c c' ≫ coconeInr τ ε E h') := by
  rw [coconeInr, Preadditive.neg_comp, Category.assoc, coconeApp_d, Preadditive.comp_neg,
    ← Category.assoc, coneInr_d_sub_one τ E h h', coconeInr, Preadditive.comp_neg, Category.assoc]

end Shift

end Inclusions

variable {k : Type} [CommRing k] {D : Type u} [Category.{v} D]
  {N F : D ⥤ CochainComplex (ModuleCat.{w} k) ℤ} {Γ : D ⥤ D}

/-- In every position the functor of mapping cones is the sum of the source and the target. -/
theorem bijective_coneInl_add_coneInr {A B : D ⥤ CochainComplex (ModuleCat.{w} k) ℤ} (τ : A ⟶ B)
    (E : D) {c c' : ℤ} (h : c + 1 = c') :
    Function.Bijective fun m : (A.obj E).X c' × (B.obj E).X c =>
      (coneInl τ E h).hom m.1 + (((coneInr τ).app E).f c).hom m.2 := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun m =>
    (((fst (τ.app E)).1.v c c' h).hom m,
      ((snd (τ.app E)).v c c (add_zero c)).hom m), fun m => ?_, fun m => ?_⟩
  · have h₁ := ConcreteCategory.congr_hom (inl_v_fst_v (τ.app E) c' c h) m.1
    have h₂ := ConcreteCategory.congr_hom (inl_v_snd_v (τ.app E) c' c (by lia)) m.1
    have h₃ := ConcreteCategory.congr_hom (inr_f_fst_v (τ.app E) c c' h) m.2
    have h₄ := ConcreteCategory.congr_hom (inr_f_snd_v (τ.app E) c) m.2
    refine Prod.ext ?_ ?_
    · exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₃).trans (add_zero _))
    · exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h₂ h₄).trans (zero_add _))
  · exact ConcreteCategory.congr_hom (id_X (τ.app E) c c' h) m

/-- A functor isomorphic to the functor of mapping cones is the cone. -/
def ConeOf.ofIso {γ : Γ ⟶ 𝟭 D} (ε : coneFunctor (Functor.whiskerRight γ F) ≅ N) :
    ConeOf N F γ where
  inr E c := ((coneInr (Functor.whiskerRight γ F) ≫ ε.hom).app E).f c |>.hom
  inl E c c' h := (coneInl (Functor.whiskerRight γ F) E h ≫ (ε.hom.app E).f c).hom
  map_inr {E E'} f c m := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f c)
    ((coneInr (Functor.whiskerRight γ F) ≫ ε.hom).naturality f).symm) m
  map_inl {E E'} f {c c'} h m := by
    have h₁ := congrArg (fun φ => φ.f c) (ε.hom.naturality f)
    have h₂ := coneInl_naturality (Functor.whiskerRight γ F) f h
    exact ConcreteCategory.congr_hom ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))))) m
  d_inr E c c' m := ConcreteCategory.congr_hom
    (((coneInr (Functor.whiskerRight γ F) ≫ ε.hom).app E).comm c c') m
  d_inl E {c c' c''} h h' m := by
    have h₁ := ConcreteCategory.congr_hom (coneInl_d (Functor.whiskerRight γ F) E h h') m
    have h₂ := ConcreteCategory.congr_hom ((ε.hom.app E).comm c c')
      ((coneInl (Functor.whiskerRight γ F) E h).hom m)
    exact h₂.trans ((congrArg ((ε.hom.app E).f c').hom h₁).trans (map_sub _ _ _))
  bijective E {c c'} h := by
    have h₁ := bijective_coneInl_add_coneInr (Functor.whiskerRight γ F) E h
    have h₂ : Function.Bijective ((ε.hom.app E).f c).hom :=
      ConcreteCategory.bijective_of_isIso ((ε.hom.app E).f c)
    refine (congrArg Function.Bijective (funext fun m => ?_)).mpr (h₂.comp h₁)
    exact (map_add ((ε.hom.app E).f c).hom _ _).symm

/-- A functor isomorphic to the functor of mapping cones shifted by minus one is the shifted
cone. -/
def CoconeOf.ofIso {γ : 𝟭 D ⟶ Γ}
    (ε : coneFunctor (Functor.whiskerRight γ F) ⋙ shiftFunctor _ (-1 : ℤ) ≅ N) :
    CoconeOf N F γ where
  inl E c := (coconeInl (Functor.whiskerRight γ F) ε.hom E c).hom
  inr E _ _ h := (coconeInr (Functor.whiskerRight γ F) ε.hom E h).hom
  map_inl f c m :=
    ConcreteCategory.congr_hom (coconeInl_naturality (Functor.whiskerRight γ F) ε.hom f c) m
  map_inr f _ _ h m :=
    ConcreteCategory.congr_hom (coconeInr_naturality (Functor.whiskerRight γ F) ε.hom f h) m
  d_inl E _ _ h m :=
    ConcreteCategory.congr_hom (coconeInl_d (Functor.whiskerRight γ F) ε.hom E h) m
  d_inr E _ _ _ h h' m :=
    ConcreteCategory.congr_hom (coconeInr_d (Functor.whiskerRight γ F) ε.hom E h h') m
  bijective E {c c'} h := by
    obtain rfl : c = c' + -1 := by lia
    have h₁ := bijective_coneInl_add_coneInr (Functor.whiskerRight γ F) E h
    have h₂ : Function.Bijective (coconeApp (Functor.whiskerRight γ F) ε.hom E c').hom :=
      ConcreteCategory.bijective_of_isIso ((ε.hom.app E).f c')
    refine (congrArg Function.Bijective (funext fun m => ?_)).mpr
      ((h₂.comp h₁).comp ((Equiv.refl _).prodCongr (Equiv.neg _)).bijective)
    simp [coconeInl, coconeInr]

end StatementNotions.WebsterWilliamson
