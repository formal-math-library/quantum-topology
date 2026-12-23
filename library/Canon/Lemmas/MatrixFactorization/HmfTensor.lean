import Canon.Lemmas.MatrixFactorization.TensorHomotopy
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# The tensor product on the homotopy categories of graded factorizations

The tensor product of graded factorizations is a functor of two variables, which passes to the
homotopy categories, and a direct sum of graded factorizations is a coproduct in the homotopy
category.  Hence the tensor product of two complexes of graded factorizations, seen as a complex
in the homotopy category, is the total complex of a bicomplex in the sense of Mathlib.

## Main definitions and results

* `MatrixFactorization.isColimitDirectSumCofan`: a direct sum is a coproduct in `hmfAll`.
* `MatrixFactorization.tensorBifunctor`, `MatrixFactorization.hmfTensor`: the tensor product as a
  functor of two variables, on graded factorizations and on the homotopy categories.
* `MatrixFactorization.hmfComplex`: a complex of graded factorizations as a complex in `hmfAll`.
* `MatrixFactorization.tensorComplexIso`: the comparison of `tensorComplex` with
  `HomologicalComplex.mapBifunctor`.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type} {n : ℕ}

section coproduct

variable {w : MvPolynomial ι ℚ} {J : Type} [DecidableEq J] (F : J → GradedFactorization ι n w)

/-- In the homotopy category, the map out of a direct sum with given components restricts to
these components. -/
theorem toHmfAll_map_directSumι_comp_desc {N : GradedFactorization ι n w}
    (φ : ∀ j, (toHmfAll ι n w).obj (F j) ⟶ (toHmfAll ι n w).obj N) (j : J) :
    (toHmfAll ι n w).map (GradedFactorization.directSumι F j) ≫
        (toHmfAll ι n w).map (GradedFactorization.directSumDesc F fun j =>
          (toHmfAll ι n w).preimage (φ j)) = φ j := by
  rw [← Functor.map_comp, GradedFactorization.directSumι_desc]
  exact Functor.map_preimage _ _

/-- Two maps out of a direct sum in the homotopy category are equal when they agree on every
summand. -/
theorem toHmfAll_directSum_hom_ext {Z : hmfAll ι n w}
    {f g : (toHmfAll ι n w).obj (GradedFactorization.directSum F) ⟶ Z}
    (h : ∀ j, (toHmfAll ι n w).map (GradedFactorization.directSumι F j) ≫ f
      = (toHmfAll ι n w).map (GradedFactorization.directSumι F j) ≫ g) : f = g := by
  have key : ∀ (N : GradedFactorization ι n w)
      (f g : (toHmfAll ι n w).obj (GradedFactorization.directSum F) ⟶ (toHmfAll ι n w).obj N),
      (∀ j, (toHmfAll ι n w).map (GradedFactorization.directSumι F j) ≫ f
        = (toHmfAll ι n w).map (GradedFactorization.directSumι F j) ≫ g) → f = g := by
    intro N f g h
    obtain ⟨f, rfl⟩ := (toHmfAll ι n w).map_surjective f
    obtain ⟨g, rfl⟩ := (toHmfAll ι n w).map_surjective g
    have e : ∀ m : GradedFactorization.directSum F ⟶ N,
        m = GradedFactorization.directSumDesc F fun j =>
          GradedFactorization.directSumι F j ≫ m :=
      fun m => GradedFactorization.directSum_hom_ext F fun j =>
        (GradedFactorization.directSumι_desc F (fun j => GradedFactorization.directSumι F j ≫ m)
          j).symm
    rw [e f, e g]
    refine (toHmfAll_map_eq_iff _ _).mpr (GradedFactorization.Homotopic.directSumDesc F fun j =>
      (toHmfAll_map_eq_iff _ _).mp ?_)
    rw [Functor.map_comp, Functor.map_comp]
    exact h j
  exact key Z.as f g h

/-- The cofan in the homotopy category made of the inclusions of the summands of a direct sum of
graded factorizations. -/
noncomputable def directSumCofan : Limits.Cofan fun j => (toHmfAll ι n w).obj (F j) :=
  Limits.Cofan.mk ((toHmfAll ι n w).obj (GradedFactorization.directSum F))
    fun j => (toHmfAll ι n w).map (GradedFactorization.directSumι F j)

/-- A direct sum of graded factorizations is their coproduct in the homotopy category. -/
noncomputable def isColimitDirectSumCofan : Limits.IsColimit (directSumCofan F) :=
  Limits.Cofan.IsColimit.mk _
    (fun s => (toHmfAll ι n w).map (GradedFactorization.directSumDesc F fun j =>
      (toHmfAll ι n w).preimage (X := F j) (Y := s.pt.as) (s.inj j)))
    (fun s j => toHmfAll_map_directSumι_comp_desc F (N := s.pt.as) (fun j => s.inj j) j)
    (fun s _ hm => toHmfAll_directSum_hom_ext F fun j =>
      (hm j).trans (toHmfAll_map_directSumι_comp_desc F (N := s.pt.as) (fun j => s.inj j) j).symm)

instance (w : MvPolynomial ι ℚ) (J : Type) : Limits.HasCoproductsOfShape J (hmfAll ι n w) := by
  classical
  refine ⟨fun K => ?_⟩
  have : Limits.HasColimit (Discrete.functor (K.obj ∘ Discrete.mk)) :=
    ⟨⟨⟨directSumCofan fun j => (K.obj ⟨j⟩).as, isColimitDirectSumCofan _⟩⟩⟩
  exact Limits.hasColimit_of_iso Discrete.natIsoFunctor

end coproduct

section tensor

open GradedFactorization

variable (ι n) (w₁ w₂ : MvPolynomial ι ℚ)

/-- The tensor product of graded factorizations as a functor of two variables. -/
noncomputable def tensorBifunctor :
    GradedFactorization ι n w₁ ⥤ GradedFactorization ι n w₂ ⥤
      GradedFactorization ι n (w₁ + w₂) where
  obj M :=
    { obj := fun N => M.tensor N
      map := fun g => tensorMap (𝟙 M) g
      map_id := fun N => tensorMap_id M N
      map_comp := fun g g' => by rw [← tensorMap_comp, Category.comp_id] }
  map f :=
    { app := fun N => tensorMap f (𝟙 N)
      naturality := fun N N' g => by
        show tensorMap (𝟙 _) g ≫ tensorMap f (𝟙 _) = tensorMap f (𝟙 _) ≫ tensorMap (𝟙 _) g
        rw [← tensorMap_comp, ← tensorMap_comp, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  map_id M := by
    ext N
    exact tensorMap_id M N
  map_comp f f' := by
    ext N
    show tensorMap (f ≫ f') (𝟙 N) = tensorMap f (𝟙 N) ≫ tensorMap f' (𝟙 N)
    rw [← tensorMap_comp, Category.comp_id]

variable {ι n w₁}

/-- The tensor product with a fixed graded factorization on the left, on the homotopy
categories. -/
noncomputable def hmfTensorLeft (M : GradedFactorization ι n w₁) :
    hmfAll ι n w₂ ⥤ hmfAll ι n (w₁ + w₂) :=
  CategoryTheory.Quotient.lift _ ((tensorBifunctor ι n w₁ w₂).obj M ⋙ toHmfAll ι n (w₁ + w₂))
    (fun _ _ g g' h => (toHmfAll_map_eq_iff (tensorMap (𝟙 M) g) (tensorMap (𝟙 M) g')).mpr
      (h.tensorMap_right M))

/-- The map between the tensor products with two fixed graded factorizations on the left that
a homomorphism between them induces, on the homotopy categories. -/
noncomputable def hmfTensorLeftMap {M M' : GradedFactorization ι n w₁} (f : M ⟶ M') :
    hmfTensorLeft w₂ M ⟶ hmfTensorLeft w₂ M' :=
  CategoryTheory.Quotient.natTransLift _
    (Functor.whiskerRight ((tensorBifunctor ι n w₁ w₂).map f) (toHmfAll ι n (w₁ + w₂)))

variable (ι n w₁)

/-- The tensor product of graded factorizations as a functor of two variables on the homotopy
categories. -/
noncomputable def hmfTensor : hmfAll ι n w₁ ⥤ hmfAll ι n w₂ ⥤ hmfAll ι n (w₁ + w₂) :=
  CategoryTheory.Quotient.lift _
    { obj := fun M => hmfTensorLeft w₂ M
      map := fun f => hmfTensorLeftMap w₂ f
      map_id := fun M => by
        apply CategoryTheory.Quotient.natTrans_ext
        ext N
        exact congrArg (toHmfAll ι n (w₁ + w₂)).map (tensorMap_id M N)
      map_comp := fun f f' => by
        apply CategoryTheory.Quotient.natTrans_ext
        ext N
        show (toHmfAll ι n (w₁ + w₂)).map (tensorMap (f ≫ f') (𝟙 N))
          = (toHmfAll ι n (w₁ + w₂)).map (tensorMap f (𝟙 N))
            ≫ (toHmfAll ι n (w₁ + w₂)).map (tensorMap f' (𝟙 N))
        rw [← Functor.map_comp, ← tensorMap_comp, Category.comp_id] }
    (fun M M' f g h => by
      apply CategoryTheory.Quotient.natTrans_ext
      ext N
      exact (toHmfAll_map_eq_iff (tensorMap f (𝟙 N)) (tensorMap g (𝟙 N))).mpr
        (h.tensorMap_left N))

variable {ι n w₁ w₂}

/-- The tensor product on the homotopy categories, on the class of a homomorphism in the first
variable. -/
theorem hmfTensor_map_app {M M' : GradedFactorization ι n w₁} (f : M ⟶ M')
    (N : GradedFactorization ι n w₂) :
    ((hmfTensor ι n w₁ w₂).map ((toHmfAll ι n w₁).map f)).app ((toHmfAll ι n w₂).obj N)
      = (toHmfAll ι n (w₁ + w₂)).map (tensorMap f (𝟙 N)) :=
  rfl

/-- The tensor product on the homotopy categories, on the class of a homomorphism in the second
variable. -/
theorem hmfTensor_obj_map (M : GradedFactorization ι n w₁) {N N' : GradedFactorization ι n w₂}
    (g : N ⟶ N') :
    ((hmfTensor ι n w₁ w₂).obj ((toHmfAll ι n w₁).obj M)).map ((toHmfAll ι n w₂).map g)
      = (toHmfAll ι n (w₁ + w₂)).map (tensorMap (𝟙 M) g) :=
  rfl

instance (X : hmfAll ι n w₁) : ((hmfTensor ι n w₁ w₂).obj X).Additive where
  map_add {N N' g g'} := by
    have key : ∀ (M : GradedFactorization ι n w₁) (N N' : GradedFactorization ι n w₂)
        (g g' : (toHmfAll ι n w₂).obj N ⟶ (toHmfAll ι n w₂).obj N'),
        ((hmfTensor ι n w₁ w₂).obj ((toHmfAll ι n w₁).obj M)).map (g + g')
          = ((hmfTensor ι n w₁ w₂).obj ((toHmfAll ι n w₁).obj M)).map g
            + ((hmfTensor ι n w₁ w₂).obj ((toHmfAll ι n w₁).obj M)).map g' := by
      intro M N N' g g'
      obtain ⟨g, rfl⟩ := (toHmfAll ι n w₂).map_surjective g
      obtain ⟨g', rfl⟩ := (toHmfAll ι n w₂).map_surjective g'
      rw [← Functor.map_add, hmfTensor_obj_map, hmfTensor_obj_map, hmfTensor_obj_map,
        tensorMap_add_right, Functor.map_add]
      rfl
    exact key X.as N.as N'.as g g'

instance : (hmfTensor ι n w₁ w₂).Additive where
  map_add {M M' f f'} := by
    have key : ∀ (M M' : GradedFactorization ι n w₁)
        (f f' : (toHmfAll ι n w₁).obj M ⟶ (toHmfAll ι n w₁).obj M')
        (N : GradedFactorization ι n w₂),
        ((hmfTensor ι n w₁ w₂).map (f + f')).app ((toHmfAll ι n w₂).obj N)
          = ((hmfTensor ι n w₁ w₂).map f).app ((toHmfAll ι n w₂).obj N)
            + ((hmfTensor ι n w₁ w₂).map f').app ((toHmfAll ι n w₂).obj N) := by
      intro M M' f f' N
      obtain ⟨f, rfl⟩ := (toHmfAll ι n w₁).map_surjective f
      obtain ⟨f', rfl⟩ := (toHmfAll ι n w₁).map_surjective f'
      rw [← Functor.map_add, hmfTensor_map_app, hmfTensor_map_app, hmfTensor_map_app,
        tensorMap_add_left, Functor.map_add]
      rfl
    ext N
    rw [NatTrans.app_add]
    exact key M.as M'.as f f' N.as

end tensor

/-- A cochain complex of graded factorizations as a cochain complex in the homotopy category of
graded factorizations. -/
noncomputable abbrev hmfComplex {w : MvPolynomial ι ℚ}
    (X : CochainComplex (GradedFactorization ι n w) ℤ) : CochainComplex (hmfAll ι n w) ℤ :=
  ((toHmfAll ι n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj X

section comparison

/-- The differential of the total complex of the bicomplex that a bifunctor attaches to two
cochain complexes, on the summand of bidegree `(i, j)`. -/
theorem ιMapBifunctor_comp_d {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    [Preadditive C₁] [Preadditive C₂] [Preadditive D] (K₁ : CochainComplex C₁ ℤ)
    (K₂ : CochainComplex C₂ ℤ) (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X₁, (F.obj X₁).Additive]
    [HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)] (k i j : ℤ)
    (h : i + j = k) :
    HomologicalComplex.ιMapBifunctor K₁ K₂ F (ComplexShape.up ℤ) i j k h ≫
        (HomologicalComplex.mapBifunctor K₁ K₂ F (ComplexShape.up ℤ)).d k (k + 1)
      = (F.map (K₁.d i (i + 1))).app (K₂.X j) ≫
          HomologicalComplex.ιMapBifunctor K₁ K₂ F (ComplexShape.up ℤ) (i + 1) j (k + 1)
            (by subst h; exact add_right_comm i 1 j)
        + (i.negOnePow : ℤ) • ((F.obj (K₁.X i)).map (K₂.d j (j + 1)) ≫
          HomologicalComplex.ιMapBifunctor K₁ K₂ F (ComplexShape.up ℤ) i (j + 1) (k + 1)
            (by subst h; exact (add_assoc i j 1).symm)) := by
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq K₁ K₂ F
      (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl) j (k + 1)
      (by subst h; exact add_right_comm i 1 j),
    HomologicalComplex.mapBifunctor.d₂_eq K₁ K₂ F
      (ComplexShape.up ℤ) i (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl) (k + 1)
      (by subst h; exact (add_assoc i j 1).symm)]
  rw [show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (i, j)
    = 1 from rfl, one_smul, Units.smul_def]
  rfl

open GradedFactorization

variable {w₁ w₂ : MvPolynomial ι ℚ} (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
  (Y : CochainComplex (GradedFactorization ι n w₂) ℤ)

/-- The term of degree `k` of the tensor product of two complexes, with the inclusions of its
summands, as a cofan of the terms of total degree `k` of the bicomplex. -/
noncomputable def tensorComplexCofan (k : ℤ) :
    GradedObject.CofanMapObjFun
      (((GradedObject.mapBifunctor (hmfTensor ι n w₁ w₂) ℤ ℤ).obj (hmfComplex X).X).obj
        (hmfComplex Y).X)
      (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) k :=
  directSumCofan (tensorComplexSummand X Y k)

/-- The term of degree `k` of the tensor product of two complexes is, in the homotopy category,
the coproduct of the terms of total degree `k` of the bicomplex. -/
noncomputable def isColimitTensorComplexCofan (k : ℤ) :
    Limits.IsColimit (tensorComplexCofan X Y k) :=
  isColimitDirectSumCofan (tensorComplexSummand X Y k)

/-- The term of degree `k` of the tensor product of two complexes of graded factorizations is
isomorphic, in the homotopy category, to the term of degree `k` of the total complex of the
bicomplex given by the tensor product on the homotopy categories. -/
noncomputable def tensorComplexXIso (k : ℤ) :
    (toHmfAll ι n (w₁ + w₂)).obj (tensorComplexX X Y k) ≅
      (HomologicalComplex.mapBifunctor (hmfComplex X) (hmfComplex Y) (hmfTensor ι n w₁ w₂)
        (ComplexShape.up ℤ)).X k :=
  GradedObject.CofanMapObjFun.iso (isColimitTensorComplexCofan X Y k)

/-- The comparison isomorphism in degree `k` carries the inclusion of a summand of the tensor
product to the inclusion of the corresponding summand of the total complex. -/
theorem map_directSumι_tensorComplexXIso_hom (k i j : ℤ) (h : i + j = k) :
    (toHmfAll ι n (w₁ + w₂)).map (directSumι (tensorComplexSummand X Y k) ⟨(i, j), h⟩) ≫
        (tensorComplexXIso X Y k).hom
      = HomologicalComplex.ιMapBifunctor (hmfComplex X) (hmfComplex Y) (hmfTensor ι n w₁ w₂)
        (ComplexShape.up ℤ) i j k h :=
  GradedObject.CofanMapObjFun.inj_iso_hom (isColimitTensorComplexCofan X Y k) (i, j) h

/-- The comparison isomorphisms commute with the differentials. -/
theorem tensorComplexXIso_hom_comp_d (k : ℤ) :
    (tensorComplexXIso X Y k).hom ≫
        (HomologicalComplex.mapBifunctor (hmfComplex X) (hmfComplex Y) (hmfTensor ι n w₁ w₂)
          (ComplexShape.up ℤ)).d k (k + 1)
      = (toHmfAll ι n (w₁ + w₂)).map (tensorComplexD X Y k) ≫
        (tensorComplexXIso X Y (k + 1)).hom := by
  refine toHmfAll_directSum_hom_ext (tensorComplexSummand X Y k) fun p => ?_
  obtain ⟨⟨i, j⟩, h⟩ := p
  dsimp only at h
  rw [← Category.assoc, map_directSumι_tensorComplexXIso_hom, ← Category.assoc,
    ← Functor.map_comp, directSumι_tensorComplexD, Functor.map_add, Functor.map_zsmul,
    Functor.map_comp, Functor.map_comp, Preadditive.add_comp, Preadditive.zsmul_comp,
    Category.assoc, Category.assoc, map_directSumι_tensorComplexXIso_hom,
    map_directSumι_tensorComplexXIso_hom]
  exact ιMapBifunctor_comp_d (hmfComplex X) (hmfComplex Y) (hmfTensor ι n w₁ w₂) k i j h

/-- The tensor product of two complexes of graded factorizations, seen as a complex in the
homotopy category of graded factorizations, is isomorphic to the total complex of the bicomplex
given by the tensor product on the homotopy categories. -/
noncomputable def tensorComplexIso :
    hmfComplex (tensorComplex X Y) ≅
      HomologicalComplex.mapBifunctor (hmfComplex X) (hmfComplex Y) (hmfTensor ι n w₁ w₂)
        (ComplexShape.up ℤ) :=
  HomologicalComplex.Hom.isoOfComponents (fun k => tensorComplexXIso X Y k) (by
    rintro k _ rfl
    exact ((tensorComplexXIso_hom_comp_d X Y k).trans (congrArg
      (fun f => f ≫ (tensorComplexXIso X Y (k + 1)).hom)
      (congrArg (toHmfAll ι n (w₁ + w₂)).map (tensorComplex_d X Y k)).symm)))

end comparison

end MatrixFactorization
