import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.TotalPairs

/-!
# Total complexes of two objects in one degree

The total complex of two objects placed in the degrees `m` and `n` is their product placed in the
degree `m + n`, naturally.

## Main definitions

* `SatakeTheory.singlePairsIso`: complexes.
* `SatakeTheory.derivedSinglePairsIso`: derived categories.
-/

universe w w' w''

open CategoryTheory Limits HomologicalComplex
open ComplexShape (up)

noncomputable section

namespace SatakeTheory

section

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- The inclusion of the only nonzero summand in a degree of a total complex is an isomorphism. -/
theorem isIso_ιMapBifunctor {K : CochainComplex C₁ ℤ} {L : CochainComplex C₂ ℤ} {p q r : ℤ}
    (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p, q) = r)
    (h₀ : ∀ p' q', p' + q' = r → p' ≠ p → IsZero ((F.obj (K.X p')).obj (L.X q'))) :
    IsIso (ιMapBifunctor K L F (up ℤ) p q r h) := by
  refine ⟨mapBifunctorDesc fun p' q' h' => if e : p' = p then eqToHom (by
    obtain rfl := e
    have h₁ : p' + q = r := h
    have h₂ : p' + q' = r := h'
    obtain rfl : q = q' := by omega
    rfl) else 0, ?_, mapBifunctor.hom_ext fun p' q' h' => ?_⟩
  · exact (ι_mapBifunctorDesc _ _ _ _).trans (dif_pos rfl)
  · by_cases e : p' = p
    · obtain rfl := e
      have h₁ : p' + q = r := h
      have h₂ : p' + q' = r := h'
      obtain rfl : q = q' := by omega
      simp
    · exact (h₀ p' q' h' e).eq_of_src _ _

variable [HasZeroObject C₁] [HasZeroObject C₂] [HasZeroObject D] {m n r : ℤ}

omit [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
/-- The products of the terms of two objects in one degree are zero but for one. -/
theorem isZero_single_single (A : C₁) (B : C₂) {p q : ℤ} (h : p ≠ m ∨ q ≠ n) :
    IsZero ((F.obj (((single C₁ (up ℤ) m).obj A).X p)).obj (((single C₂ (up ℤ) n).obj B).X q)) := by
  obtain h | h := h
  · exact (F.map_isZero (isZero_single_obj_X (up ℤ) m A p h)).obj _
  · exact (F.obj _).map_isZero (isZero_single_obj_X (up ℤ) n B q h)

/-- The total complex of two objects in one degree is zero in all degrees but one. -/
theorem isZero_mapBifunctor_single (h : m + n = r) (A : C₁) (B : C₂) {i : ℤ} (hi : i ≠ r) :
    IsZero ((mapBifunctor ((single C₁ (up ℤ) m).obj A) ((single C₂ (up ℤ) n).obj B) F
      (up ℤ)).X i) := by
  refine (IsZero.iff_id_eq_zero _).2 (mapBifunctor.hom_ext fun p q hpq => ?_)
  refine (isZero_single_single F A B ?_).eq_of_src _ _
  have : p + q = i := hpq
  omega

/-- The inclusion of the product of two objects in the total complex. -/
def singlePairsι (h : m + n = r) (A : C₁) (B : C₂) : (F.obj A).obj B ⟶
    (mapBifunctor ((single C₁ (up ℤ) m).obj A) ((single C₂ (up ℤ) n).obj B) F (up ℤ)).X r :=
  (F.map (singleObjXSelf (up ℤ) m A).inv).app B ≫
    (F.obj _).map (singleObjXSelf (up ℤ) n B).inv ≫ ιMapBifunctor _ _ F (up ℤ) m n r h

/-- It is an isomorphism. -/
theorem isIso_singlePairsι (h : m + n = r) (A : C₁) (B : C₂) : IsIso (singlePairsι F h A B) := by
  have := isIso_ιMapBifunctor F (K := (single C₁ (up ℤ) m).obj A)
    (L := (single C₂ (up ℤ) n).obj B) h fun p q _ hp => isZero_single_single F A B (.inl hp)
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance this)

omit [HasZeroObject D] in
/-- It is natural. -/
theorem singlePairsι_naturality (h : m + n = r) {A A' : C₁} {B B' : C₂} (f : A ⟶ A') (g : B ⟶ B') :
    (F.map f).app B ≫ (F.obj A').map g ≫ singlePairsι F h A' B' = singlePairsι F h A B ≫
      (mapBifunctorMap ((single C₁ (up ℤ) m).map f) ((single C₂ (up ℤ) n).map g) F (up ℤ)).f r := by
  rw [singlePairsι, singlePairsι, Category.assoc, Category.assoc, ι_mapBifunctorMap]
  simp only [single_map_f_self, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  simp

/-- The total complex of two objects in one degree. -/
def singlePairsHom (h : m + n = r) (A : C₁) (B : C₂) : (single D (up ℤ) r).obj ((F.obj A).obj B) ⟶
    mapBifunctor ((single C₁ (up ℤ) m).obj A) ((single C₂ (up ℤ) n).obj B) F (up ℤ) :=
  mkHomFromSingle (singlePairsι F h A B) fun i hi =>
    (isZero_mapBifunctor_single F h A B fun e => by
      have : r + 1 = i := hi
      omega).eq_of_tgt _ 0

/-- It is an isomorphism. -/
theorem isIso_singlePairsHom (h : m + n = r) (A : C₁) (B : C₂) :
    IsIso (singlePairsHom F h A B) := by
  have (i : ℤ) : IsIso ((singlePairsHom F h A B).f i) := by
    obtain rfl | hi := eq_or_ne i r
    · have := isIso_singlePairsι F h A B
      rw [singlePairsHom, mkHomFromSingle_f]
      infer_instance
    · exact ⟨0, (isZero_single_obj_X (up ℤ) r _ i hi).eq_of_src _ _,
        (isZero_mapBifunctor_single F h A B hi).eq_of_src _ _⟩
  exact Hom.isIso_of_components _

/-- It is natural. -/
theorem singlePairsHom_naturality (h : m + n = r) {A A' : C₁} {B B' : C₂} (f : A ⟶ A')
    (g : B ⟶ B') : (single D (up ℤ) r).map ((F.map f).app B ≫ (F.obj A').map g) ≫
        singlePairsHom F h A' B' = singlePairsHom F h A B ≫
      mapBifunctorMap ((single C₁ (up ℤ) m).map f) ((single C₂ (up ℤ) n).map g) F (up ℤ) := by
  refine from_single_hom_ext ?_
  rw [comp_f, comp_f, singlePairsHom, singlePairsHom, mkHomFromSingle_f, mkHomFromSingle_f,
    single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, singlePairsι_naturality]

/-- **The total complex of two objects in one degree** is their product in one degree. -/
def singlePairsIso (h : m + n = r) : Functor.uncurry.obj F ⋙ single D (up ℤ) r ≅
    (single C₁ (up ℤ) m).prod (single C₂ (up ℤ) n) ⋙ totalPairs F :=
  have := isIso_singlePairsHom F h
  let e A B := asIso (singlePairsHom F h A B)
  NatIso.ofComponents (fun K => e K.1 K.2) fun φ => singlePairsHom_naturality F h φ.1 φ.2

end

section Derived

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Abelian C₁] [Abelian C₂]
  [Abelian D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [HasDerivedCategory.{w} C₁] [HasDerivedCategory.{w'} C₂] [HasDerivedCategory.{w''} D]
  (hF : ((quasiIso C₁ (up ℤ)).prod (quasiIso C₂ (up ℤ))).IsInvertedBy
    (totalPairs F ⋙ DerivedCategory.Q))

open DerivedCategory (singleFunctor singleFunctorIsoCompQ)

/-- **The derived product of two objects in one degree** is their product in one degree. -/
def derivedSinglePairsIso {m n r : ℤ} (h : m + n = r) :
    (singleFunctor C₁ m).prod (singleFunctor C₂ n) ⋙ derivedPairs F hF ≅
      Functor.uncurry.obj F ⋙ singleFunctor D r :=
  Functor.isoWhiskerRight (NatIso.prod (singleFunctorIsoCompQ C₁ m) (singleFunctorIsoCompQ C₂ n))
      (derivedPairs F hF) ≪≫
    Functor.isoWhiskerLeft ((single C₁ (up ℤ) m).prod (single C₂ (up ℤ) n))
      (derivedPairsFactors F hF) ≪≫
    Functor.isoWhiskerRight (singlePairsIso F h).symm DerivedCategory.Q ≪≫
    Functor.isoWhiskerLeft (Functor.uncurry.obj F) (singleFunctorIsoCompQ D r).symm

end Derived

end SatakeTheory

end
