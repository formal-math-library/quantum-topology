import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RestrictedMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SheafOfModules
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# The complex of the sheaves of maps between two complexes of sheaves

## Main definitions

* `WebsterWilliamson.homComplex K L`: the complex of the sheaves of maps from `K` to `L`.
-/

open CategoryTheory Opposite CochainComplex.HomComplex

noncomputable section

namespace WebsterWilliamson

section

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}

/-- Families of sections of sheaves form a sheaf. -/
theorem isSheaf_of_pi {ι : Type*} {F : ι → Cᵒᵖ ⥤ Type*} (hF : ∀ i, Presieve.IsSheaf J (F i))
    {P : Cᵒᵖ ⥤ Type*} (e : ∀ X, P.obj X ≃ ∀ i, (F i).obj X)
    (he : ∀ {X Y} (f : X ⟶ Y) x i, e Y (P.map f x) i = (F i).map f (e X x i)) :
    Presieve.IsSheaf J P := by
  intro X S hS x hx
  have h (i : ι) : Presieve.FamilyOfElements.Compatible (P := F i) (R := S.arrows)
      fun Y g hg ↦ e _ (x g hg) i :=
    fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h ↦ (he _ _ _).symm.trans
      ((congrArg (e _ · i) (hx g₁ g₂ h₁ h₂ h)).trans (he _ _ _))
  choose t ht ht' using fun i ↦ hF i S hS _ (h i)
  refine ⟨(e _).symm fun i ↦ t i, fun Y g hg ↦ (e _).injective (funext fun i ↦ ?_), fun y hy ↦ ?_⟩
  · rw [he, (e _).apply_symm_apply]
    exact ht i g hg
  · exact (e _).eq_symm_apply.2 (funext fun i ↦ ht' i _ fun Y g hg ↦ (he _ _ _).symm.trans
      (congrArg (e _ · i) (hy g hg)))

end

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]

/-- The restriction of a complex of sheaves to an object `X` of a site. -/
abbrev restrictedComplex (K : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ) (X : C) :
    CochainComplex ((Over X)ᵒᵖ ⥤ ModuleCat.{0} R) ℤ :=
  ((sheafToPresheaf J _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (Over.forget X).op).mapHomologicalComplex _).obj K

variable {K L : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ} {X Y Z : C} {n m : ℤ}

/-- The restriction of cochains along a map. -/
def restrictCochain (f : X ⟶ Y) :
    Cochain (restrictedComplex K Y) (restrictedComplex L Y) n →ₗ[R]
      Cochain (restrictedComplex K X) (restrictedComplex L X) n where
  toFun z T := Functor.whiskerLeft (Over.map f).op (z T)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictCochain_δ (f : X ⟶ Y)
    (z : Cochain (restrictedComplex K Y) (restrictedComplex L Y) n) :
    restrictCochain f (δ n m z) = δ n m (restrictCochain f z) := by
  by_cases h : n + 1 = m
  · ext p q hpq : 1
    rw [δ_v n m h _ p q hpq _ _ rfl rfl]
    exact congrArg (Functor.whiskerLeft (Over.map f).op) (δ_v n m h z p q hpq _ _ rfl rfl)
  · rw [δ_shape n m h, δ_shape n m h, map_zero]

theorem restrictCochain_id (z : Cochain (restrictedComplex K X) (restrictedComplex L X) n) :
    restrictCochain (𝟙 X) z = z :=
  funext fun T ↦ congr($((presheafHom (K.X T.p).obj (L.X T.q).obj).map_id (op X)) (z T))

theorem restrictCochain_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : Cochain (restrictedComplex K Z) (restrictedComplex L Z) n) :
    restrictCochain (f ≫ g) z = restrictCochain f (restrictCochain g z) :=
  funext fun T ↦ congr($((presheafHom (K.X T.p).obj (L.X T.q).obj).map_comp g.op f.op) (z T))

variable [EssentiallySmall.{0} C]

instance (K L : Sheaf J (ModuleCat.{0} R)) :
    Small.{0} ((Over.forget X).op ⋙ K.obj ⟶ (Over.forget X).op ⋙ L.obj) :=
  small_map (restrictedMapsEquiv X K L).symm.toEquiv

instance : Small.{0} (Cochain (restrictedComplex K X) (restrictedComplex L X) n) :=
  inferInstanceAs (Small.{0} (∀ T : Triplet n, (Over.forget X).op ⋙ (K.X T.p).obj ⟶
    (Over.forget X).op ⋙ (L.X T.q).obj))

variable (K L)

/-- The complex of the presheaves of maps from `K` to `L`. Its value at an object `X` is the complex
of the maps between the restrictions of `K` and `L` to `X`. -/
def homPresheaf : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ where
  X n :=
    { obj X := .of R (Shrink.{0}
        (Cochain (restrictedComplex K X.unop) (restrictedComplex L X.unop) n))
      map f := ModuleCat.ofHom ((Shrink.linearEquiv R _).symm.toLinearMap ∘ₗ
        restrictCochain f.unop ∘ₗ (Shrink.linearEquiv R _).toLinearMap)
      map_id X := by
        ext z
        simp [restrictCochain_id]
      map_comp f g := by
        ext z
        simp [restrictCochain_comp] }
  d n m :=
    { app X := ModuleCat.ofHom ((Shrink.linearEquiv R _).symm.toLinearMap ∘ₗ δ_hom R _ _ n m ∘ₗ
        (Shrink.linearEquiv R _).toLinearMap)
      naturality X Y f := by
        ext z
        simp [restrictCochain_δ] }
  shape n m h := by
    ext X z
    simp [δ_shape n m h]
  d_comp_d' n m k _ _ := by
    ext X z
    simp [δ_δ]

/-- The maps between the restrictions of complexes of sheaves form a sheaf. -/
theorem isSheaf_homPresheaf (n : ℤ) : Presheaf.IsSheaf J ((homPresheaf K L).X n) := by
  refine isSheaf_of_isSheaf_forget (isSheaf_of_pi
    (F := fun T : Triplet n ↦ presheafHom (K.X T.p).obj (L.X T.q).obj)
      (fun T ↦ (isSheaf_iff_isSheaf_of_type _ _).1 (Presheaf.IsSheaf.hom _ _ (L.X T.q).property))
        (fun X ↦ (equivShrink _).symm) fun {X Y} f x T ↦ ?_)
  exact congrFun ((equivShrink
    (Cochain (restrictedComplex K Y.unop) (restrictedComplex L Y.unop) n)).symm_apply_apply _) T

/-- The complex `Hom(K, L)` of the sheaves of maps between two complexes of sheaves. Over an object
`X`, it is the complex of the maps between the restrictions of `K` and `L` to `X`: the sections of
degree `n` are the families of maps from `K.X p` to `L.X q`, for `p + n = q`. -/
def homComplex : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ where
  X n := ⟨(homPresheaf K L).X n, isSheaf_homPresheaf K L n⟩
  d n m := ⟨(homPresheaf K L).d n m⟩
  shape n m h := Sheaf.hom_ext ((homPresheaf K L).shape n m h)
  d_comp_d' n m k _ _ := Sheaf.hom_ext ((homPresheaf K L).d_comp_d n m k)

end WebsterWilliamson
