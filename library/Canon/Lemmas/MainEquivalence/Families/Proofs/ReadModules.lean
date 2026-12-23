import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleRead
import Canon.Lemmas.MainEquivalence.SlotReadings.OperationValues

/-!
# Maps to modules as operations to sheaves

Let the objects over operators of Hecke actions without Hecke colours, with labels, be read as
tuples of sheaves on spaces with points.  Then the maps from an object to a module are the
operations from its reading to the sheaf of the module, and the cocartesian ones are the universal
ones.

## Main definitions and results

* `SatakeTheory.MainEquivalence.BundleRead.Op`: the operations from the reading of an object.
* `SatakeTheory.MainEquivalence.BundleRead.relabel`: their pullbacks along maps of labels.
* `SatakeTheory.MainEquivalence.BundleRead.existsUnique_ofModule`: the maps to a module.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre DerivedGeometry.Prestack
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

namespace PointedSpaces

variable (G : PointedSpaces X) {l m n : ℕ}

/-- Pullback of sheaves along a map of labels. -/
@[reducible]
def pullSheaves (φ : Fin m → Fin n) : sheafColours (G.space m) ⥤ sheafColours (G.space n) :=
  colourPullback (G.relabel φ)

/-- Pullback of tuples of sheaves. -/
@[reducible]
def pullTuples (φ : Fin m → Fin n) : OperatorMap (homotopyIndex (sheafTensor (G.space m)).proj)
    (homotopyIndex (sheafTensor (G.space n)).proj) :=
  ofSymMon (isSymmetricMonoidalFunctor_pullback (G.relabel φ))

/-- The pullback of a pullback along maps of labels. -/
theorem pullSheaves_comp {φ : Fin l → Fin m} {χ : Fin m → Fin n} {ω : Fin l → Fin n}
    (h : ∀ i, χ (φ i) = ω i) (B : sheafColours (G.space l)) :
    (G.pullSheaves ω).obj B = (G.pullSheaves χ).obj ((G.pullSheaves φ).obj B) := by
  have := quasicategory_dgAlgebra k
  obtain rfl : χ ∘ φ = ω := funext h
  exact (Functor.congr_obj (pullbackColourMap_comp (isCoCartesianFamily_moduleFamilyProj k)
    (G.relabel_comp φ χ).symm) B).symm

end PointedSpaces

namespace BundleRead

open BaseSlots (forget moduleAlone relabelObjects)

variable {G : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} (T : BundleRead G P Z I) {l m n : ℕ}

/-- The sheaves as readings. -/
@[reducible] def readings (n : ℕ) : sheafColours (G.space n) ⥤ Colours (T.isOperatorCategory n) :=
  colourFunctor (isOperatorCategory_homotopyIndex _) (T.isOperatorCategory n) (T.sheaf n)

instance : (T.readings n).Faithful where
  map_injective h := T.bijective_sheaf.1 h

instance : (T.readings n).Full where
  map_surjective f := T.bijective_sheaf.2 f

/-- The operations from the reading of an object to a sheaf. -/
@[reducible] def Op (x : BaseChange (forget.{u} (Fin n)) P) (B : sheafColours (G.space n)) :=
  OpTo (T.readings n) ((T.read n).obj x) B

/-- Readings of sheaves at other labels are those of the pullbacks. -/
def pullReadings (φ : Fin m → Fin n) :
    T.readings m ⋙ colourFunctor (T.isOperatorCategory m) (T.isOperatorCategory n) (T.pull φ) ⟶
      G.pullSheaves φ ⋙ T.readings n :=
  (colourFunctorComp _ _ _ (T.sheaf m) (T.pull φ)).inv ≫
    (colourFunctorCongr _ _ (OperatorMap.ext' (T.sheaf_pull φ) : (T.sheaf m).comp (T.pull φ) =
      (G.pullTuples φ).comp (T.sheaf n))).hom ≫
      (colourFunctorComp _ _ _ (G.pullTuples φ) (T.sheaf n)).hom

instance (φ : Fin m → Fin n) : NatTrans.IsMonoidal (T.pullReadings φ) :=
  inferInstanceAs (NatTrans.IsMonoidal ((colourFunctorComp (isOperatorCategory_homotopyIndex _)
    (T.isOperatorCategory m) (T.isOperatorCategory n) (T.sheaf m) (T.pull φ)).inv ≫
    (colourFunctorCongr _ _ (OperatorMap.ext' (T.sheaf_pull φ) : (T.sheaf m).comp (T.pull φ) =
      (G.pullTuples φ).comp (T.sheaf n))).hom ≫
      (colourFunctorComp (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
        (T.isOperatorCategory n) (G.pullTuples φ) (T.sheaf n)).hom))

/-- The comparisons at other labels are identifications. -/
theorem pullReadings_app (φ : Fin m → Fin n) (B : sheafColours (G.space m)) :
    ((T.pullReadings φ).app B).1 = eqToHom (Functor.congr_obj (T.sheaf_pull φ) B.1) := by
  have h := congrArg Subtype.val (colourFunctorCongr_app (isOperatorCategory_homotopyIndex _)
    (T.isOperatorCategory n) (OperatorMap.ext' (T.sheaf_pull φ) : (T.sheaf m).comp (T.pull φ) =
      (G.pullTuples φ).comp (T.sheaf n)) B)
  refine (Category.id_comp _).trans ((Category.comp_id _).trans (h.trans ?_))
  exact eqToHom_map Functor.Fiber.fiberInclusion _

/-- A module with its labels. -/
@[reducible] def point (n : ℕ) : ℳ n ⥤ BaseChange (forget.{u} (Fin n)) P :=
  BaseChange.lift _ P ((Functor.const _).obj (moduleAlone n)) (T.module n)
    T.isHomLift_module

variable {x y : BaseChange (forget.{u} (Fin n)) P}

section Equalities

private theorem comp_conj_eqToHom {C : Type*} [Category* C] {a b c d e : C} (p : a ⟶ b) (h : b = c)
    (f : c ⟶ d) (h' : e = d) :
    (p ≫ eqToHom h ≫ f ≫ eqToHom h'.symm) ≫ eqToHom h' = (p ≫ eqToHom h) ≫ f := by
  subst h h'
  simp

private theorem eqToHom_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b c : C}
    {r s t : D} {q : r ⟶ s} (f : a ⟶ b) (h : b = c) (h₁ : r = F.obj a) (h₂ : F.obj c = t)
    (h₃ : s = F.obj b) (h₄ : s = t) (e : q = eqToHom h₁ ≫ F.map f ≫ eqToHom h₃.symm) :
    eqToHom h₁ ≫ F.map (f ≫ eqToHom h) ≫ eqToHom h₂ = q ≫ eqToHom h₄ := by
  subst h e h₂ h₁
  simp

private theorem comp_eqToHom_eqToHom {C : Type*} [Category* C] {a b c d : C} (f : a ⟶ b)
    (h : b = c) (h' : c = d) (h'' : b = d) : (f ≫ eqToHom h) ≫ eqToHom h' = f ≫ eqToHom h'' := by
  subst h h'
  simp

private theorem isUniversalArrow_eqToHom {C : Type*} [Category* C] (p : C ⥤ FinPtd.{u + 1})
    {a b : C} (h : a = b) : IsUniversalArrow p (eqToHom h) :=
  isUniversalArrow_of_isIso _

private theorem isHomLift_comp_eqToHom {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D}
    {r s : D} {f : r ⟶ s} {a b c : C} {g : a ⟶ b} (h : p.IsHomLift f g) (e : b = c) :
    p.IsHomLift f (g ≫ eqToHom e) := by
  subst e
  simpa using h

private theorem isHomLift_conj {𝒮 𝒯 : Type*} [Category* 𝒮] [Category* 𝒯] {p : 𝒯 ⥤ 𝒮} {S T : 𝒮}
    {f : S ⟶ T} {a b c d : 𝒯} (h : b = a) (h' : c = d) {g : a ⟶ c} (hg : p.IsHomLift f g) :
    p.IsHomLift f (eqToHom h ≫ g ≫ eqToHom h') :=
  inferInstance

private theorem eq_comp_eqToHom_iff {C : Type*} [Category* C] {a b c : C} {f : a ⟶ b} {g : a ⟶ c}
    (e : b = c) : f = g ≫ eqToHom e.symm ↔ f ≫ eqToHom e = g := by
  subst e
  simp

/-- Equal functors agree on maps. -/
private theorem map_comp_eqToHom {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (h : F = G)
    {a b : C} (f : a ⟶ b) : F.map f ≫ eqToHom (Functor.congr_obj h b) =
      eqToHom (Functor.congr_obj h a) ≫ G.map f := by
  subst h
  simp

end Equalities

section Read

/-- The reading of a module is its sheaf. -/
theorem read_point (M : ℳ n) :
    (T.read n).obj ((T.point n).obj M) = (T.sheaf n).functor.obj ((I n).obj M).1 :=
  Functor.congr_obj (T.module_read n) M

/-- The reading of a map of modules. -/
theorem read_map_point {M N : ℳ n} (f : M ⟶ N) : (T.read n).map ((T.point n).map f) =
    eqToHom (T.read_point M) ≫ (T.sheaf n).functor.map ((I n).map f).1 ≫
      eqToHom (T.read_point N).symm :=
  Functor.congr_hom (T.module_read n) f

/-- The reading of a module at other labels is the pullback of its sheaf. -/
theorem read_relabel_point (φ : Fin m → Fin n) (M : ℳ m) :
    (T.read n).obj ((relabelObjects P φ).obj ((T.point m).obj M)) =
      (T.sheaf n).functor.obj ((G.pullSheaves φ).obj ((I m).obj M)).1 :=
  (Functor.congr_obj (T.relabel_read φ) ((T.point m).obj M)).trans
    ((congrArg (T.pull φ).functor.obj (T.read_point M)).trans
      (Functor.congr_obj (T.sheaf_pull φ) ((I m).obj M).1))

/-- Readings of maps keep the positions. -/
theorem isHomLift_read (f : x ⟶ y) : (Z n).IsHomLift
    (HeckeActionOperad.toFinPtd.map ((forget (Fin n)).map f.base)) ((T.read n).map f) :=
  IsHomLift.of_fac' _ _ _ (Functor.congr_obj (T.read_comp n) x)
    (Functor.congr_obj (T.read_comp n) y) (Functor.congr_hom (T.read_comp n) f)

theorem eq_modulePosition (n : ℕ) (r) :
    r = ModuleOperation.modulePosition (moduleAlone.{u} n).obj.operator :=
  Subsingleton.elim (α := Fin 1) _ _

variable {M N : ℳ n}

/-- Readings of cocartesian maps to modules are universal. -/
theorem isUniversalArrow_toPoint {f : x ⟶ (T.point n).obj M}
    (hf : P.IsStronglyCocartesian f.base.hom.1 f.total) :
    IsUniversalArrow (Z n) ((T.read n).map f) :=
  T.isUniversalArrow_read f (eq_modulePosition.{u} n) hf

/-- Readings of cocartesian maps to modules are cocartesian. -/
theorem isStronglyCocartesian_toPoint {f : x ⟶ (T.point n).obj M}
    (hf : P.IsStronglyCocartesian f.base.hom.1 f.total) :
    (Z n).IsStronglyCocartesian (HeckeActionOperad.toFinPtd.map f.base.hom.1) ((T.read n).map f) :=
  (T.isUniversalArrow_toPoint hf).isStronglyCocartesian (T.isHomLift_read f)

/-- Readings of maps of modules. -/
theorem isHomLift_read_point (a : M ⟶ N) :
    (Z n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) ((T.read n).map ((T.point n).map a)) :=
  (congrArg ((Z n).IsHomLift · ((T.read n).map ((T.point n).map a)))
    (HeckeActionOperad.toFinPtd.map_id (moduleObject.{u + 1} n))).mp
      (T.isHomLift_read ((T.point n).map a))

/-- There is a cocartesian map to a module. -/
theorem exists_isStronglyCocartesian (f : x.base ⟶ moduleAlone n) :
    ∃ (M : _) (φ : x ⟶ (T.point n).obj M), φ.base = f ∧
      P.IsStronglyCocartesian f.hom.1 φ.total := by
  obtain ⟨b, φ, hφ⟩ := T.exists_lift f.hom.1 x.obj_total
  have := hφ.toIsHomLift
  have hb := IsHomLift.codomain_eq P f.hom.1 φ
  obtain ⟨M, i, hi⟩ := T.exists_iso hb
  have h := hφ.comp_right_id
    (Functor.IsStronglyCocartesian.of_isIso P (𝟙 (moduleObject.{u + 1} n)) i.hom)
  exact ⟨M, ⟨f, φ ≫ i.hom, h.toIsHomLift⟩, rfl, h⟩

/-- The operations between two modules over the identity are the maps. -/
theorem existsUnique_map
    {g : (T.read n).obj ((T.point n).obj M) ⟶ (T.read n).obj ((T.point n).obj N)}
    (hg : (Z n).IsHomLift (𝟙 (FinPtd.of 1)) g) :
    ∃! a : M ⟶ N, (T.read n).map ((T.point n).map a) = g := by
  obtain ⟨a, ha, hu⟩ := (T.bijective_sheaf.comp T.bijective_map).existsUnique
    (⟨eqToHom (T.read_point M).symm ≫ g ≫ eqToHom (T.read_point N), isHomLift_conj _ _ hg⟩ :
      (T.readings n).obj ((I n).obj M) ⟶ (T.readings n).obj ((I n).obj N))
  have key (a : M ⟶ N) : (T.read n).map ((T.point n).map a) = g ↔
      (T.sheaf n).functor.map ((I n).map a).1 =
        eqToHom (T.read_point M).symm ≫ g ≫ eqToHom (T.read_point N) := by
    rw [read_map_point]
    exact ⟨fun h => h ▸ (by simp), fun h => h ▸ (by simp)⟩
  exact ⟨a, (key a).2 (congrArg Subtype.val ha), fun a' h => hu a' (Subtype.ext ((key a').1 h))⟩

/-- **The maps to a module** are the operations to its sheaf. -/
theorem existsUnique_hom (f : x.base ⟶ moduleAlone n)
    {g : (T.read n).obj x ⟶ (T.read n).obj ((T.point n).obj M)}
    (hg : (Z n).IsHomLift (HeckeActionOperad.toFinPtd.map f.hom.1) g) :
    ∃! φ : x ⟶ (T.point n).obj M, φ.base = f ∧ (T.read n).map φ = g := by
  obtain ⟨M', U, rfl, hU⟩ := T.exists_isStronglyCocartesian f
  obtain ⟨χ, ⟨hχ, e⟩, huχ⟩ := (T.isStronglyCocartesian_toPoint hU).existsUnique_comp
    (Category.comp_id (HeckeActionOperad.toFinPtd.map U.base.hom.1)) hg
  obtain ⟨a, rfl, ha⟩ := T.existsUnique_map hχ
  refine ⟨U ≫ (T.point n).map a, ⟨Category.comp_id _, ((T.read n).map_comp _ _).trans e⟩, ?_⟩
  rintro φ ⟨hb, hφ⟩
  have hh : P.IsHomLift φ.base.hom.1 φ.total := φ.isHomLift
  rw [hb] at hh
  obtain ⟨c, ⟨hc, ec⟩, -⟩ := hU.existsUnique_comp (Category.comp_id U.base.hom.1) hh
  obtain ⟨a', rfl, -⟩ := T.existsUnique hc
  have e' : φ = U ≫ (T.point n).map a' :=
    BaseChange.Hom.ext (hb.trans (Category.comp_id _).symm) ec.symm
  subst e'
  rw [ha a' (huχ _ ⟨T.isHomLift_read_point a', ((T.read n).map_comp _ _).symm.trans hφ⟩)]

/-- **A map to a module is cocartesian** if its reading is universal. -/
theorem isStronglyCocartesian_of_read {φ : x ⟶ (T.point n).obj M}
    (h : IsUniversalArrow (Z n) ((T.read n).map φ)) :
    P.IsStronglyCocartesian φ.base.hom.1 φ.total := by
  obtain ⟨M', U, hb, hU⟩ := T.exists_isStronglyCocartesian φ.base
  obtain ⟨c, ⟨hc, ec⟩, -⟩ := hU.existsUnique_comp (Category.comp_id φ.base.hom.1) φ.isHomLift
  obtain ⟨a, rfl, -⟩ := T.existsUnique hc
  have e : U ≫ (T.point n).map a = φ :=
    BaseChange.Hom.ext ((Category.comp_id _).trans hb) ec
  have hU' := T.isStronglyCocartesian_toPoint (f := U) (hb ▸ hU)
  have h' := h.isStronglyCocartesian (T.isHomLift_read φ)
  have ha := hU'.of_comp_of_eq (Category.comp_id _) (T.isHomLift_read_point a)
    (hb ▸ h') (((T.read n).map_comp _ _).symm.trans (congrArg (T.read n).map e))
  have ha₀ : (Z n).IsStronglyCocartesian (𝟙 (FinPtd.of 1)) ((T.read n).map ((T.point n).map a)) :=
    ha
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (Z n) (𝟙 (FinPtd.of 1))
    ((T.read n).map ((T.point n).map a))
  obtain ⟨a', ha', -⟩ := T.existsUnique_map (g := inv ((T.read n).map ((T.point n).map a)))
    (IsHomLift.lift_id_inv_isIso (Z n) _ _)
  have key {N : ℳ n} {u : N ⟶ N} (hu : (T.read n).map ((T.point n).map u) = 𝟙 _) : u = 𝟙 N :=
    (T.existsUnique_map (T.isHomLift_read_point (𝟙 N))).unique (hu.trans (by simp)) rfl
  have hc' {N N' N'' : ℳ n} (u : N ⟶ N') (v : N' ⟶ N'') :
      (T.read n).map ((T.point n).map (u ≫ v)) =
        (T.read n).map ((T.point n).map u) ≫ (T.read n).map ((T.point n).map v) :=
    (T.point n ⋙ T.read n).map_comp u v
  have : IsIso a := ⟨a', key (by rw [hc', ha', IsIso.hom_inv_id]),
    key (by rw [hc', ha', IsIso.inv_hom_id])⟩
  have h₁ : P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) ((T.module n).map a) := hc
  exact ec ▸ hU.comp_right_id (.of_isIso P (𝟙 (moduleObject.{u + 1} n)) ((T.module n).map a))

end Read

section Relabel

variable {x : BaseChange (forget.{u} (Fin m)) P} {B C : sheafColours (G.space m)}
  (φ : Fin m → Fin n)

/-- An operation, at other labels. -/
def relabel (u : T.Op x B) :
    T.Op ((relabelObjects P φ).obj x) ((G.pullSheaves φ).obj B) :=
  (OpTo.push (T.pull φ) (T.pullReadings φ) u).comp
    (eqToHom (Functor.congr_obj (T.relabel_read φ) x))

theorem relabel_map (u : T.Op x B) (s : B ⟶ C) :
    T.relabel φ (OpTo.map u s) = (T.relabel φ u).map ((G.pullSheaves φ).map s) :=
  (congrArg (_ ≫ ·) (OpTo.push_map _ _ u s)).trans (OpTo.comp_map _ _ _).symm

theorem relabel_comp {y : BaseChange (forget.{u} (Fin m)) P} (p : y ⟶ x) (u : T.Op x B) :
    T.relabel φ (OpTo.comp ((T.read m).map p) u) =
      (T.relabel φ u).comp ((T.read n).map ((relabelObjects P φ).map p)) := by
  refine (congrArg (_ ≫ ·) (OpTo.push_comp _ _ _ u)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_comp_eqToHom (T.relabel_read φ)
    p).symm).trans (Category.assoc _ _ _))

theorem isUniversalArrow_relabel {u : T.Op x B} (hu : IsUniversalArrow (Z m) u) :
    IsUniversalArrow (Z n) (T.relabel φ u) :=
  (isUniversalArrow_eqToHom _ _).comp (((T.pull φ).preservesUniversal u hu).comp
    (T.pullReadings_app φ B ▸ isUniversalArrow_eqToHom _ _))

/-- Values at other labels. -/
theorem isValue_relabel {D : sheafColours (G.space m)} {u : T.Op x B} {v : T.Op x C} {w : T.Op x D}
    {s : B ⊗ C ⟶ D} (hs : OpTo.IsValue u v w s) :
    OpTo.IsValue (T.relabel φ u) (T.relabel φ v) (T.relabel φ w)
      (μ (G.pullSheaves φ) _ _ ≫ (G.pullSheaves φ).map s) :=
  (hs.push (T.pull φ) (T.pullReadings φ)).comp _

end Relabel

section Maps

variable {M N : ℳ m} {φ : Fin m → Fin n}

/-- The reading of a map to a module, with labels of the module among the given ones. -/
def ofHom (φ : Fin m → Fin n) (f : x ⟶ (relabelObjects P φ).obj ((T.point m).obj M)) :
    T.Op x ((G.pullSheaves φ).obj ((I m).obj M)) :=
  (T.read n).map f ≫ eqToHom (T.read_relabel_point φ M)

/-- The reading of a map of modules at other labels. -/
private theorem read_map_relabel_point (φ : Fin m → Fin n) (s : M ⟶ N) :
    (T.read n).map ((relabelObjects P φ).map ((T.point m).map s)) =
      eqToHom (T.read_relabel_point φ M) ≫
        (T.sheaf n).functor.map ((G.pullSheaves φ).map ((I m).map s)).1 ≫
          eqToHom (T.read_relabel_point φ N).symm := by
  have h₁ := Functor.congr_hom (T.relabel_read φ) ((T.point m).map s)
  have h₂ := congrArg (T.pull φ).functor.map (T.read_map_point s)
  have h₃ := Functor.congr_hom (T.sheaf_pull φ) ((I m).map s).1
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at h₂
  rw [Functor.comp_map, Functor.comp_map] at h₁ h₃
  refine h₁.trans ((congrArg (eqToHom _ ≫ · ≫ eqToHom _) h₂).trans ?_)
  rw [h₃]
  simp
  rfl

theorem ofHom_map (f : x ⟶ (relabelObjects P φ).obj ((T.point m).obj M)) (s : M ⟶ N) :
    T.ofHom φ (f ≫ (relabelObjects P φ).map ((T.point m).map s)) =
      (T.ofHom φ f).map ((G.pullSheaves φ).map ((I m).map s)) :=
  (congrArg (· ≫ eqToHom _) (((T.read n).map_comp _ _).trans
    (congrArg (_ ≫ ·) (T.read_map_relabel_point φ s)))).trans (comp_conj_eqToHom _ _ _ _)

theorem ofHom_comp (p : y ⟶ x) (f : x ⟶ (relabelObjects P φ).obj ((T.point m).obj M)) :
    T.ofHom φ (p ≫ f) = (T.ofHom φ f).comp ((T.read n).map p) :=
  (congrArg (· ≫ _) ((T.read n).map_comp p f)).trans (Category.assoc _ _ _)

theorem isUniversalArrow_ofHom {f : x ⟶ (relabelObjects P φ).obj ((T.point m).obj M)}
    (hf : P.IsStronglyCocartesian f.base.hom.1 f.total) : IsUniversalArrow (Z n) (T.ofHom φ f) :=
  (T.isUniversalArrow_read f (eq_modulePosition.{u} m) hf).comp (isUniversalArrow_eqToHom _ _)

/-- The positions that the reading of a map keeps. -/
private theorem selection_read {y : BaseChange (forget.{u} (Fin n)) P} (f : x ⟶ y)
    {d : Colour (Z n)} (e : (T.read n).obj y = d.1)
    (hy : HeckeActionOperad.toFinPtd.obj y.base.obj.operator = FinPtd.of 1) :
    selection (x := d) ((T.read n).map f ≫ eqToHom e) =
      eqToHom (Functor.congr_obj (T.read_comp n) x) ≫
        HeckeActionOperad.toFinPtd.map f.base.hom.1 ≫ eqToHom hy := by
  have h := Functor.congr_hom (T.read_comp n) f
  rw [Functor.comp_map] at h
  rw [selection, Functor.map_comp, h, eqToHom_map]
  simp
  rfl

theorem positions_ofHom (f : x ⟶ (relabelObjects P φ).obj ((T.point m).obj M)) :
    (T.ofHom φ f).positions = eqToHom (Functor.congr_obj (T.read_comp n) x) ≫
      HeckeActionOperad.toFinPtd.map f.base.hom.1 :=
  (T.selection_read f (d := (T.readings n).obj _) (T.read_relabel_point φ M) rfl).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))

theorem relabel_ofHom {φ : Fin l → Fin m} {χ : Fin m → Fin n} {ω : Fin l → Fin n}
    (h : ∀ i, χ (φ i) = ω i) {x : BaseChange (forget.{u} (Fin m)) P} {M : ℳ l}
    (f : x ⟶ (relabelObjects P φ).obj ((T.point l).obj M))
    (e : (relabelObjects P χ).obj ((relabelObjects P φ).obj ((T.point l).obj M)) =
      (relabelObjects P ω).obj ((T.point l).obj M)) :
    T.relabel χ (T.ofHom φ f) = (T.ofHom ω ((relabelObjects P χ).map f ≫ eqToHom e)).map
      (eqToHom (G.pullSheaves_comp h ((I l).obj M))) := by
  obtain rfl : χ ∘ φ = ω := funext h
  have e' : (T.read n).obj
      ((relabelObjects P χ).obj ((relabelObjects P φ).obj ((T.point l).obj M))) =
        (T.sheaf n).functor.obj ((G.pullSheaves χ).obj ((G.pullSheaves φ).obj ((I l).obj M))).1 :=
    (Functor.congr_obj (T.relabel_read χ) _).trans ((congrArg (T.pull χ).functor.obj
      (T.read_relabel_point φ M)).trans (Functor.congr_obj (T.sheaf_pull χ) _))
  have e₁ : T.relabel χ (T.ofHom φ f) =
      (T.read n).map ((relabelObjects P χ).map f) ≫ eqToHom e' := by
    refine (congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) (T.pullReadings_app χ _))).trans ?_
    exact eqToHom_map_comp (T.pull χ).functor ((T.read m).map f) (T.read_relabel_point φ M) _ _
      (Functor.congr_obj (T.relabel_read χ) _) e' (Functor.congr_hom (T.relabel_read χ) f)
  have e₂ : (relabelObjects P χ).map f ≫ eqToHom e = (relabelObjects P χ).map f :=
    Category.comp_id _
  refine e₁.trans (Eq.trans ?_ (OpTo.map_eqToHom _ (G.pullSheaves_comp h ((I l).obj M))).symm)
  rw [e₂]
  exact (comp_eqToHom_eqToHom _ _ _ _).symm

end Maps

section Modules

variable {M N : ℳ n}

/-- The reading of a map to a module with its own labels. -/
@[reducible] def ofModule (f : x ⟶ (T.point n).obj M) : T.Op x ((I n).obj M) :=
  (T.read n).map f ≫ eqToHom (T.read_point M)

theorem positions_ofModule (f : x ⟶ (T.point n).obj M) : (T.ofModule f).positions =
    eqToHom (Functor.congr_obj (T.read_comp n) x) ≫
      HeckeActionOperad.toFinPtd.map f.base.hom.1 :=
  selection_of_isHomLift (x := (T.readings n).obj ((I n).obj M)) _
    (isHomLift_comp_eqToHom (T.isHomLift_read f) (T.read_point M))

theorem ofModule_map (f : x ⟶ (T.point n).obj M) (s : M ⟶ N) :
    T.ofModule (f ≫ (T.point n).map s) = OpTo.map (T.ofModule f) ((I n).map s) :=
  (congrArg (· ≫ eqToHom _) (((T.read n).map_comp _ _).trans
    (congrArg (_ ≫ ·) (T.read_map_point s)))).trans (comp_conj_eqToHom _ _ _ _)

theorem isUniversalArrow_ofModule {f : x ⟶ (T.point n).obj M}
    (hf : P.IsStronglyCocartesian f.base.hom.1 f.total) : IsUniversalArrow (Z n) (T.ofModule f) :=
  (T.isUniversalArrow_toPoint hf).comp (isUniversalArrow_eqToHom _ _)

/-- The reading of a map to a module, at other labels. -/
theorem relabel_ofModule {x : BaseChange (forget.{u} (Fin n)) P} {M : ℳ n}
    (φ : Fin n → Fin m) (f : x ⟶ (T.point n).obj M) :
    T.relabel φ (T.ofModule f) = T.ofHom φ ((relabelObjects P φ).map f) := by
  refine (congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) (T.pullReadings_app φ _))).trans ?_
  exact eqToHom_map_comp (T.pull φ).functor ((T.read n).map f) (T.read_point M) _ _
    (Functor.congr_obj (T.relabel_read φ) _) (T.read_relabel_point φ M)
    (Functor.congr_hom (T.relabel_read φ) f)

/-- **Maps to a module are the operations to its sheaf.** -/
theorem existsUnique_ofModule (f : x.base ⟶ moduleAlone n) {u : T.Op x ((I n).obj M)}
    (hu : u.positions = eqToHom (Functor.congr_obj (T.read_comp n) x) ≫
      HeckeActionOperad.toFinPtd.map f.hom.1) :
    ∃! φ : x ⟶ (T.point n).obj M, φ.base = f ∧ T.ofModule φ = u :=
  (existsUnique_congr fun _ => and_congr_right' (eq_comp_eqToHom_iff _)).1
    (T.existsUnique_hom f (isHomLift_comp_eqToHom (isHomLift_of_selection
      (x := (T.readings n).obj ((I n).obj M)) u (Functor.congr_obj (T.read_comp n) x) hu)
        (T.read_point M).symm))

end Modules

end BundleRead

end SatakeTheory.MainEquivalence

end
