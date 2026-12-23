import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ModuleMaps
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemComparisons

/-!
# Maps to modules as operations

Let the objects over operators of Hecke actions with labels be read as tuples of sheaves on local
systems with points.  The maps from an object to a module are the operations from its reading to the
sheaf, and this is compatible with maps of sheaves, with maps of objects and with maps of labels.

## Main results

* `SatakeTheory.MainEquivalence.SystemOp.relabel_ofHom`: maps to modules at other labels.
* `SatakeTheory.MainEquivalence.SystemOp.existsUnique_ofHom`: the maps to a module.
* `SatakeTheory.MainEquivalence.SystemOp.isStronglyCocartesian_of_ofHom`: those that are cocartesian.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading hm X W P' O} {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} (T : SystemReading R P c Z) {l m n : ℕ}

namespace SystemOp

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem comp_conj_eqToHom {C : Type*} [Category* C] {a b c d e : C} (p : a ⟶ b) (h : b = c)
    (f : c ⟶ d) (h' : e = d) :
    (p ≫ eqToHom h ≫ f ≫ eqToHom h'.symm) ≫ eqToHom h' = (p ≫ eqToHom h) ≫ f := by
  subst h h'
  simp

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem eqToHom_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b c : C}
    {r s t : D} {q : r ⟶ s} (f : a ⟶ b) (h : b = c) (h₁ : r = F.obj a) (h₂ : F.obj c = t)
    (h₃ : s = F.obj b) (h₄ : s = t) (e : q = eqToHom h₁ ≫ F.map f ≫ eqToHom h₃.symm) :
    eqToHom h₁ ≫ F.map (f ≫ eqToHom h) ≫ eqToHom h₂ = q ≫ eqToHom h₄ := by
  subst h e h₂ h₁
  simp

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem comp_eqToHom_eqToHom {C : Type*} [Category* C] {a b c d : C} (f : a ⟶ b)
    (h : b = c) (h' : c = d) (h'' : b = d) : (f ≫ eqToHom h) ≫ eqToHom h' = f ≫ eqToHom h'' := by
  subst h h'
  simp

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem isUniversalArrow_eqToHom {C : Type*} [Category* C] (p : C ⥤ FinPtd.{u + 1})
    {a b : C} (h : a = b) : IsUniversalArrow p (eqToHom h) :=
  isUniversalArrow_of_isIso _

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem isHomLift_comp_eqToHom {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D}
    {r s : D} {f : r ⟶ s} {a b c : C} {g : a ⟶ b} (h : p.IsHomLift f g) (e : b = c) :
    p.IsHomLift f (g ≫ eqToHom e) := by
  subst e
  simpa using h

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem eq_comp_eqToHom_iff {C : Type*} [Category* C] {a b c : C} {f : a ⟶ b} {g : a ⟶ c}
    (e : b = c) : f = g ≫ eqToHom e.symm ↔ f ≫ eqToHom e = g := by
  subst e
  simp

variable {x y : BaseChange (forget.{u + 1} (Fin n)) P}
  {A B : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin m)))} {φ : Fin m → Fin n}

/-- The reading of a map of modules at other labels. -/
private theorem slots_map_relabel_point (φ : Fin m → Fin n) (s : A ⟶ B) :
    (T.slots n).map ((relabelModules P φ).map ((T.point m).map s)) =
      eqToHom (T.read_relabel_point φ A) ≫ (T.sheaf n).functor.map ((systemRelabel φ).map s).1 ≫
        eqToHom (T.read_relabel_point φ B).symm := by
  have h₁ := Functor.congr_hom (T.relabel_read φ) ((levelObjects P 0 m).map ((T.point m).map s))
  have h₂ := congrArg (T.pull φ).functor.map (T.slots_map_point s)
  have h₃ := Functor.congr_hom (T.sheaf_pull φ) s.1
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at h₂
  rw [Functor.comp_map, Functor.comp_map] at h₁ h₃
  refine h₁.trans ((congrArg (eqToHom _ ≫ · ≫ eqToHom _) h₂).trans ?_)
  rw [h₃]
  simp
  rfl

theorem ofHom_map (f : x ⟶ (relabelModules P φ).obj ((T.point m).obj A)) (s : A ⟶ B) :
    ofHom T φ (f ≫ (relabelModules P φ).map ((T.point m).map s)) =
      (ofHom T φ f).map ((systemRelabel φ).map s) :=
  (congrArg (· ≫ eqToHom _) (((T.slots n).map_comp _ _).trans
    (congrArg (_ ≫ ·) (slots_map_relabel_point T φ s)))).trans (comp_conj_eqToHom _ _ _ _)

theorem ofHom_comp (p : y ⟶ x) (f : x ⟶ (relabelModules P φ).obj ((T.point m).obj A)) :
    ofHom T φ (p ≫ f) = (ofHom T φ f).comp ((T.read n).map ((levelObjects P 0 n).map p)) :=
  (congrArg (· ≫ _) ((T.slots n).map_comp p f)).trans (Category.assoc _ _ _)

theorem isUniversalArrow_ofHom {f : x ⟶ (relabelModules P φ).obj ((T.point m).obj A)}
    (hf : P.IsStronglyCocartesian f.base.1 f.total) : IsUniversalArrow (Z n) (ofHom T φ f) :=
  (T.isUniversalArrow_slots hf).comp (isUniversalArrow_eqToHom _ _)

/-- The positions that the reading of a map keeps. -/
private theorem selection_slots {y : BaseChange (forget.{u + 1} (Fin n)) P} (f : x ⟶ y)
    {d : Colour (Z n)} (e : (T.slots n).obj y = d.1)
    (hy : HeckeActionOperad.toFinPtd.obj y.base.operator = FinPtd.of 1) :
    selection (x := d) ((T.slots n).map f ≫ eqToHom e) =
      eqToHom (Functor.congr_obj (T.slots_comp n) x) ≫
        HeckeActionOperad.toFinPtd.map f.base.1 ≫ eqToHom hy := by
  have h := Functor.congr_hom (T.slots_comp n) f
  rw [Functor.comp_map] at h
  rw [selection, Functor.map_comp, h, eqToHom_map]
  simp
  rfl

theorem positions_ofHom (f : x ⟶ (relabelModules P φ).obj ((T.point m).obj A)) :
    (ofHom T φ f).positions = eqToHom (Functor.congr_obj (T.read_comp n)
      ((levelObjects P 0 n).obj x)) ≫ HeckeActionOperad.toFinPtd.map f.base.1 :=
  (selection_slots T f (d := (systemReadings T n).obj _) (T.read_relabel_point φ A) rfl).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))

/-- The pullback of a pullback along maps of labels. -/
theorem systemRelabel_comp {φ : Fin l → Fin m} {χ : Fin m → Fin n} {ω : Fin l → Fin n}
    (h : ∀ i, χ (φ i) = ω i) (A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin l)))) :
    (systemRelabel ω).obj A = (systemRelabel χ).obj ((systemRelabel φ).obj A) := by
  obtain rfl : χ ∘ φ = ω := funext h
  exact (Functor.congr_obj (pullbackColourMap_comp hm (tupleChange_comp X W
    (fun i : ULift.{u} (Fin l) => (⟨φ i.down⟩ : ULift.{u} (Fin m)))
      fun i : ULift.{u} (Fin m) => (⟨χ i.down⟩ : ULift.{u} (Fin n))).symm) A).symm

theorem relabel_ofHom {φ : Fin l → Fin m} {χ : Fin m → Fin n} {ω : Fin l → Fin n}
    (h : ∀ i, χ (φ i) = ω i) {x : BaseChange (forget.{u + 1} (Fin m)) P}
    {A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin l)))}
    (f : x ⟶ (relabelModules P φ).obj ((T.point l).obj A))
    (e : (relabelModules P χ).obj ((relabelModules P φ).obj ((T.point l).obj A)) =
      (relabelModules P ω).obj ((T.point l).obj A)) :
    relabel T χ (ofHom T φ f) = (ofHom T ω ((relabelModules P χ).map f ≫ eqToHom e)).map
      (eqToHom (systemRelabel_comp h A)) := by
  obtain rfl : χ ∘ φ = ω := funext h
  have e' : (T.slots n).obj
      ((relabelModules P χ).obj ((relabelModules P φ).obj ((T.point l).obj A))) =
        (T.sheaf n).functor.obj ((systemRelabel χ).obj ((systemRelabel φ).obj A)).1 :=
    (Functor.congr_obj (T.relabel_read χ) _).trans ((congrArg (T.pull χ).functor.obj
      (T.read_relabel_point φ A)).trans (Functor.congr_obj (T.sheaf_pull χ) _))
  have e₁ : relabel T χ (ofHom T φ f) =
      (T.slots n).map ((relabelModules P χ).map f) ≫ eqToHom e' := by
    refine (congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) (pullSystems_app T χ _))).trans ?_
    exact eqToHom_map_comp (T.pull χ).functor ((T.slots m).map f) (T.read_relabel_point φ A) _ _
      (Functor.congr_obj (T.relabel_read χ) _) e'
      (Functor.congr_hom (T.relabel_read χ) ((levelObjects P 0 m).map f))
  have e₂ : (relabelModules P χ).map f ≫ eqToHom e = (relabelModules P χ).map f :=
    Category.comp_id _
  refine e₁.trans (Eq.trans ?_ (OpTo.map_eqToHom _ (systemRelabel_comp h A)).symm)
  rw [e₂]
  exact (comp_eqToHom_eqToHom _ _ _ _).symm

/-- **Maps to a module are the operations to its sheaf.** -/
theorem existsUnique_ofHom {A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    (f : x.base ⟶ moduleAlone n) {u : SystemOp T x A}
    (hu : u.positions = eqToHom (Functor.congr_obj (T.read_comp n)
      ((levelObjects P 0 n).obj x)) ≫ HeckeActionOperad.toFinPtd.map f.1) :
    ∃! φ : x ⟶ (T.point n).obj A, φ.base = f ∧
      (T.read n).map ((levelObjects P 0 n).map φ) ≫ eqToHom (T.read_point A) = u :=
  (existsUnique_congr fun _ => and_congr_right' (eq_comp_eqToHom_iff _)).1
    (T.existsUnique_hom f (isHomLift_comp_eqToHom (isHomLift_of_selection
      (x := (systemReadings T n).obj A) u (Functor.congr_obj (T.slots_comp n) x) hu)
        (T.read_point A).symm))

theorem isStronglyCocartesian_of_ofHom
    {A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    {f : x ⟶ (T.point n).obj A}
    (h : IsUniversalArrow (Z n) ((T.read n).map ((levelObjects P 0 n).map f))) :
    P.IsStronglyCocartesian f.base.1 f.total :=
  T.isStronglyCocartesian_of_slots h

end SystemOp

end SatakeTheory.MainEquivalence

end
