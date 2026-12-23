import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemOperations

/-!
# Maps to sheaves on local systems with points

Let the objects over operators of Hecke actions with labels be read as tuples of sheaves on local
systems with points.  Then the maps from an object to a sheaf, as a module with labels, are the
operations from its reading to the sheaf, and the cocartesian ones are the universal ones.

## Main results

* `SatakeTheory.MainEquivalence.SystemReading.existsUnique_hom`: the maps to a sheaf.
* `SatakeTheory.MainEquivalence.SystemReading.isStronglyCocartesian_of_slots`: those that are
  cocartesian.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement InfinityCat
  InfinityCat.Operators LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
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
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} (Q : SystemReading R P c Z) {n : ℕ}

namespace SystemReading

/-- The reading at all positions. -/
abbrev slots (n : ℕ) : BaseChange (forget.{u + 1} (Fin n)) P ⥤ ℰ n :=
  levelObjects P 0 n ⋙ Q.read n

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
/-- At the first level there are all positions. -/
theorem sectR_levels (n : ℕ) :
    Prod.sectR (0 : Fin 2) (CommonSlots.{u + 1} (Fin n)) ⋙ (colourPositions.{u} (Fin n)).levels =
      forget.{u + 1} (Fin n) ⋙ HeckeActionOperad.toFinPtd :=
  Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.id_comp _)

theorem slots_comp (n : ℕ) : Q.slots n ⋙ Z n =
    BaseChange.toBase _ _ ⋙ forget (Fin n) ⋙ HeckeActionOperad.toFinPtd :=
  (congrArg (levelObjects P 0 n ⋙ ·) (Q.read_comp n)).trans
    (congrArg (BaseChange.toBase _ _ ⋙ ·) (sectR_levels n))

/-- The reading of a map of sheaves. -/
theorem slots_map_point {A B : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    (f : A ⟶ B) : (Q.slots n).map ((Q.point n).map f) = eqToHom (Q.read_point A) ≫
      (Q.sheaf n).functor.map f.1 ≫ eqToHom (Q.read_point B).symm :=
  Functor.congr_hom (Q.module_read n) f

variable {x y : BaseChange (forget.{u + 1} (Fin n)) P}

/-- Readings of maps keep the positions. -/
theorem isHomLift_slots (f : x ⟶ y) :
    (Z n).IsHomLift (HeckeActionOperad.toFinPtd.map f.base.1) ((Q.slots n).map f) :=
  IsHomLift.of_fac' _ _ _ (Functor.congr_obj (Q.slots_comp n) x)
    (Functor.congr_obj (Q.slots_comp n) y) (Functor.congr_hom (Q.slots_comp n) f)

/-- Readings of cocartesian maps are universal. -/
theorem isUniversalArrow_slots {f : x ⟶ y} (hf : P.IsStronglyCocartesian f.base.1 f.total) :
    IsUniversalArrow (Z n) ((Q.slots n).map f) :=
  Q.isUniversalArrow_read _ hf

/-- Readings of cocartesian maps are cocartesian. -/
theorem isStronglyCocartesian_slots {f : x ⟶ y} (hf : P.IsStronglyCocartesian f.base.1 f.total) :
    (Z n).IsStronglyCocartesian (HeckeActionOperad.toFinPtd.map f.base.1) ((Q.slots n).map f) :=
  (Q.isUniversalArrow_slots hf).isStronglyCocartesian (Q.isHomLift_slots f)

variable {A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}

/-- Readings of maps of sheaves. -/
theorem isHomLift_map_point {B : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    (a : A ⟶ B) : (Z n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) ((Q.slots n).map ((Q.point n).map a)) :=
  (congrArg ((Z n).IsHomLift · ((Q.slots n).map ((Q.point n).map a)))
    (HeckeActionOperad.toFinPtd.map_id (moduleObject.{u + 1} n))).mp
      (Q.isHomLift_slots ((Q.point n).map a))

/-- There is a cocartesian map to a sheaf. -/
theorem exists_isStronglyCocartesian (f : x.base ⟶ moduleAlone n) :
    ∃ (A : _) (φ : x ⟶ (Q.point n).obj A), φ.base = f ∧ P.IsStronglyCocartesian f.1 φ.total := by
  obtain ⟨b, φ, hφ⟩ := Q.exists_lift f.1 x.obj_total
  have := hφ.toIsHomLift
  have hb : P.obj b = (moduleAlone n).operator := IsHomLift.codomain_eq P f.1 φ
  obtain ⟨A, i, hi⟩ := Q.exists_iso hb
  have h := hφ.comp_right_id
    (Functor.IsStronglyCocartesian.of_isIso P (𝟙 (moduleObject.{u + 1} n)) i.hom)
  exact ⟨A, ⟨f, φ ≫ i.hom, h.toIsHomLift⟩, rfl, h⟩

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
/-- Lifts do not see identifications of their ends. -/
private theorem isHomLift_conj {𝒮 𝒯 : Type*} [Category* 𝒮] [Category* 𝒯] {p : 𝒯 ⥤ 𝒮} {S T : 𝒮}
    {f : S ⟶ T} {a b c d : 𝒯} (h : b = a) (h' : c = d) {g : a ⟶ c} (hg : p.IsHomLift f g) :
    p.IsHomLift f (eqToHom h ≫ g ≫ eqToHom h') :=
  inferInstance

/-- The operations between two sheaves over the identity are the maps. -/
theorem existsUnique_map {B : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    {g : (Q.slots n).obj ((Q.point n).obj A) ⟶ (Q.slots n).obj ((Q.point n).obj B)}
    (hg : (Z n).IsHomLift (𝟙 (FinPtd.of 1)) g) :
    ∃! a : A ⟶ B, (Q.slots n).map ((Q.point n).map a) = g := by
  obtain ⟨a, ha, hu⟩ := Q.bijective_sheaf.existsUnique (⟨eqToHom (Q.read_point A).symm ≫ g ≫
    eqToHom (Q.read_point B), isHomLift_conj _ _ hg⟩ :
      (colourFunctor (isOperatorCategory_homotopyIndex _) (Q.isOperatorCategory n)
        (Q.sheaf n)).obj A ⟶ (colourFunctor _ _ (Q.sheaf n)).obj B)
  have key (a : A ⟶ B) : (Q.slots n).map ((Q.point n).map a) = g ↔ (Q.sheaf n).functor.map a.1 =
      eqToHom (Q.read_point A).symm ≫ g ≫ eqToHom (Q.read_point B) := by
    rw [slots_map_point]
    exact ⟨fun h => h ▸ (by simp), fun h => h ▸ (by simp)⟩
  exact ⟨a, (key a).2 (congrArg Subtype.val ha), fun a' h => hu a' (Subtype.ext ((key a').1 h))⟩

/-- **The maps to a sheaf** as a module are the operations to the sheaf. -/
theorem existsUnique_hom (f : x.base ⟶ moduleAlone n)
    {g : (Q.slots n).obj x ⟶ (Q.slots n).obj ((Q.point n).obj A)}
    (hg : (Z n).IsHomLift (HeckeActionOperad.toFinPtd.map f.1) g) :
    ∃! φ : x ⟶ (Q.point n).obj A, φ.base = f ∧ (Q.slots n).map φ = g := by
  obtain ⟨A', U, rfl, hU⟩ := Q.exists_isStronglyCocartesian f
  obtain ⟨χ, ⟨hχ, e⟩, huχ⟩ := (Q.isStronglyCocartesian_slots hU).existsUnique_comp
    (Category.comp_id (HeckeActionOperad.toFinPtd.map U.base.1)) hg
  obtain ⟨a, rfl, ha⟩ := Q.existsUnique_map hχ
  refine ⟨U ≫ (Q.point n).map a, ⟨Category.comp_id _, ((Q.slots n).map_comp _ _).trans e⟩, ?_⟩
  rintro φ ⟨hb, hφ⟩
  have hh := φ.isHomLift
  rw [hb] at hh
  obtain ⟨c, ⟨hc, ec⟩, -⟩ := hU.existsUnique_comp (Category.comp_id U.base.1) hh
  obtain ⟨a', rfl, -⟩ := Q.existsUnique hc
  have e' : φ = U ≫ (Q.point n).map a' :=
    BaseChange.Hom.ext (hb.trans (Category.comp_id _).symm) ec.symm
  subst e'
  rw [ha a' (huχ _
    ⟨Q.isHomLift_map_point a', ((Q.slots n).map_comp _ _).symm.trans hφ⟩)]

/-- **A map to a sheaf is cocartesian** if its reading is universal. -/
theorem isStronglyCocartesian_of_slots {φ : x ⟶ (Q.point n).obj A}
    (h : IsUniversalArrow (Z n) ((Q.slots n).map φ)) :
    P.IsStronglyCocartesian φ.base.1 φ.total := by
  obtain ⟨A', U, hb, hU⟩ := Q.exists_isStronglyCocartesian φ.base
  obtain ⟨c, ⟨hc, ec⟩, -⟩ := hU.existsUnique_comp (Category.comp_id φ.base.1) φ.isHomLift
  obtain ⟨a, rfl, -⟩ := Q.existsUnique hc
  have e : U ≫ (Q.point n).map a = φ :=
    BaseChange.Hom.ext ((Category.comp_id _).trans hb) ec
  have hU' := Q.isStronglyCocartesian_slots (f := U) (hb ▸ hU)
  have h' := h.isStronglyCocartesian (Q.isHomLift_slots φ)
  have ha := hU'.of_comp_of_eq (Category.comp_id _) (Q.isHomLift_map_point a)
    (hb ▸ h') (((Q.slots n).map_comp _ _).symm.trans (congrArg (Q.slots n).map e))
  have ha₀ : (Z n).IsStronglyCocartesian (𝟙 (FinPtd.of 1)) ((Q.slots n).map ((Q.point n).map a)) :=
    ha
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (Z n) (𝟙 (FinPtd.of 1))
    ((Q.slots n).map ((Q.point n).map a))
  obtain ⟨a', ha', -⟩ := Q.existsUnique_map (g := inv ((Q.slots n).map ((Q.point n).map a)))
    (IsHomLift.lift_id_inv_isIso (Z n) _ _)
  have key {B : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))} {u : B ⟶ B}
      (hu : (Q.slots n).map ((Q.point n).map u) = 𝟙 _) : u = 𝟙 B :=
    (Q.existsUnique_map (Q.isHomLift_map_point (𝟙 B))).unique
      (hu.trans (by simp)) rfl
  have hc' {B C D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))} (u : B ⟶ C)
      (v : C ⟶ D) : (Q.slots n).map ((Q.point n).map (u ≫ v)) =
        (Q.slots n).map ((Q.point n).map u) ≫ (Q.slots n).map ((Q.point n).map v) :=
    (Q.point n ⋙ Q.slots n).map_comp u v
  have : IsIso a := ⟨a', key (by rw [hc', ha', IsIso.hom_inv_id]),
    key (by rw [hc', ha', IsIso.inv_hom_id])⟩
  have h₁ : P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) ((Q.module n).map a) := hc
  exact ec ▸ hU.comp_right_id (.of_isIso P (𝟙 (moduleObject.{u + 1} n)) ((Q.module n).map a))

end SystemReading

end SatakeTheory.MainEquivalence

end
