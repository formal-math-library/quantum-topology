/-
Degrees as natural projections, and complexes in degree zero.
-/
import Canon.Lemmas.StatementNotions.KirbyComplexColours.TotalComplex
import Mathlib.Algebra.Homology.Single

/-!
# Degree projections

The projection to the summands of a given degree is natural in chain maps, and the projection to
a part of the total degree is a sum of values at tuples of such projections.  A complex in degree
zero is its object, with trivial sign and differential.

## Main definitions

* `FoamCat.KirbyComplexes.degreeProj`: the projection to one degree.
* `FoamCat.KirbyComplexes.zeroComplex`: complexes in degree zero, with `flatZeroIso`.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits

namespace FoamCat.KirbyComplexes

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- The projection to the summands of degree `c`. -/
def degreeProj (Y : Strict V) (c : ℤ) : flatObj Y ⟶ flatObj Y :=
  InducedCategory.homMk fun z w =>
    if (z.1 : ℤ) = c then (𝟙 (flatObj Y).mat : (flatObj Y).mat ⟶ _) z w else 0

/-- An entry after a projection. -/
theorem comp_degreeProj_apply {X Y : Strict V} (M : flatObj X ⟶ flatObj Y) (c : ℤ) (z : Place X)
    (w : Place Y) :
    (M ≫ degreeProj Y c).hom z w = if (w.1 : ℤ) = c then M.hom z w else 0 := by
  refine (Mat_.comp_apply M.hom (degreeProj Y c).hom z w).trans ?_
  refine (Finset.sum_eq_single w (fun u _ hu => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · show _ ≫ ite _ _ _ = 0
    rw [Mat_.id_apply_of_ne (flatObj Y).mat u w hu, ite_self, comp_zero]
  · show _ ≫ ite _ _ _ = _
    rw [Mat_.id_apply_self]
    split_ifs
    · exact Category.comp_id _
    · exact comp_zero

/-- An entry before a projection. -/
theorem degreeProj_comp_apply {X Y : Strict V} (M : flatObj X ⟶ flatObj Y) (c : ℤ) (z : Place X)
    (w : Place Y) :
    (degreeProj X c ≫ M).hom z w = if (z.1 : ℤ) = c then M.hom z w else 0 := by
  refine (Mat_.comp_apply (degreeProj X c).hom M.hom z w).trans ?_
  refine (Finset.sum_eq_single z (fun u _ hu => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · show ite _ _ _ ≫ _ = 0
    rw [Mat_.id_apply_of_ne (flatObj X).mat z u (Ne.symm hu), ite_self, zero_comp]
  · show ite _ _ _ ≫ _ = _
    rw [Mat_.id_apply_self]
    split_ifs
    · exact Category.id_comp _
    · exact zero_comp

/-- It is natural in chain maps. -/
theorem flatMap_comp_degreeProj {X Y : Strict V} (f : X ⟶ Y) (c : ℤ) :
    flatMap f ≫ degreeProj Y c = degreeProj X c ≫ flatMap f := by
  refine InducedCategory.hom_ext (Mat_.hom_ext _ _ fun z w => ?_)
  rw [comp_degreeProj_apply, degreeProj_comp_apply, flatMap_apply]
  by_cases e : (z.1 : ℤ) = w.1
  · simp only [e]
  · simp only [dif_neg e, ite_self]

section Levels

variable {r : ℕ} {E : Type u'} [Category.{v'} E] [Preadditive E] {Φ : (Fin r → V) ⥤ E}
  (hΦ : AdditiveInEach Φ) (X : Fin r → Strict V)

/-- The projection to a total degree as a sum over the degrees of the entries. -/
theorem levelProj_comp_levelIncl (n : ℤ) (cs : Finset (Fin r → ℤ)) (hsum : ∀ c ∈ cs, ∑ j, c j = n)
    (hmem : ∀ s : ∀ j, Place (X j), ∑ j, ((s j).1 : ℤ) = n → (fun j => ((s j).1 : ℤ)) ∈ cs) :
    levelProj hΦ X n ≫ levelIncl hΦ X n =
      ∑ c ∈ cs, (gradedTuple hΦ).map
        ((fun j => degreeProj (X j) (c j)) : flatTuple.obj X ⟶ flatTuple.obj X) := by
  classical
  refine Mat_.hom_ext _ _ fun (s : ∀ j, Place (X j)) (t : ∀ j, Place (X j)) => ?_
  let entry : ((bigTotal hΦ).obj X ⟶ (bigTotal hΦ).obj X) →+
      (((bigTotal hΦ).obj X).X s ⟶ ((bigTotal hΦ).obj X).X t) :=
    AddMonoidHom.mk' (fun M => M s t) fun _ _ => rfl
  refine (Mat_.comp_apply (levelProj hΦ X n) (levelIncl hΦ X n) s t).trans ?_
  refine Eq.trans ?_ (show entry (∑ c ∈ cs, (gradedTuple hΦ).map
    ((fun j => degreeProj (X j) (c j)) : flatTuple.obj X ⟶ flatTuple.obj X)) = _ from rfl)
  rw [map_sum]
  have term : ∀ c : Fin r → ℤ, entry ((gradedTuple hΦ).map
      ((fun j => degreeProj (X j) (c j)) : flatTuple.obj X ⟶ flatTuple.obj X)) =
      if (∀ j, ((s j).1 : ℤ) = c j) then (𝟙 ((bigTotal hΦ).obj X) : _ ⟶ _) s t else 0 := by
    intro c
    by_cases hc : ∀ j, ((s j).1 : ℤ) = c j
    · rw [if_pos hc, ← (bigTotal hΦ).map_id]
      refine congrArg Φ.map (funext fun j => (if_pos (hc j)).trans ?_)
      exact (congrArg (fun M : flatObj (X j) ⟶ _ => M.hom (s j) (t j)) ((flat V).map_id (X j))).symm
    · rw [if_neg hc]
      obtain ⟨j, hj⟩ := not_forall.1 hc
      exact hΦ.map_eq_zero _ j (if_neg hj)
  simp only [term]
  by_cases hst : s = t
  · subst hst
    by_cases hs : ∑ j, ((s j).1 : ℤ) = n
    · rw [Finset.sum_eq_single_of_mem (fun j => ((s j).1 : ℤ)) (hmem s hs) fun c _ hc =>
        if_neg fun h => hc (funext h).symm, if_pos fun _ => rfl]
      let u₀ : (level Φ X n).ι := ⟨s, hs⟩
      refine (Finset.sum_eq_single u₀ (fun u _ hu => ?_)
        fun h => absurd (Finset.mem_univ _) h).trans ?_
      · exact (congrArg (· ≫ _) (Mat_.id_apply_of_ne ((bigTotal hΦ).obj X) s u.1
          fun e => hu (Subtype.ext e.symm))).trans zero_comp
      · exact (congrArg₂ (· ≫ ·) (Mat_.id_apply_self ((bigTotal hΦ).obj X) s)
          (Mat_.id_apply_self ((bigTotal hΦ).obj X) s)).trans
            ((Category.id_comp _).trans (Mat_.id_apply_self ((bigTotal hΦ).obj X) s).symm)
    · refine (Finset.sum_eq_zero fun u _ => ?_).trans (Finset.sum_eq_zero fun c hc => ?_).symm
      · exact (congrArg (· ≫ _) (Mat_.id_apply_of_ne ((bigTotal hΦ).obj X) s u.1
          fun e : s = u.1 => hs (e ▸ u.2))).trans zero_comp
      · exact if_neg fun h => hs ((Finset.sum_congr rfl fun j _ => h j).trans (hsum c hc))
  · refine (Finset.sum_eq_zero fun u _ => ?_).trans (Finset.sum_eq_zero fun c _ => ?_).symm
    · by_cases hsu : s = u.1
      · exact (congrArg (_ ≫ ·) (Mat_.id_apply_of_ne ((bigTotal hΦ).obj X) u.1 t
          fun e => hst (hsu.trans e))).trans comp_zero
      · exact (congrArg (· ≫ _) (Mat_.id_apply_of_ne ((bigTotal hΦ).obj X) s u.1 hsu)).trans
          zero_comp
    · rw [Mat_.id_apply_of_ne ((bigTotal hΦ).obj X) s t hst, ite_self]

variable {hΦ X} in
/-- A homogeneous matrix sends only the part of the right degree to a part. -/
theorem IsHomogeneous.comp_levelProj {Y : Fin r → Strict V}
    {M : (bigTotal hΦ).obj X ⟶ (bigTotal hΦ).obj Y} {c n m : ℤ} (hM : IsHomogeneous M c)
    (h : n + c = m) :
    levelProj hΦ X n ≫ levelIncl hΦ X n ≫ M ≫ levelProj hΦ Y m = M ≫ levelProj hΦ Y m := by
  classical
  refine Mat_.hom_ext _ _ fun (s : ∀ j, Place (X j)) w => ?_
  refine (Mat_.comp_apply (levelProj hΦ X n) (levelIncl hΦ X n ≫ M ≫ levelProj hΦ Y m) s w).trans
    (Eq.trans ?_ (comp_levelProj_apply M s w).symm)
  by_cases hs : ∑ j, ((s j).1 : ℤ) = n
  · let u₀ : (level Φ X n).ι := ⟨s, hs⟩
    refine (Finset.sum_eq_single u₀ (fun u _ hu => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_
    · exact (congrArg (· ≫ _) (Mat_.id_apply_of_ne ((bigTotal hΦ).obj X) s u.1
        fun e => hu (Subtype.ext e.symm))).trans zero_comp
    · exact (congrArg₂ (· ≫ ·) (Mat_.id_apply_self ((bigTotal hΦ).obj X) s)
        (levelIncl_comp_levelProj_apply M u₀ w)).trans (Category.id_comp _)
  · refine (Finset.sum_eq_zero fun u _ => ?_).trans
      (hM s w.1 fun e => hs (by rw [w.2] at e; omega)).symm
    exact (congrArg (· ≫ _) (Mat_.id_apply_of_ne ((bigTotal hΦ).obj X) s u.1
      fun e : s = u.1 => hs (e ▸ u.2))).trans zero_comp

end Levels

/-- A place of a complex has a degree in which an isomorphic complex is not zero. -/
theorem not_isZero_of_iso {X Y : Strict V} (e : Y ≅ X) (z : Place Y) :
    ¬ IsZero ((cx X).X z.1) := fun h =>
  z.1.2 (h.of_iso ((HomologicalComplex.eval (Mat_ V) (ComplexShape.up ℤ) z.1).mapIso
    ((inducedFunctor _).mapIso e)))

section Zero

variable (V) in
/-- An object as a complex in degree zero. -/
def zeroComplex : Mat_ V ⥤ Strict V where
  obj M :=
    ⟨(HomotopyCategory.quotient _ _).obj
      ((HomologicalComplex.single (Mat_ V) (ComplexShape.up ℤ) 0).obj M),
      (Set.finite_singleton (0 : ℤ)).subset fun p hp =>
        not_not.1 fun h => hp (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M p h)⟩
  map f := InducedCategory.homMk
    ((HomologicalComplex.single (Mat_ V) (ComplexShape.up ℤ) 0).map f)
  map_id M := InducedCategory.hom_ext
    ((HomologicalComplex.single (Mat_ V) (ComplexShape.up ℤ) 0).map_id M)
  map_comp f g := InducedCategory.hom_ext
    ((HomologicalComplex.single (Mat_ V) (ComplexShape.up ℤ) 0).map_comp f g)

variable (M : Mat_ V)

/-- Its only degree is zero. -/
theorem degree_zeroComplex (z : Place ((zeroComplex V).obj M)) : (z.1 : ℤ) = 0 :=
  not_not.1 fun h =>
    z.1.2 (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M z.1 h)

/-- So is that of an isomorphic complex. -/
theorem degree_eq_zero_of_iso {Y : Strict V} (e : Y ≅ (zeroComplex V).obj M) (z : Place Y) :
    (z.1 : ℤ) = 0 :=
  not_not.1 fun h => not_isZero_of_iso e z
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M z.1 h)

/-- The sign is trivial in degree zero. -/
theorem degreeSign_zeroComplex :
    degreeSign ((zeroComplex V).obj M) = 𝟙 (flatObj ((zeroComplex V).obj M)) :=
  InducedCategory.hom_ext <| Mat_.hom_ext _ _ fun z w => by
    show (((z.1 : ℤ).negOnePow : ℤˣ) : ℤ) • _ = _
    rw [degree_zeroComplex M z, Int.negOnePow_zero, Units.val_one, one_zsmul]
    rfl

/-- The differential vanishes in degree zero. -/
theorem differential_zeroComplex : (differential ((zeroComplex V).obj M)).hom = 0 :=
  Mat_.hom_ext _ _ fun z w =>
    congrFun (congrFun (HomologicalComplex.single_obj_d (V := Mat_ V) (ComplexShape.up ℤ) 0 M
      z.1 w.1) z.2) w.2

/-- The projection to degree zero is the identity in degree zero. -/
theorem degreeProj_zeroComplex :
    degreeProj ((zeroComplex V).obj M) 0 = 𝟙 (flatObj ((zeroComplex V).obj M)) :=
  InducedCategory.hom_ext <| Mat_.hom_ext _ _ fun z _ => if_pos (degree_zeroComplex M z)

/-- The degree zero of the complex is the object. -/
def zeroTermIso : (cx ((zeroComplex V).obj M)).X 0 ≅ M :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M

/-- The comparison from the flattened complex. -/
def flatZeroHom : (flatObj ((zeroComplex V).obj M)).mat ⟶ M := fun z b =>
  (eqToHom (congrArg (cx ((zeroComplex V).obj M)).X (degree_zeroComplex M z)) ≫
    (zeroTermIso M).hom) z.2 b

/-- The comparison to the flattened complex. -/
def flatZeroInv : M ⟶ (flatObj ((zeroComplex V).obj M)).mat := fun b z =>
  ((zeroTermIso M).inv ≫
    eqToHom (congrArg (cx ((zeroComplex V).obj M)).X (degree_zeroComplex M z)).symm) b z.2

/-- An equality of degrees is an entry of the identity of the flattened complex. -/
theorem eqToHom_place_apply {Y : Strict V} (z w : Place Y) (h : (z.1 : ℤ) = w.1) :
    (eqToHom (congrArg (cx Y).X h)) z.2 w.2 = (𝟙 (flatObj Y).mat : (flatObj Y).mat ⟶ _) z w := by
  refine Eq.trans ?_ (congrArg (fun M : flatObj Y ⟶ _ => M.hom z w) ((flat V).map_id Y))
  exact (((flatMap_apply (𝟙 Y) z w).trans (dif_pos h)).trans
    (congrFun (congrFun (Category.id_comp _) z.2) w.2)).symm

/-- In degree zero a morphism is the one it comes from. -/
theorem zeroComplex_map_f {M N : Mat_ V} (f : M ⟶ N) {p : ℤ} (hp : p = 0) {q : ℤ} (hq : q = 0) :
    ((zeroComplex V).map f).hom.f p ≫
        eqToHom (congrArg (cx ((zeroComplex V).obj N)).X (hp.trans hq.symm)) =
      (eqToHom (congrArg (cx ((zeroComplex V).obj M)).X hp) ≫ (zeroTermIso M).hom) ≫ f ≫
        (zeroTermIso N).inv ≫ eqToHom (congrArg (cx ((zeroComplex V).obj N)).X hq).symm := by
  subst hp hq
  exact (Category.comp_id _).trans ((HomologicalComplex.single_map_f_self
      (V := Mat_ V) (c := ComplexShape.up ℤ) 0 f).trans
    (congrArg₂ (fun s t => s ≫ f ≫ t) (Category.id_comp _).symm (Category.comp_id _).symm))

variable (V) in
/-- **A complex in degree zero as a matrix is its object.** -/
def flatZeroIso : zeroComplex V ⋙ flat V ⋙ toMat ≅ 𝟭 (Mat_ V) :=
  NatIso.ofComponents
    (fun M =>
      { hom := flatZeroHom M
        inv := flatZeroInv M
        hom_inv_id := Mat_.hom_ext _ _ fun z w => by
          show ((eqToHom (congrArg (cx ((zeroComplex V).obj M)).X (degree_zeroComplex M z)) ≫
            (zeroTermIso M).hom) ≫ (zeroTermIso M).inv ≫
              eqToHom (congrArg (cx ((zeroComplex V).obj M)).X (degree_zeroComplex M w)).symm)
                z.2 w.2 = _
          refine Eq.trans ?_ (eqToHom_place_apply z w
            ((degree_zeroComplex M z).trans (degree_zeroComplex M w).symm))
          refine congrFun (congrFun ?_ z.2) w.2
          rw [Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans]
        inv_hom_id := Mat_.hom_ext _ _ fun a b =>
          (Finset.sum_congr rfl fun z _ => Eq.symm (dif_pos (degree_zeroComplex M z))).trans
            ((sum_place_comp (zeroTermIso M).inv (zeroTermIso M).hom a b).trans
              (congrFun (congrFun (zeroTermIso M).inv_hom_id a) b)) })
    fun {M N} f => by
      rw [← Iso.eq_comp_inv, Category.assoc]
      refine Mat_.hom_ext _ _ fun z w => ?_
      refine (flatMap_apply ((zeroComplex V).map f) z w).trans ((dif_pos
        ((degree_zeroComplex M z).trans (degree_zeroComplex N w).symm)).trans ?_)
      exact congrFun (congrFun
        (zeroComplex_map_f f (degree_zeroComplex M z) (degree_zeroComplex N w)) z.2) w.2

end Zero

end FoamCat.KirbyComplexes

end
