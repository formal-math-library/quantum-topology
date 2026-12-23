import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact
import Canon.Lemmas.MainEquivalence.SingularSupport.ClassEigenvalues
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ShiftedClasses
import Canon.Lemmas.MainEquivalence.SingularSupport.ShiftedPower

/-!
# The classes of an endomorphism of a sheaf at dg points

At a dg point over a semifree algebra an endomorphism of some degree of a quasi-coherent sheaf
gives a class of graded endomorphisms of a semifree module.  If the class is nilpotent, so is the
endomorphism at the point, and along maps of dg points the eigenvalues of the classes correspond.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsClassAtPoint`: the classes of an endomorphism at a dg point.
* `SatakeTheory.MainEquivalence.exists_isClassAtPoint`: there is one.
* `SatakeTheory.MainEquivalence.IsClassAtPoint.exists_map_shiftedPow_eq_zero`: nilpotent classes.
* `SatakeTheory.MainEquivalence.IsClassAtPoint.eigenvalueLocus_baseChange`: maps of dg points.
-/

universe u

open CategoryTheory Limits DirectSum Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.DGModule DerivedGeometry.DG

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

section Modules

variable {M P Q : SemifreeModule R.1.obj} {n : ℕ}

/-- The powers of the shifted map of a class are the shifted maps of its powers. -/
theorem exists_composeBefore_pow (c : homHomology M.toDGModule M.toDGModule (-n)) (m : ℕ) :
    ∃ d : homHomology M.toDGModule M.toDGModule (-((n * m : ℕ) : ℤ)),
      ((TotalHom.composeBefore c : Module.End (SingularityRing R.1) (TotalHom M M)) ^ m)
          (DirectSum.of _ 0 (homId M.toDGModule)) = DirectSum.of _ _ d ∧
        shiftedPow (shiftedClass n c) m = (shiftedClass (n * m) d).comp
          (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _)) (by push_cast; ring) := by
  induction m with
  | zero =>
    refine ⟨homId M.toDGModule, rfl, ?_⟩
    have h : shiftedClass (n * 0) (homId M.toDGModule) = ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _) :=
      (shiftedClass_zero _).trans (congrArg _ (stableClass_homId M))
    rw [h]
    exact ((ShiftedHom.mk₀_comp_mk₀ _ _ _ _ _).trans (congrArg _ (Category.comp_id _))).symm
  | succ m ih =>
    obtain ⟨d, hd, h⟩ := ih
    refine ⟨homComp (show -(n : ℤ) + -((n * m : ℕ) : ℤ) = -((n * (m + 1) : ℕ) : ℤ) by
      push_cast; ring) d c, ?_, ?_⟩
    · rw [pow_succ', Module.End.mul_apply, hd]
      exact TotalHom.composeBefore_of c _ d
    · rw [shiftedPow_succ', h, shiftedClass_homComp (by ring) d c _ (by push_cast; ring)]
      exact (ShiftedHom.comp_assoc _ _ _ _ _ (by push_cast; ring)).symm

/-- The shifted map of a nilpotent class is nilpotent. -/
theorem exists_shiftedPow_shiftedClass_eq_zero {c : homHomology M.toDGModule M.toDGModule (-n)}
    (hc : IsNilpotent (TotalHom.composeBefore c : Module.End (SingularityRing R.1)
      (TotalHom M M))) : ∃ m, shiftedPow (shiftedClass n c) m = 0 := by
  obtain ⟨m, hm⟩ := hc
  obtain ⟨d, hd, h⟩ := exists_composeBefore_pow c m
  refine ⟨m, ?_⟩
  rw [hm, LinearMap.zero_apply] at hd
  have hd' : d = 0 := DirectSum.of_injective (β := fun m => homHomology M.toDGModule M.toDGModule m)
    _ (hd.symm.trans (map_zero _).symm)
  rw [h, hd', shiftedClass_eq_zero_iff.2 rfl, ShiftedHom.zero_comp]

/-- Classes whose shifted maps correspond along an isomorphism have the same eigenvalues. -/
theorem eigenvalueLocus_eq_of_iso {c : homHomology P.toDGModule P.toDGModule (-n)}
    {c' : homHomology Q.toDGModule Q.toDGModule (-n)} (J : stableObject P ≅ stableObject Q)
    (h : shiftedClass n c ≫ J.hom⟦(n : ℤ)⟧' = J.hom ≫ shiftedClass n c') (a : k) :
    eigenvalueLocus c a = eigenvalueLocus c' a := by
  obtain ⟨f, hf⟩ := stableClass_bijective.2 J.hom
  obtain ⟨g, hg⟩ := stableClass_bijective.2 J.inv
  refine (eigenvalueLocus_eq_of_equiv f g (stableClass_bijective.1 ?_)
    (stableClass_bijective.1 ?_) ((shiftedClass_bijective n).1 ?_)).symm
  · rw [stableClass_homComp, hf, hg, stableClass_homId, J.inv_hom_id]
  · rw [stableClass_homComp, hf, hg, stableClass_homId, J.hom_inv_id]
  · have h₀ : shiftedClass 0 f = ShiftedHom.mk₀ (0 : ℤ) rfl J.hom :=
      (shiftedClass_zero f).trans (congrArg _ hf)
    refine (shiftedClass_homComp (zero_add n) c' f _ (add_zero _)).trans (Eq.trans ?_
      (shiftedClass_homComp (add_zero n) f c _ (zero_add _)).symm)
    rw [h₀]
    exact (ShiftedHom.mk₀_comp _ _ _ _).trans (h.symm.trans (ShiftedHom.comp_mk₀ _ _ _ _).symm)

end Modules

section BaseChange

variable {C D : Type*} [Category* C] [HasShift C ℤ] [Category* D] [HasShift D ℤ] {X Y Z : C} {m : ℤ}

/-- Maps that intertwine endomorphisms of some degree may be composed. -/
theorem shiftedHom_comp_map {φ : ShiftedHom X X m} {ψ : ShiftedHom Y Y m} {χ : ShiftedHom Z Z m}
    {i : X ⟶ Y} {j : Y ⟶ Z} (h : φ ≫ i⟦m⟧' = i ≫ ψ) (h' : ψ ≫ j⟦m⟧' = j ≫ χ) :
    φ ≫ (i ≫ j)⟦m⟧' = (i ≫ j) ≫ χ := by
  rw [Functor.map_comp, reassoc_of% h, h', Category.assoc]

/-- Functors that commute with shifts keep maps that intertwine endomorphisms of some degree. -/
theorem map_shiftedHom_comp_map {φ : ShiftedHom X X m} {ψ : ShiftedHom Y Y m} {i : X ⟶ Y}
    (h : φ ≫ i⟦m⟧' = i ≫ ψ) (F : C ⥤ D) [F.CommShift ℤ] :
    φ.map F ≫ (F.map i)⟦m⟧' = F.map i ≫ ψ.map F := by
  have := (F.commShiftIso m).hom.naturality i
  simp only [Functor.comp_map] at this
  rw [ShiftedHom.map, ShiftedHom.map, Category.assoc, ← this, ← F.map_comp_assoc, h,
    F.map_comp_assoc]

variable {n : ℕ} {φ : ShiftedHom X X (n : ℤ)} {M : SemifreeModule R.1.obj}
  {M' : SemifreeModule S.1.obj} {c : homHomology M.toDGModule M.toDGModule (-n)}
  {c' : homHomology M'.toDGModule M'.toDGModule (-n)}

/-- The classes of the values of an endomorphism under two functors to modules have the same
eigenvalues after base change, if the functors differ by base change. -/
theorem eigenvalueLocus_baseChange_eq (f : R.1 ⟶ S.1)
    {F : C ⥤ StableHomotopy (isStableCategory_moduleCategory R)} [F.CommShift ℤ]
    {F' : C ⥤ StableHomotopy (isStableCategory_moduleCategory S)} [F'.CommShift ℤ]
    (α : F' ≅ F ⋙ stableModuleBaseChange f) [NatTrans.CommShift α.hom ℤ]
    (i : stableObject M ≅ F.obj X) (i' : stableObject M' ≅ F'.obj X)
    (hc : shiftedClass n c ≫ i.hom⟦(n : ℤ)⟧' = i.hom ≫ φ.map F)
    (hc' : shiftedClass n c' ≫ i'.hom⟦(n : ℤ)⟧' = i'.hom ≫ φ.map F') (a : k) :
    eigenvalueLocus (SemifreeModule.baseChangeHomHomology f M M (-n) c) a =
      eigenvalueLocus c' a := by
  let B := stableModuleBaseChange f
  refine (eigenvalueLocus_eq_of_iso (i' ≪≫ α.app X ≪≫ B.mapIso i.symm ≪≫ stableBaseChange f M)
    ?_ a).symm
  refine shiftedHom_comp_map hc' (shiftedHom_comp_map (ψ := (φ.map F).map B) ?_
    (shiftedHom_comp_map (ψ := (shiftedClass n c).map B) (map_shiftedHom_comp_map ?_ _) ?_))
  · have h := ShiftedHom.map_naturality φ α.hom
    rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map] at h
    exact h
  · rw [Iso.symm_hom, Iso.eq_inv_comp, ← reassoc_of% hc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  · have h := map_shiftedClass f n c
    rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at h
    exact h

end BaseChange

section Points

variable {Y : Prestack k} {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- The value of sheaves at a dg point, on homotopy categories. -/
abbrev stableValue (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    StableHomotopy (isStableCategory_qcoh Y) ⥤
      StableHomotopy (isStableCategory_moduleCategory R) :=
  StableHomotopy.map _ _ (pointValue hy)

/-- The value at a dg point commutes with shifts. -/
@[implicit_reducible] def stableValueCommShift
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) : (stableValue hy).CommShift ℤ :=
  StableHomotopy.commShift (isStableCategory_qcoh Y) (isStableCategory_moduleCategory R)
    (preservesSmallColimits_pointValue hy)

attribute [local instance] stableValueCommShift

variable {X : StableHomotopy (isStableCategory_qcoh Y)} {n : ℕ} {φ : ShiftedHom X X (n : ℤ)}
  {hy : (dgPoints.algebra Y).app _ y = algebraVertex R}
  {hy' : (dgPoints.algebra Y).app _ y' = algebraVertex S} {M : SemifreeModule R.1.obj}
  {M' : SemifreeModule S.1.obj} {c : homHomology M.toDGModule M.toDGModule (-n)}
  {c' : homHomology M'.toDGModule M'.toDGModule (-n)}

variable (φ hy c) in
/-- The class `c` is that of the endomorphism `φ` at a dg point, along some isomorphism of the
module with the value there. -/
def IsClassAtPoint : Prop :=
  ∃ i : stableObject M ≅ (stableValue hy).obj X,
    shiftedClass n c ≫ i.hom⟦(n : ℤ)⟧' = i.hom ≫ φ.map (stableValue hy)

/-- An endomorphism of some degree has a class at each dg point, on the module there. -/
theorem exists_isClassAtPoint {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (φ : ShiftedHom (C := StableHomotopy (isStableCategory_qcoh Y)) (hoObj x) (hoObj x) (n : ℤ))
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    ∃ (M : SemifreeModule R.1.obj) (c : homHomology M.toDGModule M.toDGModule (-n)),
      (pointValue hy).app _ x = moduleObject R M ∧ IsClassAtPoint φ hy c := by
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((pointValue hy).app _ x)
  let i : stableObject M ≅ (stableValue hy).obj (hoObj x) := eqToIso (congrArg hoObj hM).symm
  obtain ⟨c, hc⟩ := (shiftedClass_bijective n).2
    (i.hom ≫ φ.map (stableValue hy) ≫ i.inv⟦(n : ℤ)⟧' )
  refine ⟨M, c, hM, i, ?_⟩
  rw [hc, Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- An endomorphism with a nilpotent class at a dg point is nilpotent there. -/
theorem IsClassAtPoint.exists_map_shiftedPow_eq_zero (h : IsClassAtPoint φ hy c)
    (hc : IsNilpotent (TotalHom.composeBefore c : Module.End (SingularityRing R.1)
      (TotalHom M M))) : ∃ m, (stableValue hy).map (shiftedPow φ m) = 0 := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨m, hm⟩ := exists_shiftedPow_shiftedClass_eq_zero hc
  refine ⟨m, (map_shiftedHom_eq_zero_iff (stableValue hy) (𝟭 _) (shiftedPow φ m)).1 ?_⟩
  have h := shiftedPow_comp_map hi m
  rw [hm, zero_comp] at h
  rw [map_shiftedPow]
  exact (cancel_epi i.hom).1 (h.symm.trans comp_zero.symm)

/-- **Along a map of dg points** the eigenvalues of the classes of an endomorphism correspond. -/
theorem IsClassAtPoint.eigenvalueLocus_baseChange (h : IsClassAtPoint φ hy c)
    (h' : IsClassAtPoint φ hy' c') (f : R.1 ⟶ S.1) (e : SSet.Edge y y')
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge f).edge) (a : k) :
    eigenvalueLocus (SemifreeModule.baseChangeHomHomology f M M (-n) c) a =
      eigenvalueLocus c' a := by
  have hF := preservesSmallColimits_pointValue hy
  have hB := preservesSmallColimits_moduleCategoryBaseChange f
  have hFB : SSet.PreservesSmallColimits.{u} (pointValue hy ≫ moduleCategoryBaseChange f) :=
    PresentableObj.preservesSmallColimits_comp hF hB
  obtain ⟨i, hi⟩ := h
  obtain ⟨i', hi'⟩ := h'
  obtain ⟨α, hα⟩ := StableHomotopy.exists_iso_commShift (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory S) (preservesSmallColimits_pointValue hy') hFB
    (areNaturallyEquivalent_pointValue f hy hy' e he)
  let := StableHomotopy.commShift (isStableCategory_qcoh Y) (isStableCategory_moduleCategory S) hFB
  have hc := StableHomotopy.commShift_comp (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory R) (hE := isStableCategory_moduleCategory S) hF hB hFB
  have : NatTrans.CommShift (α ≪≫ eqToIso (StableHomotopy.map_comp _ _)).hom ℤ :=
    NatTrans.CommShift.comp α.hom (eqToHom (StableHomotopy.map_comp _ _)) ℤ
  exact eigenvalueLocus_baseChange_eq f (α ≪≫ eqToIso (StableHomotopy.map_comp _ _)) i i' hi hi' a

end Points

end SatakeTheory.MainEquivalence

end
