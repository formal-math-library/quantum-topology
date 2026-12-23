import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees

/-!
# Objects on which functors raise degrees without end

Let homological functors detect zero objects, and let exact functors `V j`, closed under composition
up to isomorphism, be given.  If the values of all `V j` at an object have one bound from below on
each of the homological functors, and at the objects of some class, which the `V j` keep, one of
them has values in higher degrees than all others, then the object is zero.

## Main definitions and results

* `SatakeTheory.MainEquivalence.vanishBelow`: values without homology in low degrees.
* `SatakeTheory.MainEquivalence.boundedValues`: values with one bound from below.
* `SatakeTheory.MainEquivalence.isZero_of_raises`: the theorem.
-/

universe v v' u

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Pretriangulated Triangulated ZeroObject

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

/-- The objects at which no functor of a family has values with homology in degrees below `a`. -/
def vanishBelow {J : Type*} (V : J → C ⥤ C) (H : C ⥤ AddCommGrpCat.{v'}) (a : ℤ) :
    ObjectProperty C := fun F =>
  ∀ j m, m < a → IsZero (H.obj (((V j).obj F)⟦m⟧))

/-- The objects at which the values of the functors of a family have one bound from below on each of
some homological functors. -/
def boundedValues {J ι : Type*} (V : J → C ⥤ C) (H : ι → C ⥤ AddCommGrpCat.{v'}) :
    ObjectProperty C := fun F =>
  ∀ w, ∃ a, vanishBelow V (H w) a F

/-- **Objects on which degrees are raised are zero.** -/
theorem isZero_of_raises {ι : Type*} {H : ι → C ⥤ AddCommGrpCat.{v'}}
    (h : ∀ F : C, (∀ w (m : ℤ), IsZero ((H w).obj (F⟦m⟧))) → IsZero F) {J : Type*} {V : J → C ⥤ C}
    (hV : ∀ i j, ∃ l, Nonempty (V l ≅ V i ⋙ V j)) {j₁ : J} (h₁ : V j₁ ≅ 𝟭 C) {j₀ : J}
    (h₀ : ∀ j, ∃ i, ∀ F, Nonempty (Retract ((V j).obj F) ((V j₀).obj ((V i).obj F))))
    {K : ObjectProperty C} (hK : ∀ F, K F → ∀ w a, vanishBelow V (H w) a F → ∀ m ≤ a,
      IsZero ((H w).obj (((V j₀).obj F)⟦m⟧))) {F : C} (hF : ∀ j, K ((V j).obj F))
    (hF' : boundedValues V H F) : IsZero F := by
  have step w a (ha : vanishBelow V (H w) a F) : vanishBelow V (H w) (a + 1) F := fun j m hm => by
    obtain ⟨i, hi⟩ := h₀ j
    let r := ((hi F).some.map (shiftFunctor C m)).map (H w)
    have hr := hK _ (hF i) w a (fun l n hn => by
      obtain ⟨l', ⟨e⟩⟩ := hV i l
      exact (ha l' n hn).of_iso ((H w).mapIso ((shiftFunctor C n).mapIso (e.symm.app F)))) m
        (by lia)
    exact (IsZero.iff_id_eq_zero _).2 (by rw [← r.retract, hr.eq_zero_of_tgt r.i, zero_comp])
  refine h F fun w m => ?_
  obtain ⟨a, ha⟩ := hF' w
  have h (n : ℕ) : vanishBelow V (H w) (a + n) F := by
    induction n with
    | zero => simpa using ha
    | succ n ih => simpa [add_assoc] using step w _ ih
  exact (h (m + 1 - a).toNat j₁ m (by lia)).of_iso
    ((H w).mapIso ((shiftFunctor C m).mapIso (h₁.symm.app F)))

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- The objects with bounded values form a triangulated subcategory. -/
instance isTriangulated_boundedValues {J ι : Type*} (V : J → C ⥤ C) [∀ j, (V j).CommShift ℤ]
    [∀ j, (V j).IsTriangulated] (H : ι → C ⥤ AddCommGrpCat.{v'}) [∀ w, (H w).IsHomological] :
    (boundedValues V H).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun w => ⟨0, fun j m _ =>
    (V j ⋙ shiftFunctor C m ⋙ H w).map_isZero (isZero_zero C)⟩⟩
  isStableUnderShiftBy n := ⟨fun F hF w => by
    obtain ⟨a, ha⟩ := hF w
    exact ⟨a - n, fun j m hm => (ha j (n + m) (by lia)).of_iso ((H w).mapIso
      ((shiftFunctor C m).mapIso (((V j).commShiftIso n).app F) ≪≫
        ((shiftFunctorAdd C n m).app _).symm))⟩⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun w => by
    obtain ⟨a, ha⟩ := h₁ w
    obtain ⟨b, hb⟩ := h₃ w
    refine ⟨min a b, fun j m hm => ?_⟩
    have e := (isHomological_shift (H w) m).exact _ ((V j).map_distinguished T hT)
    exact e.isZero_X₂ ((ha j m (by lia)).eq_of_src _ _) ((hb j m (by lia)).eq_of_tgt _ _)

end SatakeTheory.MainEquivalence
