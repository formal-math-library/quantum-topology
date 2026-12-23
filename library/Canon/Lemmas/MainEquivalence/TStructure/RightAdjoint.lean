import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Right adjoints and degrees

The right adjoint of a functor that raises degrees by at most `n` lowers them by at most `n`.  If an
exact functor `c` has a right adjoint `r` and a fully faithful left adjoint, then it is bijective on
maps to an object `F` as soon as it detects zero objects among those built from `F` and `r (c F)`.

## Main results

* `CategoryTheory.Triangulated.TStructure.ge_rightAdjoint`: degrees of the right adjoint.
* `CategoryTheory.Adjunction.bijective_map_of_isZero`: maps to `F`.
-/

open CategoryTheory Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

namespace CategoryTheory.Triangulated.TStructure

variable (t : TStructure C) (T : TStructure D)

/-- Let `L` raise the degrees of objects of degrees at most zero by at most `n`, and let `V` keep
the objects with image of degrees at most zero.  Then `L (V X)` has degrees at most `m + n` if `X`
has degrees at most `m`. -/
theorem le_obj_obj {L : C ⥤ D} {V : C ⥤ C} [L.CommShift ℤ] [V.CommShift ℤ] {n : ℤ}
    (h : ∀ X, t.le 0 X → T.le n (L.obj X))
    (hV : ∀ X, T.le 0 (L.obj X) → T.le 0 (L.obj (V.obj X))) {m : ℤ} {X : C} (hX : t.le m X) :
    T.le (m + n) (L.obj (V.obj X)) := by
  have : t.IsLE X m := ⟨hX⟩
  have := t.isLE_shift X m m 0
  have : T.IsLE (L.obj (X⟦m⟧)) n := ⟨h _ this.le⟩
  have h₁ : T.IsLE ((L.obj (X⟦m⟧))⟦n⟧) 0 := T.isLE_shift _ n n 0
  have h₂ : T.le 0 (L.obj (X⟦m⟧⟦n⟧)) := (T.le 0).prop_of_iso ((L.commShiftIso n).symm.app _) h₁.le
  have e : L.obj (V.obj (X⟦m⟧⟦n⟧)) ≅ (L.obj (V.obj X))⟦m + n⟧ :=
    ((V ⋙ L).mapIso ((shiftFunctorAdd C m n).symm.app X)) ≪≫ ((V ⋙ L).commShiftIso (m + n)).app X
  have : T.IsLE ((L.obj (V.obj X))⟦m + n⟧) 0 := ⟨(T.le 0).prop_of_iso e (hV _ h₂)⟩
  exact (T.isLE_of_shift _ (m + n) (m + n) 0).le

/-- **The right adjoint of a functor that raises degrees by at most `n`** lowers them by at most
`n`. -/
theorem ge_rightAdjoint {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {n : ℤ}
    (h : ∀ m X, t.le m X → T.le (m + n) (L.obj X)) {Y : D} {m : ℤ} (hY : T.ge m Y) :
    t.ge (m - n) (R.obj Y) := by
  refine (t.ge_iff_isGE _ _).2
    ((t.isGE_iff_orthogonal (m - n - 1) (m - n) (by lia) _).2 fun Z f hZ => ?_)
  have : T.IsGE Y m := ⟨hY⟩
  have : T.IsLE (L.obj Z) (m - n - 1 + n) := ⟨h _ Z hZ.le⟩
  have hz (g : L.obj Z ⟶ Y) : g = 0 := T.zero g (m - n - 1 + n) m (by lia)
  exact (adj.homEquiv Z Y).symm.injective ((hz _).trans (hz _).symm)

end CategoryTheory.Triangulated.TStructure

/-- Let an exact functor `c` have a right adjoint `r` and a fully faithful left adjoint.  If no
object of a triangulated subcategory other than zero is killed by `c`, then `c` is bijective on maps
to each object `F` such that `F` and `r (c F)` lie in it. -/
theorem CategoryTheory.Adjunction.bijective_map_of_isZero {e r : D ⥤ C} {c : C ⥤ D} [c.CommShift ℤ]
    [c.IsTriangulated] (adj : e ⊣ c) (adj' : c ⊣ r) [IsIso adj.unit] (P : ObjectProperty C)
    [P.IsTriangulated] (hP : ∀ K, P K → IsZero (c.obj K) → IsZero K) {F : C} (hF : P F)
    (hF' : P (r.obj (c.obj F))) (G : C) : Function.Bijective (c.map : (G ⟶ F) → _) := by
  have : IsIso adj'.counit := (Adjunction.Triple.isIso_unit_iff_isIso_counit ⟨adj, adj'⟩).1 ‹_›
  obtain ⟨K, g, δ, hT⟩ := distinguished_cocone_triangle (adj'.unit.app F)
  have hK : IsZero (c.obj K) := (Triangle.isZero₃_iff_isIso₁ _ (c.map_distinguished _ hT)).2
    (isIso_of_comp_hom_eq_id (adj'.counit.app _) (adj'.left_triangle_components F))
  obtain ⟨K', hK', ⟨i⟩⟩ := P.ext_of_isTriangulatedClosed₃' _ hT hF hF'
  have : IsIso (adj'.unit.app F) := (Triangle.isZero₃_iff_isIso₁ _ hT).1
    ((hP K' hK' (hK.of_iso (c.mapIso i.symm))).of_iso i)
  have h : (c.map : (G ⟶ F) → _) = (adj'.homEquiv G (c.obj F)).symm ∘ (· ≫ adj'.unit.app F) :=
    funext fun g => ((adj'.homEquiv_naturality_left_symm g _).trans
      ((congrArg (c.map g ≫ ·) (adj'.homEquiv_symm_unit F)).trans (Category.comp_id _))).symm
  rw [h]
  exact (Equiv.bijective _).comp (asIso (adj'.unit.app F)).homToEquiv.bijective
