import Canon.Lemmas.MainEquivalence.TStructure.ExactTruncation
import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees

/-!
# Steps between exact truncations in homological functors

Let the upper half of a t-structure be stable under all translations.  Then the truncations are
exact functors, so a homological functor of what a truncation splits off is homological.  For two
such t-structures, one finer than the other, the step between the truncations of an object agrees in
a homological functor that vanishes on the smaller upper half with what the coarser one splits off.

## Main results

* `SatakeTheory.MainEquivalence.isHomological_truncGE_comp`: the values are homological.
* `SatakeTheory.MainEquivalence.nonempty_step_iso`: the steps.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {A : Type*} [Category* A] [Abelian A]
  {τ : TStructure C} (hτ : ∀ n, τ.ge n = τ.ge 0)

include hτ

/-- Values of homological functors at what a stable truncation splits off are homological. -/
theorem isHomological_truncGE_comp (F : C ⥤ A) [F.IsHomological] :
    (τ.truncGE 1 ⋙ F).IsHomological := by
  have := isTriangulated_ge_zero hτ
  let P := τ.ge 0
  have h₁ (X : C) : τ.ge 0 ((τ.truncGE 1).obj X) :=
    hτ 1 ▸ (τ.isGE_truncGE_obj X 1 1 le_rfl).ge
  let G : C ⥤ P.FullSubcategory := P.lift (τ.truncGE 1) h₁
  have hP (B : P.FullSubcategory) : τ.IsGE B.obj 1 := ⟨hτ 1 ▸ B.property⟩
  let adj : G ⊣ P.ι := Adjunction.mkOfHomEquiv
    { homEquiv X B :=
        { toFun f := (τ.truncGEπ 1).app X ≫ f.hom
          invFun g := P.homMk (τ.descTruncGE (Y := B.obj) g 1)
          left_inv f := by
            ext
            exact τ.from_truncGE_obj_ext (Y := B.obj) (τ.π_descTruncGE (Y := B.obj) _ 1)
          right_inv g := τ.π_descTruncGE (Y := B.obj) g 1 }
      homEquiv_naturality_left_symm := fun {X' X B} f g => by
        ext
        refine τ.from_truncGE_obj_ext (Y := B.obj) ((τ.π_descTruncGE (Y := B.obj) _ 1).trans ?_)
        have hn := (τ.truncGEπ 1).naturality f
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine Eq.trans ?_ (congrArg (· ≫ _) hn)
        exact (congrArg (f ≫ ·) (τ.π_descTruncGE (Y := B.obj) g 1).symm).trans
          (Category.assoc _ _ _).symm
      homEquiv_naturality_right := fun f g => (Category.assoc _ _ _).symm }
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  exact inferInstanceAs ((G ⋙ P.ι) ⋙ F).IsHomological

/-- **The steps of a tower of truncations** in homological functors that see only finitely many. -/
theorem nonempty_step_iso [IsTriangulated C] {τ' : TStructure C} (hle : τ'.ge 0 ≤ τ.ge 0)
    (hτ' : ∀ n, τ'.ge n = τ'.ge 0) (F : C ⥤ A) [F.IsHomological]
    (hF : ∀ X, τ'.ge 0 X → IsZero (F.obj X)) {R Q : C} (hQ : τ.ge 0 Q)
    {s : (τ.truncLE 0).obj R ⟶ (τ'.truncLE 0).obj R} {g : (τ'.truncLE 0).obj R ⟶ Q}
    {δ : Q ⟶ ((τ.truncLE 0).obj R)⟦(1 : ℤ)⟧} (hT : Triangle.mk s g δ ∈ distTriang C) (j : ℤ) :
    Nonempty (F.obj (Q⟦j⟧) ≅ F.obj ((τ.truncGE 1).obj (R⟦j⟧))) := by
  have := isTriangulated_ge_zero hτ
  have h' : τ'.ge 0 ((τ'.truncGE 1).obj R) := hτ' 1 ▸ (τ'.isGE_truncGE_obj R 1 1 le_rfl).ge
  have hz (i : ℤ) : IsZero (F.obj (((τ'.truncGE 1).obj R)⟦i⟧)) :=
    have := isTriangulated_ge_zero hτ'
    hF _ ((τ'.ge 0).le_shift i _ h')
  obtain ⟨X, a, b, hX⟩ := distinguished_cocone_triangle (s ≫ (τ'.truncLEι 0).app R)
  let o := someOctahedron rfl hT (τ'.triangleLEGE_distinguished 0 1 rfl R) hX
  have h₀ : τ.ge 0 X := (τ.ge 0).ext_of_isTriangulatedClosed₂ _ o.mem hQ (hle _ h')
  have h₁ : τ.ge 1 (X⟦j⟧) := hτ 1 ▸ (τ.ge 0).le_shift j _ h₀
  have := isTriangulated_le_zero hτ
  have h₂ := (τ.le 0).le_shift j _ (τ.isLE_truncLE_obj R 0 0 le_rfl).le
  obtain ⟨e, -⟩ := τ.triangle_iso_exists (Triangle.shift_distinguished _ hX j)
    (τ.triangleLEGE_distinguished 0 1 rfl (R⟦j⟧)) (Iso.refl _) 0 1 ⟨h₂⟩ ⟨h₁⟩
    (τ.isLE_truncLE_obj _ 0 0 le_rfl) (τ.isGE_truncGE_obj _ 1 1 le_rfl)
  have : IsIso (F.map (o.m₁⟦j⟧' )) := isIso_map_mor₁ F o.mem (hz _) (hz _)
  exact ⟨asIso (F.map (o.m₁⟦j⟧' )) ≪≫ F.mapIso (Triangle.π₃.mapIso e)⟩

end SatakeTheory.MainEquivalence
