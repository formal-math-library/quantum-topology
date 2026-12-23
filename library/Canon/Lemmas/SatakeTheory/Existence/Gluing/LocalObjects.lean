import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Objects determined by a localisation

Let `i` and `j` be triangulated functors that jointly detect zero objects, and let `j` have a fully
faithful right adjoint `R` with `i R = 0`.  Then the unit is invertible at the objects killed by
`i`.  A functor that `j` and `j'` carry to another one is bijective on morphisms, and reaches an
object, as soon as the other does where `j` and `j'` are bijective.

## Main results

* `SatakeTheory.isIso_unit_app_of_isZero`
* `SatakeTheory.bijective_map_of_functors`, `SatakeTheory.essImage_of_square`
-/

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory

section

variable {C A B : Type*} [Category* C] [Category* A] [Category* B] {i : C ⥤ A} {j : C ⥤ B}
  {L : A ⥤ C} {R : B ⥤ C} (adj : j ⊣ R)

include adj

/-- If one functor kills the values of a left adjoint of another, the other kills those of a right
adjoint of the one. -/
theorem isZero_obj_right [HasZeroMorphisms A] (adj' : L ⊣ i)
    (h : ∀ X, IsZero (j.obj (L.obj X))) (M : B) : IsZero (i.obj (R.obj M)) :=
  (IsZero.iff_id_eq_zero _).2 ((adj'.homEquiv _ _).symm.injective
    ((adj.homEquiv _ _).symm.injective ((h _).eq_of_src _ _)))

end

section

variable {C D B B' : Type*} [Category* C] [Category* D] [Category* B] [Category* B'] {G : C ⥤ D}
  {j : C ⥤ B} {j' : D ⥤ B'} {G' : B ⥤ B'}

/-- A functor is bijective on morphisms as soon as it is so after functors that are. -/
theorem bijective_map_of_functors (e : G ⋙ j' ≅ j ⋙ G') {F N : C}
    (h : Function.Bijective fun f : F ⟶ N => j.map f)
    (h' : Function.Bijective fun f : G.obj F ⟶ G.obj N => j'.map f)
    (hG : Function.Bijective fun f : j.obj F ⟶ j.obj N => G'.map f) :
    Function.Bijective fun f : F ⟶ N => G.map f := by
  refine (Function.Bijective.of_comp_iff' h' _).1 ?_
  have key : ((fun f : G.obj F ⟶ G.obj N => j'.map f) ∘ fun f : F ⟶ N => G.map f) =
      ((e.app F).symm.homCongr (e.app N).symm) ∘ (fun f : j.obj F ⟶ j.obj N => G'.map f) ∘
        fun f : F ⟶ N => j.map f := by
    funext f
    have := e.hom.naturality f
    simp only [Functor.comp_map] at this
    simp [Iso.homCongr, ← reassoc_of% this]
  exact key ▸ (Equiv.bijective _).comp (hG.comp h)

/-- Objects are isomorphic when their images are, under a functor that is bijective on the morphisms
between them. -/
theorem nonempty_iso_of_bijective_map {N N' : C}
    (h : ∀ M ∈ ({N, N'} : Set C), ∀ M' ∈ ({N, N'} : Set C),
      Function.Bijective fun f : M ⟶ M' => j.map f) (e : Nonempty (j.obj N ≅ j.obj N')) :
    Nonempty (N ≅ N') := by
  obtain ⟨e⟩ := e
  have hN : N ∈ ({N, N'} : Set C) := .inl rfl
  have hN' : N' ∈ ({N, N'} : Set C) := .inr rfl
  obtain ⟨f, hf⟩ := (h N hN N' hN').2 e.hom
  obtain ⟨g, hg⟩ := (h N' hN' N hN).2 e.inv
  replace hf : j.map f = e.hom := hf
  replace hg : j.map g = e.inv := hg
  exact ⟨⟨f, g, (h N hN N hN).1 (by simp [hf, hg]), (h N' hN' N' hN').1 (by simp [hf, hg])⟩⟩

/-- Objects whose images lift along the bottom of a square lift along the top, as soon as the lifts
extend. -/
theorem essImage_of_square (e : G ⋙ j' ≅ j ⋙ G') [G'.EssSurj] {E : D}
    (h : ∀ M' : B, ∃ M : C, Nonempty (j.obj M ≅ M') ∧
      ∀ A ∈ ({G.obj M, E} : Set D), ∀ A' ∈ ({G.obj M, E} : Set D),
        Function.Bijective fun f : A ⟶ A' => j'.map f) : G.essImage E := by
  obtain ⟨M, ⟨i⟩, hM⟩ := h (G'.objPreimage (j'.obj E))
  exact ⟨M, nonempty_iso_of_bijective_map hM
    ⟨e.app M ≪≫ G'.mapIso i ≪≫ G'.objObjPreimageIso (j'.obj E)⟩⟩

end

/-- A functor that commutes with shifts and kills an object kills its shifts. -/
theorem isZero_obj_shift {C A : Type*} [Category* C] [HasShift C ℤ] [Category* A] [HasShift A ℤ]
    [Preadditive A] [∀ n : ℤ, (shiftFunctor A n).Additive] (i : C ⥤ A) [i.CommShift ℤ] {N : C}
    (hN : IsZero (i.obj N)) (n : ℤ) : IsZero (i.obj (N⟦n⟧)) :=
  ((shiftFunctor A n).map_isZero hN).of_iso ((i.commShiftIso n).app N)

variable {C A B : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category* A] [HasZeroObject A] [HasShift A ℤ] [Preadditive A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [Category* B] [HasZeroObject B] [HasShift B ℤ] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {i : C ⥤ A} [i.CommShift ℤ] [i.IsTriangulated] {j : C ⥤ B} [j.CommShift ℤ] [j.IsTriangulated]
  {R : B ⥤ C} (adj : j ⊣ R)

/-- The unit is invertible at the objects killed by the other functor. -/
theorem isIso_unit_app_of_isZero [R.Full] [R.Faithful] (hR : ∀ M, IsZero (i.obj (R.obj M)))
    (hij : ∀ K : C, IsZero (i.obj K) → IsZero (j.obj K) → IsZero K) {N : C}
    (hN : IsZero (i.obj N)) : IsIso (adj.unit.app N) := by
  obtain ⟨K, g, d, hT⟩ := distinguished_cocone_triangle (adj.unit.app N)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hij _ ?_ ?_)
  · exact Triangle.isZero₃_of_isZero₁₂ _ (i.map_distinguished _ hT) hN (hR _)
  · exact (Triangle.isZero₃_iff_isIso₁ _ (j.map_distinguished _ hT)).2
      (inferInstanceAs (IsIso (j.map (adj.unit.app N))))

end SatakeTheory
