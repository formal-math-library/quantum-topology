import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Complexes with cohomology in a subcategory

Let `P` be a class of objects of an abelian category, such that the middle object of an exact
sequence of five objects lies in `P`, if the other four objects do. Then the complexes with
cohomology in `P` form a triangulated category.

## Main definitions

* `WebsterWilliamson.IsClosedUnderExact P`: the condition on `P`.

## Main results

* `WebsterWilliamson.prop_homologyFunctor_obj`: the objects in `P` generate complexes with
  cohomology in `P`.
-/

open CategoryTheory Limits DerivedCategory

namespace WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A]

/-- The middle object of an exact sequence of five objects lies in `P`, if the other objects do. -/
class IsClosedUnderExact (P : ObjectProperty A) : Prop where
  prop_of_exact {X₁ X₂ X₃ X₄ X₅ : A} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃} {f₃ : X₃ ⟶ X₄} {f₄ : X₄ ⟶ X₅}
    {w₁ : f₁ ≫ f₂ = 0} {w₂ : f₂ ≫ f₃ = 0} {w₃ : f₃ ≫ f₄ = 0} :
    (ShortComplex.mk f₁ f₂ w₁).Exact → (ShortComplex.mk f₂ f₃ w₂).Exact →
      (ShortComplex.mk f₃ f₄ w₃).Exact → P X₁ → P X₂ → P X₄ → P X₅ → P X₃

variable (P : ObjectProperty A) [IsClosedUnderExact P]

instance {B : Type*} [Category* B] [Abelian B] (G : B ⥤ A) [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] : IsClosedUnderExact (P.inverseImage G) where
  prop_of_exact h₁ h₂ h₃ :=
    IsClosedUnderExact.prop_of_exact (P := P) (h₁.map G) (h₂.map G) (h₃.map G)

variable [P.ContainsZero]

section

variable {P} {T : ShortComplex A}

/-- The kernel of a map between objects in `P` lies in `P`. -/
theorem prop_of_mono (hT : T.Exact) (h : Mono T.f) (h₂ : P T.X₂) (h₃ : P T.X₃) : P T.X₁ := by
  obtain ⟨Z, hZ, hZ'⟩ := P.exists_prop_of_containsZero
  exact IsClosedUnderExact.prop_of_exact (f₁ := (0 : Z ⟶ Z)) (f₂ := (0 : Z ⟶ T.X₁))
    (w₁ := zero_comp) (w₂ := zero_comp) (ShortComplex.exact_of_isZero_X₂ _ hZ)
    ((ShortComplex.exact_iff_mono _ rfl).2 h) hT hZ' hZ' h₂ h₃

/-- The cokernel of a map between objects in `P` lies in `P`. -/
theorem prop_of_epi (hT : T.Exact) (h : Epi T.g) (h₁ : P T.X₁) (h₂ : P T.X₂) : P T.X₃ := by
  obtain ⟨Z, hZ, hZ'⟩ := P.exists_prop_of_containsZero
  exact IsClosedUnderExact.prop_of_exact (f₃ := (0 : T.X₃ ⟶ Z)) (f₄ := (0 : Z ⟶ Z))
    (w₂ := comp_zero) (w₃ := comp_zero) hT ((ShortComplex.exact_iff_epi _ rfl).2 h)
    (ShortComplex.exact_of_isZero_X₂ _ hZ) h₁ h₂ hZ' hZ'

/-- The image of a map between objects in `P` lies in `P`. -/
theorem prop_image {X Y : A} (f : X ⟶ Y) (hX : P X) (hY : P Y) : P (Abelian.image f) :=
  have h : P (cokernel f) := prop_of_epi (ShortComplex.exact_cokernel f) inferInstance hX hY
  prop_of_mono (ShortComplex.exact_kernel (cokernel.π f)) inferInstance hY h

end

instance : P.IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    have h : r.i ≫ (𝟙 Y - r.r ≫ r.i) = 0 := by simp
    have := r.splitMono.mono
    exact prop_of_mono (ShortComplex.exact_of_f_is_kernel (.mk _ _ h) (KernelFork.IsLimit.ofι _ _
      (fun g _ ↦ g ≫ r.r) (fun g hg ↦ (by simpa [sub_eq_zero] using hg : g = _).symm)
        fun g _ m hm ↦ by rw [← hm, Category.assoc, r.retract, Category.comp_id])) this hY hY

variable [HasDerivedCategory A]

/-- The complexes with cohomology in `P`. -/
def cohomologyProperty (P : ObjectProperty A) : ObjectProperty (Plus A) := fun K ↦
  ∀ j, P ((Plus.homologyFunctor A j).obj K)

instance : (cohomologyProperty P).IsStableUnderRetracts where
  of_retract r h j := P.prop_of_retract (r.map (Plus.homologyFunctor A j)) (h j)

instance : (cohomologyProperty P).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, fun j ↦
    P.prop_of_isZero ((Plus.homologyFunctor A j).map_isZero (isZero_zero _))⟩
  isStableUnderShiftBy a := ⟨fun K h j ↦
    P.prop_of_iso (((Plus.homologyFunctor A 0).shiftIso a j (a + j) rfl).app K).symm (h (a + j))⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ j ↦
    have hT' := Plus.ι.map_distinguished T hT
    IsClosedUnderExact.prop_of_exact (HomologySequence.exact₁ _ hT' (j - 1) j)
      (HomologySequence.exact₂ _ hT' j) (HomologySequence.exact₃ _ hT' j (j + 1))
      (h₃ (j - 1)) (h₁ j) (h₃ j) (h₁ (j + 1))

variable {P}

/-- The objects in `P` generate complexes with cohomology in `P`. -/
theorem prop_homologyFunctor_obj {Q : ObjectProperty A} (h : Q ≤ P) {K : Plus A}
    (hK : (Q.map (Plus.singleFunctor A 0)).triangEnvelope K) (j : ℤ) :
    P ((Plus.homologyFunctor A j).obj K) := by
  suffices key : Q.map (Plus.singleFunctor A 0) ≤ cohomologyProperty P from
    (ObjectProperty.triangEnvelope_le_iff _).2 key _ hK j
  rintro K ⟨V, hV, ⟨e⟩⟩ j
  refine P.prop_of_iso ((Plus.homologyFunctor A j).mapIso e) ?_
  obtain rfl | hj := eq_or_ne j 0
  · exact P.prop_of_iso ((singleFunctorCompHomologyFunctorIso A 0).app V).symm (h _ hV)
  · refine P.prop_of_isZero ?_
    obtain hj | hj := hj.lt_or_gt
    · exact Plus.isZero_homology_of_isGE _ 0 j hj
    · exact Plus.isZero_homology_of_isLE _ 0 j hj

end WebsterWilliamson
