import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Invertibility of a natural map by dimension shifting

Let `α : P ⟶ P'` be a natural map between triangulated functors of derived categories, and `S` a
class of objects whose shifts `P` and `P'` send to non-negative degrees, in which every object
embeds with quotient in `S` into one on all whose shifts `α` is invertible and `P`, `P'` have no
higher cohomology. Then `α` is invertible on the shifts of the objects of `S`. Nothing is asked of
`α` with respect to the shifts of the functors.

## Main results

* `LanglandsSatake.isIso_app_single_of_effaceable`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w w' v v' u u'

namespace SatakePackage.LanglandsSatake

section

variable {C : Type*} [Category* C] [Abelian C]

/-- A map of left exact sequences invertible in the middle and injective on the right is
invertible on the left. -/
theorem isIso_τ₁_of_isIso_τ₂_of_mono_τ₃ {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (h₁ : S₁.Exact)
    [Mono S₁.f] [Mono S₂.f] [IsIso φ.τ₂] [Mono φ.τ₃] : IsIso φ.τ₁ := by
  have hk : (S₂.f ≫ inv φ.τ₂) ≫ S₁.g = 0 := by
    rw [← cancel_mono φ.τ₃, Category.assoc, Category.assoc, ← φ.comm₂₃, IsIso.inv_hom_id_assoc,
      S₂.zero, zero_comp]
  obtain ⟨l, hl⟩ : ∃ l : S₂.X₁ ⟶ S₁.X₁, l ≫ S₁.f = S₂.f ≫ inv φ.τ₂ :=
    ⟨h₁.lift _ hk, h₁.lift_f _ hk⟩
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono S₁.f, Category.assoc, hl, Category.id_comp, φ.comm₁₂_assoc,
      IsIso.hom_inv_id, Category.comp_id]
  · rw [← cancel_mono S₂.f, Category.assoc, φ.comm₁₂, reassoc_of% hl, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]

/-- A map of right exact sequences invertible on the left and in the middle is invertible on the
right. -/
theorem isIso_τ₃_of_isIso_τ₁_τ₂ {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (h₂ : S₂.Exact)
    [Epi S₁.g] [Epi S₂.g] [IsIso φ.τ₁] [IsIso φ.τ₂] : IsIso φ.τ₃ := by
  have hk : S₂.f ≫ inv φ.τ₂ ≫ S₁.g = 0 := by
    rw [← cancel_epi φ.τ₁, φ.comm₁₂_assoc, IsIso.hom_inv_id_assoc, S₁.zero, comp_zero]
  obtain ⟨l, hl⟩ : ∃ l : S₂.X₃ ⟶ S₁.X₃, S₂.g ≫ l = inv φ.τ₂ ≫ S₁.g :=
    ⟨h₂.desc _ hk, h₂.g_desc _ hk⟩
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_epi S₁.g, ← φ.comm₂₃_assoc, hl, IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi S₂.g, reassoc_of% hl, ← φ.comm₂₃, IsIso.inv_hom_id_assoc, Category.comp_id]

end

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  {P P' : DerivedCategory A ⥤ DerivedCategory B} [P.CommShift ℤ] [P.IsTriangulated]
  [P'.CommShift ℤ] [P'.IsTriangulated] (α : P ⟶ P')

/-- The three terms of a distinguished triangle in one cohomological degree. -/
abbrev homologyComplex (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ]
    [F.IsTriangulated] (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (n : ℤ) :
    ShortComplex B :=
  ShortComplex.mk ((homologyFunctor B n).map (F.map T.mor₁))
    ((homologyFunctor B n).map (F.map T.mor₂)) (by
      rw [← Functor.map_comp, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT,
        F.map_zero, Functor.map_zero])

/-- The map of these complexes given by a natural map. -/
abbrev homologyComplexMap (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (n : ℤ) :
    homologyComplex P T hT n ⟶ homologyComplex P' T hT n :=
  ShortComplex.homMk ((homologyFunctor B n).map (α.app _)) ((homologyFunctor B n).map (α.app _))
    ((homologyFunctor B n).map (α.app _))
    (by simp only [← Functor.map_comp, α.naturality])
    (by simp only [← Functor.map_comp, α.naturality])

/-- The terms of a distinguished triangle in one degree form an exact sequence. -/
theorem exact_homologyComplex (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ]
    [F.IsTriangulated] (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (n : ℤ) :
    (homologyComplex F T hT n).Exact :=
  HomologySequence.exact₂ _ (F.map_distinguished T hT) n

omit [P.CommShift ℤ] [P.IsTriangulated] [P'.CommShift ℤ] [P'.IsTriangulated] in
/-- Invertibility in one degree passes to isomorphic objects. -/
theorem isIso_homology_app_of_iso {X Y : DerivedCategory A} (e : X ≅ Y) {n : ℤ}
    (h : IsIso ((homologyFunctor B n).map (α.app X))) :
    IsIso ((homologyFunctor B n).map (α.app Y)) := by
  have : α.app Y = P.map e.inv ≫ α.app X ≫ P'.map e.hom := by
    rw [← α.naturality, ← P.map_comp_assoc, e.inv_hom_id, P.map_id, Category.id_comp]
  rw [this, Functor.map_comp, Functor.map_comp]
  infer_instance

section Triangle

variable {T : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) {j : ℤ}
  {W : DerivedCategory A}

include hT

/-- The first map of a triangle is injective in a degree where the desuspension of the third object
has no cohomology. -/
theorem mono_homologyComplex_f (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ]
    [F.IsTriangulated] (e : T.obj₃⟦(-1 : ℤ)⟧ ≅ W)
    (hW : IsZero ((homologyFunctor B j).obj (F.obj W))) : Mono (homologyComplex F T hT j).f :=
  (exact_homologyComplex F T.invRotate (inv_rot_of_distTriang T hT) j).mono_g
    ((hW.of_iso ((homologyFunctor B j).mapIso (F.mapIso e))).eq_of_src _ _)

/-- The second map of a triangle is surjective in a degree where the suspension of the first object
has no cohomology. -/
theorem epi_homologyComplex_g (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ]
    [F.IsTriangulated] (e : T.obj₁⟦(1 : ℤ)⟧ ≅ W)
    (hW : IsZero ((homologyFunctor B j).obj (F.obj W))) : Epi (homologyComplex F T hT j).g :=
  (exact_homologyComplex F T.rotate (rot_of_distTriang T hT) j).epi_f
    ((hW.of_iso ((homologyFunctor B j).mapIso (F.mapIso e))).eq_of_tgt _ _)

/-- The map is injective on the first object if it is invertible on the second and the first map
stays injective. -/
theorem mono_homology_app_obj₁ (e : T.obj₃⟦(-1 : ℤ)⟧ ≅ W)
    (hW : IsZero ((homologyFunctor B j).obj (P.obj W))) (h₂ : IsIso (α.app T.obj₂)) :
    Mono ((homologyFunctor B j).map (α.app T.obj₁)) := by
  have := mono_homologyComplex_f hT P e hW
  have : IsIso (homologyComplexMap α T hT j).τ₂ := Functor.map_isIso _ _
  have := mono_comp (homologyComplex P T hT j).f (homologyComplexMap α T hT j).τ₂
  exact mono_of_mono_fac (homologyComplexMap α T hT j).comm₁₂

/-- The map is invertible on the first object if it is so on the second and injective on the
third, and the first maps stay injective. -/
theorem isIso_homology_app_obj₁ (e : T.obj₃⟦(-1 : ℤ)⟧ ≅ W)
    (hW : IsZero ((homologyFunctor B j).obj (P.obj W)))
    (hW' : IsZero ((homologyFunctor B j).obj (P'.obj W))) (h₂ : IsIso (α.app T.obj₂))
    (h₃ : Mono ((homologyFunctor B j).map (α.app T.obj₃))) :
    IsIso ((homologyFunctor B j).map (α.app T.obj₁)) := by
  have := mono_homologyComplex_f hT P e hW
  have := mono_homologyComplex_f hT P' e hW'
  have : IsIso (homologyComplexMap α T hT j).τ₂ := Functor.map_isIso _ _
  have : Mono (homologyComplexMap α T hT j).τ₃ := h₃
  exact isIso_τ₁_of_isIso_τ₂_of_mono_τ₃ (homologyComplexMap α T hT j)
    (exact_homologyComplex P T hT j)

/-- The map is invertible on the suspension of the first object if it is so on the others and the
suspension of the second has no cohomology. -/
theorem isIso_homology_app_obj₁_shift (e : T.obj₂⟦(1 : ℤ)⟧ ≅ W)
    (hW : IsZero ((homologyFunctor B j).obj (P.obj W)))
    (hW' : IsZero ((homologyFunctor B j).obj (P'.obj W))) (h₂ : IsIso (α.app T.obj₂))
    (h₃ : IsIso ((homologyFunctor B j).map (α.app T.obj₃))) :
    IsIso ((homologyFunctor B j).map (α.app (T.obj₁⟦(1 : ℤ)⟧))) := by
  have hT' := rot_of_distTriang T hT
  have := epi_homologyComplex_g hT' P e hW
  have := epi_homologyComplex_g hT' P' e hW'
  have : IsIso (α.app T.rotate.obj₁) := h₂
  have : IsIso (homologyComplexMap α T.rotate hT' j).τ₁ := Functor.map_isIso _ _
  have : IsIso (homologyComplexMap α T.rotate hT' j).τ₂ := h₃
  exact isIso_τ₃_of_isIso_τ₁_τ₂ (homologyComplexMap α T.rotate hT' j)
    (exact_homologyComplex P' T.rotate hT' j)

end Triangle

omit [HasDerivedCategory.{w'} B] in
/-- The distinguished triangle of a monomorphism, shifted. -/
theorem exists_distTriang_single {K J : A} (m : K ⟶ J) [Mono m] (i : ℤ) :
    ∃ (f : ((singleFunctor A 0).obj K)⟦i⟧ ⟶ ((singleFunctor A 0).obj J)⟦i⟧)
      (g : _ ⟶ ((singleFunctor A 0).obj (cokernel m))⟦i⟧)
      (h : _ ⟶ (((singleFunctor A 0).obj K)⟦i⟧)⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang _ :=
  have hE : (ShortComplex.mk m (cokernel.π m) (cokernel.condition m)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel m) }
  ⟨_, _, _, Triangle.shift_distinguished _ hE.singleTriangle_distinguished i⟩

variable (S : ObjectProperty A)
  (hneg : ∀ K, S K → ∀ i j : ℤ, i + j < 0 →
    IsZero ((homologyFunctor B j).obj (P.obj (((singleFunctor A 0).obj K)⟦i⟧))) ∧
      IsZero ((homologyFunctor B j).obj (P'.obj (((singleFunctor A 0).obj K)⟦i⟧))))
  (heff : ∀ K, S K → ∃ (J : A) (m : K ⟶ J), Mono m ∧ S (cokernel m) ∧
    ∀ i : ℤ, IsIso (α.app (((singleFunctor A 0).obj J)⟦i⟧)) ∧ ∀ j : ℤ, 0 < i + j →
      IsZero ((homologyFunctor B j).obj (P.obj (((singleFunctor A 0).obj J)⟦i⟧))) ∧
      IsZero ((homologyFunctor B j).obj (P'.obj (((singleFunctor A 0).obj J)⟦i⟧))))

include hneg heff

/-- On the class the map is injective in the lowest degree. -/
theorem mono_homology_app_single {K : A} (hK : S K) {i j : ℤ} (h : i + j = 0) :
    Mono ((homologyFunctor B j).map (α.app (((singleFunctor A 0).obj K)⟦i⟧))) := by
  obtain ⟨J, m, _, hQ, hJ⟩ := heff K hK
  obtain ⟨_, _, _, hT⟩ := exists_distTriang_single m i
  exact mono_homology_app_obj₁ α hT
    ((shiftFunctorAdd' _ i (-1) (i - 1) (by omega)).app ((singleFunctor A 0).obj (cokernel m))).symm
    (hneg _ hQ (i - 1) j (by omega)).1 (hJ i).1

/-- In each degree the map is invertible on the shifts of the objects of the class. -/
theorem isIso_homology_app_single {K : A} (hK : S K) (i j : ℤ) :
    IsIso ((homologyFunctor B j).map (α.app (((singleFunctor A 0).obj K)⟦i⟧))) := by
  rcases lt_or_ge (i + j) 0 with h | h
  · exact ⟨0, (hneg K hK i j h).1.eq_of_src _ _, (hneg K hK i j h).2.eq_of_src _ _⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
  clear h
  induction n generalizing K i j with
  | zero =>
    obtain ⟨J, m, _, hQ, hJ⟩ := heff K hK
    obtain ⟨_, _, _, hT⟩ := exists_distTriang_single m i
    exact isIso_homology_app_obj₁ α hT
      ((shiftFunctorAdd' _ i (-1) (i - 1) (by omega)).app
        ((singleFunctor A 0).obj (cokernel m))).symm
      (hneg _ hQ (i - 1) j (by omega)).1 (hneg _ hQ (i - 1) j (by omega)).2 (hJ i).1
      (mono_homology_app_single α S hneg heff hQ (by omega))
  | succ n ih =>
    obtain ⟨J, m, _, hQ, hJ⟩ := heff K hK
    obtain ⟨_, _, _, hT⟩ := exists_distTriang_single m (i - 1)
    exact isIso_homology_app_of_iso α
      ((shiftFunctorAdd' _ (i - 1) 1 i (by omega)).app ((singleFunctor A 0).obj K)).symm
      (isIso_homology_app_obj₁_shift α hT
        ((shiftFunctorAdd' _ (i - 1) 1 i (by omega)).app ((singleFunctor A 0).obj J)).symm
        ((hJ i).2 j (by omega)).1 ((hJ i).2 j (by omega)).2 (hJ (i - 1)).1
        (ih hQ (i - 1) j (by omega)))

/-- **Dimension shifting.** The map is invertible on the shifts of the objects of the class. -/
theorem isIso_app_single_of_effaceable {K : A} (hK : S K) (i : ℤ) :
    IsIso (α.app (((singleFunctor A 0).obj K)⟦i⟧)) :=
  (DerivedCategory.isIso_iff _ _).2 (isIso_homology_app_single α S hneg heff hK i)

end SatakePackage.LanglandsSatake

end
