import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Adams resolutions of finite length

Let `H` be a homological functor on a pretriangulated category and suppose that every object
maps, with monomorphisms in cohomology, to an object whose cohomology is injective.  Then every
object whose cohomology has injective dimension at most `N` is built in `N` extensions from
objects with injective cohomology.  This turns statements on such objects, as full faithfulness
and essential surjectivity of an exact functor, into statements on relatively injective objects.

## Main results

* `CategoryTheory.Functor.prop_of_hasInjectiveDimensionLT`: induction along the resolution,
  for families of objects.
* `CategoryTheory.Functor.bijective_map_of_triangle`: the five lemma for bijectivity on maps.
* `CategoryTheory.Functor.nonempty_iso_of_homology_retraction`: realising injective cohomology.
-/

universe w v v' u u'

namespace CategoryTheory.Functor

open Category Limits Pretriangulated Preadditive

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

section Resolution

variable {A : Type u'} [Category.{v'} A] [Abelian A] (H : D ⥤ A) [H.IsHomological]
  [H.ShiftSequence ℤ]

/-- In a distinguished triangle whose first map is injective in every cohomology, the
cohomology sequence breaks into short exact sequences. -/
theorem shortExact_of_mono_homology (T : Triangle D) (hT : T ∈ distTriang D)
    (hmono : ∀ n : ℤ, Mono ((H.shift n).map T.mor₁)) (n : ℤ) :
    (ShortComplex.mk _ _ (H.homologySequence_comp T hT n)).ShortExact where
  exact := H.homologySequence_exact₂ T hT n
  mono_f := hmono n
  epi_g := (H.homologySequence_epi_shift_map_mor₂_iff T hT n (n + 1) rfl).2
    ((H.homologySequence_mono_shift_map_mor₁_iff T hT n (n + 1) rfl).1 (hmono (n + 1)))

/-- Induction along Adams resolutions of finite length, for families of objects: a property of
families that holds when all cohomology is injective and that passes to extensions holds when
all cohomology has injective dimension at most `N`. -/
theorem prop_of_hasInjectiveDimensionLT {J : Type w} (Q : (J → D) → Prop)
    (hext : ∀ T : J → Triangle D, (∀ j, T j ∈ distTriang D) →
      Q (fun j => (T j).obj₁) → Q (fun j => (T j).obj₃) → Q fun j => (T j).obj₂)
    (hres : ∀ X : D, ∃ (P : D) (f : X ⟶ P),
      (∀ n : ℤ, Injective ((H.shift n).obj P)) ∧ ∀ n : ℤ, Mono ((H.shift n).map f))
    (hinj : ∀ X : J → D, (∀ j (n : ℤ), Injective ((H.shift n).obj (X j))) → Q X)
    (N : ℕ) (X : J → D)
    (hX : ∀ j (n : ℤ), HasInjectiveDimensionLT ((H.shift n).obj (X j)) (N + 1)) : Q X := by
  induction N generalizing X with
  | zero => exact hinj X fun j n => injective_iff_hasInjectiveDimensionLT_one.2 (hX j n)
  | succ N ih =>
    choose P f hP hf using fun j => hres (X j)
    choose C g δ hC using fun j => distinguished_cocone_triangle (f j)
    let T : J → Triangle D := fun j => (Triangle.mk (f j) (g j) (δ j)).invRotate
    refine hext T (fun j => inv_rot_of_distTriang _ (hC j)) (ih _ fun j n => ?_) (hinj _ hP)
    have hS := H.shortExact_of_mono_homology (Triangle.mk (f j) (g j) (δ j)) (hC j) (hf j) (n - 1)
    have : HasInjectiveDimensionLT ((H.shift (n - 1)).obj (C j)) (N + 1) :=
      (hS.hasInjectiveDimensionLT_X₃_iff N (hP j _)).2 (hX j _)
    exact hasInjectiveDimensionLT_of_iso ((H.shiftIso (-1) n (n - 1) (by omega)).app (C j)).symm _

omit [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [Abelian A] [H.IsHomological] in
/-- If cohomology detects isomorphisms and a map to `P` followed by a map to `W` is bijective in
cohomology, the source is isomorphic to `W`. -/
theorem nonempty_iso_of_homology_retraction
    (hcons : ∀ {X Y : D} (f : X ⟶ Y), (∀ n : ℤ, IsIso ((H.shift n).map f)) → IsIso f)
    {X P W : D} (f : X ⟶ P) (r : P ⟶ W)
    (h : ∀ n : ℤ, IsIso ((H.shift n).map f ≫ (H.shift n).map r)) : Nonempty (X ≅ W) := by
  have := hcons (f ≫ r) fun n => by rw [Functor.map_comp]; exact h n
  exact ⟨asIso (f ≫ r)⟩

end Resolution

section FiveLemma

variable {L : Type u'} [Category.{v'} L] [HasZeroObject L] [HasShift L ℤ] [Preadditive L]
  [∀ n : ℤ, (shiftFunctor L n).Additive] [Pretriangulated L]
  (F : D ⥤ L) [F.CommShift ℤ] [F.IsTriangulated]

/-- If a triangulated functor is bijective on maps out of `X` into the first and third object
of a triangle and their shifts by `1` and `-1`, it is bijective on maps into the second. -/
theorem bijective_map_of_triangle (X : D) (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : Function.Bijective (F.map : (X ⟶ T.obj₁) → _))
    (h₃ : Function.Bijective (F.map : (X ⟶ T.obj₃) → _))
    (h₁' : Function.Injective (F.map : (X ⟶ T.obj₁⟦(1 : ℤ)⟧) → _))
    (h₃' : Function.Surjective (F.map : (X ⟶ T.obj₃⟦(-1 : ℤ)⟧) → _)) :
    Function.Bijective (F.map : (X ⟶ T.obj₂) → _) := by
  have hF := F.map_distinguished T hT
  constructor
  · refine (injective_iff_map_eq_zero (F.mapAddHom : (X ⟶ T.obj₂) →+ _)).2 fun f hf => ?_
    replace hf : F.map f = 0 := hf
    have h₀ : f ≫ T.mor₂ = 0 := h₃.1 (by simp [hf])
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ T hT f h₀
    have hrot := inv_rot_of_distTriang _ hT
    obtain ⟨d, hd⟩ := Triangle.coyoneda_exact₂ _ (F.map_distinguished _ hrot) (F.map g) (by
      change F.map g ≫ F.map T.mor₁ = 0
      rw [← F.map_comp, hf])
    obtain ⟨e, rfl⟩ := h₃' d
    have : g = e ≫ T.invRotate.mor₁ := h₁.1 (hd.trans (F.map_comp e T.invRotate.mor₁).symm)
    subst this
    exact (Category.assoc _ _ _).trans
      ((congrArg (e ≫ ·) (comp_distTriang_mor_zero₁₂ _ hrot)).trans comp_zero)
  · intro φ
    obtain ⟨ψ, hψ⟩ := h₃.2 (φ ≫ F.map T.mor₂)
    have h₀ : ψ ≫ T.mor₃ = 0 := h₁' (by
      rw [F.map_zero, F.map_comp, hψ, assoc, ← F.map_comp, comp_distTriang_mor_zero₂₃ _ hT,
        F.map_zero, comp_zero])
    obtain ⟨f, rfl⟩ := Triangle.coyoneda_exact₃ T hT ψ h₀
    obtain ⟨d, hd⟩ := Triangle.coyoneda_exact₂ _ hF (φ - F.map f) (by
      change (φ - F.map f) ≫ F.map T.mor₂ = 0
      rw [sub_comp, ← F.map_comp, ← hψ, sub_self])
    obtain ⟨e, rfl⟩ := h₁.2 d
    refine ⟨f + e ≫ T.mor₁, ?_⟩
    change φ - F.map f = F.map e ≫ F.map T.mor₁ at hd
    rw [F.map_add, F.map_comp, ← hd]
    abel

end FiveLemma

end CategoryTheory.Functor
