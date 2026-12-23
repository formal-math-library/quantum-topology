import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Localisations that change maps by torsion

Let `P` be a triangulated subcategory, and let powers of a number `c` kill the maps from an object
`X` to the objects in `P`. The localisation at `P` changes the maps from `X` only by objects that
powers of `c` kill. A functor that is bijective on maps up to powers of `c` becomes fully faithful
after an extension of scalars, if `c` becomes invertible.

## Main results

* `WebsterWilliamson.exists_smul_eq_zero_of_map_eq_zero`, `WebsterWilliamson.exists_map_eq_smul`:
  the maps in a localisation.
* `WebsterWilliamson.ScalarExtension.full_and_faithful_mapKaroubi`: the extension of scalars.
-/

open CategoryTheory Limits Idempotents TensorProduct Pretriangulated ZeroObject

namespace WebsterWilliamson

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {P : ObjectProperty C} [P.IsTriangulated] (Q : C ⥤ D) [Q.IsLocalization P.trW]

section

variable {I : Type*} {X Y : C} {X' : I → C} {s : ∀ i, X' i ⟶ X}
  (h : ∀ ⦃N⦄ (f : X ⟶ N), P N → ∃ i, s i ≫ f = 0)

include P h

/-- Let the maps from `X` to the objects that a localisation kills vanish after the composition with
one of the maps `s i`. After the composition with one of these, a map from `X` in the localisation
comes from a map. -/
theorem exists_map_eq_map_comp (g : Q.obj X ⟶ Q.obj Y) :
    ∃ (i : I) (f : X' i ⟶ Y), Q.map f = Q.map (s i) ≫ g := by
  obtain ⟨φ, rfl⟩ := Localization.exists_leftFraction Q P.trW g
  obtain ⟨N, a, _, hT, hN⟩ := (P.trW_iff φ.s).1 φ.hs
  obtain ⟨i, hi⟩ := h (φ.f ≫ a) hN
  obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hT (s i ≫ φ.f) ((Category.assoc _ _ _).trans hi)
  have := Localization.inverts Q P.trW _ φ.hs
  refine ⟨i, f, (cancel_mono (Q.map φ.s)).1 ?_⟩
  rw [Category.assoc, MorphismProperty.LeftFraction.map_comp_map_s, ← Q.map_comp]
  exact (Q.map_comp _ _).symm.trans (congrArg Q.map hf.symm)

/-- The maps from `X` that vanish in the localisation vanish after the composition with one of the
maps `s i`. -/
theorem exists_comp_eq_zero_of_map_eq_zero [HasZeroMorphisms D] [Q.PreservesZeroMorphisms]
    {f : X ⟶ Y} (hf : Q.map f = 0) : ∃ i, s i ≫ f = 0 := by
  obtain ⟨Z, t, ht, hf⟩ := (MorphismProperty.map_eq_iff_postcomp Q P.trW f 0).1
    (hf.trans (Functor.map_zero _ _ _).symm)
  obtain ⟨N, a, _, hT, hN⟩ := (P.trW_iff' t).1 ht
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ hT f (hf.trans zero_comp)
  obtain ⟨i, hi⟩ := h g hN
  exact ⟨i, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) hi).trans zero_comp)⟩

end

/-- The objects that a localisation kills are those of the subcategory, if it is closed under direct
summands. -/
theorem isZero_obj_iff [P.IsStableUnderRetracts] [HasZeroMorphisms D] [Q.PreservesZeroMorphisms]
    {X : C} : IsZero (Q.obj X) ↔ P X := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨Z, t, ht, hf⟩ := (MorphismProperty.map_eq_iff_postcomp Q P.trW (𝟙 X) 0).1
      (h.eq_of_src _ _)
    obtain ⟨N, a, _, hT, hN⟩ := (P.trW_iff' t).1 ht
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 X) (hf.trans zero_comp)
    exact P.prop_of_retract ⟨g, a, hg.symm⟩ hN
  · have : IsIso (Q.map (0 : 0 ⟶ X)) := Localization.inverts Q P.trW _
      (ObjectProperty.trW.mk P (contractible_distinguished₁ X) h)
    exact (Q.map_isZero (isZero_zero C)).of_iso (asIso (Q.map (0 : 0 ⟶ X))).symm

variable [Preadditive D] [Q.Additive] {c : ℕ} {X Y : C}
  (h : ∀ ⦃N⦄ (f : X ⟶ N), P N → ∃ m : ℕ, c ^ m • f = 0)

include P h

/-- A power of `c` kills the maps from `X` that vanish in the localisation. -/
theorem exists_smul_eq_zero_of_map_eq_zero {f : X ⟶ Y} (hf : Q.map f = 0) :
    ∃ m : ℕ, c ^ m • f = 0 := by
  simpa using exists_comp_eq_zero_of_map_eq_zero Q (s := fun m : ℕ ↦ c ^ m • 𝟙 X)
    (fun N f hN ↦ by simpa using h f hN) hf

/-- The product of a map from `X` in the localisation with a power of `c` comes from a map. -/
theorem exists_map_eq_smul (g : Q.obj X ⟶ Q.obj Y) :
    ∃ (m : ℕ) (f : X ⟶ Y), Q.map f = c ^ m • g := by
  simpa [Q.map_nsmul] using exists_map_eq_map_comp Q (s := fun m : ℕ ↦ c ^ m • 𝟙 X)
    (fun N f hN ↦ by simpa using h f hN) g

end

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A] {c : ℕ}

/-- A map of modules that is bijective up to powers of `c` becomes bijective after a flat extension
of scalars, if `c` becomes invertible. -/
theorem bijective_lTensor {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (hc : IsUnit (c : A)) (t : M →ₗ[R] N) (h₁ : ∀ x, t x = 0 → ∃ m : ℕ, c ^ m • x = 0)
    (h₂ : ∀ y, ∃ (m : ℕ) (x : M), t x = c ^ m • y) : Function.Bijective (t.lTensor A) := by
  have h (m : ℕ) (a : A) : ∃ b, c ^ m • b = a := by
    obtain ⟨b, hb⟩ := (hc.pow m).exists_right_inv
    exact ⟨b * a, by rw [nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, hb, one_mul]⟩
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact A (LinearMap.exact_subtype_ker_map t) x).1 hx
    suffices y = 0 by rw [this, map_zero]
    clear hx
    induction y using TensorProduct.induction_on with
    | zero => rfl
    | tmul a y =>
      obtain ⟨m, hm⟩ := h₁ y y.2
      obtain ⟨b, rfl⟩ := h m a
      exact (TensorProduct.smul_tmul _ _ _).trans
        ((congrArg (b ⊗ₜ ·) (Subtype.ext hm)).trans (tmul_zero _ _))
    | add y z hy hz => rw [hy, hz, add_zero]
  · intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul a y =>
      obtain ⟨m, x, hx⟩ := h₂ y
      obtain ⟨b, rfl⟩ := h m a
      exact ⟨b ⊗ₜ x, (congrArg (b ⊗ₜ ·) hx).trans (TensorProduct.smul_tmul _ _ _).symm⟩
    | add y z hy hz =>
      obtain ⟨y, rfl⟩ := hy
      obtain ⟨z, rfl⟩ := hz
      exact ⟨y + z, map_add _ _ _⟩

instance {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [Linear R C]
    [Linear R D] (P : ObjectProperty D) (G : C ⥤ D) [G.Linear R] (h : ∀ X, P (G.obj X)) :
    (P.lift G h).Linear R where
  map_smul f r := ObjectProperty.hom_ext _ (G.map_smul r f)

/-- A functor that is bijective on maps up to powers of `c` becomes fully faithful after an
extension of scalars, if `c` becomes invertible. -/
theorem ScalarExtension.full_and_faithful_mapKaroubi {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] (T : C ⥤ D) [T.Additive] [T.Linear R]
    (hc : IsUnit (c : A)) (h₁ : ∀ {X Y : C} (f : X ⟶ Y), T.map f = 0 → ∃ m : ℕ, c ^ m • f = 0)
    (h₂ : ∀ {X Y : C} (g : T.obj X ⟶ T.obj Y), ∃ (m : ℕ) (f : X ⟶ Y), T.map f = c ^ m • g) :
    (mapKaroubi R A T).Full ∧ (mapKaroubi R A T).Faithful := by
  have h (X Y : ScalarExtension R A C) : Function.Bijective ((map R A T).map : (X ⟶ Y) → _) :=
    bijective_lTensor hc (T.mapLinearMap R) h₁ h₂
  have : (map R A T).Faithful := ⟨fun {X Y} _ _ e ↦ (h X Y).1 e⟩
  have : (map R A T).Full := ⟨fun {X Y} ↦ (h X Y).2⟩
  exact ⟨inferInstanceAs ((functorExtension₂ _ _).obj _).Full,
    inferInstanceAs ((functorExtension₂ _ _).obj _).Faithful⟩

end WebsterWilliamson
