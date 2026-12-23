import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LineModules

/-!
# Crystals of finite order near a prime

Tensoring with an invertible crystal changes modules near a prime by an endomorphism of the
operators that keeps functions, up to a shift. If a power of the crystal is trivial there is no
shift, and the same power of the endomorphism gives a module isomorphic to that of functions.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_moduleAlong_pow_iso`: powers.
* `SatakeTheory.CoarseFunctor.Joint.exists_restrictScalars_iso_of_pow_eq_one`: near a prime.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TensorProduct
open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.MainEquivalence SatakeTheory.Tori

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B]

/-- Restriction of scalars along no iterate. -/
theorem nonempty_restrictScalars_pow_zero {D : Type u} [Ring D] (σ : D →+* D)
    (M : ModuleCat.{u} D) : Nonempty (M ≅ (ModuleCat.restrictScalars (σ ^ 0)).obj M) :=
  ⟨(ModuleCat.restrictScalarsId'App (σ ^ 0) (pow_zero σ) M).symm⟩

/-- Restriction of scalars along the next iterate. -/
theorem nonempty_restrictScalars_pow_succ {D : Type u} [Ring D] (σ : D →+* D) (n : ℕ)
    {M N L L' : ModuleCat.{u} D} (e : M ≅ (ModuleCat.restrictScalars σ).obj N)
    (e' : N ≅ (ModuleCat.restrictScalars (σ ^ n)).obj L) (l : L ≅ L') :
    Nonempty (M ≅ (ModuleCat.restrictScalars (σ ^ (n + 1))).obj L') :=
  ⟨e ≪≫ (ModuleCat.restrictScalars σ).mapIso
    (e' ≪≫ (ModuleCat.restrictScalars (σ ^ n)).mapIso l) ≪≫
      (ModuleCat.restrictScalarsComp'App σ (σ ^ n) (σ ^ (n + 1)) (pow_succ σ n) L').symm⟩

omit [Algebra.Smooth k A] in
/-- Iterated tensor products change modules by iterates. -/
theorem nonempty_moduleAlong_pow_iso {f : A →ₐ[k] B}
    {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A)))} {i : ℤ}
    {σ : differentialOperators k B →+* differentialOperators k B}
    (e : ∀ Z : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (CommAlgCat.of k A)))),
      Nonempty ((moduleAlong f).obj ((hoTensor c).obj Z) ≅
        (ModuleCat.restrictScalars σ).obj ((moduleAlong f).obj (Z⟦i⟧)))) (n : ℕ)
    (Z : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (CommAlgCat.of k A))))) :
    Nonempty ((moduleAlong f).obj ((hoTensor (c ^ n)).obj Z) ≅
      (ModuleCat.restrictScalars (σ ^ n)).obj ((moduleAlong f).obj (Z⟦n * i⟧))) := by
  let M : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (CommAlgCat.of k A)))) ⥤
    ModuleCat.{u} (differentialOperators k B) := moduleAlong f
  induction n generalizing Z with
  | zero =>
    obtain ⟨l⟩ := nonempty_tensorClass_one_iso (Y := (deRhamSpec k).obj (op (CommAlgCat.of k A)))
    have hi : ((0 : ℕ) : ℤ) * i = 0 := by rw [Nat.cast_zero, zero_mul]
    obtain ⟨r⟩ := nonempty_restrictScalars_pow_zero σ (M.obj (Z⟦((0 : ℕ) : ℤ) * i⟧))
    rw [pow_zero]
    exact ⟨M.mapIso (l.app Z ≪≫ ((shiftFunctorZero' _ _ hi).app Z).symm) ≪≫ r⟩
  | succ n h =>
    obtain ⟨l⟩ := nonempty_tensorClass_mul_iso (c ^ n) c
    obtain ⟨t⟩ := e ((hoTensor (c ^ n)).obj Z)
    obtain ⟨s⟩ := nonempty_hoTensor_shift_iso (c ^ n) Z i
    obtain ⟨j⟩ := h (Z⟦i⟧)
    have hi : i + n * i = ((n + 1 : ℕ) : ℤ) * i := by rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    obtain ⟨r⟩ := nonempty_restrictScalars_pow_succ σ n t (M.mapIso s.symm ≪≫ j)
      (M.mapIso ((shiftFunctorAdd' _ i (n * i) _ hi).app Z).symm)
    rw [pow_succ c]
    exact ⟨M.mapIso (l.app Z).symm ≪≫ r⟩

/-- A square of functors and a factorisation through the identity. -/
theorem nonempty_iso_comp_of_factors_id {C E : Type*} [Category* C] [Category* E]
    {T T' S : C ⥤ C} {M : C ⥤ E} {R : E ⥤ E} (θ : T ≅ S ⋙ T') (s : S ≅ 𝟭 C) (e : T' ⋙ M ≅ M ⋙ R) :
    Nonempty (T ⋙ M ≅ M ⋙ R) :=
  ⟨Functor.isoWhiskerRight (θ ≪≫ Functor.isoWhiskerRight s T') M ≪≫ e⟩

omit [Algebra.Smooth k A] in
/-- The modules of the structure sheaf and its shifts along a map of algebras. -/
theorem nonempty_moduleAlong_unitObject_shift_iso (f : A →ₐ[k] B) (j : ℤ) :
    Nonempty ((moduleAlong f).obj ((unitObject ((deRhamSpec k).obj (op (.of k A))))⟦j⟧) ≅
        (affineModule k B).obj ((unitObject ((deRhamSpec k).obj (op (.of k B))))⟦j⟧)) := by
  let S (j : ℤ) : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k A)))) ⥤
    StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k A)))) := shiftFunctor _ j
  obtain ⟨l⟩ := nonempty_moduleAlong_unitObject_iso f 0 j
  rw [add_zero] at l
  exact ⟨(moduleAlong f).mapIso ((shiftFunctorZero _ ℤ).app ((S j).obj (unitObject _))).symm ≪≫ l⟩

/-- **Near each prime tensoring with an invertible crystal of finite order changes modules by an
endomorphism of the operators** that keeps functions, and there are coordinates. -/
theorem exists_restrictScalars_iso_of_pow_eq_one (p : Ideal A) [hp : p.IsPrime]
    {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A)))} {m : ℕ} (hm : m ≠ 0)
    (hc : c ^ m = 1) :
    ∃ b ∉ p, ∃ (_ : Algebra.Smooth k (Localization.Away b))
      (σ : differentialOperators k (Localization.Away b) →+*
        differentialOperators k (Localization.Away b)), (∀ r, σ (mulOperator r) = mulOperator r) ∧
      Nonempty (tensorClass c ⋙ moduleAlong (IsScalarTower.toAlgHom k A (Localization.Away b)) ≅
        moduleAlong (IsScalarTower.toAlgHom k A (Localization.Away b)) ⋙
          ModuleCat.restrictScalars σ) ∧
      Nonempty (ModuleCat.of (differentialOperators k (Localization.Away b)) (Localization.Away b) ≅
        (ModuleCat.restrictScalars (σ ^ m)).obj (ModuleCat.of
          (differentialOperators k (Localization.Away b)) (Localization.Away b))) ∧
      ∃ n, Nonempty (CoordinateSystem k (Localization.Away b) (Fin n)) := by
  obtain ⟨i, q, ⟨θ⟩, b, hb, _, n, c₀, hq⟩ :=
    exists_shift_hasUnitValue_away p (IsUnit.of_pow_eq_one hc hm)
  obtain ⟨σ, hσ, ⟨e⟩⟩ := exists_restrictScalars_iso_of_hasUnitValue _ c₀ hq
  let B := Localization.Away b
  let f : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let O := unitObject ((deRhamSpec k).obj (op (.of k A)))
  obtain ⟨l⟩ := nonempty_moduleAlong_pow_iso (c := c) (i := i) (fun Z =>
    nonempty_obj_iso_of_factors θ e Z) m O
  have : Nontrivial B := by
    obtain ⟨P, -⟩ := (PrimeSpectrum.localization_away_comap_range B b).symm.subset
      (show (⟨p, hp⟩ : PrimeSpectrum A) ∈ _ from hb)
    exact PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨P⟩
  let R : ModuleCat.{u} (differentialOperators k B) ⥤ ModuleCat.{u} (differentialOperators k B) :=
    ModuleCat.restrictScalars (σ ^ m)
  obtain ⟨x⟩ : Nonempty (ModuleCat.of (differentialOperators k B) B ≅ R.obj ((affineModule k B).obj
      ((unitObject ((deRhamSpec k).obj (op (.of k B))))⟦(m : ℤ) * i⟧))) := by
    obtain ⟨a⟩ := nonempty_affineModule_unitObject_iso c₀ (l := 0) rfl
    obtain ⟨b'⟩ := nonempty_moduleAlong_unitObject_shift_iso f 0
    obtain ⟨d⟩ := nonempty_moduleAlong_unitObject_shift_iso f (m * i)
    obtain ⟨t⟩ := nonempty_tensorClass_one_iso (Y := (deRhamSpec k).obj (op (CommAlgCat.of k A)))
    rw [hc] at l
    exact ⟨a.symm ≪≫ b'.symm ≪≫ (moduleAlong f).mapIso ((shiftFunctorZero _ ℤ).app O ≪≫
      (t.app O).symm) ≪≫ l ≪≫ R.mapIso d⟩
  obtain rfl : i = 0 := by
    by_contra hi
    have h := (Functor.map_isZero R (isZero_affineModule_unitObject c₀
      (mul_ne_zero (Nat.cast_ne_zero.2 hm) hi))).of_iso x
    exact not_subsingleton B (ModuleCat.subsingleton_of_isZero h)
  obtain ⟨a⟩ := nonempty_affineModule_unitObject_iso c₀ (l := (m : ℤ) * 0) (mul_zero _)
  refine ⟨b, hb, ‹_›, σ, hσ, ?_, ⟨x ≪≫ R.mapIso a⟩, n, ⟨c₀⟩⟩
  exact nonempty_iso_comp_of_factors_id θ (shiftFunctorZero _ ℤ) e

end SatakeTheory.CoarseFunctor.Joint

end
