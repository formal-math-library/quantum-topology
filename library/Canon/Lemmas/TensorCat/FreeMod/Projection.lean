import Canon.Lemmas.TensorCat.CStar.FPTrace
import Canon.Lemmas.TensorCat.FreeMod.Dagger
import Canon.Lemmas.TensorCat.FreeMod.Fusion
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive

/-!
# Self-adjoint idempotents of free modules

An idempotent endomorphism `e` of an object of a dagger category need not be self-adjoint.  When
the endomorphisms of the object are finite dimensional and the dagger is positive on them, there
is a self-adjoint idempotent `p` with the same image, `e ≫ p = p` and `p ≫ e = e`
(`TensorCat.DaggerCategory.exists_dagger_eq_self_idempotent`): with `w = e - e†` the
endomorphism `z = 𝟙 + w ≫ w†` is invertible and commutes with `e` and `e†`, and
`p = e ≫ e† ≫ z⁻¹`.

For the free modules over a dagger Frobenius algebra `A` of a unitary fusion category this gives:
every retract of a free module is isomorphic to the retract of the same free module cut out by a
self-adjoint idempotent (`TensorCat.ProjMod.exists_iso_dagger_eq_self`).
-/

open CategoryTheory MonoidalCategory MonObj
open scoped ComplexOrder

universe v u

namespace TensorCat

open DaggerCategory

/-- In a dagger category, let `X` be an object with finite-dimensional endomorphisms on which
the dagger is positive: `a ≫ a† + b ≫ b† = 0` only for `a = 0`.  Then for every idempotent
endomorphism `e` of `X` there is a self-adjoint idempotent `p` with the same image:
`e ≫ p = p` and `p ≫ e = e`. -/
theorem DaggerCategory.exists_dagger_eq_self_idempotent {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear ℂ D] [DaggerCategory D] {X : D} [Module.Finite ℂ (X ⟶ X)]
    (hpos : ∀ a b : X ⟶ X, a ≫ dagger a + b ≫ dagger b = 0 → a = 0)
    {e : X ⟶ X} (he : e ≫ e = e) :
    ∃ p : X ⟶ X, p ≫ p = p ∧ dagger p = p ∧ e ≫ p = p ∧ p ≫ e = e := by
  have hde : dagger e ≫ dagger e = dagger e := by rw [← dagger_comp, he]
  -- the element `z = 𝟙 + w ≫ w†` for `w = e - e†`
  obtain ⟨z, hz, hez, hze, hzw⟩ : ∃ z : X ⟶ X, dagger z = z ∧ e ≫ z = e ≫ dagger e ≫ e ∧
      z ≫ e = e ≫ dagger e ≫ e ∧ ∀ y : X ⟶ X, y ≫ z ≫ dagger y =
        y ≫ dagger y + (y ≫ (e - dagger e)) ≫ dagger (y ≫ (e - dagger e)) := by
    refine ⟨𝟙 X + (e - dagger e) ≫ dagger (e - dagger e), ?_, ?_, ?_, fun y => ?_⟩
    · rw [map_add, dagger_id, dagger_comp, dagger_dagger]
    · simp only [map_sub, dagger_dagger, Preadditive.comp_add, Preadditive.comp_sub,
        Preadditive.sub_comp, Category.comp_id, he, reassoc_of% he, hde]
      abel
    · simp only [map_sub, dagger_dagger, Preadditive.add_comp, Preadditive.comp_sub,
        Preadditive.sub_comp, Category.id_comp, Category.assoc, he, hde]
      abel
    · simp only [dagger_comp, Preadditive.comp_add, Preadditive.add_comp, Category.id_comp,
        Category.assoc]
  -- multiplication by `z` on the right is injective
  have hinj : ∀ y : X ⟶ X, y ≫ z = 0 → y = 0 := fun y hy =>
    hpos y (y ≫ (e - dagger e)) (by rw [← hzw, reassoc_of% hy, Limits.zero_comp])
  have hsurj : Function.Surjective (Linear.rightComp ℂ X z) :=
    LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 hinj)
  -- the inverse of `z`
  obtain ⟨zi, hzi⟩ := hsurj (𝟙 X)
  replace hzi : zi ≫ z = 𝟙 X := hzi
  have hzi' : z ≫ zi = 𝟙 X := by
    refine sub_eq_zero.1 (hinj _ ?_)
    rw [Preadditive.sub_comp, Category.assoc, hzi, Category.comp_id, Category.id_comp, sub_self]
  have hcomm : zi ≫ e = e ≫ zi := by
    calc zi ≫ e = zi ≫ (e ≫ z) ≫ zi := by
          rw [Category.assoc, hzi', Category.comp_id]
      _ = (zi ≫ z) ≫ e ≫ zi := by rw [hez, ← hze, Category.assoc, Category.assoc]
      _ = e ≫ zi := by rw [hzi, Category.id_comp]
  have hzid : dagger zi = zi := by
    have h1 : z ≫ dagger zi = 𝟙 X := by
      have h := congrArg (dagger (C := D)) hzi
      rwa [dagger_comp, hz, dagger_id] at h
    calc dagger zi = (zi ≫ z) ≫ dagger zi := by rw [hzi, Category.id_comp]
      _ = zi := by rw [Category.assoc, h1, Category.comp_id]
  have hcomm' : dagger e ≫ zi = zi ≫ dagger e := by
    have h := congrArg (dagger (C := D)) hcomm
    rwa [dagger_comp, dagger_comp, hzid] at h
  -- the projection
  have hpe : (e ≫ dagger e ≫ zi) ≫ e = e := by
    calc (e ≫ dagger e ≫ zi) ≫ e = (e ≫ dagger e ≫ e) ≫ zi := by
          simp only [Category.assoc, hcomm]
      _ = e := by rw [← hez, Category.assoc, hzi', Category.comp_id]
  refine ⟨e ≫ dagger e ≫ zi, ?_, ?_, ?_, hpe⟩
  · rw [← Category.assoc (e ≫ dagger e ≫ zi), hpe]
  · rw [dagger_comp, dagger_comp, dagger_dagger, hzid, Category.assoc, reassoc_of% hcomm,
      ← hcomm']
  · rw [reassoc_of% he]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {A : C} [MonObj A] [IsDaggerFrobenius A]

/-- The dagger of the free modules over a dagger Frobenius algebra of a unitary fusion category is
positive: `a ≫ a† + b ≫ b† = 0` only for `a = 0`. -/
theorem FreeMod.eq_zero_of_comp_dagger_add_comp_dagger {V W U : FreeMod A} (a : V ⟶ W)
    (b : V ⟶ U) (h : a ≫ dagger a + b ≫ dagger b = 0) : a = 0 := by
  have := FurtherNotions.isCStarFusion C
  have h1 : FreeMod.undMap a ≫ dagger (FreeMod.undMap a) +
      FreeMod.undMap b ≫ dagger (FreeMod.undMap b) = 0 := by
    rw [← FreeMod.undMap_dagger, ← FreeMod.undMap_dagger, ← FreeMod.undMap_comp,
      ← FreeMod.undMap_comp, ← FreeMod.undMap_add, h, FreeMod.undMap_zero]
  have h2 : fpTrace (V.obj ⊗ A) (FreeMod.undMap a ≫ dagger (FreeMod.undMap a)) +
      fpTrace (V.obj ⊗ A) (FreeMod.undMap b ≫ dagger (FreeMod.undMap b)) = 0 := by
    rw [← map_add]
    exact (congrArg (fpTrace (V.obj ⊗ A)) h1).trans (map_zero _)
  have h3 := (add_eq_zero_iff_of_nonneg (fpTrace_comp_dagger_nonneg (FreeMod.undMap a))
    (fpTrace_comp_dagger_nonneg (FreeMod.undMap b))).1 h2
  apply FreeMod.undMap_injective
  rw [FreeMod.undMap_zero]
  exact (fpTrace_comp_dagger_eq_zero_iff _).1 h3.1

/-- Every idempotent endomorphism `e` of a free module over a dagger Frobenius algebra of a
unitary fusion category has a self-adjoint idempotent `p` with the same image: `e ≫ p = p` and
`p ≫ e = e`. -/
theorem FreeMod.exists_dagger_eq_self_idempotent {X : FreeMod A} {e : X ⟶ X} (he : e ≫ e = e) :
    ∃ p : X ⟶ X, p ≫ p = p ∧ dagger p = p ∧ e ≫ p = p ∧ p ≫ e = e := by
  have : Module.Finite ℂ (X.obj ⟶ X.obj ⊗ A) := IsLocallyFinite.finite_hom _ _
  have : Module.Finite ℂ (X ⟶ X) := Module.Finite.equiv (FreeMod.homLinearEquiv ℂ X X).symm
  exact DaggerCategory.exists_dagger_eq_self_idempotent
    (fun a b h => FreeMod.eq_zero_of_comp_dagger_add_comp_dagger a b h) he

/-- Every retract of a free module over a dagger Frobenius algebra of a unitary fusion category is
isomorphic to a retract of the same free module that is cut out by a self-adjoint idempotent. -/
theorem ProjMod.exists_iso_dagger_eq_self (P : ProjMod A) :
    ∃ Q : ProjMod A, Q.X = P.X ∧ dagger Q.p = Q.p ∧ Nonempty (P ≅ Q) := by
  obtain ⟨p, hpp, hp, hep, hpe⟩ := FreeMod.exists_dagger_eq_self_idempotent P.idem
  refine ⟨⟨P.X, p, hpp⟩, rfl, hp, ⟨⟨⟨p, ?_⟩, ⟨P.p, ?_⟩, ?_, ?_⟩⟩⟩
  · change P.p ≫ p ≫ p = p
    rw [hpp, hep]
  · change p ≫ P.p ≫ P.p = P.p
    rw [P.idem, hpe]
  · apply Idempotents.Karoubi.Hom.ext
    exact hpe
  · apply Idempotents.Karoubi.Hom.ext
    exact hep

end TensorCat
