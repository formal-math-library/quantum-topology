import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.RestrictScalars
import Canon.Lemmas.TensorCat.WittGroup.SmallModels
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink

/-!
# The trivial non-degenerate braided fusion category

The finite-dimensional vector spaces over an algebraically closed field `k` are a non-degenerate
braided fusion category of Frobenius–Perron dimension `1`.  There is one whose morphisms lie in a
given universe as soon as `k` fits into that universe.

* `TensorCat.hasTrivialMugerCenter_of_FPdimCat_eq_one`: a braided fusion category of dimension `1`
  has trivial Müger centre.
* `TensorCat.isFusion_restrictScalars`: a fusion category over a field is one over every
  isomorphic field.
* `TensorCat.NondegenerateBraidedFusionCat.exists_isBraidedEquivalent_fgModuleCat`: the category of
  finite-dimensional vector spaces.
* `TensorCat.NondegenerateBraidedFusionCat.exists_FPdimCat_eq_one`: a category of dimension `1`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v u

namespace TensorCat

/-- A braided fusion category of Frobenius–Perron dimension `1` has trivial Müger centre: every
object is a sum of copies of the unit object. -/
theorem hasTrivialMugerCenter_of_FPdimCat_eq_one (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] (h : FPdimCat k C = 1) : HasTrivialMugerCenter C :=
  fun X _ => by
    classical
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := exists_bicone_simple k X
    let e : ∀ j, S j ≅ 𝟙_ C := fun j =>
      haveI := hS j
      (nonempty_iso_unit_of_FPdimCat_eq_one k h (S j)).some
    let b' : Bicone fun _ : Fin n => 𝟙_ C :=
      { pt := b.pt
        π := fun j => b.π j ≫ (e j).hom
        ι := fun j => (e j).inv ≫ b.ι j
        ι_π := fun j j' => by
          by_cases h : j = j'
          · subst h
            simp
          · rw [Category.assoc, ← Category.assoc (b.ι j), bicone_ι_π_ne b h]
            simp [h] }
    exact ⟨n, b', ⟨isBilimitOfTotal b' (by simpa [b'] using IsBilimit.total hb)⟩, ⟨φ⟩⟩

/-- A fusion category over a field `K` is a fusion category over a field `k` that maps
isomorphically to `K`. -/
theorem isFusion_restrictScalars (k : Type w) [Field k] (K : Type w') [Field K] [Algebra k K]
    (hkK : Function.Bijective (algebraMap k K)) (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear K C] [MonoidalCategory C] [h : IsFusion K C] :
    letI := Linear.restrictScalars k K C
    IsFusion k C := by
  let _ := Linear.restrictScalars k K C
  let e : k ≃+* K := .ofBijective _ hkK
  have he : ∀ {X Y : C} (r : K) (f : X ⟶ Y), e.symm r • f = r • f := fun r f =>
    congrArg (· • f) (e.apply_symm_apply r)
  exact {
    abelian := h.abelian
    finite_hom := fun X Y => by
      have := h.finite_hom X Y
      let f : (X ⟶ Y) →ₛₗ[e.symm.toRingHom] (X ⟶ Y) :=
        { toFun := id
          map_add' := fun _ _ => rfl
          map_smul' := fun r f => (he r f).symm }
      exact Module.Finite.of_surjective f Function.surjective_id
    hasFiniteLength := h.hasFiniteLength
    rigid := h.rigid
    monoidalPreadditiveB := h.monoidalPreadditiveB
    monoidalLinear :=
      have := h.monoidalPreadditiveB
      { whiskerLeft_smul := fun X _ _ r f => h.monoidalLinear.whiskerLeft_smul X (e r) f
        smul_whiskerRight := fun r _ _ f X => h.monoidalLinear.smul_whiskerRight (e r) f X }
    isSemisimpleObject := h.isSemisimpleObject
    enoughProjectives := h.enoughProjectives
    finite_simples := h.finite_simples
    unit_end := h.unit_end.comp hkK }

namespace NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory
  isFusion_obj

/-- The finite-dimensional vector spaces are braided equivalent to a member of
`NondegenerateBraidedFusionCat k`, which has Frobenius–Perron dimension `1`. -/
theorem exists_isBraidedEquivalent_fgModuleCat (k : Type v) [Field k] [IsAlgClosed k] :
    ∃ V : NondegenerateBraidedFusionCat.{v, v} k, IsBraidedEquivalent k V.Obj (FGModuleCat.{v} k) ∧
      FPdimCat k V.Obj = 1 := by
  have : IsFusion k (FGModuleCat.{v} k) := fgModuleCat_isFusion
  have h1 := FrobeniusPerron.FPdimCat_fgModuleCat k
  obtain ⟨V, hV⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k (FGModuleCat.{v} k)
    (hasTrivialMugerCenter_of_FPdimCat_eq_one k h1)
  exact ⟨V, hV.symm, (FPdimCat_eq_of_isTensorEquivalent k hV.symm.isTensorEquivalent).trans h1⟩

/-- When the field `k` fits into the universe of the morphisms, there is a non-degenerate braided
fusion category over `k` of Frobenius–Perron dimension `1`. -/
theorem exists_FPdimCat_eq_one (k : Type w) [Field k] [IsAlgClosed k] [Small.{v} k] :
    ∃ V : NondegenerateBraidedFusionCat.{w, v} k, FPdimCat k V.Obj = 1 := by
  let K := Shrink.{v} k
  let e : k ≃+* K := (Shrink.ringEquiv k).symm
  let _ : Algebra k K := e.toRingHom.toAlgebra
  have : IsAlgClosed K := ⟨fun p => by
    have h := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
    rwa [Polynomial.map_map, e.toRingHom_comp_symm_toRingHom, Polynomial.map_id] at h⟩
  obtain ⟨V, -, hV⟩ := exists_isBraidedEquivalent_fgModuleCat K
  let _ := Linear.restrictScalars k K V.Obj
  have := isFusion_restrictScalars k K e.bijective V.Obj
  exact ⟨⟨V.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    this, hasTrivialMugerCenter_obj V⟩, hV⟩

end NondegenerateBraidedFusionCat

end TensorCat
