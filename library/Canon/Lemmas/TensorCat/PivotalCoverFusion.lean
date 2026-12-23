/-
The pivotal cover of a fusion category is twice as large, and spherical.
-/
import Canon.Lemmas.TensorCat.PivotalCoverEquivalence
import Canon.TensorCat.GlobalDim
import Canon.Lemmas.SphericalCover.Fusion
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim

/-!
# The global dimension of the pivotal cover

The pivotal cover of a fusion category `C` is linearly and monoidally equivalent to the category
of the objects of `C` with a two-sided dual on which the two traces agree
(`TensorCat.PivotalCover.isTensorEquivalent_sphericalCover`). Hence, in characteristic different
from `2`, its global dimension is twice that of `C`. In that characteristic a simple object `V`
of `C` has exactly two isomorphisms `ψ : V ≅ Vᘁᘁ` with `ψᘁᘁ ∘ ψ = g_V`, which differ by a sign.
The canonical pivotal structure of the cover is spherical.

The tests in `Canon/TensorCat/PivotalCover/Sanity.lean` derive the same consequences on their
own: they are replayed on changed copies of the definitions file, so they cannot import this
file, which imports it.
-/

namespace TensorCat.PivotalCover

open CategoryTheory MonoidalCategory

universe w v u

section

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [IsFusion k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In characteristic different from `2` the pivotal cover of a fusion category `C` is
twice as large as `C`: its global dimension is twice the global dimension of `C`. -/
theorem globalDim_eq_two_mul (h2 : (2 : k) ≠ 0) :
    globalDim k (PivotalCover k C).1 = 2 * globalDim k C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hS : IsFusion k (SphericalCover C) := SphericalCover.isFusion k h2
  have hP : IsFusion k (PivotalCover k C).1 := isFusion k h2
  rw [← SphericalCover.globalDim_eq_two_mul k h2]
  exact (globalDim_eq_of_equivalence k (toSphericalCover k (canonicalFourthDual.family k C))).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In characteristic different from `2` a simple object `V` of a fusion category has exactly
two isomorphisms `ψ : V ≅ Vᘁᘁ` with `ψᘁᘁ ∘ ψ = g_V`, for `g` the canonical isomorphism with the
fourth dual, and the two differ by a sign. -/
theorem exists_iso_comp_eq_iff (h2 : (2 : k) ≠ 0) (V : C) [Simple V] :
    ∃ ψ ψ' : V ≅ ((Vᘁ : C)ᘁ : C), ψ'.hom = -ψ.hom ∧ ψ ≠ ψ' ∧
      ∀ φ : V ≅ ((Vᘁ : C)ᘁ : C),
        φ.hom ≫ (φ.homᘁ)ᘁ = (canonicalFourthDual k C V).hom ↔ φ = ψ ∨ φ = ψ' := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨ψ, hψ⟩ := exists_iso_comp_doubleMate_eq k (canonicalFourthDual.family k C).naturality
    (canonicalFourthDual.family k C).simple V
  replace hψ : ψ.hom ≫ (ψ.homᘁ)ᘁ = (canonicalFourthDual k C V).hom := hψ
  let ψ' : V ≅ ((Vᘁ : C)ᘁ : C) :=
    { hom := -ψ.hom
      inv := -ψ.inv
      hom_inv_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Iso.hom_inv_id]
      inv_hom_id := by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Iso.inv_hom_id] }
  have hψ' : ψ'.hom ≫ (ψ'.homᘁ)ᘁ = (canonicalFourthDual k C V).hom := by
    change (-ψ.hom) ≫ ((-ψ.hom)ᘁ)ᘁ = (canonicalFourthDual k C V).hom
    rw [← neg_one_smul k ψ.hom, rightAdjointMate_smul, rightAdjointMate_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, neg_one_mul, neg_neg, one_smul, hψ]
  refine ⟨ψ, ψ', rfl, fun h => ?_, fun φ => ⟨fun hφ => ?_, ?_⟩⟩
  · have h0 : ψ.hom = -ψ.hom := congrArg Iso.hom h
    have h1 : (2 : k) • ψ.hom = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h0]
      rw [add_neg_cancel]
    have h3 : ψ.hom = 0 := (smul_eq_zero.mp h1).resolve_left h2
    exact id_nonzero V (by rw [← ψ.hom_inv_id, h3, Limits.zero_comp])
  · rcases eq_or_eq_neg_of_comp_eq k ψ φ hψ hφ with h | h
    · exact Or.inl (Iso.ext h)
    · exact Or.inr (Iso.ext h)
  · rintro (rfl | rfl)
    · exact hψ
    · exact hψ'

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The canonical pivotal structure of the pivotal cover of a fusion category is spherical:
the left and the right trace of every endomorphism agree. -/
theorem isSpherical : IsSpherical (PivotalCover k C).1 :=
  ⟨fun {Y} f => Subtype.ext (by
    have h : quantumTraceB (f.1 ≫ Y.iso.hom) = quantumTraceB ((Y.iso.inv ≫ f.1)ᘁ) :=
      isBalancedIso_iso k Y f.1
    rw [quantumTrace_mate_eq_loop] at h
    refine Eq.trans ?_ (congrArg (fun a : Y.obj ⟶ ((Y.objᘁ : C)ᘁ : C) =>
      η_ Y.obj (Y.objᘁ : C) ≫ (f.1 ≫ a) ▷ (Y.objᘁ : C) ≫
        ε_ (Y.objᘁ : C) ((Y.objᘁ : C)ᘁ : C)) (Obj.pivotalIso_hom_val Y)).symm
    change η_ (Y.objᘁ : C) ((Y.objᘁ : C)ᘁ : C) ≫ (Y.objᘁ : C) ◁ (Y.iso.inv ≫ f.1) ≫
        ε_ Y.obj (Y.objᘁ : C) =
      η_ Y.obj (Y.objᘁ : C) ≫ (f.1 ≫ Y.iso.hom) ▷ (Y.objᘁ : C) ≫
        ε_ (Y.objᘁ : C) ((Y.objᘁ : C)ᘁ : C)
    exact h.symm)⟩

end

end TensorCat.PivotalCover
