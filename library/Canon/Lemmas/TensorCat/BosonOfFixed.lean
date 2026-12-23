import Canon.Lemmas.Pivotal.BraidedMate
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.UnitPairing

/-!
# An invertible object of order two that fixes and centralises a simple object

In a braided monoidal category an object `X` with a right dual `X'` is closed to an
endomorphism of the unit object by the coevaluation, the braiding and the evaluation,
`𝟙 ⟶ X ⊗ X' ⟶ X' ⊗ X ⟶ 𝟙`.

* `Pivotal.coevaluation_comp_braiding_comp_evaluation_eq`,
  `Pivotal.coevaluation_comp_braiding_comp_evaluation_eq_of_iso`: the closure does not depend
  on the dual and is the same for isomorphic objects.
* `Pivotal.coevaluation_comp_braiding_comp_evaluation_tensor`: the closure of `X ⊗ Y`, when the
  double braiding of `X` and `Y` is trivial, is the closure of `Y` inside the closure of `X`.
* `TensorCat.coevaluation_comp_braiding_comp_evaluation_ne_zero`: in a braided fusion category
  the closure of a simple object is not zero.
* `TensorCat.braiding_self_eq_id_of_fixed`: let `Z` be a simple object with `Z ⊗ Z ≅ 𝟙` whose
  double braiding with itself is trivial, and `Y` a simple object with `Z ⊗ Y ≅ Y` whose double
  braiding with `Z` is trivial; then the braiding of `Z` with itself is the identity and the
  isomorphism `Z ⊗ Z ≅ 𝟙` is associative.

The braiding of `Z` with itself is a scalar `κ` with `κ² = 1`.  Associativity follows from the
hexagon identity and the naturality of the braiding.  It makes `Z` its own dual, with closure
`κ`; the closure of `Y ≅ Z ⊗ Y` is then `κ` times itself, and it is not zero, so `κ = 1`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The closure of an object `X` by the coevaluation, the braiding and the evaluation does not
depend on the right dual of `X`. -/
theorem coevaluation_comp_braiding_comp_evaluation_eq (X X' X'' : C) [ExactPairing X X']
    [ExactPairing X X''] :
    η_ X X' ≫ (β_ X X').hom ≫ ε_ X X' = η_ X X'' ≫ (β_ X X'').hom ≫ ε_ X X'' := by
  have h := coevaluation_comp_swapEvaluation_eq X X' X'' (𝟙 X)
  simpa [swapEvaluation] using h

/-- The closure of an object by the coevaluation, the braiding and the evaluation is the same
for isomorphic objects. -/
theorem coevaluation_comp_braiding_comp_evaluation_eq_of_iso {X Y : C} (e : X ≅ Y) (X' Y' : C)
    [ExactPairing X X'] [ExactPairing Y Y'] :
    η_ X X' ≫ (β_ X X').hom ≫ ε_ X X' = η_ Y Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y' := by
  let p : ExactPairing X Y' := exactPairingCongrLeft e
  rw [coevaluation_comp_braiding_comp_evaluation_eq X X' Y']
  change (η_ Y Y' ≫ e.inv ▷ Y') ≫ (β_ X Y').hom ≫ Y' ◁ e.hom ≫ ε_ Y Y' = _
  rw [Category.assoc, ← braiding_naturality_left_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The closure of a tensor product `X ⊗ Y` of two objects with trivial double braiding, for
the tensor pairing: the closure of `Y` inside the closure of `X`. -/
theorem coevaluation_comp_braiding_comp_evaluation_tensor (X X' Y Y' : C) [ExactPairing X X']
    [ExactPairing Y Y'] (h : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) :
    η_ (X ⊗ Y) (Y' ⊗ X') ≫ (β_ (X ⊗ Y) (Y' ⊗ X')).hom ≫ ε_ (X ⊗ Y) (Y' ⊗ X') =
      η_ X X' ⊗≫ X ◁ (η_ Y Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y') ▷ X' ⊗≫ (β_ X X').hom ≫ ε_ X X' := by
  have h1 := monodromy_comp_braiding_comp_tensor_evaluation X X' Y Y'
  rw [show monodromy X Y = 𝟙 (X ⊗ Y) from h, id_whiskerRight, Category.id_comp] at h1
  rw [h1, ExactPairing.tensor_coevaluation]
  dsimp only [swapEvaluationTensor, swapEvaluation]
  monoidal

end Pivotal

namespace TensorCat

open Module Limits

section

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

include k in
/-- In a braided fusion category the closure of a simple object by the coevaluation, the
braiding and the evaluation is not zero. -/
theorem coevaluation_comp_braiding_comp_evaluation_ne_zero (Y Y' : C) [Simple Y]
    [ExactPairing Y Y'] : η_ Y Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y' ≠ 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have := IsFusion.simple_unit k C
  have hY : (λ_ Y).hom ≫ (ρ_ Y).inv ≠ 0 := fun h0 => id_nonzero Y (by
    have h : 𝟙 Y = (λ_ Y).inv ≫ ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ (ρ_ Y).hom := by simp
    rw [h, h0, zero_comp, comp_zero])
  have hη : η_ Y Y' ≠ 0 := fun h0 => hY (by
    rw [← ExactPairing.evaluation_coevaluation Y Y', h0, MonoidalPreadditive.zero_whiskerRight,
      zero_comp])
  have hε : ε_ Y Y' ≠ 0 := fun h0 => hY (by
    rw [← ExactPairing.evaluation_coevaluation Y Y', h0, MonoidalPreadditive.whiskerLeft_zero,
      comp_zero, comp_zero])
  have hu : η_ Y Y' ≫ (β_ Y Y').hom ≠ 0 := fun h0 => hη (by
    rw [← cancel_mono (β_ Y Y').hom, h0, zero_comp])
  obtain ⟨r, hr⟩ :=
    IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k (Y' ⊗ Y)) hu
  have hfin : finrank k (Y' ⊗ Y ⟶ 𝟙_ C) = 1 := by
    rw [← finrank_hom_simple_comm k (Y' ⊗ Y) (𝟙_ C), finrank_hom_tensor_comm k Y' Y (𝟙_ C)]
    exact finrank_unit_hom_tensor_dual k Y Y'
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hfin hε r
  intro h0
  apply id_nonzero (𝟙_ C)
  rw [← hr, ← hc, Linear.comp_smul, Category.assoc, h0, smul_zero]

end

/-- **An invertible object of order two that fixes and centralises a simple object.** Let `Z`
be a simple object of a braided fusion category with `Z ⊗ Z ≅ 𝟙` whose double braiding with
itself is trivial, and `Y` a simple object with `Z ⊗ Y ≅ Y` whose double braiding with `Z` is
trivial.  Then the braiding of `Z` with itself is the identity, and the isomorphism
`Z ⊗ Z ≅ 𝟙` is associative. -/
theorem braiding_self_eq_id_of_fixed (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [IsFusion k C] (Z Y : C) [Simple Z] [Simple Y] (ι : Z ⊗ Z ≅ 𝟙_ C)
    (φ : Z ⊗ Y ≅ Y) (hZZ : (β_ Z Z).hom ≫ (β_ Z Z).hom = 𝟙 (Z ⊗ Z))
    (hZY : (β_ Z Y).hom ≫ (β_ Y Z).hom = 𝟙 (Z ⊗ Y)) :
    (β_ Z Z).hom = 𝟙 (Z ⊗ Z) ∧
      ι.hom ▷ Z ≫ (λ_ Z).hom = (α_ Z Z Z).hom ≫ Z ◁ ι.hom ≫ (ρ_ Z).hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsFusion.simple_unit k C
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  -- the endomorphisms of the unit object are the scalars
  have hs : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C) := fun f => by
    obtain ⟨c, hc⟩ := (IsTensor.unit_end (k := k) (C := C)).2 f
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩
  have hinj : ∀ a b : k, a • 𝟙 (𝟙_ C) = b • 𝟙 (𝟙_ C) → a = b := fun a b h =>
    smul_id_injective k (id_nonzero (𝟙_ C)) h
  -- the braiding of `Z` with itself is a scalar `κ` with `κ * κ = 1`
  obtain ⟨κ, hκ⟩ := hs (ι.inv ≫ (β_ Z Z).hom ≫ ι.hom)
  have hβ : (β_ Z Z).hom = κ • 𝟙 (Z ⊗ Z) := by
    have h : (β_ Z Z).hom = ι.hom ≫ (ι.inv ≫ (β_ Z Z).hom ≫ ι.hom) ≫ ι.inv := by simp
    rw [h, hκ]
    simp
  have hκ2 : κ * κ = 1 := by
    apply hinj
    have h : (κ * κ) • 𝟙 (Z ⊗ Z) = 𝟙 (Z ⊗ Z) := by
      have h' := hZZ
      rw [hβ] at h'
      simpa [smul_smul] using h'
    calc (κ * κ) • 𝟙 (𝟙_ C) = ι.inv ≫ ((κ * κ) • 𝟙 (Z ⊗ Z)) ≫ ι.hom := by simp
      _ = (1 : k) • 𝟙 (𝟙_ C) := by rw [h]; simp
  -- associativity
  have hassoc : ι.hom ▷ Z ≫ (λ_ Z).hom = (α_ Z Z Z).hom ≫ Z ◁ ι.hom ≫ (ρ_ Z).hom := by
    have h1 := braiding_naturality_left ι.hom Z
    have h2 : (β_ (Z ⊗ Z) Z).hom = (α_ Z Z Z).hom := by
      rw [braiding_tensor_left_hom, hβ]
      simp [smul_smul, hκ2]
    rw [h2, braiding_tensorUnit_left] at h1
    rw [← reassoc_of% h1]
    simp
  refine ⟨?_, hassoc⟩
  -- `Z` is its own dual
  let pZ : ExactPairing Z Z :=
    { coevaluation' := ι.inv
      evaluation' := ι.hom
      coevaluation_evaluation' := by
        have h : ι.hom ▷ Z = (α_ Z Z Z).hom ≫ Z ◁ ι.hom ≫ (ρ_ Z).hom ≫ (λ_ Z).inv := by
          rw [← reassoc_of% hassoc]; simp
        rw [h]
        simp [← MonoidalCategory.whiskerLeft_comp_assoc]
      evaluation_coevaluation' := by
        have h : (α_ Z Z Z).hom ≫ Z ◁ ι.hom = ι.hom ▷ Z ≫ (λ_ Z).hom ≫ (ρ_ Z).inv := by
          rw [reassoc_of% hassoc]; simp
        rw [h]
        simp [← comp_whiskerRight_assoc] }
  have hZ : η_ Z Z ≫ (β_ Z Z).hom ≫ ε_ Z Z = κ • 𝟙 (𝟙_ C) := by
    change ι.inv ≫ (β_ Z Z).hom ≫ ι.hom = _
    exact hκ
  -- the closure of `Y`
  obtain ⟨c, hc⟩ := hs (η_ Y (Yᘁ) ≫ (β_ Y (Yᘁ)).hom ≫ ε_ Y (Yᘁ))
  have hc0 : c ≠ 0 := fun h0 =>
    coevaluation_comp_braiding_comp_evaluation_ne_zero k Y (Yᘁ) (by rw [hc, h0, zero_smul])
  have h3 := Pivotal.coevaluation_comp_braiding_comp_evaluation_tensor Z Z Y (Yᘁ) hZY
  rw [Pivotal.coevaluation_comp_braiding_comp_evaluation_eq_of_iso φ ((Yᘁ : C) ⊗ Z) (Yᘁ), hc] at h3
  have h4 : η_ Z Z ⊗≫ Z ◁ (c • 𝟙 (𝟙_ C)) ▷ Z ⊗≫ (β_ Z Z).hom ≫ ε_ Z Z =
      c • (η_ Z Z ≫ (β_ Z Z).hom ≫ ε_ Z Z) := by
    have h : η_ Z Z ⊗≫ Z ◁ 𝟙 (𝟙_ C) ▷ Z ⊗≫ (β_ Z Z).hom ≫ ε_ Z Z =
        η_ Z Z ≫ (β_ Z Z).hom ≫ ε_ Z Z := by
      monoidal
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, ← h]
    simp only [monoidalComp, Linear.smul_comp, Linear.comp_smul]
  rw [h4, hZ, smul_smul] at h3
  have h5 : c = c * κ := hinj _ _ h3
  have hκ1 : κ = 1 := by
    have : c * (κ - 1) = 0 := by rw [mul_sub, mul_one, ← h5, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc0
    · exact sub_eq_zero.mp h
  rw [hβ, hκ1, one_smul]

end TensorCat
