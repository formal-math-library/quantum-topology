import Canon.Lemmas.ModularExtension.Mext.Universe
import Canon.Lemmas.ModularExtension.Sixteen.ClassProduct
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.IsingMonodromy
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Lines
import Canon.Lemmas.TensorCat.VecG.SVecBridge

/-!
# An Ising category over super vector spaces

A minimal non-degenerate extension of super vector spaces with three simple objects, in a small
model: the objects of charge `1` are the images of super vector spaces, and there is exactly one
simple object of charge `-1`, on which the odd line acts.

## Main results

* `StatementNotions.exists_ising`: the category.
-/

open CategoryTheory MonoidalCategory HigherFusion TensorCat
open FurtherProofs.MultifusionClassification FurtherProofs.EmergentFermions

namespace StatementNotions

open Sixteen in
/-- There is a small braided fusion category under super vector spaces whose objects of charge `1`
are the super vector spaces, with one more simple object.  It has charge `-1`, and the two values of
the braiding of its square differ by the imaginary unit. -/
theorem exists_ising : ∃ (I : Type) (_ : Category.{0} I) (_ : Preadditive I) (_ : Linear ℂ I)
    (_ : MonoidalCategory I) (_ : BraidedCategory I) (_ : IsFusion ℂ I) (j : (SuperVec ℂ).1 ⥤ I)
    (_ : j.Braided) (_ : j.Additive) (_ : j.Linear ℂ) (_ : j.Full) (_ : j.Faithful),
    (∀ V, HasCharge j 1 V → j.essImage V) ∧ ∃ σ : I, Simple σ ∧
      HasCharge j (Multiplicative.ofAdd 1) σ ∧
      Nonempty (σ ⊗ j.obj (superLines.line 1) ≅ σ) ∧
      (∀ V, Simple V → (∃ a, Nonempty (V ≅ j.obj (superLines.line a))) ∨ Nonempty (V ≅ σ)) ∧
      ∃ r : ℂ, r ≠ 0 ∧ (∀ f : 𝟙_ I ⟶ σ ⊗ σ, f ≫ (β_ σ σ).hom = r • f) ∧
        ∀ f : j.obj (superLines.line 1) ⟶ σ ⊗ σ, f ≫ (β_ σ σ).hom = (Complex.I * r) • f := by
  let ξ : ℂ := Complex.exp (Real.pi * Complex.I / 8)
  have hξ : ξ ^ 4 = Complex.I := by
    refine (Complex.exp_nat_mul _ 4).symm.trans ((congrArg Complex.exp ?_).trans
      Complex.exp_pi_div_two_mul_I)
    push_cast
    ring
  have h8 : ξ ^ 8 = -1 := by
    linear_combination (ξ ^ 4 + Complex.I) * hξ + Complex.I_sq
  have h16 : ξ ^ 16 = 1 := by
    linear_combination (ξ ^ 8 - 1) * h8
  obtain ⟨I, _, _, _, _, _, _, _, _, j, _, hj, e⟩ :=
    (std ⟨ξ, h16⟩).isMinimalExtension.exists_unitaryModular_model.{0, _, _, 0}
  obtain ⟨R, ε, -, hg, -, hR, ⟨φ⟩⟩ : IsIsingType ξ j := by
    rcases hj.hasType ((isInvariant_std _).of_isEquivalentExtension e.symm) with
      ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (hξ.symm.trans h) (by simp [Complex.ext_iff])
    · exact absurd (hξ.symm.trans h) (by simp [Complex.ext_iff])
  let S : (SuperVec ℂ).1 ⥤ SVec.1 := VecG.toSVec _
  let _ : S.Braided := VecG.toSVecBraidedSVecCocycle
  have : S.IsEquivalence := VecG.toSVec_isEquivalence
  have hS' : IsTensorFunctor ℂ S := by
    have : S.Additive := VecG.toSVec_additive
    have : S.Linear ℂ := VecG.toSVec_linear
    exact IsTensorFunctor.of_isEquivalence S
  have hS : IsMinimalExtension (S ⋙ j) := hj.equivalence_comp S hS'
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := I)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := I)
  have := hS.additive
  have := hS.linear
  obtain ⟨i⟩ : Nonempty (S.obj (SuperVec.fermionLine ℂ) ≅ SVec.fermion) :=
    VecG.nonempty_toSVec_single_iso_fermion
  let t : R.X isingFermion ≅ (S ⋙ j).obj (SuperVec.fermionLine ℂ) := φ ≪≫ j.mapIso i.symm
  let u : R.X isingFermion ≅ (S ⋙ j).obj (superLines.line 1) := t
  let σ := R.X none
  refine ⟨I, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, S ⋙ j, inferInstance, hS.additive, hS.linear, hS.full, hS.faithful,
    fun V hV => ?_, σ, R.simple hg none, .of_fermionLine ?_,
    ⟨whiskerLeftIso σ u.symm ≪≫ channelIso R fun x => Iff.rfl⟩, fun V hV => ?_, ?_⟩
  · rw [← hS.centralizer_map_mugerCenter]
    rintro Z ⟨X, -, ⟨i⟩⟩
    have h : Centralize ((S ⋙ j).obj X) V := (hV X).trans (by
      rw [signHom_one, CategoryTheory.Functor.map_id, id_whiskerRight])
    exact h.symm.of_iso_right i
  · have h : (β_ (R.X isingFermion) σ).hom ≫ (β_ σ (R.X isingFermion)).hom = (-1 : ℂ) • 𝟙 _ :=
      R.braiding_comp_braiding_eq_smul fun u hu => by
        obtain rfl : u = none := hu
        rw [hR, isingR_fermion_sigma h8]
    rw [signHom_fermionLine, ← neg_one_smul ℂ, Functor.map_smul, CategoryTheory.Functor.map_id,
      MonoidalLinear.smul_whiskerRight, ← cancel_epi (t.hom ▷ σ),
      BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right,
      reassoc_of% h]
    simp
  · obtain ⟨_ | a, ⟨e⟩⟩ := R.exists_iso_of_simple hg V
    · exact .inr ⟨e.symm⟩
    obtain rfl | rfl := isingLabel_cases a
    · exact .inl ⟨0, ⟨e.symm ≪≫ ε.symm ≪≫ Functor.Monoidal.εIso (S ⋙ j)⟩⟩
    · exact .inl ⟨1, ⟨e.symm ≪≫ u⟩⟩
  · have hβ {u} (g : R.X u ⟶ σ ⊗ σ) : g ≫ (β_ σ σ).hom = isingR ξ none none u • g := by
      rw [R.eq_coeff_smul_v g, Linear.smul_comp, R.v_braiding, hR, smul_comm]
    refine ⟨isingR ξ none none (some 1), isingR_sigma_unit_ne_zero h8, fun f => ?_, fun f => ?_⟩
    · rw [← cancel_epi ε.inv, ← Category.assoc, hβ, Linear.comp_smul]
    · rw [← cancel_epi u.hom, ← Category.assoc, hβ, Linear.comp_smul, isingR_sigma_fermion hξ]

end StatementNotions
