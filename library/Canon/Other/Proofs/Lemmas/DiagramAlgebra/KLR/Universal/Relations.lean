import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Layers
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.StrataBaseChange
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Universal.BaseChange
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Universal.Rank
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Universal.Strata
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.UniversalParameters
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The relations of `_A f` in `K₀(R)` over any coefficients

Over a domain each layer of a stratified family of `R(ν)` is faithful or zero: the number of
layers that survive at a residue field is the rank of `K₀(R(ν))` there, which does not see the
field. If moreover finitely generated projective modules over the domain are stably free, the
faithful layers span `K₀(R(ν))`, and as their classes are independent over every field, a
specialisation to a field loses no class.

## Main statements

* `Canon.KLR.layerAnnihilator_eq_bot_or_eq_top`: the dichotomy.
* `Canon.KLR.K0.coeffMap_injective`: from such a domain to a field.
* `Canon.KLR.wordsToK0_eq_zero_of_specialisation`: relations of `_A f` pass to specialisations.
-/

noncomputable section

namespace Canon

universe u v w

/-- The parameters carried along a map of coefficients. -/
def KLRParameters.map {I : Type u} {D : CartanDatum I} {k : Type v} {k' : Type w} [CommRing k]
    [CommRing k'] (f : k →+* k') (P : KLRParameters D k) : KLRParameters D k' where
  Q i j := MvPolynomial.map f (P.Q i j)
  Q_self i := by rw [P.Q_self, map_zero]
  Q_swap i j := by rw [← MvPolynomial.map_rename, P.Q_swap]
  isWeightedHomogeneous i j h e he := P.isWeightedHomogeneous h fun h0 =>
    he (by rw [MvPolynomial.coeff_map, h0, map_zero])
  isUnit_coeff i j h := by
    rw [MvPolynomial.coeff_map]
    exact (P.isUnit_coeff h).map f

namespace KLR

open GradedProjective

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} {k' : Type w} [CommRing k] [CommRing k']
  {f : k →+* k'} {P : KLRParameters D k} {P' : KLRParameters D k'} {ν : I →₀ ℕ}

/-- `R'(ν)` is the base change of `R(ν)`. -/
lemma isGradedBaseChange_coeffMap (hf : ∀ i j, MvPolynomial.map f (P.Q i j) = P'.Q i j) :
    IsGradedBaseChange f (degreePiece P ν) (degreePiece P' ν) (coeffMap ν hf) where
  map_smul := coeffMap_smul hf
  map_mem := coeffMap_mem_degreePiece hf
  span_range := span_range_coeffMap hf
  exists_extension := exists_linearMap_coeffMap hf

section domain

variable [IsDomain k] {N : ℕ} {M : Fin N → Proj P ν}

omit [IsDomain k] in
/-- The layers that survive at a prime are as many as the rank of the component of weight `ν`. -/
lemma card_layerAnnihilator_le (hM : IsStratified M) (p : Ideal k) [p.IsPrime] :
    (Finset.univ.filter fun c => layerAnnihilator M c ≤ p).card =
      Module.finrank (LaurentPolynomial ℤ) (NegativeHalf.integralWeightSpace D ν) := by
  set f : k →+* FractionRing (k ⧸ p) :=
    (algebraMap (k ⧸ p) (FractionRing (k ⧸ p))).comp (Ideal.Quotient.mk p)
  have hker : RingHom.ker f = p := by
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _), Ideal.mk_ker]
  have h := isGradedBaseChange_coeffMap (P := P) (P' := P.map f) (ν := ν) (f := f) fun _ _ => rfl
  have hi := isInternal_degreePiece (P.map f) ν
  have hM' := hM.baseChange h (iSup_degreePiece P) hi.submodule_iSupIndep
  rw [← finrank_K0_eq (P.map f) ν, hM'.finrank_K0 hi.submodule_iSupIndep (iSup_degreePiece _)
    (degreePiece_fg _) (degreePiece_bddBelow _), Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg _ (Finset.filter_congr fun c _ => ?_)
  rw [layerAnnihilator_baseChange_eq_bot_iff h (isInternal_degreePiece P ν) hM, hker]

/-- Over a domain each layer of a stratified family is faithful or zero. -/
theorem layerAnnihilator_eq_bot_or_eq_top (hM : IsStratified M) (c : Fin N) :
    layerAnnihilator M c = ⊥ ∨ layerAnnihilator M c = ⊤ :=
  GradedProjective.layerAnnihilator_eq_bot_or_eq_top
    (fun p _ => card_layerAnnihilator_le hM p) c

end domain

end KLR

namespace KLR

open GradedProjective

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} {K : Type w} [CommRing k] [IsDomain k]
  [Field K] {f : k →+* K} {P : KLRParameters D k} {P' : KLRParameters D K}

/-- From a domain with stably free projective modules to any field, no class of `K₀(R)` is
lost. -/
theorem K0.coeffMap_injective (hf : ∀ i j, MvPolynomial.map f (P.Q i j) = P'.Q i j)
    (hk : ∀ (M : Type v) [AddCommGroup M] [Module k M] [Module.Finite k M]
      [Module.Projective k M], Module.IsStablyFree k M) :
    Function.Injective (K0.coeffMap hf) := by
  have key : ∀ ν, Function.Injective
      (GradedProjective.K0.changeRing (KLR.coeffMap ν hf) (coeffMap_mem_degreePiece hf)) := by
    intro ν
    obtain ⟨N, M, hM, -⟩ := exists_strata P ⊤ trivial (fun _ _ _ _ => trivial) ν
    have h := isGradedBaseChange_coeffMap (ν := ν) hf
    have hi := isInternal_degreePiece P ν
    have hi' := isInternal_degreePiece P' ν
    have hspan := hM.span_eq_top hi.submodule_iSupIndep (iSup_degreePiece P) hk
      (layerAnnihilator_eq_bot_or_eq_top hM)
    have hli := (hM.baseChange h (iSup_degreePiece P) hi'.submodule_iSupIndep).linearIndependent
      hi'.submodule_iSupIndep (iSup_degreePiece P') (degreePiece_fg P') (degreePiece_bddBelow P')
    let ι : {c // layerAnnihilator M c = ⊥} →
        {c // layerAnnihilator (fun c => changeRingObj _ h.map_mem (M c)) c = ⊥} := fun c =>
      ⟨c.1, (layerAnnihilator_baseChange_eq_bot_iff h hi hM).2 (c.2.le.trans bot_le)⟩
    have hli' := hli.comp ι fun a b e =>
      Subtype.ext (congrArg Subtype.val e :)
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨a, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1
      (hspan ▸ Submodule.mem_top : z ∈ _)
    have ha : a = 0 := linearIndependent_iff.1 hli' a (by
      rw [Finsupp.linearCombination_apply, ← hz, map_finsuppSum]
      simp [ι])
    simp [ha]
  intro x y hxy
  refine DirectSum.ext_component (LaurentPolynomial ℤ) fun ν => key ν ?_
  have e : ∀ z, DirectSum.component (LaurentPolynomial ℤ) _ _ ν (K0.coeffMap hf z) =
      GradedProjective.K0.changeRing (KLR.coeffMap ν hf) (coeffMap_mem_degreePiece hf)
        (DirectSum.component (LaurentPolynomial ℤ) _ _ ν z) := fun z => by
    refine LinearMap.congr_fun (f := (DirectSum.component (LaurentPolynomial ℤ) _ _ ν).comp
      (K0.coeffMap hf)) (g := (GradedProjective.K0.changeRing (KLR.coeffMap ν hf)
      (coeffMap_mem_degreePiece hf)).comp (DirectSum.component (LaurentPolynomial ℤ) _ _ ν))
      (DirectSum.linearMap_ext _ fun μ => LinearMap.ext fun w => ?_) z
    simp only [LinearMap.comp_apply, K0.coeffMap, DirectSum.toModule_lof]
    rw [DirectSum.component.of, DirectSum.component.of]
    split_ifs with h
    · subst h; rfl
    · rw [map_zero]
  rw [← e, ← e, hxy]

end KLR

namespace KLR

variable {I : Type u} {D : CartanDatum I} {Λ : Type v} {k : Type w} [CommRing Λ] [IsDomain Λ]
  [CommRing k] {φ : Λ →+* k} {PΛ : KLRParameters D Λ} {P : KLRParameters D k}

/-- A combination of words of divided powers that vanishes in `_A f` vanishes in `K₀(R)` for
every specialisation of parameters over a domain with stably free projective modules. -/
theorem wordsToK0_eq_zero_of_specialisation
    (hφ : ∀ i j, MvPolynomial.map φ (PΛ.Q i j) = P.Q i j)
    (hΛ : ∀ (M : Type v) [AddCommGroup M] [Module Λ M] [Module.Finite Λ M]
      [Module.Projective Λ M], Module.IsStablyFree Λ M)
    {c : List (I × ℕ) →₀ LaurentPolynomial ℤ} (hc : wordsToForm D c = 0) :
    wordsToK0 P c = 0 := by
  set g := algebraMap Λ (FractionRing Λ)
  have hg : ∀ i j, MvPolynomial.map g (PΛ.Q i j) = (PΛ.map g).Q i j := fun _ _ => rfl
  have hΛ0 : wordsToK0 PΛ c = 0 := by
    refine K0.coeffMap_injective hg hΛ ?_
    have hS := strandsSatisfySerre (P := PΛ.map g)
    have hB := formAgreesOnWords (P := PΛ.map g) fun _ _ s => isRestriction_shuffleModule _ 0 s
    rw [map_zero, wordsToK0, Finsupp.apply_linearCombination]
    have : c ∈ LinearMap.ker (wordsToK0 (PΛ.map g)) :=
      ker_wordsToForm hS hB ▸ LinearMap.mem_ker.2 hc
    refine Eq.trans ?_ (LinearMap.mem_ker.1 this)
    exact congrArg (Finsupp.linearCombination _ · c) (funext (K0.coeffMap_of_seqModule hg))
  rw [wordsToK0] at hΛ0 ⊢
  have := congrArg (K0.coeffMap hφ) hΛ0
  rw [map_zero, Finsupp.apply_linearCombination] at this
  refine Eq.trans (congrArg (Finsupp.linearCombination _ · c) ?_) this
  exact funext fun w => (K0.coeffMap_of_seqModule hφ w).symm

end KLR

end Canon

end
