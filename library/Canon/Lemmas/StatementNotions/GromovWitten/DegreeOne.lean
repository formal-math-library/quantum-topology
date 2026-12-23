import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.FreeChart
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Maps of degree one from a curve to the projective line

## Main results

* `StatementNotions.GromovWitten.isFinite_of_mem_range`,
  `StatementNotions.GromovWitten.flat_of_mem_range`: a map from an integral curve onto the line is
  finite and flat.
* `StatementNotions.GromovWitten.isIso_of_finrank_eq_one`: a map of degree one from an integral curve
  to the line is an isomorphism.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace GromovWitten MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace StatementNotions.GromovWitten

/-- A closed subset of an irreducible space of dimension at most one is finite, or everything. -/
theorem finite_of_isClosed {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [T0Space X]
    [IrreducibleSpace X] (hdim : topologicalKrullDim X ≤ 1) {Z : Set X} (hZ : IsClosed Z)
    (hne : Z ≠ Set.univ) : Z.Finite := by
  obtain ⟨S, hS, hcl, hirr, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine hS.sUnion fun t ht => ?_
  obtain ⟨z, hz, hzcl⟩ := IsClosed.exists_closed_singleton (hcl t ht) (hirr t ht).1
  suffices h : ({z} : Set X) = t from h ▸ Set.finite_singleton z
  by_contra hzt
  let a : IrreducibleCloseds X := ⟨{z}, isIrreducible_singleton, hzcl⟩
  let b : IrreducibleCloseds X := ⟨t, hirr t ht, hcl t ht⟩
  let c : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hab : a < b := lt_of_le_of_ne (Set.singleton_subset_iff.2 hz)
    fun e => hzt (congrArg SetLike.coe e)
  have hbc : b < c := lt_of_le_of_ne (Set.subset_univ t) fun e => hne
    (Set.univ_subset_iff.1 ((congrArg SetLike.coe e).ge.trans (Set.subset_sUnion_of_mem ht)))
  let s : LTSeries (IrreducibleCloseds X) :=
    { length := 2
      toFun := ![a, b, c]
      step := Fin.forall_fin_two.2 ⟨hab, hbc⟩ }
  have h2 : ((2 : ℕ) : WithBot ℕ∞) ≤ 1 :=
    (Order.LTSeries.length_le_krullDim s).trans hdim
  norm_cast at h2

variable {k : Type} [Field k]

/-- The functions on a standard chart are a principal ideal domain. -/
theorem isPrincipalIdealRing_standardChart (i : Fin 2) :
    IsPrincipalIdealRing Γ((projectiveLine k).left, standardChart k i) := by
  let e : Polynomial k ≃+* Γ((projectiveLine k).left, standardChart k i) :=
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toRingEquiv.trans
      ((projectiveLine.chartEquiv k i).trans (Proj.basicOpenIsoAway (grading 1 k) (X i)
        (coordinate_mem 1 k i) one_pos).commRingCatIsoToRingEquiv)
  exact .of_surjective e.toRingHom e.surjective

variable {X : Scheme.{0}} (φ : X ⟶ (projectiveLine k).left) [IsIntegral X]
  {η : (projectiveLine k).left} (hη : IsGenericPoint η Set.univ)

omit hη in
/-- A map from an integral curve to the line is finite if it is not constant. -/
theorem isFinite_of_forall_ne [IsProper φ] [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    (h : ∀ p, IsClosed {p} → φ ⁻¹' {p} ≠ Set.univ) : IsFinite φ := by
  have : LocallyQuasiFinite φ := .of_finite_preimage_singleton φ fun p => by
    by_cases hp : IsClosed {p}
    · exact finite_of_isClosed hdim (hp.preimage φ.continuous) (h p hp)
    · exact finite_preimage_singleton φ.isClosedMap hdim hp
  exact IsFinite.of_isProper_of_locallyQuasiFinite φ

include hη

/-- A map from an integral curve onto the line is finite. -/
theorem isFinite_of_mem_range [IsProper φ] [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    (h : η ∈ Set.range φ) : IsFinite φ :=
  isFinite_of_forall_ne φ hdim fun p hp h' => by
    obtain ⟨x, hx⟩ := h
    have : x ∈ φ ⁻¹' {p} := h' ▸ Set.mem_univ x
    exact not_isClosed_genericPoint k hη (hx ▸ (show φ x = p from this) ▸ hp)

omit [IsIntegral X] in
/-- Functions on an open part of the line are determined by their pull backs along a map onto it. -/
theorem injective_app_of_mem_range (h : η ∈ Set.range φ) (V : (projectiveLine k).left.Opens) :
    Function.Injective (φ.app V) := by
  have := isIntegral_projectiveLine k hη
  refine (injective_iff_map_eq_zero (φ.app V).hom).2 fun r hr => ?_
  by_contra hr0
  obtain ⟨y, hy⟩ := h
  have h1 : η ∈ (projectiveLine k).left.basicOpen r := by
    refine (hη.mem_open_set_iff ((projectiveLine k).left.basicOpen r).isOpen).2 ?_
    rw [Set.univ_inter]
    exact ((projectiveLine k).left.basicOpen r).ne_bot_iff_nonempty.1
      fun h' => hr0 (eq_zero_of_basicOpen_eq_bot r h')
  have h2 : y ∈ φ ⁻¹ᵁ (projectiveLine k).left.basicOpen r := show φ y ∈ _ from hy ▸ h1
  rw [φ.preimage_basicOpen, show φ.app V r = 0 from hr, Scheme.basicOpen_zero] at h2
  exact h2

/-- A finite map from an integral curve onto the line is flat. -/
theorem flat_of_mem_range [IsFinite φ] (h : η ∈ Set.range φ) : Flat φ := by
  refine (HasRingHomProperty.iff_exists_appLE (P := @Flat)
    (RingHom.Flat.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Flat.holdsForLocalizationAway).left).2 fun x => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 ((iSup_standardChart_eq_top k).ge
    (show φ x ∈ (⊤ : (projectiveLine k).left.Opens) from trivial))
  refine ⟨⟨_, isAffineOpen_standardChart k i⟩, ⟨_, (isAffineOpen_standardChart k i).preimage φ⟩,
    hi, le_rfl, ?_⟩
  let V := standardChart k i
  have : Nonempty (φ ⁻¹ᵁ V : X.Opens) := ⟨⟨x, hi⟩⟩
  have := isPrincipalIdealRing_standardChart (k := k) i
  have := isDomain_standardChart k i
  show (φ.appLE V (φ ⁻¹ᵁ V) le_rfl).hom.Flat
  rw [← Scheme.Hom.app_eq_appLE]
  let := (φ.app V).hom.toAlgebra
  exact Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1
      (Module.isTorsionFree_iff_algebraMap_injective.2 (injective_app_of_mem_range φ hη h V)))

/-- **A map of degree one from an integral curve to the line is an isomorphism.** -/
theorem isIso_of_finrank_eq_one [IsProper φ] [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    (h : η ∈ Set.range φ) (h1 : φ.finrank η = 1) : IsIso φ := by
  have := isIntegral_projectiveLine k hη
  have := isFinite_of_mem_range φ hη hdim h
  have := flat_of_mem_range φ hη h
  have : IsLocallyNoetherian (projectiveLine k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  refine (Scheme.Hom.isIso_iff_finrank_eq φ).2 (funext fun y => ?_)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 ((iSup_standardChart_eq_top k).ge
    (show y ∈ (⊤ : (projectiveLine k).left.Opens) from trivial))
  rw [finrank_eq_sectionsRank φ (isAffineOpen_standardChart k i) hi,
    ← finrank_eq_sectionsRank φ (isAffineOpen_standardChart k i) (mem_standardChart k hη i), h1]
  rfl

end StatementNotions.GromovWitten
