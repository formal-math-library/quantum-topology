import Canon.Other.Proofs.LinkHomology.Khovanov.Homology
import Canon.Other.Proofs.LinkHomology.Khovanov.Resolution
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting the generators of the Khovanov complex

The span of a set of generators is free on that set, the circles of a state are as many as
`stateCircles` says, and over a Noetherian domain the rank of the homology is that of the cycles
less that of the boundaries.
-/

namespace Canon.LinkHomology

open UnorientedDiagram

section Chains

variable (R : Type*) [CommRing R] (D : UnorientedDiagram) (P : KhovanovGenerator D → Prop)

open Classical in
/-- The chains supported on a set of generators are the functions on that set. -/
noncomputable def supportedChainsEquiv :
    supportedChains R D P ≃ₗ[R] ({g // P g} → R) where
  toFun v g := v.1 g.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun g => if h : P g then w ⟨g, h⟩ else 0, fun g hg => by simp [hg]⟩
  left_inv v := by
    ext g
    by_cases h : P g
    · simp [h]
    · simp [h, v.2 g h]
  right_inv w := by
    ext g
    simp [g.2]

theorem finrank_supportedChains [StrongRankCondition R] [DecidablePred P] :
    Module.finrank R (supportedChains R D P) = (Finset.univ.filter P).card := by
  rw [(supportedChainsEquiv R D P).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype]

/-- Chains supported on no generator vanish. -/
theorem supportedChains_eq_bot (h : ∀ g, ¬ P g) : supportedChains R D P = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hv => funext fun g => hv g (h g)

end Chains

open KhovanovGenerator in
/-- The chains of a bidegree are the bracket's chains of the shifted height and degree. -/
theorem khovanovChains_eq_bracketChains {R : Type*} [CommRing R] (D : LinkDiagram) (i j : ℤ) :
    khovanovChains R D i j = bracketChains R D.toUnorientedDiagram
      (i + D.numNegative, j - D.numPositive + 2 * D.numNegative) := by
  refine congrArg (supportedChains R D.toUnorientedDiagram) (funext fun g => propext ?_)
  simp only [homologicalDegree, quantumDegree]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> omega

/-- The circles of a state are as many as `stateCircles` counts. -/
theorem card_circle (D : UnorientedDiagram) (B : Finset (Fin D.numCrossings)) :
    Fintype.card (D.Circle B) = D.stateCircles B := by
  rw [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_coe]
  rfl

/-- The labellings of a finite set of circles, counted by degree. -/
theorem sum_labels {S : Type*} [CommSemiring S] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : KhovanovLabel → S) :
    ∑ l : κ → KhovanovLabel, ∏ c, u (l c) = (u .one + u .x) ^ Fintype.card κ := by
  rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [show (Finset.univ : Finset KhovanovLabel) = {.one, .x} from rfl]
  simp

section Domain

variable (k : Type*) [CommRing k] [IsDomain k] [IsNoetherianRing k] (D : LinkDiagram) (i j : ℤ)

theorem finrank_khovanovCycles_add :
    Module.finrank k (khovanovCycles k D i j) + Module.finrank k (khovanovBoundaries k D (i + 1) j)
      = Module.finrank k (khovanovChains k D i j) := by
  set C := khovanovChains k D i j
  set f := (khovanovDifferential k D).domRestrict C
  have h₁ := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  rw [f.quotKerEquivRange.finrank_eq] at h₁
  have hrange : LinearMap.range f = C.map (khovanovDifferential k D) :=
    LinearMap.range_domRestrict C _
  have hker : (LinearMap.ker f).map C.subtype = C ⊓ LinearMap.ker (khovanovDifferential k D) := by
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  rw [hrange, ← Submodule.finrank_map_subtype_eq C (LinearMap.ker f), hker] at h₁
  simp only [C] at h₁ ⊢
  unfold khovanovBoundaries khovanovCycles
  rw [show i + 1 - 1 = i by ring]
  omega

theorem finrank_khovanovHomology_add
    (h : khovanovBoundaries k D i j ≤ khovanovCycles k D i j) :
    Module.finrank k (khovanovHomology k D i j) + Module.finrank k (khovanovBoundaries k D i j) =
      Module.finrank k (khovanovCycles k D i j) := by
  rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

omit [IsDomain k] [IsNoetherianRing k] in
/-- A nonzero homology group sits in the bidegree of some generator. -/
theorem exists_generator_of_nontrivial [Nontrivial (khovanovHomology k D i j)] :
    ∃ g : KhovanovGenerator D.toUnorientedDiagram,
      g.homologicalDegree = i ∧ g.quantumDegree = j := by
  by_contra h
  push Not at h
  have hbot : khovanovCycles k D i j = ⊥ := by
    refine eq_bot_iff.2 (le_trans inf_le_left (le_of_eq ?_))
    exact supportedChains_eq_bot _ _ _ fun g hg => h g hg.1 hg.2
  have : Subsingleton (khovanovCycles k D i j) := by rw [hbot]; infer_instance
  exact not_subsingleton (khovanovHomology k D i j)
    (Submodule.Quotient.mk_surjective _).subsingleton

end Domain

instance finiteDimensional_khovanovHomology (k : Type*) [Field k] (D : LinkDiagram) (i j : ℤ) :
    FiniteDimensional k (khovanovHomology k D i j) :=
  Module.Finite.quotient k _

end Canon.LinkHomology
