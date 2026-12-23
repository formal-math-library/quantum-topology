/-
The signed complexes and hat tops of carried families of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckComplexes

/-!
# Carried complexes and hat tops

A biholomorphism of surfaces carries two families of circles, their common points and their discs to
those of another surface, with signs of the points.  Then it carries the degrees, the complexes of
the signed discs and the hat tops.

## Main results

* `RefinedNotions.SignedNaturality.HasCarriedSigns.exists_torsion`: the torsion generators.
* `RefinedNotions.SignedNaturality.HasCarriedSigns.isHatTop`: the hat tops.
* `RefinedNotions.SignedNaturality.HasCarriedSigns.isCarriedBy`: the complexes.
* `RefinedNotions.SignedNaturality.HasCarriedSigns.hasParity`: the parities.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherProofs.FloerNaturality
open FloerTheory.AbsoluteGrading (hasDegreeDifference_of_class)
open FloerAnalysis.Degeneration (Gen Cls)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Orientation (IsTamedPath)
open FurtherProofs.NeckTriangles (maslovDifference_of_eq_one)
open scoped Manifold

noncomputable section

namespace RefinedNotions.SignedNaturality

section Classes

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {a b : Fin d → Circle → S} {a' b' : Fin d' → Circle → S'} {χ : ClassCharacter S d}
  {χ' : ClassCharacter S' d'} {h : S → S'} {ε : Gen a b → ℤˣ}

/-- The classes of discs are carried, with their indices and multiplicities. -/
theorem HasCarriedSigns.exists_cls (H : HasCarriedSigns h a b χ ε a' b' χ') {x y : Gen a b}
    {x' y' : Gen a' b'} (hx : Carries h x.1 x'.1) (hy : Carries h y.1 y'.1) :
    ∃ e : Cls a b x y ≃ Cls a' b' x' y', ∀ φ,
      (∀ μ, IsMaslovIndex (range ∘ a') (range ∘ b') (e φ) μ ↔
        IsMaslovIndex (range ∘ a) (range ∘ b) φ μ) ∧
      ∀ w n, IsClassMultiplicity (range ∘ a') (range ∘ b') (h w) (e φ) n ↔
        IsClassMultiplicity (range ∘ a) (range ∘ b) w φ n := by
  obtain @⟨a', b', χ', τ, rfl, -, -, hα, hβ, -⟩ := H
  obtain rfl : x' = hα.gen hβ x :=
    Subtype.ext ((Conjugation.carries_iff_eq τ.toHomeomorph _ _).1 hx).symm
  obtain rfl : y' = hα.gen hβ y :=
    Subtype.ext ((Conjugation.carries_iff_eq τ.toHomeomorph _ _).1 hy).symm
  obtain ⟨π, h⟩ := id hα
  obtain ⟨ρ, h'⟩ := id hβ
  exact ⟨hα.cls hβ x y, fun φ => ⟨Transport.isMaslovIndex_classMap_iff h h' φ, fun w n =>
    Transport.isClassMultiplicity_classMap_iff h h' w φ n⟩⟩

end Classes

variable {N N' : ℕ} {D : MultiDiagram N} {D' : MultiDiagram N'} {m : Fin D.k} {m' : Fin D'.k}
  {h : D.Surface → D'.Surface} {i j : Fin N} {i' j' : Fin N'}
  {χ : ClassCharacter D.Surface D.d} {χ' : ClassCharacter D'.Surface D'.d}
  {ε : D.Generator i j → ℤˣ}
  (H : HasCarriedSigns h (D.curve i) (D.curve j) χ ε (D'.curve i') (D'.curve j') χ')
  (hw : h (D.w m) = D'.w m') {hij : i ≠ j} {hij' : i' ≠ j'}
include H hw

/-- The relative degrees are carried. -/
theorem HasCarriedSigns.hasDegreeDifference_iff (hk : D.k = 1) (hk' : D'.k = 1)
    {x y : D.Generator i j} {x' y' : D'.Generator i' j'}
    (hx : Carries h x.1 x'.1) (hy : Carries h y.1 y'.1) (d : ℤ) :
    (D'.pair i' j' hij').HasDegreeDifference x' y' d ↔
      (D.pair i j hij).HasDegreeDifference x y d := by
  obtain ⟨e, he⟩ := H.exists_cls hx hy
  constructor
  · rintro ⟨φ, μ, n, hμ, hn, rfl⟩
    obtain ⟨φ, rfl⟩ := e.surjective φ
    rw [maslovDifference_of_eq_one hk' μ n m']
    exact hasDegreeDifference_of_class (D := D.pair i j hij) hk m φ (((he φ).1 μ).1 hμ)
      (((he φ).2 (D.w m) _).1 (by rw [hw]; exact hn m'))
  · rintro ⟨φ, μ, n, hμ, hn, rfl⟩
    rw [maslovDifference_of_eq_one hk μ n m]
    exact hasDegreeDifference_of_class (D := D'.pair i' j' hij') hk' m' (e φ) (((he φ).1 μ).2 hμ)
      (by have := ((he φ).2 (D.w m) _).2 (hn m); rwa [hw] at this)

/-- The torsion generators are carried. -/
theorem HasCarriedSigns.exists_torsion (hk : D.k = 1) (hk' : D'.k = 1) (hij : i ≠ j)
    (hij' : i' ≠ j') : ∃ ι : torsionGenerators D m i j → torsionGenerators D' m' i' j',
      Bijective ι ∧ ∀ x, Carries h x.1.1 (ι x).1.1 := by
  obtain ⟨e, he⟩ := H.exists_equiv
  have hc : ∀ x, Carries h x.1 (e x).1 := fun x => (he x _).2 rfl
  have := mem_torsionGenerators_iff_of_degree (m := m) (m' := m') hk hk' hij hij'
    fun x y d => H.hasDegreeDifference_iff (hij := hij) (hij' := hij') hw hk hk' (hc x) (hc y) d
  exact ⟨e.subtypeEquiv fun x => (this x).symm, Equiv.bijective _, fun x => hc x.1⟩

variable {P : D.PathOn} {P' : D'.PathOn}
  (hP : IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) P)
  (hP' : IsTamedPath (torus (range ∘ D'.curve i')) (torus (range ∘ D'.curve j')) P')
  (hi : IntertwinesPaths h P P')
include hP hP' hi

/-- **Hat tops are carried.** -/
theorem HasCarriedSigns.isHatTop (hk : D.k = 1) (hk' : D'.k = 1) (hij : i ≠ j) (hij' : i' ≠ j')
    {ι : torsionGenerators D m i j → torsionGenerators D' m' i' j'}
    (hι : ∀ x, Carries h x.1.1 (ι x).1.1) {θ : torsionGenerators D m i j →₀ ℤ}
    (hθ : ((absoluteRule _ _).twist χ).IsHatTop m P θ) :
    ((absoluteRule _ _).twist χ').IsHatTop m' P' (signedChains ι (fun x => ε x.1) θ) := by
  obtain ⟨e, he⟩ := H.exists_equiv
  have hc : ∀ x, Carries h x.1 (e x).1 := fun x => (he x _).2 rfl
  have := hθ.signedChains (σ' := (absoluteRule _ _).twist χ') (P' := P') (m' := m')
    (ε := fun x => ε x.1) hk hk' hij hij' (fun x y d =>
      H.hasDegreeDifference_iff (hij := hij) (hij' := hij') hw hk hk' (hc x) (hc y) d) e.bijective
    ⟨1, fun x y => by
      rw [Units.val_one, one_mul]
      exact H.discCount_eq hP hP' hi (hc x.1) (hc y.1) hw⟩
  convert this using 3
  exact funext fun x => Subtype.ext ((he x.1 (ι x).1).1 (hι x)).symm

/-- **Carried complexes**: the points of a closed set and their images. -/
theorem HasCarriedSigns.isCarriedBy (hij' : i' ≠ j') {S : Set (D.Generator i j)}
    {S' : Set (D'.Generator i' j')} (hS : IsClassClosed (D.pair i j hij) S) {ι : S → S'}
    (hι : ∀ x, Carries h x.1.1 (ι x).1.1) :
    (((absoluteRule _ _).twist χ).pathComplex m P S).IsCarriedBy
      (((absoluteRule _ _).twist χ').pathComplex m' P' S') ι fun x => ε x.1 := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D'.Generator i' j') := (D'.pair i' j' hij').finite_generator
  obtain ⟨e, he⟩ := H.exists_equiv
  refine ⟨fun x y hxy => Subtype.ext (e.injective ?_), fun {x y} =>
    H.joinedPoints_iff (hι x) (hι y), fun {x v} hv => ?_, fun x y => ?_⟩
  · rw [(he _ _).1 (hι x), (he _ _).1 (hι y), hxy]
  · obtain ⟨y, hy⟩ := e.surjective v.1
    have hxy := (H.joinedPoints_iff (hι x) ((he y v.1).2 hy)).1 hv
    exact ⟨⟨y, (hS _ _ hxy).1 x.2⟩, Subtype.ext (((he _ _).1 (hι _)).symm.trans hy)⟩
  · exact (SignRule.differential_single_one hij' _ m' P' (ι x) (ι y)).trans
      ((H.discCount_eq hP hP' hi (hι x) (hι y) hw).trans
        (congrArg (_ * ·) (SignRule.differential_single_one hij _ m P x y).symm))

/-- The parities of chains of torsion generators change as those of the points. -/
theorem HasCarriedSigns.hasParity (hij' : i' ≠ j')
    (hS : IsClassClosed (D.pair i j hij) (torsionGenerators D m i j))
    {ι : torsionGenerators D m i j → torsionGenerators D' m' i' j'} (hb : Bijective ι)
    (hι : ∀ x, Carries h x.1.1 (ι x).1.1) {δ : ZMod 2}
    (hδ : ∀ x, (absoluteRule _ _).parity (D'.curve i') (D'.curve j') (ι x).1 =
      (absoluteRule _ _).parity (D.curve i) (D.curve j) x.1 + δ)
    {θ : torsionGenerators D m i j →₀ ℤ} {n : ℕ}
    (hn : ((absoluteRule _ _).twist χ).HasParity m P θ n) :
    ((absoluteRule _ _).twist χ').HasParity m' P' (signedChains ι (fun x => ε x.1) θ)
      (n + δ.val) := by
  obtain ⟨b, hb'⟩ := hn
  have e : ((absoluteRule _ _).twist χ').involution (torsionGenerators D' m' i' j')
      (signedChains ι (fun x => ε x.1) θ) - (-1 : ℤˣ) ^ (n + δ.val) •
        signedChains ι (fun x => ε x.1) θ = ((-1 : ℤˣ) ^ δ.val) • signedChains ι (fun x => ε x.1)
          (((absoluteRule _ _).twist χ).involution _ θ - (-1 : ℤˣ) ^ n • θ) := by
    refine Finsupp.ext (hb.2.forall.2 fun x => ?_)
    have e₁ : ((absoluteRule _ _).twist χ').parity (D'.curve i') (D'.curve j') (ι x).1 =
      (absoluteRule _ _).parity _ _ x.1 + δ := hδ x
    have e₂ : ((absoluteRule _ _).twist χ).parity _ _ x.1 = (absoluteRule _ _).parity _ _ x.1 := rfl
    simp only [Units.smul_def, Finsupp.sub_apply, Finsupp.smul_apply, signedChains_apply hb.1,
      SignRule.involution_apply, e₁, e₂, SignRule.neg_one_pow_val_add, smul_eq_mul]
    push_cast
    ring
  rw [SignRule.HasParity, e]
  exact Submodule.smul_mem _ _ ⟨_, ((H.isCarriedBy (m := m) hw hP hP' hi hij' hS
    hι).differential_signedChains b).trans (congrArg _ hb')⟩

end RefinedNotions.SignedNaturality
