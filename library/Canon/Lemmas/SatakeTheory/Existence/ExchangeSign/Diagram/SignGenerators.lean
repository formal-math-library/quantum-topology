import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.ApartRoots
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.ConvolvedGenerators
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.MovingGenerators

/-!
# The diagram of the sign of an exchange from generators

Two steps move apart on a disc.  Generators of relative determinants for the steps at the point give
ones for all chains of the diagram of the sign of their exchange, and all maps keep them but those
of the second order with labels apart.  So the chains with trivial roots make the diagram.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.SpacedSteps.SignGenerators`: the generators.
* `SatakeTheory.SpacedSteps.SignGenerators.diagram`: the diagram.

## Main results

* `SatakeTheory.SpacedSteps.nonempty_signGenerators`: generators exist.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation FactorisationOperad
open SatakeTheory.RunGenerators

namespace SatakeTheory.SpacedSteps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {K R R' : CommAlgCat.{u} k}
  (p : ChartedPoint K X) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ) {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair p.value τ)
  {ev : R ⟶ K} (hev : ∀ a, τ a ≫ ev = 𝟙 K) (φ : R ⟶ R')
  (hu : ∀ i j, i ≠ j → IsUnit ((τ i ≫ φ).hom p.value - (τ j ≫ φ).hom p.value)) (m : ℤ)

/-- Generators for two steps moving apart, with their joins and convolution, that all maps keep but
those of the second order with labels apart. -/
structure SignGenerators where
  /-- The generators at the point. -/
  atPoint : JoinedGenerators.{u, u + 1} p T l (isPair_const p.value (𝟙 K))
  /-- The generators on the disc. -/
  onDisc : JoinedGenerators.{u, u + 1} p T l hτ
  /-- The generators on the punctured disc. -/
  offPoint : JoinedGenerators.{u, u + 1} p T l (hτ.comp φ)
  isKept_lift (a : Fin 2) : IsKept (atPoint.step a) (onDisc.step a)
    ((stepMap (τ a) a (Category.id_comp (τ a))).chain p T l)
  isKept_eval (a : Fin 2) : IsKept (onDisc.step a) (atPoint.step a)
    ((stepMap ev a (hev a)).chain p T l)
  isKept_restrict (a : Fin 2) : IsKept (onDisc.step a) (offPoint.step a)
    ((stepMap φ a rfl).chain p T l)
  isKept_swap (a : Fin 2) : IsKept (atPoint.step a) (atPoint.step (Equiv.swap 0 1 a))
    ((stepSwapAt a (𝟙 K)).chain p T l)
  /-- The generators for the convolution. -/
  convolved : RunGenerators ((convolvedAt.{u, u + 1} (𝟙 K)).chain p T l)
  /-- The generator for the output at the point, with its labels brought together. -/
  merged : RunGenerators ((mergedAt.{u, u + 1} (𝟙 K)).chain p T l)
  /-- The generator for the output of the convolution. -/
  one : RunGenerators ((oneAt.{u, u + 1} (𝟙 K)).chain p T l)
  isKept_convolvedToJoin (i : Fin 2) : IsKept convolved (atPoint.join i)
    ((convolvedToJoinAt (𝟙 K) i).chain p T l)
  isKept_convolvedToMerged (i : Fin 2) : IsKept convolved merged
    ((convolvedToMergedAt (𝟙 K) i).chain p T l)
  isKept_mergedToTwo : IsKept merged atPoint.two ((mergedToTwoAt (𝟙 K)).chain p T l)
  isKept_mergedToOne : IsKept merged one ((mergedToOneAt (𝟙 K)).chain p T l)
  /-- The generators for the joins with labels apart. -/
  apart : ApartGenerators hu m offPoint

variable {p T l} in
/-- **Generators for two steps moving apart exist.** -/
theorem nonempty_signGenerators (hH : HopfAlgebra.IsReductive k H) (hK : IsField K)
    (hφ : Function.Injective φ.hom)
    (hm : ∀ a (g : RunGenerators ((stepAt.{u, u + 1} a (τ a ≫ φ)).chain p T l)),
      ∃ s : Scalars g g (turn p T l (turnUnits p hu a)), ∀ D, s.scalar D = turnValue hu a ^ m) :
    Nonempty (SignGenerators p T l hτ hev φ hu m) := by
  have : IsLocalRing ((stepAt.{u, u + 1} 0 (𝟙 K)).chain p T l).algebra :=
    let _ : Field K := hK.toField
    inferInstanceAs (IsLocalRing K)
  obtain ⟨g⟩ := nonempty_of_isLocalRing hH ((stepAt.{u, u + 1} 0 (𝟙 K)).chain p T l)
  obtain ⟨gs, hgs⟩ := exists_isKept_stepSwapAt p T l hH (𝟙 K) g
  obtain ⟨G, G₁, G₂, hG, h, h', h''⟩ := exists_joinedGenerators p T l hH hτ hev φ hφ hu (m := m)
    (fun a g D => by
      obtain ⟨s, hs⟩ := hm a g
      rw [← hs D]
      exact s.isScaledAt D) gs
  obtain ⟨c, m, o, hc, hm', ht, ho⟩ := exists_isKept_convolvedAt p T l hH (G := G) (hG ▸ hgs)
  obtain ⟨A⟩ := nonempty_apartGenerators hH G₂ hm
  exact ⟨⟨G, G₁, G₂, h, h', h'', hG ▸ hgs, c, m, o, hc, hm', ht, ho, A⟩⟩

namespace SignGenerators

variable {p T l hτ hev φ hu m} (G : SignGenerators p T l hτ hev φ hu m)
  (hH : HopfAlgebra.IsReductive k H)

/-- The sign of the root of the output. -/
def signScalars : Scalars G.apart.output G.apart.output
    (ChainPoint.Hom.id ((outputAt (hτ.comp φ) hu).chain p T l)) :=
  scalarsOf (fun _ => (-1) ^ m) (fun h => (not_isSplit_of_card rfl h).elim) fun D =>
    (congrArg (fun c : R' => IsScaledAt G.apart.output G.apart.output _ D c)
      (sq_neg_one_zpow R' m)).mpr (isKept_id hH _ D)

/-- The output of the joins with labels apart, in both orders. -/
theorem apart_toTwo (i : Fin 2) : RunGenerators.hom hH (G.apart.toJoin i) ≫
      RunGenerators.hom hH (G.offPoint.isKept_toTwo i).scalars =
    RunGenerators.hom hH (G.apart.toSeparated i) ≫
      RunGenerators.hom hH G.apart.isKept_toTwo.scalars := by
  refine hom_comp_eq hH _ _ _ _ (apartToJoinAt_comp_joinToTwoAt p T l (hτ.comp φ) hu i) fun D => ?_
  have e : (G.apart.toJoin i).scalar (RootSet.comap (joinToTwo i) D) =
      (G.apart.toSeparated i).scalar (RootSet.comap separateToTwo D) := by
    match i with
    | 0 => exact (G.apart.toJoin_zero _).trans (G.apart.toSeparated_zero _).symm
    | 1 =>
      exact (G.apart.toJoin_one _).trans ((congrArg (turnProduct hu m)
        (carrier_comap_joinToTwo 1 D)).trans ((turnProduct_univ hu m).trans
          (G.apart.toSeparated_one _).symm))
  exact congrArg (fun c : R'ˣ => Units.map (RingHom.id R').toMonoidHom c * 1) e

/-- Units before and after trivial ones. -/
theorem map_id_mul_one {R : Type*} [CommRing R] {c c' d e : Rˣ} (hc : c = e) (hc' : c' = 1)
    (hd : d = e) : Units.map (RingHom.id R).toMonoidHom c * 1 =
      Units.map (RingHom.id R).toMonoidHom c' * (Units.map (RingHom.id R).toMonoidHom 1 * d) := by
  subst hc hc' hd
  rw [map_one, one_mul, one_mul, mul_one]
  rfl

/-- The output with labels apart, in both orders. -/
theorem apart_toOutput : RunGenerators.hom hH (G.apart.toSeparated 1) ≫
      RunGenerators.hom hH G.apart.isKept_toOutput.scalars =
    RunGenerators.hom hH (G.apart.toSeparated 0) ≫
      RunGenerators.hom hH G.apart.isKept_toOutput.scalars ≫
        RunGenerators.hom hH (G.signScalars hH) := by
  rw [hom_comp_hom, hom_comp_hom, hom_comp_hom]
  refine hom_congr hH ((apartToSeparatedAt_comp_separatedToOutputAt p T l (hτ.comp φ) hu).trans
    (congrArg _ (ChainPoint.Hom.comp_id _).symm)) _ _ fun D => ?_
  exact map_id_mul_one (R := R') (G.apart.toSeparated_one _) (G.apart.toSeparated_zero _) rfl

/-- The steps of the joins with labels apart, in both orders. -/
theorem apart_toStep (a : Fin 2) : RunGenerators.hom hH (G.apart.toJoin 1) ≫
      RunGenerators.hom hH (G.offPoint.isKept_toStep 1 a).scalars =
    RunGenerators.hom hH (G.apart.toJoin 0) ≫
      RunGenerators.hom hH (G.offPoint.isKept_toStep 0 a).scalars ≫
        RunGenerators.hom hH (G.apart.turn a) := by
  rw [hom_comp_hom, hom_comp_hom, hom_comp_hom]
  refine hom_congr hH (apartToJoinAt_turn p (hτ.comp φ) hu T l a) _ _ fun D => ?_
  exact map_id_mul_one (R := R') ((G.apart.toJoin_one _).trans ((congrArg (turnProduct hu m)
    (carrier_comap_joinToStep 1 a D)).trans (turnProduct_singleton hu m a))) (G.apart.toJoin_zero _)
      (G.apart.turn_scalar a D)

/-- The convolution of the exchanged steps. -/
theorem convolved_toStep (a : Fin 2) :
    RunGenerators.hom hH (G.isKept_convolvedToJoin 1).scalars ≫
        RunGenerators.hom hH (G.atPoint.isKept_toStep 1 a).scalars ≫
          RunGenerators.hom hH (G.isKept_swap a).scalars =
      RunGenerators.hom hH (G.isKept_convolvedToJoin 0).scalars ≫
        RunGenerators.hom hH (G.atPoint.isKept_toStep 0 (Equiv.swap 0 1 a)).scalars := by
  rw [hom_comp_hom, hom_comp_hom, hom_comp_hom]
  refine hom_congr hH (convolvedToJoinAt_comp_stepSwapAt p T l (𝟙 K) a) _ _ fun D => ?_
  simp only [Scalars.comp_scalar, scalarsOf_scalar, map_one, mul_one]

theorem sign_eq_id (h : Even m) : RunGenerators.hom hH (G.signScalars hH) = 𝟙 _ :=
  hom_eq_id hH _ fun _ => h.neg_one_zpow

theorem isNegation_sign (h : Odd m) :
    RootedChainPoint.IsNegation (RunGenerators.hom hH (G.signScalars hH)) :=
  isNegation_hom hH _ (fun _ => h.neg_one_zpow)
    ⟨LanglandsTheory.inputRun (x := (0 : Fin 1)) ⟨rfl, rfl⟩⟩ (subsingleton_rootSet rfl)

variable (hK : IsField K) (hR' : IsField R') {t : R} (ht : t ∈ nonZeroDivisors R)
  (hev' : Function.Surjective ev.hom) (hker : RingHom.ker ev.hom = Ideal.span {t})
  (hloc : letI := φ.hom.toRingHom.toAlgebra
    IsLocalization.Away t R') (hm : (2 : ℤ) ∣ m - l T.twoRho)
  (hturn : ∀ a, IsJoinedToId (RunGenerators.hom hH (G.apart.turn a)))

/-- **The chains at which the sign of an exchange is seen**, from generators. -/
def diagram : SignDiagram k H X (l T.twoRho) where
  point := K
  disc := R
  punctured := R'
  isField_point := hK
  isField_punctured := hR'
  eval := ev
  restrict := φ
  coordinate := t
  coordinate_mem := ht
  surjective_eval := hev'
  ker_eval := hker
  isLocalization := hloc
  lift := τ
  lift_eval := hev
  atPoint := G.atPoint.joined hH
  onDisc := G.onDisc.joined hH
  offPoint := G.offPoint.joined hH
  evalHom := JoinedGenerators.hom hH G.isKept_eval
  restrictHom := JoinedGenerators.hom hH (h := fun _ => rfl) G.isKept_restrict
  liftStep a := RunGenerators.hom hH (G.isKept_lift a).scalars
  isMapOver_liftStep a := isMapOverParts_hom hH (G.isKept_lift a).scalars
  liftStep_eval a := hom_comp_eq_id hH _ _ (stepMap_comp_stepMap p T l (τ a) ev a _ _ (hev a))
  swapStep a := RunGenerators.hom hH (G.isKept_swap a).scalars
  isMapOver_swapStep a := isMapOverParts_hom hH (G.isKept_swap a).scalars
  convolved := G.convolved.rooted hH
  merged := G.merged.rooted hH
  one := G.one.rooted hH
  convolvedToJoin i := RunGenerators.hom hH (G.isKept_convolvedToJoin i).scalars
  convolvedToMerged i := RunGenerators.hom hH (G.isKept_convolvedToMerged i).scalars
  mergedToTwo := RunGenerators.hom hH G.isKept_mergedToTwo.scalars
  mergedToOne := RunGenerators.hom hH G.isKept_mergedToOne.scalars
  isMapOver_convolvedToJoin i := isMapOverParts_hom hH (G.isKept_convolvedToJoin i).scalars
  isMapOver_convolvedToMerged i := isMapOverParts_hom hH (G.isKept_convolvedToMerged i).scalars
  isMapOver_mergedToTwo := isMapOverParts_hom hH G.isKept_mergedToTwo.scalars
  isMapOver_mergedToOne := isMapOverParts_hom hH G.isKept_mergedToOne.scalars
  convolvedToJoin_toTwo i := hom_comp_of_isKept hH _ _ _ _
    (convolvedToJoinAt_comp_joinToTwoAt p T l (𝟙 K) i)
  convolvedToMerged_toOne := hom_comp_of_isKept hH _ _ _ _
    (convolvedToMergedAt_comp_mergedToOneAt p T l (𝟙 K))
  convolvedToJoin_toStep := G.convolved_toStep hH
  apart := G.apart.apart.rooted hH
  separated := G.apart.separated.rooted hH
  output := G.apart.output.rooted hH
  apartToJoined i := RunGenerators.hom hH (G.apart.toJoin i)
  apartToSeparated i := RunGenerators.hom hH (G.apart.toSeparated i)
  separatedToTwo := RunGenerators.hom hH G.apart.isKept_toTwo.scalars
  separatedToOutput := RunGenerators.hom hH G.apart.isKept_toOutput.scalars
  isMapOver_apartToJoined i := isMapOverParts_hom hH (G.apart.toJoin i)
  isMapOver_apartToSeparated i := isMapOverParts_hom hH (G.apart.toSeparated i)
  isMapOver_separatedToTwo := isMapOverParts_hom hH G.apart.isKept_toTwo.scalars
  isMapOver_separatedToOutput := isMapOverParts_hom hH G.apart.isKept_toOutput.scalars
  apartToJoined_toTwo := G.apart_toTwo hH
  sign := RunGenerators.hom hH (G.signScalars hH)
  sign_eq_id h := G.sign_eq_id hH ((Int.even_sub.1 (even_iff_two_dvd.2 hm)).2 h)
  isNegation_sign h := G.isNegation_sign hH (Int.not_even_iff_odd.1 fun h' =>
    Int.not_even_iff_odd.2 h ((Int.even_sub.1 (even_iff_two_dvd.2 hm)).1 h'))
  apartToSeparated_toOutput := G.apart_toOutput hH
  turn a := RunGenerators.hom hH (G.apart.turn a)
  isJoinedToId_turn := hturn
  apartToJoined_toStep := G.apart_toStep hH

end SignGenerators

end SatakeTheory.SpacedSteps
