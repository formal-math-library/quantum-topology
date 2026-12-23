import Canon.Lemmas.MainEquivalence.LocallyClosed.ClosedLoci
import Canon.Lemmas.MainEquivalence.MovingDivisors.CellFunctions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.CoveredReductions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.DegenerateModifications
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PositionsOfPushes
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.JoinConnectivity

/-!
# The bundles with a push are a locally closed part of the modifications

Let `G` be reductive with a Borel subgroup `B`, and consider the modifications of a bundle for `G`
that is induced from a bundle for `B`.  The pairs of the bundles for `B` whose push along the
section is the given one are the intersection of a closed and an open part of the modifications.

## Main result

* `MainEquivalence.TypePush.SectionMap.exists_coversLocus_pushedPairs`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement HopfAlgebra
open LanglandsTheory.BunPicard (inducedFunctor)
open LanglandsTheory.Kashiwara (CutOut)
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} {ρ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _)
  (hc : c.IsCompatible c' (groupMap ρ)) {V V₀ : BunPoint X P.torusGroup} {t : TypePush c' V V₀}
  (r : t.SectionMap s) [IsIso r.base]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {E₀ : BundlesOfType X (groupMap ρ) V₀} {g : E₀.right.algebra ⟶ S}
  (hg : ∀ {E : BundlesOfType X (groupMap ρ) V} (p : t.Push c E E₀),
    g ≫ r.base ≫ E.hom.map = p.base)
  (hg' : E₀.hom.map ≫ g ≫ r.base = t.base)

include hc' hc hg'

/-- **The bundles with a push are a locally closed part of the modifications.** -/
theorem TypePush.SectionMap.exists_coversLocus_pushedPairs [CharZero k]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {m : ℕ} (hs : s.HasDegree m)
    {ν : Λ →+ ℤ} (hcν : c.cocharacter = groupMap
      ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction)) :
    ∃ S₁ O₁ S₂ O₂ : Set (s.modifications ((inducedFunctor X P.borelInclusion).obj E₀.right) g).obj,
      CutOut _ S₁ O₁ ∧ CutOut _ S₂ O₂ ∧
        SatakeTheory.CoversLocus (r.pushedPairs P.borelInclusion hg) (S₁ ∩ O₂) := by
  obtain ⟨N, d, C, n, hC⟩ := exists_isCellSystem hH P hcν
  have h₁ := cutOut_extendedEntries (E₀ := E₀.right) (g := g) (C := C) (n := n) hs
  refine ⟨_, _, _, _, h₁, h₁.image (cutOut_degenerateEntries hs hC) (degenerateEntries_of_hom hs),
    SatakeTheory.coversLocus_of_iso (fun z => ?_) fun a ⟨ha, ha'⟩ => ?_⟩
  · obtain ⟨L, s', w, p, hw, hp⟩ := r.exists_isInducedFrom (j := P.borelInclusion) hg z
    obtain ⟨h₁, h₂⟩ := IsCellSystem.hasPositionFunctions hs w hw hC hp
    exact ⟨h₁, (mem_avoiding_iff_isDegeneratePoint hs h₁).2 h₂⟩
  · have h := (mem_avoiding_iff_isDegeneratePoint hs ha).1 ha'
    let w : MapOver (X ◁ (algSpec (.of k)).map (modificationBase a).op) _ ℓ :=
      (MapOver.ofPullback t.line (X ◁ (algSpec (.of k)).map
        (inv r.base ≫ modificationBase a).op)).compOver r.line
          ((whiskerLeft_algSpec_comp X _ _).trans
            (congrArg (fun b => X ◁ (algSpec (.of k)).map (Quiver.Hom.op b))
              (IsIso.hom_inv_id_assoc r.base (modificationBase a))))
    have hw : w.hom ≫ s.toFun = (t.sec.pullback _).toFun :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r.comp_toFun)
    obtain ⟨Q, m, p, hp⟩ := IsCellSystem.exists_pushMap hs w hw hC ha h
    exact r.exists_iso_pushedPairs hc' hc hg hg' a m p hp

end MainEquivalence

end
