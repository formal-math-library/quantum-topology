import Canon.Lemmas.MainEquivalence.CasselmanShalika.UniversalPushes
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushesOfModifications

/-!
# Modifications with the loops of a push

Let the section of a type for the maximal torus have its zeros at points of a curve whose graphs do
not meet, with multiplicities `n i`, and let `ν` be the cocharacter of the contraction of the Borel
subgroup. If the loops of a modification for the whole group at these points are arcs of the Borel
subgroup times `t ^ (n i • ν)`, then the modification comes from a bundle for the Borel subgroup
with the given push.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_pushedPairs_of_hasLoops`: **these modifications.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement HopfAlgebra
open LanglandsTheory.BunPicard (inducedFunctor inducedAlong)

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence PartialBundle

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)} (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) [Algebra.Smooth k H]
  {ν : Λ →+ ℤ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {I : Type u} [Fintype I] {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _)
  (hc : c.IsCompatible c' (groupMap r)) (hcν : c.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction))
  {V V₀ : BunPoint X P.torusGroup} {t : TypePush c' V V₀} [IsIso t.base] {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (ρ : t.SectionMap s) [IsIso ρ.base] {E₀ E : BundlesOfType X (groupMap r) V₀}
  {g : E₀.right.algebra ⟶ S} (hg : ∀ {Z : BundlesOfType X (groupMap r) V} (p : t.Push c Z E₀),
    g ≫ ρ.base ≫ Z.hom.map = p.base) (hg' : E₀.hom.map ≫ g ≫ ρ.base = t.base)
  (F : I → FramedPoint E.right) (hF : AreApart fun i => (F i).point) {n : I → ℕ} (hn : ∀ i, 0 < n i)
  (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).HasZeros
    fun i : Σ i, Fin (n i) => (F i.1).point)
  (hs : ∀ i, (F i).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _)
    (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)) (n i))

include hev htor hc' hc hcν hg' hF hn hz hs in
/-- **Modifications with the loops of a push come from a push**: the loops are arcs of the Borel
subgroup times the powers `t ^ (n i • ν)`. -/
theorem exists_iso_pushedPairs_of_hasLoops (m : E₀ ⟶ E) {f : S ⟶ E.right.algebra}
    (hf : g ≫ f = m.right.map)
    {b : (s.modifications ((inducedFunctor X P.borelInclusion).obj E₀.right) g).obj}
    {β : restriction (p := s.partToBase) s.partToCurve
      ((inducedFunctor X P.borelInclusion).obj E.right) f ⟶
        restriction s.partToCurve b.fst.fst (modificationBase b)}
    (hβ : β.torsor.hom ≫ ((inducedFunctor X P.borelInclusion).obj E.right).torsor.pullbackFst _ ≫
      ((inducedFunctor X P.borelInclusion).map m.right).torsor.hom = (modificationMap b).hom)
    {l : I → LoopGroup k H b.fst.fst.algebra}
    (hl : HasLoops β (fun i => (F i).induced P.borelInclusion) l)
    (hh : ∀ i, ∃ h : ArcGroup k (H ⧸ P.borel) b.fst.fst.algebra, loopTorsorClass k H _ (l i) =
      loopTorsorClass k H _ (Points.comap (borelMap P)
        (ArcGroup.toLoopGroup k (H ⧸ P.borel) _ h) * constantLoop k H _ (P.loopPoint (n i • ν)))) :
    ∃ z, Nonempty (b ≅ (ρ.pushedPairs P.borelInclusion hg).obj z) := by
  obtain ⟨o, ho, hcl⟩ := hl
  obtain ⟨z, a, φ, ha, h⟩ := exists_pushes_of_hasClass hev htor hc' hc hcν F hF hz hs
    (⟨β.map.hom, b.fst.fst.torsor, o⟩ : Modification _ (fun i => (F i).point)
      (inducedAlong P.borelInclusion E.right.torsor)) fun i => by
        obtain ⟨h, hh⟩ := hh i
        exact ⟨h, hh ▸ hcl i⟩
  exact ⟨⟨z.1, z.2.precomp m⟩, ρ.nonempty_iso_pushedPairs_of_isPush P.borelInclusion hg hg' F hn hz
    m hf hβ ho z.2 ha φ h⟩

end SatakeTheory.MainEquivalence

end
