import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitArcs
import Canon.Lemmas.MainEquivalence.MovingDivisors.LoopsOverExtensions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ModificationPositions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ProductValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushesOfLoops
import Canon.Lemmas.MainEquivalence.Push.SectionsOverBase
import Canon.Lemmas.MainEquivalence.Zeros.SmoothZeros

/-!
# Modifications that do not come from a push

Let `s` be a section of a line over a family `S`, with ordered zeros, and let `q` be a modification
at these zeros of a bundle that is induced from a Borel subgroup. If the loops of `q` all lie in the
orbits of the multiples of a cocharacter, then `q` is the modification of a push. So if `q` is
nowhere the modification of a push, then everywhere some loop is off its orbit.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_pushedPairs_of_orbitPoint`: loops in the orbits.
* `SatakeTheory.MainEquivalence.exists_isEmpty_orbitPoint_hom`: loops off the orbits.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.OneLabel LanglandsTheory.BunPicard DerivedGeometry.ClassicalPrestack
open PartialBundle

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  {P : BorelTorus k H Λ} (R : RootDecomposition P.torus D.P) (hD : D.torus = P.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {ν₁ ν₂ : Λ →+ ℤ}

include R hD hev hpos in
/-- Translates of the loops of an orbit are arcs of the Borel subgroup. -/
theorem exists_arc_of_translated_orbitPoint {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    {l : LoopGroup k H A} {n : ℕ} {z} (φ : (orbitPoint D b (fun i => D.P.root' i (n • ν₁))
      (n • (ν₂ - ν₁))).obj z ⟶ (⟨B, fun _ => (DiscChange.ofUnit f 1).loops H ((constantLoop k H A
        (P.loopPoint (n • ν₁)))⁻¹ * l)⟩ : FramedChain k H 1)) :
    ∃ a : ArcGroup k (H ⧸ P.borel) B, loopTorsorClass k H B ((DiscChange.ofUnit f 1).loops H l) =
      loopTorsorClass k H B (Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) B a) *
        constantLoop k H B (P.loopPoint (n • ν₂))) := by
  obtain ⟨x, hx⟩ := exists_arc_of_orbitPoint hev hD R hpos φ
  refine ⟨x, ?_⟩
  rwa [map_mul, map_inv, (DiscChange.loops_ofUnit_one _ _).trans (map_constantLoop k H _ _),
    mul_inv_cancel_left, ← smul_add, add_sub_cancel] at hx

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} {c : Contraction P.borelGroup}
  {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' (groupMap r))
  (hcν : c.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₂).comp P.torusRestriction))
  {V V₀ : BunPoint X P.torusGroup} {t : TypePush c' V V₀} [IsIso t.base] {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (ρ : t.SectionMap s) [IsIso ρ.base] {E₀ E : BundlesOfType X (groupMap r) V₀}
  {g : E₀.right.algebra ⟶ S} (hg : ∀ {Z : BundlesOfType X (groupMap r) V} (p : t.Push c Z E₀),
    g ≫ ρ.base ≫ Z.hom.map = p.base) (hg' : E₀.hom.map ≫ g ≫ ρ.base = t.base)
  {m : E₀ ⟶ E} {f : S ⟶ E.right.algebra} (hf : g ≫ f = m.right.map)
  {J : Type u} [Fintype J] {G : J → FramedPoint E.right} {n : J → ℕ}

section Modifications

variable {q q' : (s.modifications ((inducedFunctor X P.borelInclusion).obj E₀.right) g).obj}
  {β : restriction (p := s.partToBase) s.partToCurve
      ((inducedFunctor X P.borelInclusion).obj E.right) f ⟶
    restriction s.partToCurve q.fst.fst (modificationBase q)}
  (hβ : β.torsor.hom ≫ ((inducedFunctor X P.borelInclusion).obj E.right).torsor.pullbackFst _ ≫
    ((inducedFunctor X P.borelInclusion).map m.right).torsor.hom = (modificationMap q).hom)
  (hG : AreApart fun j => (G j).point) {l : J → LoopGroup k H q.fst.fst.algebra}
  (hl : HasLoops β (fun j => (G j).induced P.borelInclusion) l) (hn : ∀ j, 0 < n j)

include R hD hev hpos hc' hc hcν hg' hf hβ hG hl hn

/-- **Modifications with all loops in the orbits** come from a push. -/
theorem exists_iso_pushedPairs_of_orbitPoint
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros
      fun i : Σ j, Fin (n j) => (G i.1).point)
    (hs : ∀ j, (G j).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _)
      (s.pullback (X ◁ (algSpec (.of k)).map f.op)) (n j)) (μ : q ⟶ q')
    (h : ∀ j, ∃ z, Nonempty
      ((orbitPoint D b (fun i => D.P.root' i (n j • ν₁)) (n j • (ν₂ - ν₁))).obj z ⟶
        (⟨q'.fst.fst.algebra, fun _ => (DiscChange.ofUnit μ.fst.fst.map 1).loops H
          ((constantLoop k H _ (P.loopPoint (n j • ν₁)))⁻¹ * l j)⟩ : FramedChain k H 1))) :
    ∃ z, Nonempty (q' ≅ (ρ.pushedPairs P.borelInclusion hg).obj z) := by
  obtain ⟨e, he⟩ := ρ.exists_mapOver hg' m hf
  have hs' := fun j => (hs j).of_mapOver (s' := t.sec.pullback _)
    (e.lift (.ofPullback ℓ _) (𝟙 _) (Category.id_comp _)) ((congrArg (_ ≫ ·) he.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.toFun) (e.lift_hom_fst ..))))
  have hz' := hz.of_mapOver (t' := t.sec.pullback _) rfl (.ofPullback ℓ _) e rfl he
  have hb := modificationBase_comp μ
  have hβ' : (β ≫ restrictionMap s.partToCurve μ.fst.fst hb).torsor.hom ≫
      ((inducedFunctor X P.borelInclusion).obj E.right).torsor.pullbackFst _ ≫
        ((inducedFunctor X P.borelInclusion).map m.right).torsor.hom = (modificationMap q').hom :=
    (Category.assoc (restrictionMap s.partToCurve μ.fst.fst hb).torsor.hom
      β.torsor.hom _).trans ((congrArg (_ ≫ ·) hβ).trans (restrictBundles_map_modificationMap μ))
  have hl' := hl.comp_restrictionMap μ.fst.fst hb
  exact exists_iso_pushedPairs_of_hasLoops hev hD hc' hc hcν ρ hg hg' G hG hn hz' hs' m hf hβ' hl'
    fun j => (h j).elim fun _ ⟨ψ⟩ => exists_arc_of_translated_orbitPoint R hD hev hpos _ ψ

end Modifications

variable {L : StackLine (bunStack X (hopfGroup k H))}
  {q : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
    (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H))
      (s.partBundle ((inducedFunctor X P.borelInclusion).obj E₀.right) g))).obj}
  {β : restriction (p := s.partToBase) s.partToCurve
      ((inducedFunctor X P.borelInclusion).obj E.right) f ⟶
    restriction s.partToCurve q.fst.point.fst (rootStructure q.fst)}
  (hβ : β.torsor.hom ≫ ((inducedFunctor X P.borelInclusion).obj E.right).torsor.pullbackFst _ ≫
    ((inducedFunctor X P.borelInclusion).map m.right).torsor.hom =
      (PartialBundle.Hom.torsor (pairArrow q)).hom ≫
        (s.partBundleFst ((inducedFunctor X P.borelInclusion).obj E₀.right) g).hom)
  (hG : AreApart fun j => (G j).point) {l : J → LoopGroup k H q.fst.point.fst.algebra}
  (hl : HasLoops β (fun j => (G j).induced P.borelInclusion) l) (hn : ∀ j, 0 < n j)

include R hD hev hpos hc' hc hcν hg' hf hβ hG hl hn

/-- **Some loop is off its orbit**, if a modification does not come from a push. -/
theorem exists_isEmpty_orbitPoint_hom
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros
      fun i : Σ j, Fin (n j) => (G i.1).point)
    (hs : ∀ j, (G j).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _)
      (s.pullback (X ◁ (algSpec (.of k)).map f.op)) (n j))
    {a : (s.modifications ((inducedFunctor X P.borelInclusion).obj E₀.right) g).obj}
    (μ : a ⟶ (mapFirst (squareRootGerbeProj _) (restrictBundles s.partToBase _ s.partToCurve) _).obj
      q) (ha : ∀ w, (a ⟶ (ρ.pushedPairs P.borelInclusion hg).obj w) →
        _root_.IsReduced w.1.right.algebra → ¬ Nontrivial w.1.right.algebra)
    {B : CommAlgCat.{u} k} (φ : q.fst.point.fst.algebra ⟶ B) [Nontrivial B] [_root_.IsReduced B] :
    ∃ j, ∀ z, IsEmpty
      ((orbitPoint D b (fun i => D.P.root' i (n j • ν₁)) (n j • (ν₂ - ν₁))).obj z ⟶
        (⟨B, fun _ => (DiscChange.ofUnit φ 1).loops H ((constantLoop k H _
          (P.loopPoint (n j • ν₁)))⁻¹ * l j)⟩ : FramedChain k H 1)) := by
  by_contra! h
  let W := s.modifications ((inducedFunctor X P.borelInclusion).obj E₀.right) g
  let q₀ : W.obj := (mapFirst (squareRootGerbeProj _)
    (restrictBundles s.partToBase _ s.partToCurve) _).obj q
  obtain ⟨q', ν, hν⟩ := W.exists_lift q₀ φ
  obtain rfl : q'.fst.fst.algebra = B := @IsHomLift.codomain_eq _ _ _ _ W.p _ _ _ _ φ ν hν
  obtain rfl : φ = ν.fst.fst.map := @IsHomLift.eq_of_isHomLift _ _ _ _ W.p q₀ q' φ ν hν
  obtain ⟨z, ⟨ε⟩⟩ := exists_iso_pushedPairs_of_orbitPoint R hD hev hpos hc' hc hcν ρ hg hg' hf
    (q := q₀) hβ hG hl hn hz hs ν h
  let i : q'.fst.fst.algebra ≃ₐ[k] z.1.right.algebra := CommAlgCat.algEquivOfIso (W.p.mapIso ε)
  exact ha z (μ ≫ ν ≫ ε.hom) (isReduced_of_injective i.symm i.symm.injective)
    i.symm.toEquiv.nontrivial

end SatakeTheory.MainEquivalence

end
