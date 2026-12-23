import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LoopsOffOrbits
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.UniversalPairLoops
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.UniversalPushes

/-!
# Universal pairs over families off a part

Let two pushes of bundles for a Borel subgroup be given, along the same section of a line, and a
family of modifications with no points in the part of the second push. Over an extension of the
family the pairs with the first push are a product of orbits with an affine space; the function of
the first push is there a sum of the characters of the orbits, and at every point some loop of the
family is off the orbit that belongs to the second push.

## Main results

* `SatakeTheory.MainEquivalence.exists_universalPair`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry LanglandsSpectral HopfAlgebra SatakeTheory.OneLabel ClassicalLanglands
open LanglandsStatement MainEquivalence LanglandsTheory.BunPicard DerivedGeometry.ClassicalPrestack
open PartialBundle

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **The universal pair over a family off a part.** Over an extension `q` of the family `a` the
pairs with the first push are the product of an affine space with the orbits of the multiples of the
first cocharacter, at the zeros of the section; the loops of the pairs are the universal loops of
these orbits, moved by the loops `h` of the family. -/
theorem exists_universalPair
    {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) [Algebra.Smooth k H]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Finite ι]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base} {P : Pinning k H Λ}
    (R : RootDecomposition P.toBorelTorus.torus D.P) (hD : D.torus = P.torus)
    (hb : P.HasBasedRootDatum D.P b) (hroot : D.root = R.rootCurve)
    (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hpos : P.toBorelTorus.positiveRoots = D.P.root '' {i | b.IsPos i})
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {θ : X.left.Modules}
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} (hF : IsRhoTorsor P.toBorelTorus θ F)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.toBorelTorus.productHom)
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hχ : IsRootCharacter P F χ) {c₁ c₂ : Contraction P.toBorelTorus.borelGroup}
    {c₁' c₂' : Contraction P.toBorelTorus.torusGroup} (hc₁' : c₁'.act = snd _ _)
    (hc₂' : c₂'.act = snd _ _) (hc₁ : c₁.IsCompatible c₁' (groupMap r))
    (hc₂ : c₂.IsCompatible c₂' (groupMap r)) {ν₁ ν₂ : Λ →+ ℤ}
    (hcν₁ : c₁.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₁).comp
      P.toBorelTorus.torusRestriction))
    (hcν₂ : c₂.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₂).comp
      P.toBorelTorus.torusRestriction))
    {V₀ V₁ V₂ : BunPoint X P.toBorelTorus.torusGroup} (v : constantType F ⟶ V₁)
    {t₁ : TypePush c₁' V₁ V₀} {t₂ : TypePush c₂' V₂ V₀} [IsIso t₁.base] [IsIso t₂.base]
    {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {m : ℕ} (hs : s.HasDegree m) (r₁ : t₁.SectionMap s) (r₂ : t₂.SectionMap s) [IsIso r₁.base]
    [IsIso r₂.base] {E₀ : BundlesOfType X (groupMap r) V₀} {g : E₀.right.algebra ⟶ S}
    (hg₁ : ∀ {E : BundlesOfType X (groupMap r) V₁} (p : t₁.Push c₁ E E₀),
      g ≫ r₁.base ≫ E.hom.map = p.base)
    (hg₂ : ∀ {E : BundlesOfType X (groupMap r) V₂} (p : t₂.Push c₂ E E₀),
      g ≫ r₂.base ≫ E.hom.map = p.base)
    (hg₁' : E₀.hom.map ≫ g ≫ r₁.base = t₁.base) (hg₂' : E₀.hom.map ≫ g ≫ r₂.base = t₂.base)
    {L : StackLine (bunStack X (hopfGroup k H))}
    {Rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : Rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    {z₀ : (t₁.pushPrestack c₁ E₀).obj} (hz₀ : IsFreeAtlas (t₁.pushPrestack c₁ E₀).p z₀)
    (hν : ∀ j ∈ b.support, 0 < D.P.root' j ν₁) {n₀ : ℕ} {x₀ : Fin n₀ → z₀.1.right.algebra}
    (hx₀ : BunUnipotent.IsFreeExtension (r₁.base ≫ z₀.1.hom.map) x₀)
    {a : (s.modifications ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E₀.right) g).obj}
    [Algebra.Smooth k a.fst.fst.algebra] [IsDomain a.fst.fst.algebra]
    (ha : ∀ w, (a ⟶ (r₂.pushedPairs P.toBorelTorus.borelInclusion hg₂).obj w) →
      _root_.IsReduced w.1.right.algebra → ¬ Nontrivial w.1.right.algebra) :
    ∃ (q : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
        (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle
          ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E₀.right) g))).obj)
      (μ : a ⟶ (mapFirst (squareRootGerbeProj _)
        (restrictBundles s.partToBase _ s.partToCurve) _).obj q)
      (c : FamilyProduct q (r₁.rootedPair hg₁ i z₀)) (J : Type u) (_ : Fintype J) (n : J → ℕ)
      (G : J → FramedPoint q.fst.point.fst) (h : J → LoopGroup k H q.fst.point.fst.algebra) (d : ℕ)
      (e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (fun i => D.P.root' i (n j • ν₁))
        (0 : Λ →+ ℤ)) (MvPolynomial (Fin d) q.fst.point.fst.algebra)) ≅
          c.pair.fst.point.fst.algebra) (φ : q.fst.point.fst.algebra),
      Algebra.Smooth k q.fst.point.fst.algebra ∧ IsDomain q.fst.point.fst.algebra ∧
      Function.Injective μ.fst.fst.map.hom ∧ (∀ j, 0 < n j) ∧
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k q.fst.point.fst.algebra _) ≫ e.hom =
        c.left.fst.point.fst.map ∧
      AreApart (fun j => (G j).point) ∧
      (s.pullback (X ◁ (algSpec (.of k)).map (rootStructure q.fst).op)).HasZeros
        (fun i : Σ j, Fin (n j) => (G i.1).point) ∧
      PartialBundle.HasLoops (secondArrow s (w := c.pair) c.left.fst) G (fun j =>
        ((DiscChange.ofUnit (c.left.fst.point.fst.map ≫ c.pair.iso.hom.map) 1).loops H (h j))⁻¹ *
          (DiscChange.ofUnit (CommAlgCat.ofHom ((MvPolynomial.rename (R := MvPolynomial (Fin d)
            q.fst.point.fst.algebra) (Sigma.mk j)).restrictScalars k) ≫ e.hom ≫ c.pair.iso.hom.map)
              1).loops H (D.orbitLoop b (fun i => D.P.root' i (n j • ν₁)) 0 _)) ∧
      c.fromRight ((i.inv.app z₀.1.right).map
        (lineValue χ ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj z₀.1)))) =
        e.hom (MvPolynomial.C (MvPolynomial.C φ) + ∑ j, MvPolynomial.rename (Sigma.mk j)
          (D.residueCharacter b (fun i => D.P.root' i (n j • ν₁)) 0 _)) ∧
      ∀ {B : CommAlgCat.{u} k} (f : q.fst.point.fst.algebra ⟶ B), Nontrivial B →
        _root_.IsReduced B → ∃ j, ∀ z, IsEmpty
          ((orbitPoint D b (fun i => D.P.root' i (n j • ν₁)) (n j • (ν₂ - ν₁))).obj z ⟶
            (⟨B, fun _ => (DiscChange.ofUnit f 1).loops H (h j)⟩ : FramedChain k H 1)) := by
  refine (exists_universalPush_of_family (L := L) hG R hD hb hroot hev hpos hlpos hθω
      hF hinj hr hχ hc₁' hc₁ hcν₁ v hs r₁ hg₁' hν a).elim fun q h => h.elim fun μ h => h.elim
        fun E h => h.elim fun m' h => h.elim fun f h => h.elim fun β h => h.elim fun J h => h.elim
          fun _ h => h.elim fun n h => h.elim fun G h => h.elim fun l h => h.elim fun y h => h.elim
            fun e h => h.elim fun o h => h.elim fun φ h => ?_
  obtain ⟨⟨_, _, hμ⟩, ⟨hf, _, hβ⟩, ⟨hn, hG', hz, hn', hl⟩, he, hy, ho, hy', hφ⟩ := h
  refine (exists_pair_of_universalPush hinj hr v r₁ hg₁ hg₁' i hz₀ hf hβ hl hx₀ e he hy ho hy'
    hφ).elim fun c h => h.elim fun K h => h.elim fun d h => h.elim fun e' h => ?_
  obtain ⟨hK, he', hloops, hchar⟩ := h
  have h₁ : AreApart fun j => (K j).point := by
    rw [funext hK]
    exact hG'.map β.map
  have h₂ : (s.pullback (X ◁ (algSpec (.of k)).map (rootStructure q.fst).op)).HasZeros
      fun i : Σ j, Fin (n j) => (K i.1).point := by
    rw [funext fun i : Σ j, Fin (n j) => hK i.1]
    exact hasZeros_comp β.base_map hz
  exact ⟨q, μ, c, J, _, n, K, fun j => (constantLoop k H _
    (P.toBorelTorus.loopPoint (n j • ν₁)))⁻¹ * l j, d, e', β.map φ, ‹_›, ‹_›, hμ, hn, he', h₁, h₂,
    hloops, hchar, fun {B} f' h h' => exists_isEmpty_orbitPoint_hom R hD hev hpos hc₂' hc₂ hcν₂ r₂
      hg₂ hg₂' hf hβ hG' hl hn hz hn' μ ha f'⟩

end SatakeTheory.MainEquivalence
