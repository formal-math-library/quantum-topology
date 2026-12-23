import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PairCharacter
import Canon.Lemmas.MainEquivalence.CasselmanShalika.UniversalPushes
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LoopsOverBaseChanges
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedFamilies
import Canon.Lemmas.MainEquivalence.Push.SectionsOverBase

/-!
# The universal push over an extension of a family

Let a smooth family of bundles for a reductive group agree with a given bundle for a Borel subgroup
where a section of a line has no zeros. After an extension of the base, the zeros of the section do
not meet, the family is given by loops at framed points over them, and the bundles for the Borel
subgroup with a push to the given bundle are a tuple of universal points of Whittaker orbits. The
root character is on these a constant plus the sum of the residue characters.

## Main results

* `SatakeTheory.MainEquivalence.exists_universalPush_baseChange`: the universal push.
* `SatakeTheory.MainEquivalence.exists_universalPush_of_family`: the same for a family.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.OneLabel SatakeTheory.OpenWindow
open LanglandsTheory.BunPicard (inducedFunctor inducedAlong)
open DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence PartialBundle

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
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
  (hχ : IsRootCharacter P F χ)

variable {c₁ : Contraction P.toBorelTorus.borelGroup}
  {c₁' : Contraction P.toBorelTorus.torusGroup} (hc₁' : c₁'.act = snd _ _)
  (hc₁ : c₁.IsCompatible c₁' (groupMap r)) {ν₁ : Λ →+ ℤ}
  (hcν₁ : c₁.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₁).comp
    P.toBorelTorus.torusRestriction))
  {V₀ V₁ : BunPoint X P.toBorelTorus.torusGroup} (v : constantType F ⟶ V₁)
  {t₁ : TypePush c₁' V₁ V₀} [IsIso t₁.base]

variable {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  {m : ℕ} (hs : s.HasDegree m) (r₁ : t₁.SectionMap s) [IsIso r₁.base]
  {E₀ : BundlesOfType X (groupMap r) V₀} {g : E₀.right.algebra ⟶ S}
  (hg₁' : E₀.hom.map ≫ g ≫ r₁.base = t₁.base)

include hG R hD hb hlpos hθω hF hχ hc₁' hc₁ hcν₁ r₁ hg₁' in
/-- Framed points of a base change of a bundle at the zeros of a section, with orders, and the
character on the bundles with a push to it. -/
theorem exists_framedPoints_baseChange {A : CommAlgCat.{u} k} [Algebra.FiniteType k A] [IsDomain A]
    (f₁ : S ⟶ A) {J : Type u} [Fintype J] {y : J → (testScheme A ⟶ X)} (hy : AreApart y) {n : J → ℕ}
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map f₁.op)).HasZeros fun i : Σ j, Fin (n j) => y i.1) :
    ∃ (E : BundlesOfType X (groupMap r) V₀) (m : E₀ ⟶ E) (ψ : A ⟶ E.right.algebra)
      (G : J → FramedPoint E.right),
      (g ≫ f₁ ≫ ψ = m.right.map ∧ Algebra.Smooth k E.right.algebra ∧ IsDomain E.right.algebra ∧
        Function.Injective ψ.hom) ∧ (∀ j, (G j).point = testHom ψ ≫ y j) ∧
      (∀ j, (G j).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _) (t₁.sec.pullback
        (X ◁ (algSpec (.of k)).map (inv t₁.base ≫ E.hom.map).op)) (n j)) ∧
      ∀ (z : (t₁.pushes c₁ E).Elements)
        (e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (fun i => D.P.root' i (n j • ν₁))
          (0 : Λ →+ ℤ)) E.right.algebra) ≅ z.1.right.algebra)
        (a : MapOver (graphsComplementι (paramTuple (fun j => (G j).point) z.2.base.hom))
          (E.right.torsor.pullback (offToBase _ z.2.base.hom)) z.1.right.torsor),
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k E.right.algebra _) ≫ e.hom = z.2.base →
        z.2.map.IsOffMap _ a →
        (∀ j, ((G j).induced P.toBorelTorus.borelInclusion).HasClass
          ((⟨z.2.base.hom, z.1.right.torsor, a⟩ : Modification _ (fun j => (G j).point)
            E.right.torsor).induced P.toBorelTorus.borelInclusion)
          (loopTorsorClass k H _ (constantLoop k H _ (P.toBorelTorus.loopPoint (n j • ν₁)) *
            pointsMap k H (LaurentSeries.mapCoeffAlgHom (e.hom.hom.comp
              ((MvPolynomial.rename (Sigma.mk j)).restrictScalars k)))
                (D.orbitLoop b (fun i => D.P.root' i (n j • ν₁)) 0 E.right.algebra)))) →
        ∃ φ : E.right.algebra,
          lineValue χ ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj z.1)) =
            e.hom (.C φ + ∑ j, MvPolynomial.rename (Sigma.mk j)
              (D.residueCharacter b (fun i => D.P.root' i (n j • ν₁)) 0 E.right.algebra)) := by
  let φ₁ : E₀.right ⟶ (⟨A, E₀.right.torsor.pullback (X ◁ (algSpec (.of k)).map (g ≫ f₁).op)⟩ :
    BunPoint X P.toBorelTorus.borelGroup) := { map := g ≫ f₁, torsor := .ofPullback _ _ }
  let E₁ : BundlesOfType X (groupMap r) V₀ :=
    StructuredArrow.mk (E₀.hom ≫ (inducedFunctor X (groupMap r)).map φ₁)
  let m₁ : E₀ ⟶ E₁ := StructuredArrow.homMk φ₁ rfl
  obtain ⟨e₁, he₁⟩ := r₁.exists_mapOver hg₁' m₁ (f := f₁) rfl
  have hz₁ : (t₁.sec.pullback (X ◁ (algSpec (.of k)).map
      (inv t₁.base ≫ E₁.hom.map).op)).HasZeros fun i : Σ j, Fin (n j) => y i.1 :=
    hz.of_mapOver rfl (.ofPullback ℓ _) e₁ rfl he₁
  have : Algebra.FiniteType k E₁.right.algebra := ‹Algebra.FiniteType k A›
  have : IsDomain E₁.right.algebra := ‹IsDomain A›
  refine (hχ.exists_framedPoints hG hD hb hlpos hθω hF hinj hr v R hc₁' hc₁ hcν₁ t₁ E₁ hy
    hz₁).elim fun E h => h.elim fun m₂ h => h.elim fun G h => ?_
  exact ⟨E, m₁ ≫ m₂, m₂.right.map, G, ⟨(Category.assoc _ _ _).symm, h.1, h.2.1, h.2.2.1⟩,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H] in
include r₁ hg₁' in
/-- Zeros and orders of a section and of the section of a type. -/
theorem hasZeros_of_baseChange {A : CommAlgCat.{u} k} {f₁ : S ⟶ A} {J : Type u}
    [Fintype J] {y : J → (testScheme A ⟶ X)} {n : J → ℕ}
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map f₁.op)).HasZeros fun i : Σ j, Fin (n j) => y i.1)
    {E : BundlesOfType X (groupMap r) V₀} {m : E₀ ⟶ E} {ψ : A ⟶ E.right.algebra}
    {G : J → FramedPoint E.right} (hψ : g ≫ f₁ ≫ ψ = m.right.map)
    (hG : ∀ j, (G j).point = testHom ψ ≫ y j)
    (hn : ∀ j, (G j).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _) (t₁.sec.pullback
      (X ◁ (algSpec (.of k)).map (inv t₁.base ≫ E.hom.map).op)) (n j)) :
    (s.pullback (X ◁ (algSpec (.of k)).map (f₁ ≫ ψ).op)).HasZeros
        (fun i : Σ j, Fin (n j) => (G i.1).point) ∧
      (t₁.sec.pullback (X ◁ (algSpec (.of k)).map (inv t₁.base ≫ E.hom.map).op)).HasZeros
        (fun i : Σ j, Fin (n j) => (G i.1).point) ∧
      ∀ j, (G j).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _)
        (s.pullback (X ◁ (algSpec (.of k)).map (f₁ ≫ ψ).op)) (n j) := by
  obtain ⟨e₁, he₁⟩ := r₁.exists_mapOver hg₁' m (f := f₁ ≫ ψ) hψ
  have hz₁ : (s.pullback (X ◁ (algSpec (.of k)).map (f₁ ≫ ψ).op)).HasZeros
      fun i : Σ j, Fin (n j) => (G i.1).point := by
    rw [funext fun i : Σ j, Fin (n j) => hG i.1]
    exact hasZeros_comp rfl hz
  refine ⟨hz₁, hz₁.of_mapOver rfl (.ofPullback ℓ _) e₁ rfl he₁, fun j => (hn j).of_mapOver
    ((MapOver.ofPullback ℓ _).lift e₁ (𝟙 _) (Category.id_comp _)) ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.toFun)
    (MapOver.lift_hom_fst _ _ _ _)).trans he₁)

include hG R hD hb hroot hev hpos hlpos hθω hF hχ hc₁' hc₁ hcν₁ r₁ hg₁' in
/-- **The universal push of a base change** of a bundle along a section with given zeros. -/
theorem exists_universalPush_baseChange (hν : ∀ j ∈ b.support, 0 < D.P.root' j ν₁)
    {A : CommAlgCat.{u} k} [Algebra.FiniteType k A] [IsDomain A] (f₁ : S ⟶ A) {J : Type u}
    [Fintype J] {y : J → (testScheme A ⟶ X)} (hy : AreApart y) {n : J → ℕ} (hn : ∀ j, 0 < n j)
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map f₁.op)).HasZeros fun i : Σ j, Fin (n j) => y i.1) :
    ∃ (E : BundlesOfType X (groupMap r) V₀) (m : E₀ ⟶ E) (ψ : A ⟶ E.right.algebra)
      (G : J → FramedPoint E.right) (z : (t₁.pushes c₁ E).Elements)
      (e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (fun i => D.P.root' i (n j • ν₁))
        (0 : Λ →+ ℤ)) E.right.algebra) ≅ z.1.right.algebra)
      (o : MapOver (graphsComplementι (paramTuple (fun j => (G j).point) z.2.base.hom))
        (E.right.torsor.pullback (offToBase _ z.2.base.hom)) z.1.right.torsor)
      (φ : E.right.algebra),
      (g ≫ f₁ ≫ ψ = m.right.map ∧ Algebra.Smooth k E.right.algebra ∧ IsDomain E.right.algebra ∧
        Function.Injective ψ.hom) ∧
      ((∀ j, (G j).point = testHom ψ ≫ y j) ∧ (AreApart fun j => (G j).point) ∧
        (s.pullback (X ◁ (algSpec (.of k)).map (f₁ ≫ ψ).op)).HasZeros
          (fun i : Σ j, Fin (n j) => (G i.1).point) ∧
        ∀ j, (G j).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _)
          (s.pullback (X ◁ (algSpec (.of k)).map (f₁ ≫ ψ).op)) (n j)) ∧
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k E.right.algebra _) ≫ e.hom = z.2.base ∧
      (∀ z' : (t₁.pushes c₁ E).Elements, Algebra.FiniteType k z'.1.right.algebra →
        _root_.IsReduced z'.1.right.algebra → Nonempty (Unique (z ⟶ z'))) ∧
      z.2.map.IsOffMap _ o ∧
      (∀ j, ((G j).induced P.toBorelTorus.borelInclusion).HasClass
        ((⟨z.2.base.hom, z.1.right.torsor, o⟩ : Modification _ (fun j => (G j).point)
          E.right.torsor).induced P.toBorelTorus.borelInclusion)
        (loopTorsorClass k H _ (constantLoop k H _ (P.toBorelTorus.loopPoint (n j • ν₁)) *
          HopfAlgebra.pointsMap k H (LaurentSeries.mapCoeffAlgHom (e.hom.hom.comp
            ((MvPolynomial.rename (Sigma.mk j)).restrictScalars k)))
              (D.orbitLoop b (fun i => D.P.root' i (n j • ν₁)) 0 E.right.algebra)))) ∧
      lineValue χ ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj z.1)) =
        e.hom (.C φ + ∑ j, MvPolynomial.rename (Sigma.mk j)
          (D.residueCharacter b (fun i => D.P.root' i (n j • ν₁)) 0 E.right.algebra)) := by
  refine (exists_framedPoints_baseChange hG R hD hb hlpos hθω hF hinj hr hχ hc₁' hc₁ hcν₁ v r₁ hg₁'
    f₁ hy hz).elim fun E h => h.elim fun m h => h.elim fun ψ h => h.elim fun G h => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨hz₁, hz₂, hs₁⟩ := hasZeros_of_baseChange r₁ hg₁' hz h₁.1 h₂ h₃
  have hG₁ : AreApart fun j => (G j).point := by
    rw [funext h₂]
    exact hy.map ψ
  refine (exists_universal_pushes hev hD hc₁' hc₁ hcν₁ G hG₁ hz₂ h₃ R hroot hlpos hpos hG hr hν
    hn).elim fun z h => h.elim fun e h => h.elim fun o h => ?_
  exact (h₄ z e o h.1 h.2.2.1 h.2.2.2).elim fun φ hφ => ⟨E, m, ψ, G, z, e, o, φ, h₁,
    ⟨h₂, hG₁, hz₁, hs₁⟩, h.1, h.2.1, h.2.2.1, h.2.2.2, hφ⟩

variable {L : StackLine (bunStack X (hopfGroup k H))}

include hG R hD hb hroot hev hpos hlpos hθω hF hχ hc₁' hc₁ hcν₁ hs r₁ hg₁' in
/-- **G.a** The universal push over an extension of a family. -/
theorem exists_universalPush_of_family
    (hν : ∀ j ∈ b.support, 0 < D.P.root' j ν₁)
    (a : (s.modifications ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E₀.right) g).obj)
    [Algebra.Smooth k a.fst.fst.algebra] [IsDomain a.fst.fst.algebra] :
    ∃ (q : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H))
        (s.partBundle ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E₀.right) g))).obj)
      (μ : a ⟶ (mapFirst (squareRootGerbeProj _) (restrictBundles s.partToBase _ s.partToCurve)
        _).obj q) (E : BundlesOfType X (groupMap r) V₀) (m : E₀ ⟶ E) (f : S ⟶ E.right.algebra)
      (β : restriction (p := s.partToBase) s.partToCurve
          ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E.right) f ⟶
        restriction s.partToCurve q.fst.point.fst (rootStructure q.fst))
      (J : Type u) (_ : Fintype J) (n : J → ℕ) (G : J → FramedPoint E.right)
      (l : J → LoopGroup k H q.fst.point.fst.algebra) (y : (t₁.pushes c₁ E).Elements)
      (e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (fun i => D.P.root' i (n j • ν₁))
        (0 : Λ →+ ℤ)) E.right.algebra) ≅ y.1.right.algebra)
      (o : MapOver (graphsComplementι (paramTuple (fun j => (G j).point) y.2.base.hom))
        (E.right.torsor.pullback (offToBase _ y.2.base.hom)) y.1.right.torsor)
      (φ : E.right.algebra),
      (Algebra.Smooth k q.fst.point.fst.algebra ∧ IsDomain q.fst.point.fst.algebra ∧
        Function.Injective μ.fst.fst.map.hom) ∧
      (g ≫ f = m.right.map ∧ IsIso β.map ∧
        β.torsor.hom ≫ ((inducedFunctor X P.toBorelTorus.borelInclusion).obj
            E.right).torsor.pullbackFst _ ≫
          ((inducedFunctor X P.toBorelTorus.borelInclusion).map m.right).torsor.hom =
            (PartialBundle.Hom.torsor (pairArrow q)).hom ≫ (s.partBundleFst
              ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E₀.right) g).hom) ∧
      ((∀ j, 0 < n j) ∧ (AreApart fun j => (G j).point) ∧
        (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros
          (fun i : Σ j, Fin (n j) => (G i.1).point) ∧
        (∀ j, (G j).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _)
          (s.pullback (X ◁ (algSpec (.of k)).map f.op)) (n j)) ∧
        HasLoops β (fun j => (G j).induced P.toBorelTorus.borelInclusion) l) ∧
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k E.right.algebra _) ≫ e.hom = y.2.base ∧
      (∀ y' : (t₁.pushes c₁ E).Elements, Algebra.FiniteType k y'.1.right.algebra →
        _root_.IsReduced y'.1.right.algebra → Nonempty (Unique (y ⟶ y'))) ∧
      y.2.map.IsOffMap _ o ∧
      (∀ j, ((G j).induced P.toBorelTorus.borelInclusion).HasClass
        ((⟨y.2.base.hom, y.1.right.torsor, o⟩ : Modification _ (fun j => (G j).point)
          E.right.torsor).induced P.toBorelTorus.borelInclusion)
        (loopTorsorClass k H _ (constantLoop k H _ (P.toBorelTorus.loopPoint (n j • ν₁)) *
          HopfAlgebra.pointsMap k H (LaurentSeries.mapCoeffAlgHom (e.hom.hom.comp
            ((MvPolynomial.rename (Sigma.mk j)).restrictScalars k)))
              (D.orbitLoop b (fun i => D.P.root' i (n j • ν₁)) 0 E.right.algebra)))) ∧
      lineValue χ ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj y.1)) =
        e.hom (.C φ + ∑ j, MvPolynomial.rename (Sigma.mk j)
          (D.residueCharacter b (fun i => D.P.root' i (n j • ν₁)) 0 E.right.algebra)) := by
  refine (exists_rooted_family (L := L) hs a).elim fun q₀ h => h.elim fun μ₀ h => h.elim fun J h =>
    h.elim fun _ h => h.elim fun n h => h.elim fun y h => ?_
  obtain ⟨_, _, hμ₀, hn, hy, hz, hτ⟩ := h
  refine (exists_universalPush_baseChange hG R hD hb hroot hev hpos hlpos hθω hF hinj hr hχ hc₁' hc₁
    hcν₁ v r₁ hg₁' hν (rootStructure q₀.fst) hy hn hz).elim fun E h => h.elim fun m h => h.elim
      fun ψ h => h.elim fun G h => h.elim fun z h => h.elim fun e h => h.elim fun o h => h.elim
        fun φ h => ?_
  refine (exists_pair_hasLoops ((inducedFunctor X P.toBorelTorus.borelInclusion).map m.right) q₀
    (ψ := ψ) h.1.1 hτ (G := fun j => (G j).induced P.toBorelTorus.borelInclusion) h.2.1.1 h.2.1.2.1
    h.2.1.2.2.1).elim fun q h' => h'.elim fun l h' => h'.elim fun β h' => h'.elim fun w h' => ?_
  let ε : E.right.algebra ≃ₐ[k] q.fst.point.fst.algebra :=
    CommAlgCat.algEquivOfIso (@asIso _ _ E.right.algebra q.fst.point.fst.algebra β.map h'.1)
  have : Algebra.Smooth k E.right.algebra := h.1.2.1
  have : IsDomain E.right.algebra := h.1.2.2.1
  have hμ : (μ₀ ≫ (mapFirst (squareRootGerbeProj _) (restrictBundles s.partToBase _ s.partToCurve)
      _).map l).fst.fst.map = μ₀.fst.fst.map ≫ ψ ≫ β.map := congrArg (μ₀.fst.fst.map ≫ ·) h'.2.1
  exact ⟨q, μ₀ ≫ (mapFirst _ _ _).map l, E, m, rootStructure q₀.fst ≫ ψ, β, J, inferInstance, n, G,
    w, z, e, o, φ, ⟨.of_equiv ε, ε.symm.toMulEquiv.isDomain _, by
      rw [hμ]
      exact (ε.injective.comp h.1.2.2.2).comp hμ₀⟩, ⟨h.1.1, h'.1, h'.2.2.1⟩,
    ⟨hn, h.2.1.2.1, h.2.1.2.2.1, h.2.1.2.2.2, h'.2.2.2⟩, h.2.2⟩

end SatakeTheory.MainEquivalence
