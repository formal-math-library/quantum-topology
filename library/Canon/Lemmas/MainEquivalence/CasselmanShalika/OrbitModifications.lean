import Canon.Lemmas.MainEquivalence.CasselmanShalika.HigherPoles
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitProducts
import Canon.Lemmas.MainEquivalence.Hecke.SubgroupClasses
import Canon.Lemmas.MainEquivalence.Push.BaseChangeModifications
import Canon.Lemmas.MainEquivalence.Push.Frames

/-!
# Bundles with a push whose loops are those of the Whittaker orbits

A bundle for a Borel subgroup is a modification of its push at the zeros of the section. Let the
classes of the induced modification for the group be those of the universal loops of the Whittaker
orbits, for some parameters. Then the bundle is a modification of its base change to zero of the
parameters, and the loops of this modification are the universal ones.

## Main results

* `SatakeTheory.MainEquivalence.hasClass_of_induced_borel`: classes for the Borel subgroup.
* `SatakeTheory.MainEquivalence.exists_modification_orbitLoop`: the modification.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement HopfAlgebra
open SatakeTheory.OpenWindow HopfAlgebra.BorelTorus
open AlgebraicGeometry.SchemeTorsor (MapOver)
open TensorProduct KaehlerDifferential
open LaurentSeries (mapCoeffAlgHom)
open scoped LaurentSeries

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The translation by a multiple of a cocharacter is a power of one of the Borel subgroup. -/
theorem constantLoop_loopPoint_nsmul (P : BorelTorus k H Λ) (ν : Λ →+ ℤ) (n : ℕ)
    (A : CommAlgCat.{u} k) : constantLoop k H A (P.loopPoint (n • ν)) =
      subgroupPoints P.borel (constantLoop k (H ⧸ P.borel) A (AffineGrassmannian.tPow k
        (H ⧸ P.borel) ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction) ^ n)) := by
  have h : P.loopPoint (n • ν) = P.loopPoint ν ^ n := (MonoidHom.mk' (fun l : Multiplicative
    (Λ →+ ℤ) => P.loopPoint l.toAdd) P.loopPoint_add).map_pow (.ofAdd ν) n
  rw [h]
  refine Eq.trans ?_ (congrArg (constantLoop k H A) (map_pow (subgroupPoints P.borel) _ n)).symm
  exact congrArg (fun g => constantLoop k H A (g ^ n))
    (Units.ext (WithConv.ext (AlgHom.ext fun a => rfl)))

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I]
  {n : I → ℕ} {ν : Λ →+ ℤ}

include hH

/-- **The classes of a bundle with a push for a Borel subgroup** are those of the induced
modification for the group. -/
theorem hasClass_of_induced_borel [Algebra.FiniteType k H] {P : BorelTorus k H Λ}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _)
    (hν : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
      P.torusRestriction)) {V V₀ : BunPoint X P.torusGroup} {t : TypePush c' V V₀}
    {E : BundlesOfType X (groupMap r) V} {E₀ : BundlesOfType X (groupMap r) V₀} (p : t.Push c E E₀)
    {G : I → FramedPoint E₀.right} (hG : AreApart fun i => (G i).point)
    (hs : ∀ i, (G i).HasOrder (H := H ⧸ P.borel) p.base.hom
      (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)) (n i))
    {a : MapOver (graphsComplementι (paramTuple (fun i => (G i).point) p.base.hom))
      (E₀.right.torsor.pullback (offToBase _ p.base.hom)) E.right.torsor}
    (ha : p.map.IsOffMap _ a) {i : I} {g : LoopGroup k (H ⧸ P.borel) E.right.algebra}
    (hg : ((G i).induced P.borelInclusion).HasClass ((⟨p.base.hom, E.right.torsor, a⟩ :
        Modification _ (fun i => (G i).point) E₀.right.torsor).induced P.borelInclusion)
      (loopTorsorClass k H _ (constantLoop k H _ (P.loopPoint (n i • ν)) *
        subgroupPoints P.borel g))) :
    (G i).HasClass (⟨p.base.hom, E.right.torsor, a⟩ :
        Modification _ (fun i => (G i).point) E₀.right.torsor)
      (loopTorsorClass k (H ⧸ P.borel) _ (constantLoop k (H ⧸ P.borel) _ (AffineGrassmannian.tPow k
        (H ⧸ P.borel) ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction) ^ n i) *
          g)) := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨σ⟩ := nonempty_pointSection_of_push hH hr hc' p (G i) (hs i)
  let M : Modification E.right.algebra (fun i => (G i).point) E₀.right.torsor :=
    ⟨p.base.hom, E.right.torsor, a⟩
  obtain ⟨h, hh⟩ := exists_hasClass_of_isOffMap G hG hν (M := M) (n := n) hs (m := p.map) @ha i σ
  refine hasClass_of_induced hG hh ?_
  rw [constantLoop_loopPoint_nsmul, ← map_mul] at hg
  exact hg

/-- **A bundle with the loops of the Whittaker orbits**, for some parameters, is a modification of
its base change to zero of the parameters with these loops. -/
theorem exists_modification_orbitLoop [Algebra.Smooth k H] {ι : Type u} [Finite ι]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base} {P : Pinning k H Λ}
    (R : RootDecomposition P.toBorelTorus.torus D.P) (hD : D.torus = P.torus)
    (hb : P.HasBasedRootDatum D.P b) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} {w : TorusFrame F}
    {η : b.support → Ω[w.curve.A₁⁄k]} {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {c : Contraction P.toBorelTorus.borelGroup} {c' : Contraction P.toBorelTorus.torusGroup}
    (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' (groupMap r))
    (hν : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
      P.toBorelTorus.torusRestriction)) {V V₀ : BunPoint X P.toBorelTorus.torusGroup}
    {v : constantType F ⟶ V} {t : TypePush c' V V₀} [IsIso t.base]
    {E : BundlesOfType X (groupMap r) V} {E₀ : BundlesOfType X (groupMap r) V₀} {p : t.Push c E E₀}
    {G : I → FramedPoint E₀.right} (hG : AreApart fun i => (G i).point)
    (hw : ∀ i, t.IsNormalisedAt w η v (G i) (n i))
    (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E₀.hom.map).op)).HasZeros
      fun i : Σ i, Fin (n i) => (G i.1).point)
    {a : MapOver (graphsComplementι (paramTuple (fun i => (G i).point) p.base.hom))
      (E₀.right.torsor.pullback (offToBase _ p.base.hom)) E.right.torsor}
    (ha : p.map.IsOffMap _ a) {S : Type u} [CommRing S] [Algebra k S]
    {φ : ∀ i, MvPolynomial (D.OrbitIndex b (fun β => D.P.root' β (n i • ν)) (0 : Λ →+ ℤ)) S →ₐ[k]
      E.right.algebra}
    (hφ : ∀ i, ((G i).induced P.toBorelTorus.borelInclusion).HasClass
      ((⟨p.base.hom, E.right.torsor, a⟩ : Modification _ (fun i => (G i).point)
        E₀.right.torsor).induced P.toBorelTorus.borelInclusion)
      (loopTorsorClass k H _ (constantLoop k H _ (P.toBorelTorus.loopPoint (n i • ν)) *
        pointsMap k H (mapCoeffAlgHom (φ i)) (D.orbitLoop b _ 0 S))))
    {f : E.right.algebra ⟶ E.right.algebra} (hf : p.base ≫ f = p.base)
    (hf' : ∀ i j, f.hom (φ i (MvPolynomial.X j)) = 0) :
    ∃ (E' : BundlesOfType X (groupMap r) V) (m : E ⟶ E') (l : E'.right.algebra ⟶ E.right.algebra)
      (G' : I → FramedPoint E'.right)
      (a' : MapOver (graphsComplementι (paramTuple (fun i => (G' i).point) l.hom))
        (E'.right.torsor.pullback (offToBase _ l.hom)) E.right.torsor)
      (x : I → ι → E.right.algebra⸨X⸩) (g : I → LoopGroup k (H ⧸ P.borel) E.right.algebra),
      m.right.map ≫ l = f ∧ AreApart (fun i => (G' i).point) ∧
      (∀ i, w.IsNormalised η
        ((G' i).seriesFrame ≫ E'.toType ≫ v.torsor.hom ≫ F.pullbackFst _)) ∧
      a'.hom ≫ E.toType = E'.right.torsor.pullbackFst _ ≫ E'.toType ∧
      (∀ i, subgroupPoints P.borel (g i) = (D.lpos.map fun β => D.x β (x i β)).prod) ∧
      (∀ i, (G' i).HasClass (⟨l.hom, E.right.torsor, a'⟩ :
        Modification _ (fun i => (G' i).point) E'.right.torsor)
          (loopTorsorClass k (H ⧸ P.borel) _ (g i))) ∧
      ∀ i, ∑ β : b.support, (x i β).coeff (-1) = φ i (D.residueCharacter b _ 0 S) := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  choose g x hg hx hres using fun i => exists_prod_eq_orbitLoop hH R hD hb hlpos (φ i)
  have hgf (i : I) : pointsMap k (H ⧸ P.borel) (mapCoeffAlgHom f.hom) (g i) = 1 := by
    refine subgroupPoints_injective P.borel
      ((pointsMap_subgroupPoints P.borel _ (g i)).symm.trans ?_)
    rw [hg]
    exact (D.map_orbitLoop_eq_one b (f := f.hom.comp (φ i)) (hf' i)).trans (map_one _).symm
  obtain ⟨E', m, l, G', a', h₁, h₂, h₃, h₄, h₅⟩ := TypePush.exists_modification_baseChange hc' hc
    hν hG hw hz @ha (fun i => hasClass_of_induced_borel hH hr hc' hν p hG
      (fun i => (hw i).hasOrder.push p.map_comp_base) @ha (g := g i) (by rw [hg]; exact hφ i))
    hf hgf
  exact ⟨E', m, l, G', a', x, g, h₁, h₂, h₃, h₄, hx, h₅, hres⟩

end SatakeTheory.MainEquivalence

end
