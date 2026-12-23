import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PullbackFunction
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExtendedPushes
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushedFamilies

/-!
# The loops of the universal pair

Let `q` be a family of bundles for a group, with a root of a line and an isomorphism with a bundle
induced from a Borel subgroup off the zeros of a section.  Its product with the family of a free
atlas of the bundles with a push to that bundle is an affine space over the algebra of `q`.  At each
zero the isomorphism of the two bundles of the product is the loop of `q` times the universal loop
of an orbit, and the character of the free atlas is the sum of the residues of these loops.

## Main results

* `SatakeTheory.MainEquivalence.exists_pair_of_isFreeAtlas`: the universal pair with its loops.
* `SatakeTheory.MainEquivalence.exists_pair_of_universalPush`: the pair for the character of the
  unipotent radical.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra
open SatakeTheory.OneLabel SatakeTheory.MainEquivalence
open LanglandsTheory.BunPicard (inducedFunctor)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence PartialBundle DerivedGeometry DerivedGeometry.ClassicalPrestack

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **The universal pair**, for any function on the bundles with a push that is compatible with
their maps. -/
theorem exists_pair_of_isFreeAtlas {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] [CommRing H'] [HopfAlgebra k H']
    {X M : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [GrpObj M]
    [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
    {π : hopfGroup k H' ⟶ M} [IsMonHom π] {c₁ : Contraction (hopfGroup k H')}
    {c₁' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c₁' V V₀} [IsIso t.base]
    {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
    {s : SectionOfLine ℓ} (r : t.SectionMap s) [IsIso r.base] {E₀ : BundlesOfType X π V₀}
    {j : hopfGroup k H' ⟶ hopfGroup k H} [IsMonHom j] {g : E₀.right.algebra ⟶ S}
    (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c₁ E E₀), g ≫ r.base ≫ E.hom.map = p.base)
    (hg' : E₀.hom.map ≫ g ≫ r.base = t.base) {L : StackLine (bunStack X (hopfGroup k H))}
    {R : BunPoint X (hopfGroup k H') ⥤ (squareRootGerbe L).obj}
    (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
    {z₀ : (t.pushPrestack c₁ E₀).obj} (hz₀ : IsFreeAtlas (t.pushPrestack c₁ E₀).p z₀)
    {q : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H))
        (s.partBundle ((inducedFunctor X j).obj E₀.right) g))).obj}
    {E : BundlesOfType X π V₀} {m : E₀ ⟶ E} {f : S ⟶ E.right.algebra} (hf : g ≫ f = m.right.map)
    {β : restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E.right) f ⟶
      restriction s.partToCurve q.fst.point.fst (rootStructure q.fst)} [IsIso β.map]
    (hβ : β.torsor.hom ≫ ((inducedFunctor X j).obj E.right).torsor.pullbackFst _ ≫
      ((inducedFunctor X j).map m.right).torsor.hom = (PartialBundle.Hom.torsor (pairArrow q)).hom ≫
        (s.partBundleFst ((inducedFunctor X j).obj E₀.right) g).hom)
    {J : Type u} [Fintype J] {F : J → FramedPoint E.right}
    {l : J → LoopGroup k H q.fst.point.fst.algebra} (hl : HasLoops β (fun i => (F i).induced j) l)
    [Algebra.Smooth k q.fst.point.fst.algebra] [IsDomain q.fst.point.fst.algebra]
    {n₀ : ℕ} {x₀ : Fin n₀ → z₀.1.right.algebra}
    (hx₀ : IsFreeExtension (r.base ≫ z₀.1.hom.map) x₀) {y : (t.pushes c₁ E).Elements}
    {ι : Type u} [Finite ι] {Λ N : Type*} [AddCommGroup Λ] [AddCommGroup N]
    {D : CellDatum k H ι Λ N} {b : D.P.Base} {μ : J → ι → ℤ} {ν : N}
    (e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (μ j) ν) E.right.algebra) ≅
      y.1.right.algebra) (he : CommAlgCat.ofHom (IsScalarTower.toAlgHom k E.right.algebra _) ≫
        e.hom = y.2.base)
    (hy : ∀ y' : (t.pushes c₁ E).Elements, Algebra.FiniteType k y'.1.right.algebra →
      _root_.IsReduced y'.1.right.algebra → Nonempty (Unique (y ⟶ y')))
    {a : MapOver (graphsComplementι (paramTuple (fun j => (F j).point) y.2.base.hom))
      (E.right.torsor.pullback (offToBase _ y.2.base.hom)) y.1.right.torsor}
    (ha : y.2.map.IsOffMap _ a) {θ : J → LoopGroup k H k}
    (hy' : ∀ i, ((F i).induced j).HasClass ((⟨y.2.base.hom, y.1.right.torsor, a⟩ :
      Modification _ (fun i => (F i).point) E.right.torsor).induced j)
        (loopTorsorClass k H _ (constantLoop k H _ (θ i) * HopfAlgebra.pointsMap k H
          (LaurentSeries.mapCoeffAlgHom (e.hom.hom.comp
            ((MvPolynomial.rename (Sigma.mk i)).restrictScalars k)))
              (D.orbitLoop b (μ i) ν E.right.algebra))))
    {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π V} (n : E ⟶ E'), n.right.map (ψ E) = ψ E')
    {φ : E.right.algebra} (hφ : ψ y.1 = e.hom (.C φ + ∑ j, MvPolynomial.rename (Sigma.mk j)
      (D.residueCharacter b (μ j) ν E.right.algebra))) :
    ∃ (c : FamilyProduct q (r.rootedPair hg i z₀)) (K : J → FramedPoint q.fst.point.fst) (d : ℕ)
      (e' : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (μ j) ν)
        (MvPolynomial (Fin d) q.fst.point.fst.algebra)) ≅ c.pair.fst.point.fst.algebra),
      (∀ j, (K j).point = testHom β.map ≫ (F j).point) ∧
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k q.fst.point.fst.algebra _) ≫ e'.hom =
        c.left.fst.point.fst.map ∧
      HasLoops (secondArrow s (w := c.pair) c.left.fst) K (fun j =>
        ((DiscChange.ofUnit (c.left.fst.point.fst.map ≫ c.pair.iso.hom.map) 1).loops H
          ((constantLoop k H _ (θ j))⁻¹ * l j))⁻¹ *
          (DiscChange.ofUnit (CommAlgCat.ofHom ((MvPolynomial.rename (R := MvPolynomial (Fin d)
            q.fst.point.fst.algebra) (Sigma.mk j)).restrictScalars k) ≫ e'.hom ≫
              c.pair.iso.hom.map) 1).loops H (D.orbitLoop b (μ j) ν _)) ∧
      c.fromRight ((i.inv.app z₀.1.right).map (ψ z₀.1)) =
        e'.hom (MvPolynomial.C (MvPolynomial.C (β.map φ)) + ∑ j, MvPolynomial.rename (Sigma.mk j)
          (D.residueCharacter b (μ j) ν _)) := by
  let τ : (E.right.algebra : CommAlgCat.{u} k) ⟶ q.fst.point.fst.algebra := β.map
  have : IsIso τ := ‹IsIso β.map›
  have hy₀ := CommAlgCat.finiteType_and_isReduced_of_iso τ e
  have := hy₀.1
  have := hy₀.2
  refine (exists_push_of_universalPush r hg hg' i hz₀ hf (β := β) hx₀ hy).elim fun c h =>
    h.elim fun z h => h.elim fun o h => h.elim fun d h => h.elim fun x h => h.elim fun w h =>
      h.elim fun hw h => h.elim fun u h => ?_
  have hx := h.1
  have := h.2.1
  have h₁ := h.2.2.1
  have h₂ := h.2.2.2.1
  have h₃ := h.2.2.2.2
  have : IsIso w.map := ⟨(inv w).map, congrArg (fun n => n.map) (IsIso.hom_inv_id w),
    congrArg (fun n => n.map) (IsIso.inv_hom_id w)⟩
  let B' : CommAlgCat.{u} k := c.pair.fst.point.fst.algebra
  let W' : CommAlgCat.{u} k := c.pair.snd.point.fst.algebra
  let I : B' ⟶ W' := c.pair.iso.hom.map
  have : IsIso I := ⟨c.pair.iso.inv.map, congrArg (fun n => n.map) c.pair.iso.hom_inv_id,
    congrArg (fun n => n.map) c.pair.iso.inv_hom_id⟩
  refine (y.2.exists_pair_of_isFreeExtension r j (D := D) (b := b) o.1 o.2
    (comp_base_of_push r hg' hf y.2) (hg _) (hg _) hβ w hw h₁ h₃ ha e he hy' hl hx
      (q := c.left.fst.point.fst.map) (B := B') (i := I) rfl).elim fun K h => h.elim fun e' h => ?_
  refine ⟨c, K, d, e', h.1, h.2.1, h.2.2.1, (ConcreteCategory.bijective_of_isIso I).1 ?_⟩
  refine Eq.trans ?_ (h.2.2.2 φ)
  exact (congr($h₂ _)).trans (congrArg w.map ((hψ u).trans
    ((hψ o.1).symm.trans (congrArg o.1.right.map hφ))))

/-- **The universal pair for the character of the unipotent radical**: its loops are those of the
family times the universal loops of the orbits, and the character is the sum of their residues. -/
theorem exists_pair_of_universalPush {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)}
    {b : D.P.Base} {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.toBorelTorus.productHom)
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
    {c₁ : Contraction P.toBorelTorus.borelGroup} {c₁' : Contraction P.toBorelTorus.torusGroup}
    {ν₁ : Λ →+ ℤ} {V₀ V₁ : BunPoint X P.toBorelTorus.torusGroup} (v : constantType F ⟶ V₁)
    {t₁ : TypePush c₁' V₁ V₀} [IsIso t₁.base] {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    (r₁ : t₁.SectionMap s) [IsIso r₁.base] {E₀ : BundlesOfType X (groupMap r) V₀}
    {g : E₀.right.algebra ⟶ S}
    (hg₁ : ∀ {E : BundlesOfType X (groupMap r) V₁} (p : t₁.Push c₁ E E₀),
      g ≫ r₁.base ≫ E.hom.map = p.base)
    (hg₁' : E₀.hom.map ≫ g ≫ r₁.base = t₁.base) {L : StackLine (bunStack X (hopfGroup k H))}
    {R : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    {z₀ : (t₁.pushPrestack c₁ E₀).obj} (hz₀ : IsFreeAtlas (t₁.pushPrestack c₁ E₀).p z₀)
    {q : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle
        ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E₀.right) g))).obj}
    {E : BundlesOfType X (groupMap r) V₀} {m : E₀ ⟶ E} {f : S ⟶ E.right.algebra}
    (hf : g ≫ f = m.right.map) {β : restriction (p := s.partToBase) s.partToCurve
      ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E.right) f ⟶
        restriction s.partToCurve q.fst.point.fst (rootStructure q.fst)} [IsIso β.map]
    (hβ : β.torsor.hom ≫ ((inducedFunctor X P.toBorelTorus.borelInclusion).obj
      E.right).torsor.pullbackFst _ ≫ ((inducedFunctor X P.toBorelTorus.borelInclusion).map
        m.right).torsor.hom = (PartialBundle.Hom.torsor (pairArrow q)).hom ≫
          (s.partBundleFst ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E₀.right) g).hom)
    {J : Type u} [Fintype J] {G : J → FramedPoint E.right} {n : J → ℕ}
    {l : J → LoopGroup k H q.fst.point.fst.algebra}
    (hl : HasLoops β (fun j => (G j).induced P.toBorelTorus.borelInclusion) l)
    [Algebra.Smooth k q.fst.point.fst.algebra] [IsDomain q.fst.point.fst.algebra] {n₀ : ℕ}
    {x₀ : Fin n₀ → z₀.1.right.algebra} (hx₀ : IsFreeExtension (r₁.base ≫ z₀.1.hom.map) x₀)
    {y : (t₁.pushes c₁ E).Elements}
    (e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (fun i => D.P.root' i (n j • ν₁))
      (0 : Λ →+ ℤ)) E.right.algebra) ≅ y.1.right.algebra)
    (he : CommAlgCat.ofHom (IsScalarTower.toAlgHom k E.right.algebra _) ≫ e.hom = y.2.base)
    (hy : ∀ y' : (t₁.pushes c₁ E).Elements, Algebra.FiniteType k y'.1.right.algebra →
      _root_.IsReduced y'.1.right.algebra → Nonempty (Unique (y ⟶ y')))
    {a : MapOver (graphsComplementι (paramTuple (fun j => (G j).point) y.2.base.hom))
      (E.right.torsor.pullback (offToBase _ y.2.base.hom)) y.1.right.torsor}
    (ha : y.2.map.IsOffMap _ a)
    (hy' : ∀ j, ((G j).induced P.toBorelTorus.borelInclusion).HasClass
      ((⟨y.2.base.hom, y.1.right.torsor, a⟩ : Modification _ (fun j => (G j).point)
        E.right.torsor).induced P.toBorelTorus.borelInclusion)
      (loopTorsorClass k H _ (constantLoop k H _ (P.toBorelTorus.loopPoint (n j • ν₁)) *
        pointsMap k H (LaurentSeries.mapCoeffAlgHom (e.hom.hom.comp
          ((MvPolynomial.rename (Sigma.mk j)).restrictScalars k)))
            (D.orbitLoop b (fun i => D.P.root' i (n j • ν₁)) 0 E.right.algebra))))
    {φ : E.right.algebra} (hφ : lineValue χ ((constantTypeFunctor hinj hr F).obj
      ((StructuredArrow.map v).obj y.1)) = e.hom (.C φ + ∑ j, MvPolynomial.rename (Sigma.mk j)
        (D.residueCharacter b (fun i => D.P.root' i (n j • ν₁)) 0 E.right.algebra))) :
    ∃ (c : FamilyProduct q (r₁.rootedPair hg₁ i z₀)) (K : J → FramedPoint q.fst.point.fst) (d : ℕ)
      (e' : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (fun i => D.P.root' i (n j • ν₁))
        (0 : Λ →+ ℤ)) (MvPolynomial (Fin d) q.fst.point.fst.algebra)) ≅
          c.pair.fst.point.fst.algebra),
      (∀ j, (K j).point = testHom β.map ≫ (G j).point) ∧
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k q.fst.point.fst.algebra _) ≫ e'.hom =
        c.left.fst.point.fst.map ∧
      HasLoops (secondArrow s (w := c.pair) c.left.fst) K (fun j =>
        ((DiscChange.ofUnit (c.left.fst.point.fst.map ≫ c.pair.iso.hom.map) 1).loops H
          ((constantLoop k H _ (P.toBorelTorus.loopPoint (n j • ν₁)))⁻¹ * l j))⁻¹ *
          (DiscChange.ofUnit (CommAlgCat.ofHom ((MvPolynomial.rename (R := MvPolynomial (Fin d)
            q.fst.point.fst.algebra) (Sigma.mk j)).restrictScalars k) ≫ e'.hom ≫
              c.pair.iso.hom.map) 1).loops H
                (D.orbitLoop b (fun i => D.P.root' i (n j • ν₁)) 0 _)) ∧
      c.fromRight ((i.inv.app z₀.1.right).map
        (lineValue χ ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj z₀.1)))) =
        e'.hom (MvPolynomial.C (MvPolynomial.C (β.map φ)) + ∑ j, MvPolynomial.rename (Sigma.mk j)
          (D.residueCharacter b (fun i => D.P.root' i (n j • ν₁)) 0 _)) :=
  exists_pair_of_isFreeAtlas (H' := H ⧸ P.borel) (j := P.toBorelTorus.borelInclusion) r₁ hg₁ hg₁' i
    hz₀ hf hβ hl hx₀ e he hy ha hy' (ψ := fun E => lineValue χ ((constantTypeFunctor hinj hr F).obj
      ((StructuredArrow.map v).obj E))) (fun n => map_lineValue χ
        ((constantTypeFunctor hinj hr F).map ((StructuredArrow.map v).map n))) hφ

end SatakeTheory.MainEquivalence

end
