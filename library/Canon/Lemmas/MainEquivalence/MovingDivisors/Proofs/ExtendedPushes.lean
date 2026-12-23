import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PolynomialLoops
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ResidueValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.FactoredArrows
import Canon.Lemmas.MainEquivalence.MovingDivisors.PolynomialExtensions
import Canon.Lemmas.MainEquivalence.MovingDivisors.RelativeLoops

/-!
# Loops over a free extension of a push

Let `p` be a bundle with a push over an algebra of polynomials, with the universal loops of some
orbits, up to given loops over the ground field.  An arrow that factors through the push after a
free extension then has these loops, relative to the loops of the first arrow, and the sum of the
residues does not change.

## Main results

* `HopfAlgebra.CellDatum.inv_loops_mul_loops_eq`: the loops of an orbit relative to others.
* `MainEquivalence.TypePush.Push.exists_pair_of_isFreeExtension`: the loops of the arrow.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra
open SatakeTheory.OneLabel SatakeTheory.MainEquivalence
open LanglandsTheory.BunPicard (inducedFunctor)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open BunUnipotent (IsFreeExtension)

namespace HopfAlgebra.CellDatum

open MvPolynomial

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u} {M N : Type*}
  [AddCommGroup M] [AddCommGroup N] (D : CellDatum k H ι M N) (b : D.P.Base) {J : Type u}
  {m : J → ι → ℤ} {ν : N} {A B A' B' T : CommAlgCat.{u} k} {f : A ⟶ B} {d : ℕ}
  {e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) A) ⟶ A'}
  {a : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) (MvPolynomial (Fin d) B)) ⟶ B'}
  {g : A' ⟶ T} {i : B' ⟶ T}
  (h : CommAlgCat.ofHom (mapAlgHom ((IsScalarTower.toAlgHom k B (MvPolynomial (Fin d) B)).comp
    f.hom)) ≫ a ≫ i = e ≫ g)

include h in
/-- The loops of an arrow relative to another, in two families of parameters. -/
theorem inv_loops_mul_loops_eq (q : B ⟶ T) (p : LoopGroup k H k) (l : LoopGroup k H B) (j : J) :
    ((DiscChange.ofUnit q 1).loops H l)⁻¹ * (DiscChange.ofUnit g 1).loops H
      (constantLoop k H A' p * pointsMap k H (LaurentSeries.mapCoeffAlgHom (e.hom.comp
        ((rename (Sigma.mk j)).restrictScalars k))) (D.orbitLoop b (m j) ν A)) =
    ((DiscChange.ofUnit q 1).loops H ((constantLoop k H B p)⁻¹ * l))⁻¹ *
      (DiscChange.ofUnit (CommAlgCat.ofHom ((rename (R := MvPolynomial (Fin d) B)
        (Sigma.mk j)).restrictScalars k) ≫ a ≫ i) 1).loops H (D.orbitLoop b (m j) ν _) := by
  have hc {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
      (DiscChange.ofUnit φ 1).loops H (constantLoop k H R p) = constantLoop k H S p :=
    (DiscChange.loops_ofUnit_one _ _).trans (map_constantLoop k H φ p)
  let r : CommAlgCat.of k (MvPolynomial (D.OrbitIndex b (m j) ν) A) ⟶ A' :=
    CommAlgCat.ofHom (e.hom.comp ((rename
      (Sigma.mk (β := fun j => D.OrbitIndex b (m j) ν) j)).restrictScalars k))
  have ho : (DiscChange.ofUnit g 1).loops H (pointsMap k H (LaurentSeries.mapCoeffAlgHom
      (e.hom.comp ((rename (Sigma.mk j)).restrictScalars k))) (D.orbitLoop b (m j) ν A)) =
      (DiscChange.ofUnit (CommAlgCat.ofHom ((rename (R := MvPolynomial (Fin d) B)
        (Sigma.mk j)).restrictScalars k) ≫ a ≫ i) 1).loops H (D.orbitLoop b (m j) ν _) := by
    refine (congrArg _ (DiscChange.loops_ofUnit_one r _).symm).trans ?_
    rw [← DiscChange.loops_comp, ← DiscChange.ofUnit_comp_one]
    refine D.loops_orbitLoop_eq b (m j) ν (R := A) (S := .of k (MvPolynomial (Fin d) B))
      (f ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k B _)) ?_
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    refine Eq.trans ?_ congr($h (rename (Sigma.mk j) x))
    exact congrArg (fun x => i (a x)) (map_rename _ _ x).symm
  rw [map_mul, map_mul, map_inv, hc, hc, ho]
  group

end HopfAlgebra.CellDatum

namespace MainEquivalence

open PartialBundle

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FinitePresentation k H] {X M : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj M] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {π : hopfGroup k H' ⟶ M} [IsMonHom π]
  {c : Contraction (hopfGroup k H')} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) (j : hopfGroup k H' ⟶ hopfGroup k H) [IsMonHom j]
  {E₀ E : BundlesOfType X π V₀} {m : E₀ ⟶ E} {Z : BundlesOfType X π V} (p : t.Push c Z E)
  {g : E₀.right.algebra ⟶ S} {f : S ⟶ E.right.algebra}
  {Q W : BunPoint X (hopfGroup k H)} {gQ : S ⟶ Q.algebra} {gW : S ⟶ W.algebra}
  {α : s.partBundle ((inducedFunctor X j).obj E₀.right) g ⟶ restriction s.partToCurve Q gQ}
  {β : restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E.right) f ⟶
    restriction s.partToCurve Q gQ}
  {γ : restriction (p := s.partToBase) s.partToCurve Q gQ ⟶ restriction s.partToCurve W gW}

/-- **The loops of an arrow that factors through a free extension of a push**, relative to those of
the first arrow, and the sum of their residues. -/
theorem TypePush.Push.exists_pair_of_isFreeExtension {ι : Type u} {Λ Y : Type*} [AddCommGroup Λ]
    [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {J : Type u} [Fintype J]
    {μ : J → ι → ℤ} {ν : Y} {Z' : BundlesOfType X π V} (o : Z ⟶ Z')
    {p' : t.Push c Z' E} (hp' : p.baseChange o = p') (hp : f ≫ p.base = r.base ≫ Z.hom.map)
    (hg : g ≫ r.base ≫ Z.hom.map = (p.precomp m).base)
    (hg' : g ≫ r.base ≫ Z'.hom.map = (p'.precomp m).base) (hβ : β.torsor.hom ≫
      ((inducedFunctor X j).obj E.right).torsor.pullbackFst _ ≫
        ((inducedFunctor X j).map m.right).torsor.hom =
          α.torsor.hom ≫ (s.partBundleFst ((inducedFunctor X j).obj E₀.right) g).hom)
    (n : (inducedFunctor X j).obj Z'.right ⟶ W) (hn : (r.base ≫ Z'.hom.map) ≫ n.map = gW)
    (h₁ : p'.base ≫ n.map = β.map ≫ γ.map)
    (h₂ : α ≫ γ = (p'.precomp m).inducedArrow r j hg' ≫ restrictionMap s.partToCurve n hn)
    {F : J → FramedPoint E.right}
    {a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p.base.hom))
      (E.right.torsor.pullback (offToBase _ p.base.hom)) Z.right.torsor}
    (ha : p.map.IsOffMap _ a) {θ : J → LoopGroup k H k}
    (e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (μ j) ν) E.right.algebra) ≅
      Z.right.algebra) (he : CommAlgCat.ofHom (IsScalarTower.toAlgHom k E.right.algebra _) ≫
        e.hom = p.base)
    (hl : ∀ i, ((F i).induced j).HasClass ((⟨p.base.hom, Z.right.torsor, a⟩ :
      Modification _ (fun i => (F i).point) E.right.torsor).induced j)
        (loopTorsorClass k H _ (constantLoop k H _ (θ i) * pointsMap k H
          (LaurentSeries.mapCoeffAlgHom (e.hom.hom.comp
            ((MvPolynomial.rename (Sigma.mk i)).restrictScalars k)))
              (D.orbitLoop b (μ i) ν E.right.algebra))))
    {l : J → LoopGroup k H Q.algebra} (hl' : HasLoops β (fun i => (F i).induced j) l)
    [IsIso β.map] [IsIso n.map] {d : ℕ} {x : Fin d → Z'.right.algebra}
    (hx : IsFreeExtension o.right.map x) {B : CommAlgCat.{u} k} {q : Q.algebra ⟶ B}
    {i : B ⟶ W.algebra} [IsIso i] (hi : γ.map = q ≫ i) :
    ∃ (K : J → FramedPoint Q) (e' : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (μ j) ν)
        (MvPolynomial (Fin d) Q.algebra)) ≅ B),
      (∀ j, (K j).point = testHom β.map ≫ (F j).point) ∧
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k Q.algebra _) ≫ e'.hom = q ∧
      HasLoops γ K (fun j =>
        ((DiscChange.ofUnit (q ≫ i) 1).loops H ((constantLoop k H _ (θ j))⁻¹ * l j))⁻¹ *
          (DiscChange.ofUnit (CommAlgCat.ofHom ((MvPolynomial.rename (R := MvPolynomial (Fin d)
            Q.algebra) (Sigma.mk j)).restrictScalars k) ≫ e'.hom ≫ i) 1).loops H
              (D.orbitLoop b (μ j) ν _)) ∧
      ∀ φ, n.map (o.right.map (e.hom (.C φ + ∑ j, MvPolynomial.rename (Sigma.mk j)
        (D.residueCharacter b (μ j) ν E.right.algebra)))) =
          i (e'.hom (MvPolynomial.C (MvPolynomial.C (β.map φ)) + ∑ j, MvPolynomial.rename
            (Sigma.mk j) (D.residueCharacter b (μ j) ν _))) := by
  obtain ⟨K, hK, hγ⟩ := hl'.exists_framedPoints
  let τ : E.right.algebra ⟶ Q.algebra := β.map
  let w : Z'.right.algebra ⟶ W.algebra := n.map
  have : IsIso τ := ‹IsIso β.map›
  have : IsIso w := ‹IsIso n.map›
  obtain ⟨e', he'⟩ := hx.exists_iso_comm e τ (w ≫ inv i)
  have key : CommAlgCat.ofHom (MvPolynomial.mapAlgHom ((IsScalarTower.toAlgHom k Q.algebra
      (MvPolynomial (Fin d) Q.algebra)).comp τ.hom)) ≫ e'.hom ≫ i = e.hom ≫ o.right.map ≫ w := by
    rw [reassoc_of% he']
    simp
  refine ⟨K, e', hK, ?_, ?_, fun φ => ?_⟩
  · have hC : CommAlgCat.ofHom (IsScalarTower.toAlgHom k E.right.algebra _) ≫ CommAlgCat.ofHom
        (MvPolynomial.mapAlgHom ((IsScalarTower.toAlgHom k Q.algebra
          (MvPolynomial (Fin d) Q.algebra)).comp τ.hom)) =
        τ ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k Q.algebra (MvPolynomial (Σ j,
          D.OrbitIndex b (μ j) ν) (MvPolynomial (Fin d) Q.algebra))) :=
      CommAlgCat.hom_ext (AlgHom.ext fun x => MvPolynomial.map_C _ x)
    rw [← cancel_epi τ, ← cancel_mono i, Category.assoc, Category.assoc, ← reassoc_of% hC, key,
      reassoc_of% he]
    subst hp'
    exact (Category.assoc _ _ _).symm.trans (h₁.trans (congrArg (β.map ≫ ·) hi))
  · have h := hγ γ (p.hasLoops_of_baseChange r j o hp' hp hg hg' hβ n hn h₁ h₂ ha hl)
    refine (congrArg (HasLoops γ K) (funext fun t => ?_)).mp h
    refine (congrArg (fun f => ((DiscChange.ofUnit f 1).loops H (l t))⁻¹ * _) hi).trans ?_
    exact D.inv_loops_mul_loops_eq b key (q ≫ i) (θ t) (l t) t
  · exact D.map_sum_residueCharacter_eq b key φ

end MainEquivalence

end
