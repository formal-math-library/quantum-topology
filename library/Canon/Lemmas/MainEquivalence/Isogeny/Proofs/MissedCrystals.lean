import Canon.Lemmas.MainEquivalence.Contraction.Proofs.CarriedCrystals
import Canon.Lemmas.MainEquivalence.CurveClasses.MissedCharts
import Canon.Lemmas.MainEquivalence.Isogeny.FiniteTorsors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.HalfTwistedArrows
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SplitCharts
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.PointCovers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.LinesOnAtlas

/-!
# Crystals from an isogeny vanish where no bundle is induced

A crystal carried by a map vanishes on a smooth chart if each point of the chart over the ground
field is on a smooth chart that the map does not meet.  Whether a bundle on a curve is induced along
an isogeny of reductive groups does not change in families.  So half-twisted crystals that come from
the bundles of the source of the isogeny vanish on the charts without induced bundles.

## Main results

* `SatakeTheory.MainEquivalence.IsCarriedBy.isZero_chartComplex`
* `SatakeTheory.MainEquivalence.isZero_chartComplex_of_isUniversalArrowTo`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands DerivedGeometry
  HopfAlgebra LanglandsStatement Limits Opposite LanglandsTheory.BunPicard
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsSpectral (TorsorMapAlong)
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (chartComplex nonempty_chartComplex_iso)
open _root_.MainEquivalence (IsIsogeny toBunImage)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Carried crystals vanish away from the map**: on a smooth chart such that each point over the
ground field is on a smooth chart that the map does not meet. -/
theorem IsCarriedBy.isZero_chartComplex [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {W X : ClassicalPrestack k} {F : W.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {N : StableHomotopy (isStableCategory_qcoh X.deRham)} (hN : IsCarriedBy F N)
    (hX : ∀ (t : X.obj) [Algebra.Smooth k (X.p.obj t)], X.HasInfinitesimalLifting t →
      ∀ x : X.obj, ∃ (d : X.obj) (m : x ⟶ d) (n : t ⟶ d), (X.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : X.obj} (f : x ⟶ y) (g : t ⟶ y), ∃! s : d ⟶ y, m ≫ s = f ∧ n ≫ s = g)
    {x : X.obj} [Algebra.Smooth k (X.p.obj x)]
    (h : ∀ V : X.obj, (x ⟶ V) → Function.Bijective (algebraMap k (X.p.obj V)) →
      ∃ (c : X.obj) (_ : Algebra.Smooth k (X.p.obj c)), X.HasInfinitesimalLifting c ∧
        Nonempty (c ⟶ V) ∧ ∀ a : W.obj, (c ⟶ F.obj a) → Subsingleton (X.p.obj (F.obj a))) :
    IsZero ((chartComplex x).obj N) := by
  refine isZero_of_forall_point fun V v hV => ?_
  obtain ⟨c, _, hc, ⟨s⟩, h⟩ := h V v hV
  obtain ⟨d, m, n, hm, hd⟩ := hX c hc x
  obtain ⟨u, ⟨hu, -⟩, -⟩ := hd v s
  have : Algebra.Smooth k (X.p.obj d) := smooth_of_hom m hm
  obtain ⟨i⟩ := nonempty_chartComplex_iso m
  obtain ⟨j⟩ := nonempty_chartComplex_iso n
  have h₀ : IsZero ((chartComplex c).obj N) := (IsZero.iff_id_eq_zero _).2
    (hN.eq_zero (hX c hc) (ι := PEmpty.{1}) (x := PEmpty.elim)
      (fun a n => have := h a n; Subsingleton.elim _ _) (fun j => j.elim) _)
  exact ⟨d, m, u, hm, hu, ((Functor.map_isZero _ h₀).of_iso (j.app N).symm).of_iso (i.app N)⟩

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  {φ : H₂ →ₐc[k] H₁}

/-- A family of bundles without induced members over the ground field has no induced members. -/
theorem subsingleton_of_forall_isEmpty (h₁ : IsReductive k H₁) {c : BunPoint X (hopfGroup k H₂)}
    [Algebra.FiniteType k c.algebra]
    (hc : ∀ T : SchemeTorsor (hopfGroup k H₂) (X ⊗ (algSpec (.of k)).obj (op (.of k k))),
      (c ⟶ ⟨.of k k, T⟩) →
      ∀ T₁ : SchemeTorsor (hopfGroup k H₁) (X ⊗ (algSpec (.of k)).obj (op (.of k k))),
        IsEmpty (TorsorMapAlong φ T₁ T)) {a : BunPoint X (hopfGroup k H₁)}
    (q : c ⟶ (bunStackMap X (isogenyHom φ)).obj a) : Subsingleton a.algebra := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H₂›
  have : Algebra.FiniteType k ((bunStack X (hopfGroup k H₂)).p.obj c) := ‹_›
  let F := bunStackMap X (isogenyHom φ)
  obtain ⟨d, p, hd, -⟩ := BunG.exists_descend_bunStack X h₁ a
  obtain ⟨⟨a', q'⟩, j, ha'⟩ := exists_finiteType_slice (T := F) hasAffineDiagonal_bunStack (v := c)
    ⟨a, q⟩ ⟨d, p, hd⟩
  by_contra hn
  have : Nontrivial a.algebra := not_subsingleton_iff_nontrivial.1 hn
  have : Nontrivial (BunPoint.algebra a') := (BunPoint.Hom.map j.1).hom.toRingHom.domain_nontrivial
  have : Algebra.FiniteType k (BunPoint.algebra a') := ha'
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (BunPoint.algebra a')
  obtain ⟨s, -⟩ := Unicity.exists_algHom_ker_eq (k := k) I
  let s' : BunPoint.algebra a' ⟶ .of k k := CommAlgCat.ofHom s
  let b : BunPoint X (hopfGroup k H₁) :=
    ⟨.of k k, (BunPoint.torsor a').pullback (X ◁ (algSpec (.of k)).map s'.op)⟩
  let n : a' ⟶ b := BunPoint.Hom.mk s' (.ofPullback _ _)
  exact (hc _ (q' ≫ F.map n) _).false (toBunImage φ b)

/-- **Crystals from an isogeny vanish where no bundle is induced.** -/
theorem isZero_chartComplex_of_isUniversalArrowTo [ConnectedSpace (PrimeSpectrum H₂)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
    [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
    {f : Λ₂ →+ Λ₁} (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f)
    {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    {e : StackLine.Iso L₁ (L₂.pullback (bunStackMap X (isogenyHom φ)))}
    {M : StableHomotopy (isStableCategory_halfTwisted L₁)}
    {N : StableHomotopy (isStableCategory_halfTwisted L₂)}
    {v : M ⟶ (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).obj N}
    (hv : (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).IsUniversalArrowTo v)
    {w : (squareRootGerbe L₂).obj} [Algebra.Smooth k ((squareRootGerbe L₂).p.obj w)]
    (hw : ∀ T : SchemeTorsor (hopfGroup k H₂) (X ⊗ (algSpec (.of k)).obj (op (.of k k))),
      (SquareRootPoint.point (L := L₂) w ⟶ (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H₂))) →
      ∀ T₁ : SchemeTorsor (hopfGroup k H₁) (X ⊗ (algSpec (.of k)).obj (op (.of k k))),
        IsEmpty (TorsorMapAlong φ T₁ T)) :
    IsZero ((chartComplex w).obj ((ofHalfTwisted L₂).obj N)) := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H₂›
  have hN : IsCarriedBy (squareRootGerbeMap (bunStackMap X (isogenyHom φ)) e)
      ((ofHalfTwisted L₂).obj N) := fun Z hZ f =>
    ((isUniversalArrowTo_ofHalfTwisted _ e hv) Z).1 (hZ.eq_of_tgt _ _)
  refine hN.isZero_chartComplex (fun t _ ht x => exists_smooth_coproduct_of_lifting h₂ L₂ ht x)
    fun V v hV => ?_
  -- the bundle of `V`
  let Y := bunStack X (hopfGroup k H₂)
  let V' : BunPoint X (hopfGroup k H₂) := SquareRootPoint.point (L := L₂) V
  let σ : V'.algebra ≅ .of k k :=
    CommAlgCat.isoMk (AlgEquiv.ofBijective (Algebra.ofId k V'.algebra) hV).symm
  let T := V'.torsor.pullback (X ◁ (algSpec (.of k)).map σ.hom.op)
  let n : V' ⟶ ⟨.of k k, T⟩ := { map := σ.hom, torsor := .ofPullback _ _ }
  obtain ⟨n', -, -⟩ := Y.exists_factor n (𝟙 V') σ.inv σ.hom_inv_id.symm
  -- a chart without induced bundles, with a square root
  obtain ⟨c, hc, hc', ⟨i⟩, h'⟩ := exists_chart_of_forall_isEmpty h₁ h₂ h (hw T (v.point ≫ n))
  have : Algebra.Smooth k (Y.p.obj c) := hc
  obtain ⟨b, m, δ, hδ, hm⟩ := Presentation.exists_isRootedPoint L₂ c
  have := SquareRootPoint.invertible V
  obtain ⟨ε, hε⟩ := exists_span_singleton_of_iso (n := 0) (A := Y.p.obj (SquareRootPoint.point V))
    (σ ≪≫ CommAlgCat.isoMk (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm) (SquareRootPoint.root V)
  obtain ⟨g, -⟩ := hδ.existsUnique (i ≫ n') ε hε
  exact ⟨b, smooth_of_hom (V := Y) m hm, hδ.hasInfinitesimalLifting hc', ⟨g⟩, fun a q =>
    subsingleton_of_forall_isEmpty h₁ h' (m ≫ SquareRootPoint.Hom.point q)⟩

end SatakeTheory.MainEquivalence

end
