import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.PointPairs
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.TorsorPointFunctor

/-!
# The transported torsors at the pairs of points are the inverse images

A point of `A × V` over an algebra and the lift chosen for its pair differ in the first factor by
a nilpotent amount only, so the transport of a formal section carries the torsor at the lift to
the inverse image at the point, naturally over the algebras.

Original citation: Mazur, Messing, Universal extensions and one dimensional crystalline cohomology.
See more: Cais, Canonical extensions of Néron models of Jacobians, arXiv:0909.1849, Section 2.

## Main results

* `LanglandsSpectral.RankOne.isCloseFst_pairLift_pointPairs`: the two points are close.
* `LanglandsSpectral.RankOne.exists_pairTorsors_natTrans`: the map of the torsors.
-/

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement.RankOne
  SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
open LanglandsSpectral (SchemePoint)
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] {A V : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- The two quotients by the nilradical of a discrete algebra agree. -/
theorem toDiscreteReduction_comp_iso (R : CommAlgCat.{u} k) :
    (toDiscreteReduction k).app R ≫ (discreteReductionIso k).hom.app R =
      (CommAlgCat.toReduction k).app R := by
  let I := (Functor.isoWhiskerRight (componentsLiftIso k) (AlgebraPresheaf.toAlgebra k) ≪≫
    AlgebraPresheaf.toAlgebraPointsIso k).app R
  change ((CommAlgCat.toReduction k).app R ≫ (CommAlgCat.nilradicalReduction k).map I.inv) ≫
    (CommAlgCat.nilradicalReduction k).map I.hom ≫ 𝟙 _ = _
  rw [Category.comp_id, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

omit [CharZero k] in
/-- **A point is close to the lift of its pair.** -/
theorem isCloseFst_pairLift_pointPairs [Smooth A.hom] [IsSeparated A.hom]
    (c : SchemePoint (A ⊗ V)) :
    IsCloseFst (A := A) (V := V) c.1 c.2 (pairLift ((pointPairs A V).obj c)) := by
  have h₁ : ∀ q : PairPoints V A, pairLift q ≫ fst A V = pointOfPair q := fun q => lift_fst _ _
  have h₂ : ∀ q : PairPoints V A, pairLift q ≫ snd A V = pairFst q := fun q => lift_snd _ _
  refine ⟨IsClose.symm ?_, (h₂ ((pointPairs A V).obj c)).symm⟩
  change ReductionPoint.reductionInclusion _ ≫ pairLift ((pointPairs A V).obj c) ≫ fst A V =
    ReductionPoint.reductionInclusion _ ≫ c.2 ≫ fst A V
  refine (congrArg (ReductionPoint.reductionInclusion _ ≫ ·)
    (h₁ ((pointPairs A V).obj c))).trans ?_
  refine (reductionInclusion_pointOfPair ((pointPairs A V).obj c)).trans ?_
  change (algSpec (CommRingCat.of k)).map ((discreteReductionIso k).hom.app c.1).op ≫
      (algSpec (CommRingCat.of k)).map ((toDiscreteReduction k).app c.1).op ≫ c.2 ≫ fst A V = _
  rw [← Functor.map_comp_assoc, ← op_comp, toDiscreteReduction_comp_iso]

variable [IsAlgClosed k] [Smooth A.hom] [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  [Algebra.Smooth k (LaurentPolynomial k)]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
  (S : Φ.FormalSection) (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))

/-- **The transported torsors at the pairs of points are the inverse images**, over the
algebras. -/
theorem exists_pairTorsors_natTrans :
    ∃ θ : pointPairs A V ⋙ pairTorsors S he₀ ⟶ pointTorsors E,
      Functor.whiskerRight θ (LocallyTrivialTorsor.forget k (LaurentPolynomial k)) = 𝟙 _ := by
  have hRel : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] {a b}
      (χ : T →ₐ[k] T'), IsCloseFst (A := A) (V := V) T a b →
        IsCloseFst (A := A) (V := V) T' (algHomEquivSpec χ ≫ a) (algHomEquivSpec χ ≫ b) :=
    fun χ h => h.comp χ
  have hτ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot) a b
      (h : IsCloseFst T (p ≫ E.proj) b) (h'),
      (S.transport he₀).map (lift p a ≫ E.act) b h' =
        lift ((S.transport he₀).map p b h) a ≫ E.act :=
    fun p a b h h' => S.transport_act he₀ p a b h h'
  have hid : ∀ c : SchemePoint (A ⊗ V), IsCloseFst c.1 c.2
      (algHomEquivSpec (AlgHom.id k c.1) ≫ pairLift ((pointPairs A V).obj c)) := fun c => by
    rw [algHomEquivSpec_id, Category.id_comp]
    exact isCloseFst_pairLift_pointPairs c
  have ex := fun c : SchemePoint (A ⊗ V) => (existsUnique_isTransportHom (P := E)
    (Rel := IsCloseFst (A := A) (V := V)) (τ := S.transport he₀) (ψ := AlgHom.id k c.1)
    (j := pairLift ((pointPairs A V).obj c)) (j' := c.2) hRel (hid c) hτ
    (SchemeTorsor.exists_affineRestriction E (pairLift ((pointPairs A V).obj c))).some
    (pointRestriction E c)).exists
  refine ⟨{ app := fun c => ⟨𝟙 _, (ex c).choose⟩, naturality := fun a b f => ?_ }, rfl⟩
  refine LocallyTrivialTorsor.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
  let p := (existsUnique_pointHom E f).exists.choose
  have hlift : ∀ {q q' : PairPoints V A} (g : q ⟶ q'), IsCloseFst (PairPoints.alg.obj q')
      (pairLift q') (algHomEquivSpec (PairPoints.alg.map g).hom ≫ pairLift q) :=
    fun g => isCloseFst_pairLift g
  let t := arrowTransport (P := E) (Rel := IsCloseFst (A := A) (V := V)) hRel (S.transport he₀)
    hτ (PairPoints.alg (V := V) (A := A)) (pairLift (V := V) (A := A)) hlift
    ((pointPairs A V).map f)
  have ht := isTransportHom_arrowTransport (P := E) (Rel := IsCloseFst (A := A) (V := V)) hRel
    (S.transport he₀) hτ (PairPoints.alg (V := V) (A := A)) (pairLift (V := V) (A := A)) hlift
    ((pointPairs A V).map f)
  have hf : IsCloseFst b.1 b.2 (algHomEquivSpec f.1.hom ≫ a.2) := by
    rw [show algHomEquivSpec f.1.hom ≫ a.2 = b.2 from f.2]
    exact .refl _
  have hp : IsTransportHom (S.transport he₀) (pointRestriction E a) (pointRestriction E b) p := by
    intro h
    refine (existsUnique_pointHom E f).exists.choose_spec.trans ?_
    refine ((S.transport he₀).map_self _ (.refl _)).symm.trans
      ((S.transport he₀).map_congr rfl ?_)
    rw [(pointRestriction E b).point_proj]
    exact congrArg (algHomEquivSpec _ ≫ ·) f.2.symm
  let c₁ := (ex b).choose.comp t (χ := f.1.hom) fun _ => rfl
  let c₂ := p.comp (ex a).choose (χ := f.1.hom) fun _ => rfl
  have hc : IsCloseFst b.1 b.2
      (algHomEquivSpec f.1.hom ≫ pairLift ((pointPairs A V).obj a)) :=
    hf.trans (by simpa using (hid a).comp f.1.hom)
  have hc₁ : IsTransportHom (S.transport he₀) _ (pointRestriction E b) c₁ :=
    IsTransportHom.comp (P := E) (Rel := IsCloseFst (A := A) (V := V))
      (j := pairLift ((pointPairs A V).obj a)) (j' := pairLift ((pointPairs A V).obj b))
      (j'' := b.2) (ψ := f.1.hom) (ψ' := AlgHom.id k b.1) (ψ'' := f.1.hom) hRel
      (hlift ((pointPairs A V).map f)) (hid b) (fun _ => rfl) ht (ex b).choose_spec
  have hc₂ : IsTransportHom (S.transport he₀) _ (pointRestriction E b) c₂ :=
    IsTransportHom.comp (P := E) (Rel := IsCloseFst (A := A) (V := V))
      (j := pairLift ((pointPairs A V).obj a)) (j' := a.2) (j'' := b.2) (ψ := AlgHom.id k a.1)
      (ψ' := f.1.hom) (ψ'' := f.1.hom) hRel (hid a) hf (fun _ => rfl) (ex a).choose_spec hp
  exact congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
    ((existsUnique_isTransportHom (P := E) (Rel := IsCloseFst (A := A) (V := V))
      (τ := S.transport he₀) (ψ := f.1.hom) (j := pairLift ((pointPairs A V).obj a)) (j' := b.2)
      hRel hc hτ _ _).unique hc₁ hc₂)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
