import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BaseAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TwistedExterior
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.LabelChange

/-!
# Exterior products as tensor products with base colours

The exterior product of a half-twisted crystal on the bundles with a crystal on the tuples of points
is the tensor product of the pullback of the first to the bundles with a tuple and of the second at
this tuple.  So a base colour makes it from a crystal without labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.exists_isPointwiseTensorOf_const`: tensor products of constant families.
* `SatakeTheory.exists_isPointwiseTensorOf_exterior`: exterior products.
* `SatakeTheory.ModuleFibre.exists_isPointwiseTensorOf_actingTuple`: with the tuples of points.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack LanglandsStatement
  InfinityCat LanglandsTheory ClassicalLanglands AlgebraicGeometry

namespace SatakeTheory

/-- A coCartesian edge as a family of them. -/
theorem isCoCartesianTransformation_constEdge {E B : SSet.{u}} {p : E ⟶ B} {x y : E _⦋0⦌}
    {e : SSet.Edge x y} (he : IsCoCartesianEdge p e.edge) {f : B _⦋1⦌}
    (hf : p.app _ e.edge = f) (K : SSet.{u}) :
    IsCoCartesianTransformation p f (constEdge K e) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [constEdge, Category.assoc, yonedaEquiv_symm_comp, hf]
  · rw [constEdge, component_snd_yonedaEquiv_symm]
    exact he

/-- A tensor product of objects is one of constant families. -/
theorem exists_isPointwiseTensorOf_const {E K : SSet.{u}} {q : E ⟶ NFin.{u}} {n : ℕ}
    {x : Fin n → E _⦋0⦌} {t : E _⦋0⦌} (h : IsTensorOf q x t)
    {a : Fin n → (K ⟶ (underlying q : SSet.{u}))}
    (ha : ∀ i, a i ≫ (underlying q).ι = SSet.const (x i)) {b : K ⟶ (underlying q : SSet.{u})}
    (hb : b ≫ (underlying q).ι = SSet.const t) : ∃ y r s, IsPointwiseTensorOf q a y r b s := by
  obtain ⟨w, hw, e, he, he'⟩ := h
  choose f hf hf' using hw
  have hw : q.app _ w = NFin.pt n := (e.map q).src_eq.symm.trans
    ((congrArg (NFin.{u}.δ 1) he').trans (NFin.fold n).src_eq)
  have h := isCoCartesianTransformation_constEdge he he' K
  exact ⟨SSet.const w, fun i => constEdge K (f i), constEdge K e,
    ⟨by rw [SSet.const_comp, hw], fun i => ι₀_constEdge _,
      fun i => (ι₁_constEdge _).trans (ha i).symm,
      fun i => isCoCartesianTransformation_constEdge (hf i) (hf' i) K⟩,
    ⟨ι₀_constEdge _, (ι₁_constEdge _).trans hb.symm, h.1⟩, h⟩

section

variable {k : Type u} [Field k] [CharZero k]

/-- The tensor product of two pullbacks, from its class. -/
theorem exists_isPointwiseTensorOf_pullbacks {Y Y₀ Z Z' T : Prestack k} {p : Y ⟶ Z} {q : Y ⟶ Z'}
    {s : Z' ⟶ T} (hs : IsIso s) {p₀ : Y₀ ⟶ Z} {r : Y ⟶ Y₀} (hr : r ≫ p₀ = p) {a : Y ⟶ T}
    (ha : a = q ≫ s) {N : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {F G}
    (hN : sheafClass N = pullbackClass p (sheafClass F) * pullbackClass q (sheafClass G))
    {M : (QCoh Y₀ : SSet.{u + 1}) _⦋0⦌} (hM : sheafClass M = pullbackClass p₀ (sheafClass F)) :
    ∃ V : (QCoh T : SSet.{u + 1}) _⦋0⦌, ∀ K : SSet.{u + 1}, ∃ x pr t,
      IsPointwiseTensorOf (qcohProj Y) ![(SSet.const V : K ⟶ _) ≫ underlyingPullback a,
        SSet.const M ≫ underlyingPullback r] x pr (SSet.const N) t := by
  subst hr ha
  obtain ⟨V, hV⟩ := exists_sheafClass_eq (pullbackClass (inv s) (sheafClass G))
  refine ⟨V, fun K => ?_⟩
  have h : sheafClass N = sheafClass ((underlyingPullback (q ≫ s)).app (op ⦋0⦌) V) *
      sheafClass ((underlyingPullback r).app (op ⦋0⦌) M) := by
    rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass, hV, hM, hN,
      pullbackClass_pullbackClass, pullbackClass_pullbackClass, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, mul_comm]
  exact exists_isPointwiseTensorOf_const
    ((Operators.isTensorOf_pair_iff (C := ⟨_, qcohProj _, isSymmetricMonoidal_qcoh _⟩)).2
      (sheafClass_eq_mul_iff.1 h))
    (Fin.forall_fin_two.2 ⟨(congrArg (· ≫ _) (SSet.const_comp _ _)).trans (SSet.const_comp _ _),
      (congrArg (· ≫ _) (SSet.const_comp _ _)).trans (SSet.const_comp _ _)⟩) (SSet.const_comp _ _)

variable {W T T₀ : ClassicalPrestack k} {L : StackLine W}

/-- Half-twisted crystals pull back to a product. -/
theorem exists_halfTwistedProd_class (T : ClassicalPrestack k)
    (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    ∃ M : (halfTwistedProd L T : SSet.{u + 1}) _⦋0⦌, sheafClass M.1 =
      pullbackClass (ClassicalPrestack.deRhamMap (fiberProductFst _ _)) (sheafClass F.1) := by
  obtain ⟨U, hU⟩ := exists_sheafClass_eq (Y := T.deRham) 1
  obtain ⟨M, hM⟩ := exists_sheafClass_eq
    (pullbackClass (ClassicalPrestack.deRhamMap (fiberProductFst _ _)) (sheafClass F.1) *
      pullbackClass (ClassicalPrestack.deRhamMap (fiberProductSnd _ _)) (sheafClass U))
  exact ⟨⟨M, Tori.mem_halfTwistedProd_of_sheafClass L _ F.2 U hM⟩, by
    rw [hM, hU, map_one, mul_one]⟩

/-- **An exterior product is the tensor product** of the pullbacks of a crystal on the second factor
and of a half-twisted crystal on any other product with the first. -/
theorem exists_isPointwiseTensorOf_exterior {g : T.toBasedCategory ⥤ᵇ T₀.toBasedCategory}
    {b : (halfTwistedProd L T₀ : SSet.{u + 1}) ⟶ halfTwistedProd L T}
    (hb : b ≫ (halfTwistedProd L T).ι =
      (halfTwistedProd L T₀).ι ≫ ClassicalPrestack.dmodPullback (rootGerbeBaseChange L g))
    {T' : Prestack k} {s : T.deRham ⟶ T'} (hs : IsIso s)
    {a : ((squareRootGerbe L).prod T).deRham ⟶ T'}
    (ha : a = ClassicalPrestack.deRhamMap (fiberProductSnd _ _) ≫ s)
    {N : (halfTwistedProd L T : SSet.{u + 1}) _⦋0⦌} (hN : N ∈ Tori.twistedExteriorCrystals L T) :
    ∃ (V : (QCoh T' : SSet.{u + 1}) _⦋0⦌) (M : (halfTwistedProd L T₀ : SSet.{u + 1}) _⦋0⦌),
      ∀ K : SSet.{u + 1}, ∃ x pr t,
        IsPointwiseTensorOf (qcohProj ((squareRootGerbe L).prod T).deRham)
          ![(SSet.const V : K ⟶ _) ≫ underlyingPullback a,
            (SSet.const M ≫ b) ≫ (halfTwistedProd L _).ι] x pr
          (SSet.const N ≫ (halfTwistedProd L _).ι) t := by
  obtain ⟨F, G, hN⟩ := hN
  obtain ⟨M, hM⟩ := exists_halfTwistedProd_class T₀ F
  obtain ⟨V, hV⟩ := exists_isPointwiseTensorOf_pullbacks hs
    (deRhamMap_comp_eq (rootGerbeBaseChange L g) (fiberProductFst _ _)) ha hN hM
  refine ⟨V, M, fun K => ?_⟩
  rw [Category.assoc, hb]
  exact hV K

end

namespace ModuleFibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))} {n : ℕ}

/-- **An exterior product is the tensor product of a crystal at the tuple of points and of the
pullback of a half-twisted crystal on the bundles.** -/
theorem exists_isPointwiseTensorOf_actingTuple
    {N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌}
    (hN : N ∈ Tori.twistedExteriorCrystals L (pointsStack X (ULift.{u} (Fin (n + 1))))) :
    ∃ (V : (QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌)
      (M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 0))) : SSet.{u + 1}) _⦋0⦌),
      ∀ K : SSet.{u + 1}, ∃ x pr t, IsPointwiseTensorOf (qcohProj (rootedTuples L (n + 1)).deRham)
        ![(SSet.const V : K ⟶ _) ≫ underlyingPullback (actingTuple L id),
          (SSet.const M ≫ labelPullback L Fin.elim0) ≫ (halfTwistedProd L _).ι] x pr
        (SSet.const N ≫ (halfTwistedProd L _).ι) t :=
  exists_isPointwiseTensorOf_exterior (labelPullback_ι L Fin.elim0) (isIso_stackTuples X _)
    (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (tuplesDiagonal_id X)).trans (Category.comp_id _))) hN

end ModuleFibre

end SatakeTheory
