import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.MoveValues

/-!
# Moves of any section as values of maps of sheaves

Let a section over the points of one operator have a universal value at an output.  Over a field
algebra its move at a point is slot injective in the degrees in which the universal map of sheaves,
followed by the transport to a point of the end, is injective on classes.

## Main result

* `SatakeTheory.isSlotInjective_move_of_values`: the criterion.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Koszul LanglandsSpectral
  LanglandsTheory
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {q : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))
  {σ : ComposableArrows O 1} {r : Fin (π.obj (σ.obj 1)).card}
  {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)

include hc hW in
/-- **The move of a section at a point is slot injective** in degrees of total `N` if, at the dg
points over it, the universal map of sheaves followed by the transport to a point of the end is
injective on classes of degree `N`. -/
theorem isSlotInjective_move_of_values (hu : IsUniversalValue hs (pushHom r) (𝟙 _))
    (hr : ∃ i, positionMap π (σ.map (homOfLE (Fin.zero_le 1))) i = some r)
    (hB : IsFieldAlgebra B) (b y : (pullback a (toAnimated k)) _⦋0⦌)
    (w : (pullback a (toAnimated k)) _⦋1⦌)
    (hw : (pullback.snd a (toAnimated k)).app _ w = (DGAlgebra k).σ 0 (algebraVertex B))
    (hw₁ : (pullback a (toAnimated k)).δ 1 w = b) (hw₀ : (pullback a (toAnimated k)).δ 0 w = y)
    (hwσ : (pullback.fst a (toAnimated k) ≫ ω).app _ w =
      ComposableArrows.mk₁ ((SubOperation.toOperation σ).map (pushHom r)))
    (hb : (pullback.fst a (toAnimated k) ≫ ω).app _ b =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (startPart r)))
    {N : ℤ}
    (H : ∀ (m : (Prestack.QCoh (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (n : (Prestack.QCoh (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (d : SSet.Edge m ((Prestack.underlyingPullback
        (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n))
      (x : (Prestack.QCohTensor (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (θ : SSet.Edge x m.1),
      x = (sectionsPullback (moduleFamilyProj k) (Hecke.fibreSpaceIso hlift hfac hc hW _).hom
          (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
            (SSet.yonedaEquiv (partValue (startPart r) hs)) →
      IsCoCartesianEdge (Prestack.qcohProj _) θ.edge →
      (Prestack.qcohProj _).app _ θ.edge =
        ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map (pushHom r)) →
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap
        (opTransport hlift hfac r))).IsUniversalArrowTo
        (N := HomotopyCategory.mk n) (HomotopyCategory.homMk d.toTruncated) →
      ∀ (v : (Prestack.dgPoints (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
        (yb : (Prestack.dgPoints (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
        (e : SSet.Edge ((Prestack.dgPointsMap
          (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ v) yb)
        (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex B)
        (hyb : (Prestack.dgPoints.algebra _).app _ yb = algebraVertex B),
      (Prestack.dgPoints.algebra _).app _ e.edge = (DGAlgebra k).σ 0 (algebraVertex B) →
      (∀ θe : (opTransport hlift hfac r).obj (ClassicalPrestack.classicalPointAt v) ⟶
          ClassicalPrestack.classicalPointAt yb,
        (ClassicalPrestack.classicalPoints _).app _ e.edge = ComposableArrows.mk₁ θe →
          c.app _ ((pullback.fst a (toAnimated k)).app _ w) = ComposableArrows.mk₁
            (transportHom q hlift ((SubOperation.toOperation σ).map (pushHom r))
              (ClassicalPrestack.classicalPointAt v) ≫ θe.1)) →
      ∀ (T : SSet.Edge (valueVertexAt hv ((Prestack.underlyingPullback
          (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n))
          (valueVertexAt hyb n)),
      T.edge = (Prestack.qcohFamily (opFibre hlift hfac (endPart r)).deRham).app _
        (e.edge, (Prestack.QCoh (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}).σ 0 n) →
      ∀ {p p₁ l} (hd : fibre (levelEdgeMap (valueEdgeAt hv d)).indexHom p₁ = {p})
        (hT : fibre (levelEdgeMap T).indexHom l = {p₁})
        (u : ((vertexTuple (valueVertexAt hv m)).obj p).homology N),
        unaryClass (levelEdgeMap T) l hT N
            (unaryClass (levelEdgeMap (valueEdgeAt hv d)) p₁ hd N u) = 0 →
        u = 0)
    (j : Fin _) (e : Fin _ → ℤ) (he : ∑ z, e z = N) :
    IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r b hb).map
      s)) j e := by
  have hy : (pullback.fst a (toAnimated k) ≫ ω).app _ y =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r)) := by
    rw [← hw₀, SSet.δ_naturality_apply, hwσ]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨R, hR, hRw⟩ := exists_edge (endHom r) w
    (hwσ.trans (congrArg ComposableArrows.mk₁ toOperation_endHom.symm))
    (pointOf (raisedPart r) b hb) (pointOf (endPart r) y hy)
    (hw₁.trans (val_pointOf (raisedPart r) b hb).symm)
    (hw₀.trans (val_pointOf (endPart r) y hy).symm)
  obtain ⟨T, hT, hTc⟩ := exists_partTransport_transport_chains hlift @hfac hc hW (pushHom r)
  obtain ⟨x, m, n, θ, d, g, hx, hn, hg, hθp, hθ, ⟨S⟩, hd⟩ :=
    exists_isUniversalArrowTo_valueEdge hlift @hfac hc hW hs r hu T hT
  obtain ⟨v, hvb⟩ := exists_fibrePoint hlift @hfac hc hW _ b hb
  obtain ⟨yb, hyy⟩ := exists_fibrePoint hlift @hfac hc hW _ y hy
  have hv := (algebra_fibrePoint hlift @hfac hc hW _ v).symm.trans
    ((congrArg _ (hvb.trans hw₁.symm)).trans (algebra_of_edge hw 1))
  have hyb := (algebra_fibrePoint hlift @hfac hc hW _ yb).symm.trans
    ((congrArg _ (hyy.trans hw₀.symm)).trans (algebra_of_edge hw 0))
  obtain ⟨-, hyn, ε, hεB, hεc, Te, hTe, Θ, hA, hΘ, key⟩ := exists_moveFactor hlift @hfac hc hW hs
    T hT hTc hn hg hθ S hB hv hyb hvb hyy hb hy hw R hRw
  let R₁ : SSet.Edge (s.app _ (pointOf (raisedPart r) b hb).point) (valueVertexAt hyb n) :=
    SSet.Edge.mk (R.map s).edge (R.map _).src_eq ((R.map s).tgt_eq.trans hyn)
  obtain ⟨p⟩ := nonempty_position hv m
  obtain ⟨i⟩ := nonempty_position hv ((Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (opTransport hlift @hfac r))).app _ n)
  obtain ⟨l⟩ := nonempty_position hyb n
  have hTi := fibre_levelEdgeMap_qcohFamily Te hTe i l
  have hDi := fibre_valueEdgeAt hv d p i
  have hl : fibre (levelEdgeMap R₁).indexHom l = {j} :=
    fibre_singleton_ofEq (R.map _) R₁ rfl (fun l j => fibre_restriction_eq hs hb hy R hR l j) l j
  obtain ⟨hfib, hval⟩ := key R₁ rfl hl hTi hDi
  obtain ⟨huniv, hne⟩ := fibre_move_eq_univ hs hb j
  with_reducible
    refine isSlotInjective_of_two_steps hl hDi hTi hfib
      (hΘ p ((hfib.trans huniv).symm ▸ hne hr)) hA hval ?_ ?_ (N := N)
  · exact (Finset.sum_congr huniv fun _ _ => rfl).trans he
  · with_reducible exact H m n d x θ hx hθ hθp hd v yb ε hv hyb hεB hεc Te hTe hDi hTi

end SatakeTheory

end
