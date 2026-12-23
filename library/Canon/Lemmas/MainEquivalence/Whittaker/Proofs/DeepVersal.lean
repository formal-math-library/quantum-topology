import Canon.Lemmas.MainEquivalence.Levels.ConjugateArcs
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopForm
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepFamilies
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.RegluedLifting
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingClass

/-!
# Versal families are deep

A family of bundles with sections on the disc that is versal up to arcs that are the unit to a high
order is deep.

## Main results

* `SatakeTheory.MainEquivalence.isDeep_of_isVersal`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement Opposite SatakeTheory.OneLabel
open scoped MonObj PowerSeries TensorProduct

/-- The factors of a tensor product, in the other order. -/
theorem formallySmooth_productMap (k A B : Type u) [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] : (Algebra.TensorProduct.productMap
      (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)
        Algebra.TensorProduct.includeLeft).toRingHom.FormallySmooth := by
  have e : Algebra.TensorProduct.productMap (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)
      Algebra.TensorProduct.includeLeft = (Algebra.TensorProduct.comm k B A).toAlgHom :=
    Algebra.TensorProduct.ext' fun a b => by simp
  rw [e]
  exact RingHom.FormallySmooth.of_bijective (Algebra.TensorProduct.comm k B A).bijective

namespace ClassicalLanglands

/-- A morphism of bundles with points, seen after the point is moved by a loop and back. -/
def OffPoint.moveBack {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {C : DiscCover X} {P Q : OffPoint G C} (m : P ⟶ Q) {g h : C.meet.obj (op Q.algebra) ⟶ G}
    (w : g * h = 1) : P ⟶ (Q.move g).move h where
  map := m.map
  torsor := m.torsor
  point := by
    have e : lift (lift Q.point g ≫ Q.torsor.act) h ≫ Q.torsor.act = Q.point :=
      (Q.torsor.action.act_mul _ _ _).symm.trans (w ▸ Q.torsor.action.act_one_point _)
    exact (congrArg (· ≫ m.torsor.hom) e).trans m.point

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Arcs that are the unit to an order are the unit modulo smaller powers of the coordinate. -/
theorem exists_eq_of_mem_levelArcs {m n : ℕ} (hmn : m ≤ n) {A : CommAlgCat.{u} k}
    {h : discOver k A ⟶ hopfGroup k H} (hh : h ∈ levelArcs (hopfGroup k H) n A) :
    ∃ c : ArcGroup k H A, algHomEquivSpec c.val.ofConv = h ∧
      pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : A⟦X⟧) ^ m})) c = 1 := by
  obtain ⟨a, rfl⟩ := algHomEquivSpec.surjective h
  have hb : truncateArc H A n (Points.ofAlgHom k H a) = 1 :=
    Units.ext (WithConv.ofConv_injective (algHomEquivSpec.injective
      ((algHomEquivSpec_comp _ _).trans (Eq.trans hh algHomEquivSpec_one.symm))))
  refine ⟨Points.ofAlgHom k H a, rfl, Units.ext (WithConv.ofConv_injective
    (AlgHom.ext fun x => Eq.trans ?_ ((Ideal.Quotient.mkₐ k _).commutes
      (Coalgebra.counit (R := k) x))))⟩
  have hx : (TruncatedDisc.ofSeries (a x) : TruncatedDisc A n) =
      TruncatedDisc.ofSeries (algebraMap k _ (Coalgebra.counit (R := k) x)) :=
    (congrArg (fun u => u.val.ofConv x) hb).trans
      (((TruncatedDisc.ofSeries : A⟦X⟧ →ₐ[A] TruncatedDisc A n).restrictScalars k).commutes _).symm
  refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (PowerSeries.X_pow_dvd_iff.2
    fun i hi => ?_))
  have hi := hi.trans_le hmn
  rw [map_sub, ← TruncatedDisc.coeff_ofSeries hi, ← TruncatedDisc.coeff_ofSeries hi]
  exact sub_eq_zero.2 (congrArg (TruncatedDisc.coeff i) hx)

end ClassicalLanglands

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (L : StackLine (bunStack X (hopfGroup k H)))
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  (ht : IsUniformizerAt x t)

/-- **Versal families are deep.** -/
theorem isDeep_of_isVersal (h2 : IsUnit (2 : k)) {m n : ℕ} (hmn : m ≤ n)
    {P : OffPoint (hopfGroup k H) (pointCover ht)}
    (hP : P.IsVersal (squareZeroThickenings k) (levelArcs (hopfGroup k H) n)) :
    IsDeep L ht m P := by
  intro B _ _ g hg c
  let inl : P.algebra ⟶ .of k (P.algebra ⊗[k] B) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let inr : CommAlgCat.of k B ⟶ .of k (P.algebra ⊗[k] B) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  have hmap {A : CommAlgCat.{u} k} (b : CommAlgCat.of k B ⟶ A) : (pointCover ht).meet.map b.op ≫
      loopSection k H (.of k B) g⁻¹ = (loopSection k H A (LoopGroup.map k H b.hom g))⁻¹ := by
    refine (puncturedDiscOverMap_loopSection k H b g⁻¹).trans ?_
    rw [← loopSection_inv, ← map_inv]
    exact congrArg (fun z => loopSection k H A (pointsMap k H z g⁻¹))
      (OpenWindow.mapAlgHom_eq_mapCoeffAlgHom b.hom).symm
  refine c.hasRelativeLifting_point h2 (c.glueing.hasRelativeLifting_of_isVersal hP
    (OffPoint.moveBack (P.toPush inl) ?_) inr ?_ (loopSection k H (.of k B) g⁻¹) rfl
      fun A b h hh => ?_)
  · rw [hmap]
    exact mul_inv_cancel _
  · exact formallySmooth_productMap k P.algebra B
  · obtain ⟨a, rfl, ha⟩ := exists_eq_of_mem_levelArcs hmn hh
    obtain ⟨d, hd⟩ := hg A b.hom a ha
    refine ⟨algHomEquivSpec d.val.ofConv, (loopSection_toLoopGroup k H A d).symm.trans ?_⟩
    rw [hd, loopSection_mul, loopSection_mul, loopSection_inv, loopSection_toLoopGroup, hmap]
    exact congrArg₂ (· * ·) rfl (inv_inv _).symm

end SatakeTheory.MainEquivalence

end
