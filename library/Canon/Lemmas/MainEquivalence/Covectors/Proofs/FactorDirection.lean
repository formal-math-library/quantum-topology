import Canon.Lemmas.MainEquivalence.Covectors.FieldCharts
import Canon.Lemmas.MainEquivalence.Covectors.FiniteDirection
import Canon.Lemmas.MainEquivalence.Covectors.ProductDirection
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ChartIndependence
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.SchemeDiagonal

/-!
# Crystals that are finite along one factor

Let an algebra act on a crystal on a product of two stacks.  If on products of charts each section
lies in a finite module over the algebra and the functions on the second chart, stable under the
fields of this chart, then the covectors of the crystal vanish on the vectors that keep the first
component.

## Main definition

* `SatakeTheory.CoarseFunctor.Joint.IsFiniteAlong`: crystals that are finite along the second factor.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.eq_zero_of_isFiniteAlong`: their covectors.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]

/-- Modules on which an algebra `A` acts and that are finite in the direction of a coordinate: its
powers take each element into a finite module over the functions `S`, with coefficients in `A`. -/
def IsFiniteInDirection {R A S : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    [CommRing S] [Algebra k S] {N : ModuleCat.{u} (differentialOperators k R)} (β : A →ₐ[k] End N)
    (f : S →ₐ[k] R) {n : ℕ} (c : CoordinateSystem k R (Fin n)) (l : Fin n) : Prop :=
  ∀ x : N, ∃ s : Finset N, ∀ i : ℕ, c.derivOperator l ^ i • x ∈ AddSubgroup.closure
    {z | ∃ a b, ∃ y ∈ s, z = (β a).hom (mulOperator (k := k) (f b) • y)}

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {W T : ClassicalPrestack k} {A : Type u} [CommRing A] [Algebra k A]
  {F : StableHomotopy (isStableCategory_qcoh (W.prod T).deRham)} {β : A →ₐ[k] End F}

variable (β) in
/-- **Crystals that are finite along the second factor**: on products of charts, the second in a
given class, they are finite in the directions of the second chart, over its functions and the
algebra that acts. -/
def IsFiniteAlong (C : ObjectProperty T.obj) : Prop :=
  ∀ ⦃w : W.obj⦄ ⦃u : T.obj⦄ (_ : C u) ⦃P : (W.prod T).obj⦄ (m : w ⟶ P.fst) (n : u ⟶ P.snd)
    [Algebra.Smooth k (W.p.obj w)] [Algebra.Smooth k (T.p.obj u)]
    [Algebra.Smooth k ((W.prod T).p.obj P)] (h : IsProductPoint m n) ⦃i j : ℕ⦄
    (c : CoordinateSystem k (W.p.obj w) (Fin i)) (d : CoordinateSystem k (T.p.obj u) (Fin j))
    (l : Fin j) (q : ℤ), IsFiniteInDirection (chartAction β P q)
      (T.p.map n ≫ eqToHom P.base_eq).hom (h.coordinates c d) (Fin.natAdd i l)

/-- **Covectors of crystals that are finite along the second factor** vanish on the vectors that
keep the first component. -/
theorem IsCharacteristic.eq_zero_of_isFiniteAlong [IsNoetherianRing A] (hW : W.HasAffineDiagonal)
    (hT : T.HasAffineDiagonal) {C : ObjectProperty T.obj} (hW' : W.HasFieldCharts)
    (hT' : T.HasFieldCharts C) (hβ : IsFiniteAlong β C) {z : (W.prod T).obj}
    [IsDomain ((W.prod T).p.obj z)] {χ : A →ₐ[k] (W.prod T).p.obj z} {ξ : Covector z}
    (h : IsCharacteristic β χ ξ) {v : (W.prod T).obj} (g : v ⟶ z)
    (D : tangentVectors ((W.prod T).p.map g).hom) {w : W.obj} (m : w ⟶ v.fst)
    (hD : D.1 ∘ₗ (W.p.map m).hom.toLinearMap = 0) : ξ.toFun g D = 0 := by
  have hWT := hW.prod hT
  -- a point with values in a larger field which comes from a product of charts
  obtain ⟨z₁, j₁, e, hj₁⟩ := (W.prod T).exists_lift_iso z (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k ((W.prod T).p.obj z) (FractionRing ((W.prod T).p.obj z))))
  have hz₁ : IsField ((W.prod T).p.obj z₁) := (CommAlgCat.algEquivOfIso e).symm.toRingEquiv.isField
    (Field.toIsField (FractionRing ((W.prod T).p.obj z)))
  obtain ⟨y, j₂, w', u, P, a, b, t, i, j, c, d, hP, hC, hy, hw', hu, hw'', hu'⟩ :=
    hW'.exists_isProductPoint hT' hz₁
  have hdom : IsDomain ((W.prod T).p.obj y) := hy.isDomain
  have hinj : Function.Injective ((W.prod T).p.map (j₁ ≫ j₂)).hom := by
    have := (isSimpleRing_iff_isField _).2 hz₁
    have h₁ : Function.Injective ((W.prod T).p.map j₁).hom := by
      rw [hj₁]
      exact (CommAlgCat.algEquivOfIso e).injective.comp (IsFractionRing.injective _ _)
    rw [Functor.map_comp]
    exact (((W.prod T).p.map j₂).hom.toRingHom.injective).comp h₁
  -- the image of the covector belongs to the product of charts
  obtain ⟨w₀, _, n₀, c₀, g₀, i₀, hl₀, -⟩ := id h
  obtain ⟨ξ', hξ', -⟩ := Covector.existsUnique_isMap hl₀ (fun b => by
    obtain ⟨v, m, n, h, -⟩ := hWT w₀ b
    exact ⟨v, m, n, fun _ => h⟩) (hWT.haveSmoothCoproduct hl₀ hl₀) ξ g₀ (j₁ ≫ j₂)
  have := hP.smooth
  obtain ⟨q, h₁⟩ := (isCharacteristic_iff β _ (fun _ _ _ _ ha hb => hWT.haveSmoothCoproduct ha hb)
    hy (hP.hasInfinitesimalLifting hw'' hu') (hP.coordinates c d) t ξ').1 (h.map hξ')
  have : IsNoetherianRing (A ⊗[k] T.p.obj u) := Algebra.FiniteType.isNoetherianRing A _
  have h₂ := ξ'.eq_zero_of_isProductPoint hP hu' t c d (fun l =>
    h₁.eq_zero _ (hβ hC a b hP c d l q)) (g ≫ j₁ ≫ j₂) (tangentPush (j₁ ≫ j₂) rfl D) m (by
      ext r
      exact (congrArg ((W.prod T).p.map (j₁ ≫ j₂)).hom (LinearMap.congr_fun hD r)).trans
        (map_zero _))
  exact hinj (((hξ' g D).symm.trans h₂).trans (map_zero _).symm)

end SatakeTheory.CoarseFunctor.Joint

end
