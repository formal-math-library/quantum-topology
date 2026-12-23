import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopPoints
import Canon.Lemmas.MainEquivalence.Levels.RootThickening
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepCharts
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepReach

/-!
# Bundles with sections on the disc come from charts

Smooth locally on its base, each family of bundles with a section on the disc at a rational point is
the inverse image of a smooth chart of the stack of bundles with such a section and a square root of
a given line, changed by an arc and any given loop.

## Main results

* `SatakeTheory.MainEquivalence.IsDeep.hasInfinitesimalLifting`: deep families are charts.
* `SatakeTheory.MainEquivalence.exists_chart_offPoint`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry.ClassicalPrestack
  HopfAlgebra LanglandsStatement SatakeTheory.CoarseFunctor
open LaurentSeries (mapCoeffAlgHom)
open Opposite (op)
open scoped MonObj

/-- If an inverse image of a point that a loop moves is one of `Q`, moved by another loop, then the
inverse loops make of the latter an inverse image of the point. -/
theorem ClassicalLanglands.OffPoint.exists_hom_mul {k : Type u} [Field k]
    {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscCover X} {P Q : OffPoint G C}
    {A : CommAlgCat.{u} k} {i : P.algebra ⟶ A} {j : Q.algebra ⟶ A}
    {g g' : C.meet.obj (op P.algebra) ⟶ G} (hg : g * g' = 1) {c c' : C.meet.obj (op A) ⟶ G}
    (hc : c * c' = 1) {e : ((P.move g).push i).move c ⟶ Q.push j} (he : e.map = 𝟙 A)
    {l : C.meet.obj (op A) ⟶ G} (hl : l = c' * (C.meet.map i.op ≫ g')) :
    ∃ r : (Q.push j).move l ⟶ P.push i, r.map = 𝟙 A := by
  subst hl
  obtain ⟨f, T, h⟩ := e
  obtain rfl : f = 𝟙 A := he
  let m : (P.move g).push i ⟶ (Q.push j).move c' := moveBack (𝟙 _) hc ≫
    moveHom ⟨𝟙 A, T, h⟩ ((congrArg (· ≫ c') (C.meet.map_id _)).trans (Category.id_comp _))
  have hm : i ≫ m.map = i := (congrArg (i ≫ ·) (Category.id_comp (𝟙 A))).trans (Category.comp_id i)
  let n : P ⟶ ((Q.push j).move c').move (C.meet.map i.op ≫ g') :=
    moveBack (𝟙 P) hg ≫ moveHom ((P.move g).toPush i ≫ m)
      (congrArg (fun z => C.meet.map z.op ≫ g') hm)
  have hn : n.map = i := (Category.id_comp (i ≫ m.map)).trans hm
  exact ⟨moveMul _ _ _ ≫ factor n (P.toPush i) (𝟙 A) ((Category.comp_id _).trans hn).symm,
    Category.id_comp _⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {P : OffPoint (hopfGroup k H) (pointCover ht)}

/-- **Deep families are charts.** -/
theorem IsDeep.hasInfinitesimalLifting {m : ℕ} [Algebra.Smooth k P.algebra]
    (hP : IsDeep L ht m P) (c : RegluedRoot L P (𝟙 P.algebra) (loopSection k H _ 1))
    (F : Glueing P) : HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) F.toBun := by
  have hc : (squareRootGerbe L).HasInfinitesimalLifting c.point := by
    refine (hP k 1 (fun R _ _ f d _ => ⟨d, ?_⟩) (c.ofIso (CommAlgCat.isoMk
      (Algebra.TensorProduct.rid k k P.algebra)) ?_ ?_)).hasInfinitesimalLifting
    · rw [map_one, inv_one, one_mul, mul_one]
    · exact CommAlgCat.hom_ext (AlgHom.ext fun a => (Algebra.TensorProduct.rid_tmul k 1 a).trans
        (one_smul k a))
    · exact (puncturedDiscOverMap_loopSection k H _ _).trans (congrArg (loopSection k H _)
        (by rw [map_one]; exact map_one (pointsMap k H _)))
  have := c.isIso
  have : IsIso c.inv := inferInstanceAs (IsIso (inv c.hom.map))
  let w : SquareRootPoint L := c.point
  have : Algebra.FormallySmooth k ((bunStack X _).p.obj w.point) :=
    have : Algebra.Smooth k c.glueing.toBun.algebra := ‹Algebra.Smooth k P.algebra›
    (Algebra.Smooth.of_equiv (CommAlgCat.algEquivOfIso (asIso c.hom.map))).formallySmooth
  let n : c.glueing.toBun ⟶ F.toBun := c.glueing.hom F (OffPoint.moveTo (OffPoint.factor
    (P.toPush (𝟙 _)) (𝟙 P) (𝟙 _) (Category.comp_id _).symm) ((congrArg (_ ≫ ·)
      (loopSection_one _)).trans (MonObj.comp_one _)))
  obtain ⟨χ, hχ, -⟩ := (bunStack X (hopfGroup k H)).exists_factor c.hom n c.inv
    (IsIso.hom_inv_id c.hom.map).symm
  exact hasInfinitesimalLifting_of_smooth (w.hasInfinitesimalLifting_point (k := k) hc) χ
    ((congrArg (fun z => z.hom.toRingHom.Smooth) hχ).mpr
      (.of_bijective (ConcreteCategory.bijective_of_isIso c.inv)))

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

variable (L P) in
include hG in
/-- **Smooth locally every bundle with a section on the disc comes from a smooth chart** with a
square root of a line, changed by an arc and a given loop. -/
theorem exists_chart_offPoint (g : LoopGroup k H P.algebra) :
    ∃ (E : OffPoint (hopfGroup k H) (pointCover ht)) (_ : Algebra.Smooth k E.algebra)
      (S : CommAlgCat.{u} k) (f : P.algebra ⟶ S) (φ : E.algebra ⟶ S) (u : ArcGroup k H S)
      (m : (E.push φ).move (loopSection k H S
        (ArcGroup.toLoopGroup k H S u * pointsMap k H (mapCoeffAlgHom f.hom) g)) ⟶ P.push f),
      (∀ F : Glueing E, HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) F.toBun) ∧
        f.hom.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom) ∧
          m.map = 𝟙 S ∧ Nonempty (RegluedRoot L E (𝟙 E.algebra) (loopSection k H _ 1)) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨E, S, f, φ, u, hE, hdeep, hf, hs, -, ⟨e, he⟩, ⟨c⟩⟩ :=
    exists_isDeep (L := L) hG 0 (P.move (loopSection k H P.algebra g⁻¹))
  have h {A : CommAlgCat.{u} k} {a b : LoopGroup k H A} (w : a * b = 1) :
      loopSection k H A a * loopSection k H A b = 1 :=
    (loopSection_mul k H A a b).symm.trans ((congrArg _ w).trans (loopSection_one A))
  have hu := (map_mul (ArcGroup.toLoopGroup k H S) u u⁻¹).symm.trans
    ((congrArg _ (mul_inv_cancel u)).trans (map_one _))
  have hl := (loopSection_mul k H S (ArcGroup.toLoopGroup k H S u⁻¹) _).trans
    (congrArg (_ * ·) (puncturedDiscOverMap_loopSection k H f g).symm)
  exact (OffPoint.exists_hom_mul (P := P) (i := f) (h (inv_mul_cancel g)) (h hu) he hl).elim
    fun n hn => ⟨E, hE, S, f, φ, u⁻¹, n, hdeep.hasInfinitesimalLifting c, hf, hs, hn, ⟨c⟩⟩

end SatakeTheory.MainEquivalence

end
