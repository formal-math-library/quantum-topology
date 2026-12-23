import Canon.Lemmas.MainEquivalence.Uniformisation.LoopForm
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopMaps
import Canon.Lemmas.MainEquivalence.Uniformisation.RigidCover

/-!
# The linear form at one point determines a covector

A covector of a bundle on a curve has a linear form on the Lie algebra of loops at a point. The form
determines the covector, and the form of the image of a covector over a larger algebra is the image
of its form.

## Main results

* `ClassicalLanglands.exists_tangentLoop_eq`: the loops that are trivial at `ε = 0`.
* `ClassicalLanglands.Glueing.loopForm_of_isMap`: images of covectors.
* `ClassicalLanglands.Glueing.eq_of_loopForm_eq`: the form determines the covector.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack HopfAlgebra LaurentSeries
open LanglandsStatement (hopfGroup)
open scoped MonObj PowerSeries LaurentSeries

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {A B : CommAlgCat.{u} k}

/-- **All loops that are trivial at `ε = 0`** come from tangent vectors. -/
theorem exists_tangentLoop_eq {g : LoopGroup k H (dualNumbers A)}
    (h : pointsMap k H (mapCoeffAlgHom (ofDualNumbers A).hom) g = 1) :
    ∃ v, tangentLoop v = g := by
  have hc (f : A⸨X⸩) (n : ℤ) : (mapCoeffAlgHom (toDualNumbers A).hom f *
      HahnSeries.C DualNumber.eps : (DualNumber A)⸨X⸩).coeff n = .inr (f.coeff n) := by
    rw [mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
    show (DualNumber.eps : DualNumber A) * TrivSqZeroExt.inl (f.coeff n) = _
    exact TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]; rfl) (by
      rw [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps]
      simp)
  refine exists_firstOrderPoint_eq (fun r hr => HahnSeries.ext (funext fun n => ?_)) fun x =>
    ⟨(g.toAlgHom x).map (TrivSqZeroExt.sndHom A A), HahnSeries.ext (funext fun n => ?_)⟩
  · have h1 := congrArg (fun z : (DualNumber A)⸨X⸩ => (z.coeff n).snd) hr
    rw [hc] at h1
    exact h1
  · have h1 := congrArg (fun g : LoopGroup k H A => (g.toAlgHom x).coeff n) h
    have h2 : ((g.toAlgHom x).coeff n : DualNumber A).fst = if n = 0 then
        algebraMap k A (Coalgebra.counit x) else 0 := by
      refine h1.trans ?_
      rw [Points.toAlgHom_one_apply, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single]
      split_ifs <;> rfl
    rw [HahnSeries.coeff_add, hc, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [h2]
      split_ifs <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
    · split_ifs <;> simp [TrivSqZeroExt.algebraMap_eq_inl']

namespace Glueing

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {P Q : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.FiniteType k H] {E : Glueing P}
  {F : Glueing Q} {φ : Covector (X := bunStack X (hopfGroup k H)) E.toBun}

/-- **The linear form of the image of a covector** is the image of its form. -/
theorem loopForm_of_isMap {φ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun} {m : P ⟶ Q}
    (h : φ.IsMap (E.hom F m) φ') (v : tangentSpace k H P.algebra⸨X⸩) :
    F.loopForm φ' (tangentBaseChange (mapCoeffAlgHom m.map.hom) v) =
      m.map.hom (E.loopForm φ v) := by
  have e : tangentLoop (tangentBaseChange (mapCoeffAlgHom m.map.hom) v) =
      pointsMap k H (mapCoeffAlgHom (dualNumberMap m.map.hom)) (tangentLoop v) := by
    refine (firstOrderPoint_tangentBaseChange _ _ _ v).trans
      ((firstOrderPoint_congr _ _ v ?_ ?_ _).trans (pointsMap_firstOrderPoint _ _ v _).symm)
    · refine AlgHom.ext fun f => HahnSeries.ext (funext fun n => ?_)
      exact ((dualNumberMap_apply m.map.hom (.inl (f.coeff n))).trans (by simp)).symm
    · refine Eq.trans ?_ (mapCoeffAlgHom_C (CommAlgCat.ofHom (dualNumberMap m.map.hom) :
        dualNumbers P.algebra ⟶ dualNumbers Q.algebra) _).symm
      exact congrArg HahnSeries.C ((dualNumberMap_apply m.map.hom _).trans
        (TrivSqZeroExt.ext (by simp) (by simp))).symm
  have e' : loopSection k H (dualNumbers Q.algebra)
      (tangentLoop (tangentBaseChange (mapCoeffAlgHom m.map.hom) v)) =
      (pointCover ht).meet.map (CommAlgCat.ofHom (dualNumberMap m.map.hom)).op ≫
        loopSection k H (dualNumbers P.algebra) (tangentLoop v) :=
    (congrArg _ e).trans (puncturedDiscOverMap_loopSection (k := k) (H := H)
      (CommAlgCat.ofHom (dualNumberMap m.map.hom) : dualNumbers P.algebra ⟶ _) _).symm
  exact (loopValue_congr φ' e' _ (e' ▸ map_loopSection_tangentLoop _)).trans
    (loopValue_of_isMap _ (map_loopSection_tangentLoop v) h _)

/-- **A covector is determined by its linear form at one point.** -/
theorem eq_of_loopForm_eq [CharZero k] [AlgebraicGeometry.IsIntegral X.left] [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {φ' : Covector (X := bunStack X (hopfGroup k H)) E.toBun}
    (h : ∀ v, E.loopForm φ v = E.loopForm φ' v) : φ = φ' :=
  eq_of_loopValue_eq (liftsFrames_pointCover ht H) (isRigid_pointCover ht hH) fun g w => by
    obtain ⟨c, rfl⟩ : ∃ c, loopSection k H (dualNumbers P.algebra) c = g :=
      ⟨Points.ofAlgHom k H (algHomEquivSpec.symm g), algHomEquivSpec.apply_symm_apply g⟩
    obtain ⟨v, rfl⟩ := exists_tangentLoop_eq (g := c) (Points.toAlgHom_injective
      (algHomEquivSpec.injective (((puncturedDiscOverMap_loopSection (k := k) (H := H)
        _ _).symm.trans w).trans algHomEquivSpec_one.symm)))
    exact h v

end Glueing

end ClassicalLanglands

end
