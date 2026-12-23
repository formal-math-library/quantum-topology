import Canon.Lemmas.MainEquivalence.Push.LineFrames
import Canon.Lemmas.MainEquivalence.Uniformisation.NearbyPoints

/-!
# Frames of a line with a section on a disc

Let a line on a curve have a section whose only zero is a rational point, of order `n`. Then the
line has a frame on the disc at this point in which the section is `t ^ n`, and the section is
invertible off the point, also after a change of the algebra.

## Main results

* `MainEquivalence.SectionOfLine.HasZeros.exists_discFrame`
* `MainEquivalence.SectionOfLine.HasZeros.exists_units_off`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open BunUnipotent ClassicalLanglands LanglandsStatement SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.PointFibre (ratPoint constantPoint testHom_ofId_comp
  algHomEquivSpec_constantCoeff_comp_discMapOver)
open scoped MonObj PowerSeries

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {y : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint y))} (ht : IsUniformizerAt (ratPoint y) t)
  {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {s : SectionOfLine L} {n : ℕ}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The disc at a point in a chart. -/
theorem discMapOver_eq_comp_toConstant {A : Type u} [CommRing A] [Algebra k A]
    {w : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {e : A →ₐ[k] k⟦X⟧}
    (h : discMap ht = algHomEquivSpec e ≫ w) :
    discMapOver ht (CommAlgCat.of k k) = algHomEquivSpec e ≫ toConstant w := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (lift_fst _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (algHomEquivSpec e ≫ ·) (lift_fst _ _))).symm)
    rw [← h]
    refine (congrArg (· ≫ discMap ht) (Over.OverMorphism.ext ?_)).trans (Category.id_comp _)
    refine (congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) ?_).trans (Spec.map_id _)
    exact RingHom.ext fun f => PowerSeries.ext fun m => PowerSeries.coeff_map _ _ _
  · exact algHomEquivSpec.symm.injective (Subsingleton.elim (α := k →ₐ[k] k⟦X⟧) _ _)

include ht

/-- **A frame of the line on the disc** in which the section is a power of the coordinate. -/
theorem SectionOfLine.HasZeros.exists_discFrame (hs : s.HasZeros fun _ : Fin n => y) :
    ∃ l : discOver k (CommAlgCat.of k k) ⟶ L.tot, l ≫ L.proj = discMapOver ht (CommAlgCat.of k k) ∧
      lineMonoidEquiv (A := k⟦X⟧) (l ≫ s.toFun) = PowerSeries.X ^ n := by
  obtain ⟨A, _, _, w, e, t₀, _, hpar, he, hdisc, -, -⟩ := ht.exists_parameterChart
  let ε : A →ₐ[k] k := (SatakeTheory.PointFibre.centre k).comp e
  have hε : algHomEquivSpec ε ≫ w = y := by
    have h₁ : constantPoint (ratPoint y) k = y :=
      (testHom_ofId_comp (CommAlgCat.of k k) y).symm.trans ((congrArg (· ≫ y)
        ((congrArg algHomEquivSpec (Subsingleton.elim (Algebra.ofId k k) (AlgHom.id k k))).trans
          algHomEquivSpec_id)).trans (Category.id_comp y))
    have h₂ : algHomEquivSpec ε ≫ toConstant w =
        CartesianMonoidalCategory.lift (constantPoint (ratPoint y) k) (𝟙 _) :=
      (congrArg (· ≫ toConstant w) (algHomEquivSpec_comp _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (discMapOver_eq_comp_toConstant ht hdisc).symm).trans
          (algHomEquivSpec_constantCoeff_comp_discMapOver ht k)))
    exact (congrArg (algHomEquivSpec ε ≫ ·) (lift_fst w _)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst X _) h₂).trans
        ((lift_fst _ _).trans h₁)))
  have h₀ : ε t₀ = 0 := (congrArg PowerSeries.constantCoeff he).trans PowerSeries.constantCoeff_X
  have hker : RingHom.ker ε.toRingHom = Ideal.span {t₀} := by
    refine le_antisymm (fun a ha => ?_) ((Ideal.span_singleton_le_iff_mem _).2 h₀)
    obtain ⟨b, hb⟩ := hpar.exists_eq_constant_add a
    have h : ε a = hpar.constant a := by
      rw [hb, map_add, map_mul, h₀, zero_mul, add_zero, ← hb]
      exact AlgHom.commutes ε _
    rw [hb, ← h, show ε a = 0 from ha, map_zero, zero_add]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨l, hl, hl'⟩ := exists_lineFrame hs (comap_graphsIdeal_toConstant hε hker n)
  refine ⟨algHomEquivSpec e ≫ l, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (algHomEquivSpec e ≫ ·) hl).trans
      (discMapOver_eq_comp_toConstant ht hdisc).symm)
  · refine (congrArg (lineMonoidEquiv (A := k⟦X⟧)) ((Category.assoc _ _ _).trans
      (congrArg (algHomEquivSpec e ≫ ·) hl'))).trans ((lineMonoidEquiv_comp e _).trans ?_)
    rw [MulEquiv.apply_symm_apply, map_pow, he]

/-- **A section whose only zero is a rational point is invertible off this point.** -/
theorem SectionOfLine.HasZeros.exists_units_off (hs : s.HasZeros fun _ : Fin n => y)
    {A : CommAlgCat.{u} k} (φ : CommAlgCat.of k k ⟶ A) :
    ∃ u, (L.pullback (X ◁ (algSpec (.of k)).map φ.op)).pullbackFst
      ((pointCover ht).offMap.app (op A)) ≫ (s.pullback (X ◁ (algSpec (.of k)).map φ.op)).toFun =
        u ≫ lineUnitsInclusion k := by
  obtain ⟨u, hu⟩ := hs.exists_units
  have h₀ : Function.Surjective
      (PrimeSpectrum.comap (CommAlgCat.ofHom (Algebra.ofId k k)).hom.toRingHom) :=
    fun p => ⟨p, PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl)⟩
  obtain ⟨v, hv⟩ := exists_off_graphsComplement ht (CommAlgCat.ofHom (Algebra.ofId k k)) h₀
    (testHom_ofId_comp (.of k k) y) (Fin n)
  let p := (pointCover ht).off.map φ.op ≫ v
  let w := (pointCover ht).offMap.app (op A)
  have hp : w ≫ X ◁ (algSpec (.of k)).map φ.op = p ≫ graphsComplementι _ :=
    ((pointCover ht).offMap.naturality φ.op).symm.trans
      ((congrArg (_ ≫ ·) hv.symm).trans (Category.assoc _ _ _).symm)
  have hl := MapOver.lift_hom_fst (MapOver.ofPullback L (graphsComplementι fun _ : Fin n => y))
    ((MapOver.ofPullback (L.pullback (X ◁ (algSpec (.of k)).map φ.op)) w).comp (.ofPullback L _)) p
      hp.symm
  exact ⟨_ ≫ u, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.toFun) hl.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hu).trans (Category.assoc _ _ _).symm)))⟩

end MainEquivalence

end
