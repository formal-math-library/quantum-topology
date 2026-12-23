import Canon.Lemmas.MainEquivalence.Irregular.OrbitPointMaps
import Canon.Lemmas.MainEquivalence.Levels.ConjugateArcs
import Canon.Lemmas.MainEquivalence.Levels.RelativeCharts
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepFamilies
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingClass
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion

/-!
# Charts from deep families of bundles

Every loop conjugates the arcs that are trivial to high order to arcs. So the bundles that the
universal point of a Whittaker orbit makes of a family of bundles form a smooth chart of the stack
of bundles, if the family is deep enough.

## Main results

* `SatakeTheory.MainEquivalence.keepsArcs_of_hasLevel`, `SatakeTheory.MainEquivalence.exists_keepsArcs`:
  loops and arcs of high order.
* `SatakeTheory.MainEquivalence.RegluedRoot.ofIso`: changed bundles over an isomorphic algebra.
* `SatakeTheory.MainEquivalence.exists_hasInfinitesimalLifting_orbitRoot`: the charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra
open scoped TensorProduct PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Loops of level `N` conjugate the arcs that are trivial to order `2N` to arcs. -/
theorem keepsArcs_of_hasLevel {ρ : MatrixRealisation k H} {N : ℕ} {B : Type u} [CommRing B]
    [Algebra k B] {g : LoopGroup k H B} (hg : OneLabel.HasLevel ρ N g) : KeepsArcs (2 * N) g := by
  intro R _ _ f c hc
  have hc' : OneLabel.truncateArc H (.of k R) (2 * N) c = 1 := by
    let q : R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (2 * N)} →ₐ[k]
        OneLabel.TruncatedDisc R (2 * N) :=
      Ideal.Quotient.liftₐ _ (OneLabel.TruncatedDisc.ofSeries.restrictScalars k) fun a ha => by
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
        change OneLabel.TruncatedDisc.ofSeries (b * PowerSeries.X ^ (2 * N)) = 0
        rw [map_mul, map_pow, OneLabel.TruncatedDisc.ofSeries_X,
          OneLabel.TruncatedDisc.coord_pow_eq_zero le_rfl, mul_zero]
    exact (congrArg (pointsMap k H q) hc).trans (map_one _)
  have hg' : OneLabel.HasLevel ρ N g⁻¹ := ⟨hg.2, (inv_inv g).symm ▸ hg.1⟩
  have h := OneLabel.HasLevel.conj_mem_range (R := .of k R) (hg'.map f) le_rfl hc'
  rw [map_inv, inv_inv] at h
  have e : LoopGroup.map k H f g = pointsMap k H (LaurentSeries.mapCoeffAlgHom f) g :=
    congrArg (pointsMap k H · g) (OpenWindow.mapAlgHom_eq_mapCoeffAlgHom f)
  rw [e]
  exact h

/-- **Every loop conjugates the arcs that are trivial to high order to arcs.** -/
theorem exists_keepsArcs [Algebra.FiniteType k H] {B : Type u} [CommRing B] [Algebra k B]
    (g : LoopGroup k H B) : ∃ m, KeepsArcs m g :=
  let ⟨ρ, _⟩ := exists_isSelfDual (k := k) (H := H)
  let ⟨N, hN⟩ := OneLabel.exists_hasLevel ρ g
  ⟨2 * N, keepsArcs_of_hasLevel (hN N le_rfl)⟩

variable [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  {L : StackLine (bunStack X (hopfGroup k H))}

section Transport

variable [QuasiCompact X.hom] {C : DiscCover X} {P : OffPoint (hopfGroup k H) C}
  {A : CommAlgCat.{u} k} {f : P.algebra ⟶ A} {g : C.meet.obj (.op A) ⟶ hopfGroup k H}

/-- A point over a bundle changed by a loop, over an isomorphic algebra. -/
def RegluedRoot.ofIso (c : RegluedRoot L P f g) {A' : CommAlgCat.{u} k} {f' : P.algebra ⟶ A'}
    {g' : C.meet.obj (.op A') ⟶ hopfGroup k H} (i : A' ≅ A) (hf : f' ≫ i.hom = f)
    (hg : C.meet.map i.hom.op ≫ g' = g) : RegluedRoot L P f' g' :=
  let E : Glueing ((P.push f').move g') := (Glueing.nonempty _).some
  { point := c.point
    glueing := E
    hom := E.hom c.glueing (OffPoint.moveHom
      (OffPoint.factor (P.toPush f') (P.toPush f) i.hom hf.symm) hg) ≫ c.hom
    isIso := by
      have := c.isIso
      exact inferInstanceAs (IsIso (i.hom ≫ c.hom.map)) }

end Transport

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  (ht : IsUniformizerAt x t) {Λ ι : Type u} [AddCommGroup Λ] (D : CellDatum k H ι Λ (Λ →+ ℤ))
  (b : D.P.Base) (ν : Λ →+ ℤ)

/-- **The universal point of an orbit makes a chart of every deep family of bundles.** -/
theorem exists_hasInfinitesimalLifting_orbitRoot :
    ∃ m : ℕ, ∀ P : OffPoint (hopfGroup k H) (pointCover ht), IsDeep L ht m P →
      ∀ c : OrbitRoot L ht D b P ν, (squareRootGerbe L).HasInfinitesimalLifting c.point := by
  obtain ⟨m, hm⟩ := exists_keepsArcs (D.orbitPoint b b.height ν k)
  refine ⟨m, fun P hP c => ?_⟩
  let B := MvPolynomial (D.OrbitIndex b b.height ν) k
  let i : CommAlgCat.of k (P.algebra ⊗[k] B) ≅ CommAlgCat.of k
      (MvPolynomial (D.OrbitIndex b b.height ν) P.algebra) :=
    CommAlgCat.isoMk ((MvPolynomial.algebraTensorAlgEquiv k P.algebra).restrictScalars k)
  let c' := c.ofIso (f' := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)
    (g' := loopSection k H _ (LoopGroup.map k H Algebra.TensorProduct.includeRight
      (D.orbitPoint b b.height ν k))) i ?_ ?_
  · exact (hP B _ hm c').hasInfinitesimalLifting
  · refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
    refine (MvPolynomial.algebraTensorAlgEquiv_tmul k P.algebra r 1).trans ?_
    rw [map_one, Algebra.smul_def, mul_one]
    rfl
  · refine (puncturedDiscOverMap_loopSection k H i.hom _).trans (congrArg (loopSection k H _) ?_)
    rw [← D.map_orbitPoint b b.height ν (Algebra.ofId k P.algebra)]
    refine congrArg (fun φ => pointsMap k H φ (D.orbitPoint b b.height ν k))
      (AlgHom.ext fun q => HahnSeries.ext (funext fun n => ?_) :
        (LaurentSeries.mapCoeffAlgHom i.hom.hom).comp (LaurentSeries.mapAlgHom
          Algebra.TensorProduct.includeRight) = LaurentSeries.mapCoeffAlgHom
            (MvPolynomial.mapAlgHom (Algebra.ofId k P.algebra)))
    rw [LaurentSeries.coeff_mapCoeffAlgHom, AlgHom.comp_apply, LaurentSeries.coeff_mapCoeffAlgHom]
    exact (MvPolynomial.algebraTensorAlgEquiv_tmul k P.algebra 1 (q.coeff n)).trans (one_smul _ _)

end SatakeTheory.MainEquivalence

end
