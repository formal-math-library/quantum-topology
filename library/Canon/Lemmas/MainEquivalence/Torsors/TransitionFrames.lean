import Canon.Lemmas.MainEquivalence.Chart.FrameTransition
import Canon.Lemmas.MainEquivalence.VacuumCharacter.ChangedPoints
import Canon.MainEquivalence.MovedCovector

/-!
# Transitions of bundles and loops

A bundle on a curve times an affine scheme with sections on two charts of the curve has a transition
on the overlap.  If the second chart contains a given point, then the bundle has a frame on the disc
at this point.  If the transition of another bundle differs from it by a point of the group over the
second chart off the point, then this bundle comes from the first one by a loop.

## Main definition

* `ClassicalLanglands.Picard.TwoChartCover.HasTransition`: the transitions of a bundle.

## Main results

* `LanglandsStatement.TorusFrame.IsGluedBy.hasTransition`: the transition of a glued bundle.
* `LanglandsStatement.TorusFrame.exists_discFrame`: bundles with two transitions and loops.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra LanglandsStatement BunUnipotent BunUnipotent.Cospan
open PositiveGradedBialgebra SatakeTheory.MainEquivalence
open ClassicalLanglands.Picard (TwoChartCover)
open scoped TensorProduct MonObj

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]

/-- **The transitions of a bundle** over two charts of a curve: the bundle has sections on the
charts that differ on the overlap by this point of the group. -/
def ClassicalLanglands.Picard.TwoChartCover.HasTransition {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) (b : BunPoint X (hopfGroup k H))
    (g : Points k H (C.toTwoChartCurve.A ⊗[k] b.algebra)) : Prop :=
  ∃ (e₀ : affineBase ((chartFunctor (.of k C.toTwoChartCurve.A₀)).obj b.algebra) ⟶ b.torsor.tot)
    (e₁ : affineBase ((chartFunctor (.of k C.toTwoChartCurve.A₁)).obj b.algebra) ⟶ b.torsor.tot),
    e₀ ≫ b.torsor.proj = chartIncl C.ι₀ b.algebra ∧
    e₁ ≫ b.torsor.proj = chartIncl C.ι₁ b.algebra ∧
    affineMap ((chartMap (CommAlgCat.ofHom C.toTwoChartCurve.i₁)).app b.algebra) ≫ e₁ =
      lift (affineMap ((chartMap (CommAlgCat.ofHom C.toTwoChartCurve.i₀)).app b.algebra) ≫ e₀)
        (Generators.specPointsEquiv _ g) ≫ b.torsor.act

namespace BunUnipotent

variable {Λ : Type u} [AddCommGroup Λ] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {F : SchemeTorsor (SplitTorus.scheme k Λ) C}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C} {t : C.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  {c : TwoCharts Λ C F R₀ R₁ R a₀ a₁} (q : PointParameter ht c.chart₀ c.chart₁)
  {b : BunPoint C (hopfGroup k H)} {e₀ : (c.frame b.algebra).piece₀ ⟶ b.torsor.tot}
  {e₁ : (c.frame b.algebra).piece₁ ⟶ b.torsor.tot}
  {g : (c.frame b.algebra).overlap ⟶ hopfGroup k H}

/-- A bundle with sections on two charts has a frame on the disc, and its changes by the loops of
points of the group off the point have the changed transitions. -/
theorem PointParameter.exists_discFrame [Algebra.FinitePresentation k H]
    (h₀ : e₀ ≫ b.torsor.proj = (c.frame b.algebra).incl₀)
    (h₁ : e₁ ≫ b.torsor.proj = (c.frame b.algebra).incl₁)
    (hg : (c.frame b.algebra).res₁ ≫ e₁ =
      lift ((c.frame b.algebra).res₀ ≫ e₀) g ≫ b.torsor.act) :
    ∃ r : DiscFrame ht b, ∀ {B : CommAlgCat.{u} k} (f : b.algebra ⟶ B) (l : LoopGroup k H B)
      (G : Glueing ((r.offPoint.push f).move (loopSection k H B l)))
      {b' : BunPoint C (hopfGroup k H)} (θ : B ⟶ b'.algebra)
      {e₀' : (c.frame b'.algebra).piece₀ ⟶ b'.torsor.tot}
      {e₁' : (c.frame b'.algebra).piece₁ ⟶ b'.torsor.tot}
      (_ : e₀' ≫ b'.torsor.proj = (c.frame b'.algebra).incl₀)
      (_ : e₁' ≫ b'.torsor.proj = (c.frame b'.algebra).incl₁)
      (S : PunctureAlgebra c q b'.algebra) {u : Points k H S.algebra}
      (_ : pointsMap k H S.laurent.hom u = pointsMap k H (LaurentSeries.mapCoeffAlgHom θ.hom) l)
      (_ : (c.frame b'.algebra).res₁ ≫ e₁' = lift ((c.frame b'.algebra).res₀ ≫ e₀')
        ((c.frameMap (f ≫ θ)).mapOverlap ≫ g *
          Generators.specPointsEquiv _ (pointsMap k H S.restrict.hom u)) ≫ b'.torsor.act),
      ∃ v : G.toBun ⟶ b', v.map = θ := by
  refine ⟨⟨q.disc b.algebra ≫ e₁, q.disc_comp_proj h₁⟩,
    fun {B} f l G {b'} θ {e₀' e₁'} h₀' h₁' S {u} hu hg' ↦ ?_⟩
  obtain ⟨D, v, hv⟩ := S.exists_glueing h₀ h₁ h₀' h₁' hg (f ≫ θ) hg'
  let P := OffPoint.ofFrame b (q.disc b.algebra ≫ e₁) (q.disc_comp_proj h₁)
  refine ⟨G.hom D (OffPoint.moveHom (OffPoint.factor (P.toPush f) (P.toPush (f ≫ θ)) θ rfl) ?_) ≫ v,
    (congrArg (θ ≫ ·) hv).trans (Category.comp_id θ)⟩
  rw [hu]
  exact puncturedDiscOverMap_loopSection k H θ l

end BunUnipotent

namespace LanglandsStatement.TorusFrame

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {F : SchemeTorsor P.torusGroup X}

/-- **The group bundle of a bundle glued by a point of the Borel subgroup** has this transition. -/
theorem IsGluedBy.hasTransition {w : TorusFrame F} {a : BunUnipotentPoint P X F}
    {g : Points k H (a.borel.algebra ⊗[k] w.curve.A)} (h : w.IsGluedBy a g) :
    w.cover.HasTransition a.groupPoint (pointsMap k H
      (Algebra.TensorProduct.comm k a.borel.algebra w.curve.A).toAlgHom g) := by
  obtain ⟨g, e₀, e₁, rfl, p₀, p₁, -, -, ht⟩ := h
  let K := a.borel.algebra
  let c (A : Type u) [CommRing A] [Algebra k A] :=
    algHomEquivSpec (Algebra.TensorProduct.comm k K A).toAlgHom
  have h₀ : affineMap ((chartMap (CommAlgCat.ofHom w.curve.i₀)).app K) ≫ c _ =
      c _ ≫ algHomEquivSpec ((w.curve.res₀ K).restrictScalars k) := by
    refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans (congrArg algHomEquivSpec ?_)
      (algHomEquivSpec_comp _ _))
    exact Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  have h₁ : affineMap ((chartMap (CommAlgCat.ofHom w.curve.i₁)).app K) ≫ c _ =
      c _ ≫ algHomEquivSpec ((w.curve.res₁ K).restrictScalars k) := by
    refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans (congrArg algHomEquivSpec ?_)
      (algHomEquivSpec_comp _ _))
    exact Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  refine ⟨c _ ≫ e₀ ≫ a.toGroup, c _ ≫ e₁ ≫ a.toGroup, ?_, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
    exact (congrArg (fun z ↦ _ ≫ e₀ ≫ z) (toGroup_proj a)).trans ((congrArg (_ ≫ ·) p₀).trans
      (algHomEquivSpec_comm_prodChart _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
    exact (congrArg (fun z ↦ _ ≫ e₁ ≫ z) (toGroup_proj a)).trans ((congrArg (_ ≫ ·) p₁).trans
      (algHomEquivSpec_comm_prodChart _))
  · have e : c _ ≫ algHomEquivSpec g ≫ P.borelInclusion = Generators.specPointsEquiv _
        (pointsMap k H (Algebra.TensorProduct.comm k K w.curve.A).toAlgHom
          (Points.ofAlgHom k H (g.comp (Ideal.Quotient.mkₐ k P.borel)))) := by
      refine Over.OverMorphism.ext ?_
      change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl
    have ht' := congrArg (c _ ≫ · ≫ a.toGroup) ht
    simp only [Category.assoc, a.inducesGroup.equivariant, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc] at ht'
    rw [e] at ht'
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₁ ≫ a.toGroup) h₁)).trans ?_
    refine (Category.assoc _ _ _).trans (ht'.trans ?_)
    exact congrArg (fun z ↦ lift z _ ≫ a.groupPoint.torsor.act) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e₀ ≫ a.toGroup) h₀.symm).trans (Category.assoc _ _ _)))

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}

/-- **Bundles whose transitions differ by a point of the group off a point of the curve** come from
each other by its loop. -/
theorem exists_discFrame [Algebra.FiniteType k H] (w : TorusFrame F)
    (q : PointParameter ht (R₀ := .of k w.curve.A₀) (R₁ := .of k w.curve.A₁) w.cover.ι₀ w.cover.ι₁)
    {b : BunPoint X (hopfGroup k H)} {g} (h : w.cover.HasTransition b g) :
    ∃ r : DiscFrame ht b, ∀ {B : CommAlgCat.{u} k} (f : b.algebra ⟶ B) (l : LoopGroup k H B)
      (G : Glueing ((r.offPoint.push f).move (loopSection k H B l)))
      {b' : BunPoint X (hopfGroup k H)} (θ : B ⟶ b'.algebra) {g'} (_ : w.cover.HasTransition b' g')
      (S : PunctureAlgebra w.twoCharts q b'.algebra) {u : Points k H S.algebra}
      (_ : pointsMap k H S.laurent.hom u = pointsMap k H (LaurentSeries.mapCoeffAlgHom θ.hom) l)
      (_ : pointsMap k H (Algebra.TensorProduct.map (.id k w.curve.A) (θ.hom.comp f.hom)) g *
        pointsMap k H S.restrict.hom u = g'), ∃ v : G.toBun ⟶ b', v.map = θ := by
  obtain ⟨e₀, e₁, h₀, h₁, hg⟩ := h
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hr := PointParameter.exists_discFrame (c := w.twoCharts) q h₀ h₁ hg
  obtain ⟨r, hr⟩ := hr
  refine ⟨r, fun {B} f l G {b'} θ {g'} h' S {u} hu hg' ↦ ?_⟩
  obtain ⟨e₀', e₁', h₀', h₁', hg''⟩ := h'
  have e := (congrArg (Generators.specPointsEquiv _) hg').symm.trans (map_mul _ _ _)
  exact hr f l G θ h₀' h₁' S hu (hg''.trans (congrArg (fun z ↦ lift _ z ≫ b'.torsor.act)
    (e.trans (congrArg (· * _) (Generators.specPointsEquiv_comp _ g).symm))))

end LanglandsStatement.TorusFrame

end
