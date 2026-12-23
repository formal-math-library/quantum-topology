import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.ConstantTransport
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.CoveredOutput
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.PowerMaps
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.ZeroPart

/-!
# Merging labels of tuples with a bundle for each class

Along a map of operations that is onto on the labels of the outputs a tuple is restricted along a
diagonal, or labels that are disjoint are no longer asked to be.  A point of `W` for each class of
labels is carried along, and this is a weak equivalence of the fibres over the tuples: over a
nonzero algebra the classes are the same, over a zero algebra `W` has one point.

## Main results

* `SatakeTheory.spectralSpace.exists_extension`: the spaces over zero algebras.
* `SatakeTheory.CoversOutput.isWeakEquivalence_fibre`: the equivalence.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory

/-- The fibre of a base change at a point over which maps extend is contractible. -/
theorem isWeakEquivalence_fibre_of_extension {M S K P : SSet.{u}} {g : M ⟶ S} {s : K ⟶ S}
    {m : P ⟶ M} {d : P ⟶ K} (h : IsPullback m d g s) {y : K _⦋0⦌}
    (hy : ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (w : A ⟶ M), w ≫ g = SSet.const (s.app _ y) →
      ∃ v : B ⟶ M, i ≫ v = w ∧ v ≫ g = SSet.const (s.app _ y)) :
    HigherCat.IsWeakEquivalence (pullback.snd d (SSet.const (X := Δ[0]) y)) := by
  refine CobordismLow.isWeakEquivalence_of_rlp fun {A B} i hi => ⟨fun {top bot} sq => ?_⟩
  have q := (IsPullback.of_hasPullback d (SSet.const (X := Δ[0]) y)).paste_horiz h
  rw [SSet.const_comp] at q
  obtain ⟨v, hv, hvg⟩ := hy i (top ≫ pullback.fst _ _ ≫ m) (by
    rw [Category.assoc, Category.assoc, h.w, pullback.condition_assoc, SSet.const_comp,
      SSet.comp_const, SSet.comp_const])
  refine ⟨⟨⟨q.lift v bot (by rw [hvg, SSet.comp_const]), q.hom_ext ?_ ?_, ?_⟩⟩⟩
  · rw [Category.assoc, q.lift_fst, hv]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **Over zero algebras** maps to the spaces of tuples with a point of `W` for each class of labels
extend. -/
theorem spectralSpace.exists_extension [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hP : PreservesFiniteProductsOfPoints W.obj) {A B : SSet.{u + 1}} (i : A ⟶ B) [Mono i]
    {t : B ⟶ (operationTuples X).left}
    (ht : ∀ y, ¬ Nontrivial (pointRing (animatedAlgebras.piZero k)
      (t ≫ operationTuples.toAlgebras X) y)) {w : A ⟶ (spectralSpace X W).left}
    (hw : w ≫ (spectralSpace X W).hom = i ≫ t) :
    ∃ v : B ⟶ (spectralSpace X W).left, i ≫ v = w ∧ v ≫ (spectralSpace X W).hom = t :=
  variablePower.exists_extension (fun g hg => exists_extension_of_zero hT W.property hP
    (variablePower.pullbackMap i t (classesOver X).hom)
      (a := pullback.fst _ _ ≫ t ≫ operationTuples.toAlgebras X) (fun y => ht _)
        (by rw [hg, variablePower.pullbackMap_fst_assoc, Category.assoc])) hw

variable {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}

/-- **Merging labels** keeps the spaces of tuples with a point of `W` for each class of labels:
along a map of operations that covers the output the transport of points is a weak equivalence of
the fibres over a tuple and the restricted one. -/
theorem CoversOutput.isWeakEquivalence_fibre [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hP : PreservesFiniteProductsOfPoints W.obj)
    (hf : CoversOutput f) {K : SSet.{u + 1}} {t : K ⊗ Δ[1] ⟶ (operationTuples X).left}
    {b : K ⟶ animatedAlgebras k}
    (ht : t ≫ (operationTuples X).hom ≫ fst _ _ =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hb : t ≫ operationTuples.toAlgebras X = fst _ _ ≫ b) {P₀ P₁ : SSet.{u + 1}}
    {m₀ : P₀ ⟶ (spectralSpace X W).left} {d₀ : P₀ ⟶ K}
    (h₀ : IsPullback m₀ d₀ (spectralSpace X W).hom (ι₀ ≫ t)) {m₁ : P₁ ⟶ (spectralSpace X W).left}
    {d₁ : P₁ ⟶ K} (h₁ : IsPullback m₁ d₁ (spectralSpace X W).hom (ι₁ ≫ t))
    {J : P₀ ⊗ Δ[1] ⟶ (spectralSpace X W).left} (hJ₀ : ι₀ ≫ J = m₀)
    (hJ : J ≫ (spectralSpace X W).hom = d₀ ▷ Δ[1] ≫ t) {c : P₀ ⟶ P₁} (hc : c ≫ m₁ = ι₁ ≫ J)
    (hcd : c ≫ d₁ = d₀) (y : K _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (pullback.map d₀ (SSet.const (X := Δ[0]) y) d₁ (SSet.const y) c (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hcd.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  by_cases hy : Nontrivial (pointRing (animatedAlgebras.piZero k) b y)
  · have hb' : ((SSet.const y : Δ[0] ⟶ K) ▷ Δ[1] ≫ t) ≫ operationTuples.toAlgebras X =
        fst _ _ ≫ SSet.const y ≫ b := by
      rw [Category.assoc, hb, whiskerRight_fst_assoc]
    refine isWeakEquivalence_fibre_of_isConstantAlong (leftFibrations_spectralSpace X W) h₀ h₁ hJ₀
      hJ hc hcd (variablePower.isConstantAlong (hf.isConstantAlong_classesOver
        (by rw [Category.assoc, ht, whiskerRight_snd_assoc]) hb' fun z => ?_) hb')
    have e : pointRing (animatedAlgebras.piZero k) (SSet.const y ≫ b) z =
        pointRing (animatedAlgebras.piZero k) b y :=
      pointRing_eq_of_app_eq _ (congrArg (b.app _) (SSet.const_app_vertex y z))
    exact e.symm ▸ hy
  · have key : ∀ {ι : K ⟶ K ⊗ Δ[1]}, ι ≫ fst _ _ = 𝟙 K → ∀ {P : SSet.{u + 1}}
        {m : P ⟶ (spectralSpace X W).left} {d : P ⟶ K},
        IsPullback m d (spectralSpace X W).hom (ι ≫ t) →
          HigherCat.IsWeakEquivalence (pullback.snd d (SSet.const (X := Δ[0]) y)) := by
      intro ι hι P m d h
      refine isWeakEquivalence_fibre_of_extension h fun i _ w hw => ?_
      refine spectralSpace.exists_extension hT hP i (fun z hz => hy ?_)
        (hw.trans (by rw [comp_const]))
      have e : pointRing (animatedAlgebras.piZero k)
          (SSet.const ((ι ≫ t).app _ y) ≫ operationTuples.toAlgebras X) z =
            pointRing (animatedAlgebras.piZero k) b y := by
        refine pointRing_eq_of_app_eq _ ((congrArg ((operationTuples.toAlgebras X).app _)
          (SSet.const_app_vertex ((ι ≫ t).app _ y) z)).trans ?_)
        have e' : (ι ≫ t) ≫ operationTuples.toAlgebras X = b := by
          rw [Category.assoc, hb, reassoc_of% hι]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app e' _) y
      exact e ▸ hz
    refine (key (ι₁_fst _) h₁).of_comp_right ?_
    rw [pullback.map, pullback.lift_snd, Category.comp_id]
    exact key (ι₀_fst _) h₀

end SatakeTheory
