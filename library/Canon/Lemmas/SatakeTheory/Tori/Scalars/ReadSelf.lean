import Canon.Lemmas.SatakeTheory.Tori.Scalars.ReadFamily
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SelfMove

/-!
# Sheaves restricted to a tuple read in itself

A tuple of colours of Hecke actions read in itself has no labels at the rational point.  Restricting
sheaves on its spectral spaces does nothing, up to natural equivalence over the operators.

## Main results

* `SatakeTheory.areNaturallyEquivalentOver_readSelf`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad
open LanglandsTheory.SpectralFibration (tupleChains)

noncomputable section

namespace SatakeTheory

lemma span_self {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    SubOperation.span RationalReading.positions (σ ⋙ RationalReading.self) =
      𝟭 (SubOperation HeckeActionOperad.toFinPtd σ) :=
  CategoryTheory.Functor.ext (fun x => congrArg
    (SubOperation.mk x.first x.level x.last x.first_le x.le_last) (slotPosition_slot x.root))
    fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

variable {x₀} in
/-- A tuple over an operation of a tuple of colours read in itself stays. -/
lemma readTuple_self {n : ℕ} {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
    {z : SubOperation HeckeActionOperad.toFinPtd
      ((σ ⋙ RationalReading.self) ⋙ RationalReading.target)}
    {κ : ReadOperation.{u}} (h : κ = (SubOperation.toKeptOperation RationalReading.positions
      (σ ⋙ RationalReading.self)).obj z) {R : CommAlgCat.{u} k}
    (x : HeckeTuple X ((operationOver k ReadOperation.part).obj (κ, R))) :
    (⟨_, ⟨ReadOperation.reading.tuple x₀ _ x⟩⟩ : (heckeTupleFunctor X).Elements) = ⟨_, ⟨x⟩⟩ := by
  subst h
  exact tuple_element_ext (congrArg (Operation.mk _ _ _) (slotPosition_slot z.root)) fun i i' hi =>
    ReadOperation.reading.point_eq (x₀ := x₀) (x := x.1) (i := i) (j := i')
      (congrArg some (Fin.ext hi))

variable {W} in
/-- Spectral points over operations that read every tuple as it is lose their change of
operation. -/
lemma points_eq_selfMove {K : SSet.{u + 1}} {c : K ⟶ nerve ReadOperation.{u}}
    {w : K ⟶ (localSystemPoints X W).left}
    (h : c ≫ nerveMap ReadOperation.part = w ≫ localSystemPoints.toOperation X W)
    (hc : c ≫ nerveMap ReadOperation.whole = c ≫ nerveMap ReadOperation.part)
    (hv : ∀ (v : K _⦋0⦌) (R : CommAlgCat.{u} k)
      (x : HeckeTuple X ((operationOver k ReadOperation.part).obj (nerveEquiv (c.app _ v), R))),
      (⟨_, ⟨ReadOperation.reading.tuple x₀ _ x⟩⟩ : (heckeTupleFunctor X).Elements) = ⟨_, ⟨x⟩⟩) :
    ReadOperation.reading.points x₀ h = w ≫ selfMove X W := by
  have hw : IsMove w (w ≫ selfMove X W) := by
    have := (isMove_selfMove X W).comp w
    rwa [Category.comp_id] at this
  refine (ReadOperation.reading.isMove_points x₀ h).unique hw ?_
  refine (ReadOperation.reading.points_hom x₀ h).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (w ≫ ·) (selfMove_hom X W))).symm)
  refine tuples_hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) fun v => ?_
  · rw [Category.assoc, OutputReading.tuples_operations, hc, h, localSystemPoints.toOperation]
    simp only [Category.assoc]
  · exact (Category.assoc _ _ _).trans ((ReadOperation.reading.tuples_toAlgebras x₀ _).trans
      (Category.assoc _ _ _).symm)
  · obtain ⟨R, x, hx, hx'⟩ := ReadOperation.reading.exists_tuples_app x₀
      (q := w ≫ (localSystemPoints X W).hom) (h.trans (Category.assoc _ _ _).symm) v
    exact hx'.trans ((hv v R x).trans hx.symm)

/-- The points over the parts of a chain of tuples read in themselves. -/
lemma partPoints_span_self {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    partPoints.span RationalReading.positions (readDGPoints x₀ W) (readDGPoints_toOperation x₀ W)
        (σ ⋙ RationalReading.self) =
      partPoints.map (selfMoveDG X W) (selfMoveDG_toOperation X W) σ := by
  let P := partPoints.toKept RationalReading.positions (ω' := dgPointsToOperation X W)
    (σ ⋙ RationalReading.self)
  have hP : P ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation
      RationalReading.positions (σ ⋙ RationalReading.self)) := pullback.lift_fst _ _ _
  have hP' : P ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  refine pullback.hom_ext ?_ ?_
  · refine (partPoints.span_fst _ _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    exact (congrArg (fun F => _ ≫ nerveMap F) (span_self σ)).trans (Category.comp_id _)
  · refine (partPoints.span_snd _ _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (P ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm)).symm
      have h : (P ≫ pullback.fst _ _) ≫ nerveMap ReadOperation.part =
          (P ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫ localSystemPoints.toOperation X W := by
        rw [Category.assoc, pullback.condition]
        simp only [Category.assoc]
      refine (ReadOperation.reading.comp_points x₀ _ P h).trans
        ((points_eq_selfMove x₀ h ?_ ?_).trans ?_)
      · rw [hP, Category.assoc, Category.assoc]
        refine congrArg (pullback.fst _ _ ≫ ·) ?_
        exact congrArg (fun F => nerveMap (F ⋙ SubOperation.toOperation σ)) (span_self σ)
      · intro v R x
        exact readTuple_self (z := nerveEquiv ((pullback.fst (nerveMap
          (SubOperation.toOperation ((σ ⋙ RationalReading.self) ⋙ RationalReading.target)))
            (dgPointsToOperation X W)).app _ v))
          (congrArg (fun f => nerveEquiv (f.app _ v)) hP) x
      · exact congrArg (· ≫ selfMove X W)
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) hP'))
    · refine ((Category.assoc _ _ _).trans (congrArg (P ≫ ·) (pullback.lift_snd _ _ _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (pullback.lift_snd _ _ _))).symm
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hP')

variable (X) in
/-- Sheaves on the spaces of a tuple, as those of the tuple in which it is read by itself. -/
def readInSelf : spectralFamily X W ⟶
    pullback (nerveMap RationalReading.source.{u}) (spectralFamily.proj X W) :=
  pullback.lift (spectralFamily.proj X W ≫ nerveMap RationalReading.self) (𝟙 _)
    ((Category.assoc _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The restriction to a tuple read in itself only moves the points over their tuples. -/
theorem readInSelf_readSheaves : readInSelf X W ≫ readSheaves x₀ W =
    correspondenceFamily.pullback (moduleFamilyProj k) (selfMoveDG X W)
      (selfMoveDG_toOperation X W) (selfMoveDG_snd X W) := by
  have h₁ : readInSelf X W ≫ pullback.fst _ _ =
    spectralFamily.proj X W ≫ nerveMap RationalReading.self := pullback.lift_fst _ _ _
  have h₂ : readInSelf X W ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨σ, s⟩ => ?_)
  refine (correspondenceFamily.span_app RationalReading.positions (moduleFamilyProj k)
    (readDGPoints x₀ W) (readDGPoints_toOperation x₀ W) (readDGPoints_snd x₀ W)
    ((readInSelf X W).app d ⟨σ, s⟩) (σ ⋙ RationalReading.self)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) ⟨σ, s⟩) s
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) ⟨σ, s⟩)).trans ?_
  exact congrArg (Sigma.mk σ) (Subtype.ext (congrArg (· ≫ s.1) (partPoints_span_self x₀ W σ)))

/-- **Restricting sheaves to a tuple read in itself does nothing**, up to natural equivalence over
the operators. -/
theorem areNaturallyEquivalentOver_readSelf [Algebra ℚ k] :
    AreNaturallyEquivalentOver (spectralFamily.proj X W) (readInSelf X W ≫ readSheaves x₀ W)
      (𝟙 _) := by
  rw [readInSelf_readSheaves]
  exact areNaturallyEquivalentOver_selfMove X W

end SatakeTheory
