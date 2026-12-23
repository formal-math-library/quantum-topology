import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.NonzeroPart

/-!
# Points of prestacks over zero algebras

Over a zero algebra a prestack that keeps finite products has one point, so maps into it over zero
algebras extend along monomorphisms.

## Main results

* `SatakeTheory.exists_extension_of_zero`
-/

universe u

open CategoryTheory Opposite Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory

/-- The ring of a point only depends on its image. -/
theorem pointRing_eq_of_app_eq {k : Type u} [CommRing k] {B X Y : SSet.{u + 1}}
    (π : B ⟶ nerve (CommAlgCat.{u} k)) {a : X ⟶ B} {b : Y ⟶ B} {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (h : a.app _ x = b.app _ y) : pointRing π a x = pointRing π b y :=
  congrArg (fun s => nerveEquiv (π.app _ s)) h

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W : Over (animatedAlgebras k)}

/-- Families of maps into a prestack that keeps finite products extend over zero algebras. -/
theorem exists_family_of_zero (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hW : SSet.leftFibrations W.hom) (hP : PreservesFiniteProductsOfPoints W) {K P Q : SSet.{u + 1}}
    [SSet.Quasicategory K] {a : K ⟶ animatedAlgebras k}
    (ha : ∀ y, ¬ Nontrivial (pointRing (animatedAlgebras.piZero k) a y)) (i : P ⟶ Q) [Mono i]
    {w : K ⊗ P ⟶ W.left} (hw : w ≫ W.hom = fst _ _ ≫ a) :
    ∃ v : K ⊗ Q ⟶ W.left, v ≫ W.hom = fst _ _ ≫ a ∧ K ◁ i ≫ v = w := by
  have h0 : ∀ {m : SimplexCategoryᵒᵖ}, (nonzeroPart a : SSet.{u + 1}).obj m → False :=
    fun x => ha _ ((vertex_mem_fullSubcomplex_iff _).1 (vertexOf x 0).2)
  obtain ⟨v, hv, hvw, -⟩ := exists_extension (restricts_nonzeroPart hT hW hP a i
    (MorphismProperty.monomorphisms.infer_property _)) w
      { app := fun m => ↾fun x => (h0 x.1).elim
        naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun x => (h0 x.1).elim }
    hw (by ext m x; exact (h0 x.1).elim) (by ext m x; exact (h0 x.1).elim)
  exact ⟨v, hv, hvw⟩

/-- **Over zero algebras** maps into a prestack that keeps finite products extend. -/
theorem exists_extension_of_zero (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hW : SSet.leftFibrations W.hom) (hP : PreservesFiniteProductsOfPoints W) {A B : SSet.{u + 1}}
    (i : A ⟶ B) [Mono i] {a : B ⟶ animatedAlgebras k}
    (ha : ∀ y, ¬ Nontrivial (pointRing (animatedAlgebras.piZero k) a y)) {w : A ⟶ W.left}
    (hw : w ≫ W.hom = i ≫ a) : ∃ v : B ⟶ W.left, i ≫ v = w ∧ v ≫ W.hom = a := by
  have hq : SSet.leftFibrations (pullback.snd W.hom a) :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hW
  have key := hq.rlp_monomorphisms_of_fibres (fun t n w hw => ?_) i
    (MorphismProperty.monomorphisms.infer_property _)
  · have sq : CommSq (pullback.lift w i hw) i (pullback.snd W.hom a) (𝟙 B) :=
      ⟨by rw [pullback.lift_snd, Category.comp_id]⟩
    refine ⟨sq.lift ≫ pullback.fst _ _, by rw [sq.fac_left_assoc, pullback.lift_fst], ?_⟩
    rw [Category.assoc, pullback.condition, sq.fac_right_assoc, Category.id_comp]
  · obtain ⟨K, _, ⟨z⟩⟩ : ∃ K : SSet.{u + 1}, SSet.Quasicategory K ∧ Nonempty (K _⦋0⦌) :=
      ⟨Δ[0], (SSet.quasicategory_iff_of_isTerminal (𝟙 _) SSet.stdSimplex.isTerminalObj₀).2
        inferInstance, ⟨SSet.stdSimplex.obj₀Equiv.symm 0⟩⟩
    have hw' : (w ≫ pullback.fst _ _) ≫ W.hom = SSet.const (a.app _ t) := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hw, SSet.const_comp]
    obtain ⟨v, hv, hvw⟩ := exists_family_of_zero hT hW hP (K := K) (a := SSet.const (a.app _ t))
      (fun z hz => by
        rw [pointRing_eq_of_app_eq _ (SSet.const_app_vertex (a.app _ t) z)] at hz
        exact ha t hz)
      (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι (w := snd _ _ ≫ w ≫ pullback.fst _ _)
      (by rw [Category.assoc, hw', SSet.comp_const, SSet.comp_const])
    have e : (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι ≫ lift (SSet.const z) (𝟙 _) =
        lift (SSet.const z) (𝟙 _) ≫ K ◁ (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι := by
      rw [lift_whiskerLeft, Category.id_comp, comp_lift, SSet.comp_const, Category.comp_id]
    refine ⟨pullback.lift (lift (SSet.const z) (𝟙 _) ≫ v) (SSet.const t) ?_, ?_, ?_⟩
    · rw [Category.assoc, hv, lift_fst_assoc, SSet.comp_const, SSet.const_comp]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, e, Category.assoc, hvw,
          lift_snd_assoc, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, hw, SSet.comp_const]
    · exact pullback.lift_snd _ _ _

end SatakeTheory
