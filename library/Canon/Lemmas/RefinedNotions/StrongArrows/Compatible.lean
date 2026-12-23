import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.FoldTransport
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.TensorColimitsComm
import Canon.Lemmas.InfinityCat.TransportNaturality

/-!
# Compatibility with colimits from a family of symmetric monoidal functors

Let a family of symmetric monoidal functors detect the colimits of a shape.  If the tensor products
of their target preserve these colimits in each variable, so do those of their source.

## Main definitions and results

* `RefinedNotions.DetectsColimits`: the families of maps that detect colimits.
* `RefinedNotions.isCompatibleWithColimitsOfShape_of_values`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace RefinedNotions

variable {ι : Type*} {X Y L : SSet.{u}}

/-- A family of maps *detects colimits* of shape `L` if a cocone on a diagram of this shape is a
colimit cocone exactly when all its images are. -/
def DetectsColimits (L : SSet.{u}) (E : ι → (X ⟶ Y)) : Prop :=
  ∀ (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌), ι₁ ≫ h = SSet.const x →
    (IsColimitCocone h x ↔ ∀ v, IsColimitCocone (h ≫ E v) ((E v).app _ x))

variable {p : X ⟶ NFin.{u}} {q : Y ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q) {E : ι → (X ⟶ Y)}
  (hE : ∀ v, E v ≫ q = p)
  (hEc : ∀ v (e : X _⦋1⦌), IsCoCartesianEdge p e → IsCoCartesianEdge q ((E v).app _ e))

include hq hEc

/-- Let a family of symmetric monoidal functors preserve and jointly detect colimits of a shape.
Tensor products preserve these colimits in the source if they do in the target. -/
theorem isCompatibleWithColimitsOfShape_of_values
    (hX : HasColimitsOfShape L (underlying p : SSet.{u}))
    (hcol : DetectsColimits L fun v => fibreMap (E v) (hE v) (NFin.pt 1))
    (h : IsCompatibleWithColimitsOfShape L (𝟙 NFin.{u}) q) :
    IsCompatibleWithColimitsOfShape L (𝟙 NFin.{u}) p := by
  have hc := hq.isCoCartesianFibration
  have : InnerFibration q := hc.1
  have hQ (s) : Quasicategory (fibre q s : SSet.{u}) := quasicategory_fibre q s
  refine (isCompatibleWithColimitsOfShape_id_iff L p).2 ⟨hX, fun n i V G hG => ?_⟩
  obtain ⟨F, T, M, hF, hT, rfl, hi, hj⟩ := hG
  refine fun c x hx => (hcol _ _ (ι₁_comp_comp_eq_const _ hx.choose)).2 fun v => ?_
  choose F₀ hF₀ using fun j => hc.exists_isAssociatedFunctor (NFin.rho n j)
  obtain ⟨T₀, hT₀⟩ := hc.exists_isAssociatedFunctor (NFin.fold n)
  let W (s) := fibreMap (E v) (hE v) s
  let A (j : Fin n) : (underlying q : SSet.{u}) ⟶ (underlying q : SSet.{u}) :=
    if hj : j = i then 𝟙 _ else SSet.const ((W _).app _ (V ⟨j, hj⟩))
  obtain ⟨M₀, hM₀⟩ := hq.exists_family_of_members hF₀ A
  have hA (j) : AreNaturallyEquivalent (M ≫ F j ≫ W _) (W _ ≫ A j) := by
    rw [← Category.assoc]
    by_cases hj' : j = i
    · subst hj'
      simpa only [A, dite_true, Category.comp_id, Category.id_comp] using hi.comp_right (W _)
    · simpa only [A, hj', dite_false, comp_const, const_comp] using (hj ⟨j, hj'⟩).comp_right (W _)
  have hM : AreNaturallyEquivalent (M ≫ W _) (W _ ≫ M₀) :=
    hq.areNaturallyEquivalent_of_rho hF₀ fun j => by
      rw [Category.assoc, Category.assoc]
      exact ((((hF j).areNaturallyEquivalent_comp_fibreMap hc (E v) (hE v) (hEc v)
        (hF₀ j)).comp_left M).symm.trans (hA j)).trans ((hM₀ j).comp_left (W _)).symm
  have hG : AreNaturallyEquivalent ((M ≫ T) ≫ W _) (W _ ≫ M₀ ≫ T₀) := by
    have h₁ := (hT.areNaturallyEquivalent_comp_fibreMap hc (E v) (hE v) (hEc v) hT₀).comp_left M
    have h₂ := hM.comp_right T₀
    rw [← Category.assoc] at h₁
    rw [Category.assoc, Category.assoc] at h₂
    exact h₁.trans h₂
  have hM₀T : PreservesColimitsOfShape L (M₀ ≫ T₀) :=
    ((isCompatibleWithColimitsOfShape_id_iff L q).1 h).2 n i (fun j => (W _).app _ (V j)) _
      ⟨F₀, T₀, M₀, hF₀, hT₀, rfl, by simpa only [A, dite_true] using hM₀ i,
        fun j => by simpa only [A, j.2, dite_false] using hM₀ j⟩
  have hc' := hM₀T _ _ ((hcol c x hx.choose).1 hx v)
  rw [Category.assoc] at hc' ⊢
  exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hG hx.choose).2 hc'

end RefinedNotions
