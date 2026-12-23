import Canon.Lemmas.MainEquivalence.Hecke.PointCharts
import Canon.Lemmas.MainEquivalence.Uniformisation.PointCover

/-!
# Discs at different points of a curve

Let `y` be a moving point of a curve that does not meet a rational point `x`. The disc at `y` lies
off `x`, and the disc at `x` lies off the graph of `y`: a closed part of a disc that does not meet
its centre is empty.

## Main results

* `SatakeTheory.MainEquivalence.exists_pointDisc_off`: the disc at `y`.
* `SatakeTheory.MainEquivalence.exists_disc_complement`: the disc at `x`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  Opposite
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OpenWindow SatakeTheory.PointFibre

namespace SatakeTheory.MainEquivalence

/-- A map with values in an open part factors through it. -/
theorem exists_comp_eq_of_range_subset {B : Scheme.{u}} {U Y Z : Over B} (j : U ⟶ Y)
    [IsOpenImmersion j.left] {f : Z ⟶ Y} (h : Set.range f.left ⊆ Set.range j.left) :
    ∃ r : Z ⟶ U, r ≫ j = f :=
  ⟨Over.homMk (IsOpenImmersion.lift j.left f.left h) (by
    rw [← Over.w f, ← Over.w j, IsOpenImmersion.lift_fac_assoc]),
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) {R : CommAlgCat.{u} k}

instance : IsOpenImmersion ((pointCover ht).offMap.app (op R)).left :=
  inferInstanceAs (IsOpenImmersion (punctureAt x _).ι)

/-- **The disc at a point off `x`** lies in the part of the curve off `x`. -/
theorem exists_pointDisc_off {y : testScheme R ⟶ X} (hy : ratPointImage x ∉ Set.range y.left) :
    ∃ u : testScheme (functionsFunctor.obj (pointDisc y)) ⟶ (pointCover ht).off.obj (op R),
      u ≫ (pointCover ht).offMap.app (op R) = pointDiscι y := by
  let V : X.left.Opens := ⟨{ratPointImage x}ᶜ, (isClosed_singleton_ratPointImage x).isOpen_compl⟩
  have hV : ⊤ ≤ y.left ⁻¹ᵁ V := fun z _ h => hy ⟨z, h⟩
  have h := le_preimage_discCurvePoint (D := pointDisc y) (V := V) fun q hq =>
    (Finset.mem_singleton.1 hq) ▸ hV
  refine exists_comp_eq_of_range_subset ((pointCover ht).offMap.app (op R)) ?_
  rintro _ ⟨z, rfl⟩
  exact (Scheme.Opens.range_ι _).ge (h (Set.mem_univ z))

/-- **The disc at `x`** lies in the part of the curve off the graphs of points off `x`. -/
theorem exists_disc_complement {I : Type u} [Fintype I] {y : I → (testScheme R ⟶ X)}
    (hy : ∀ i, ratPointImage x ∉ Set.range (y i).left) :
    ∃ v : (pointCover ht).disc.obj (op R) ⟶ graphsComplement y,
      v ≫ graphsComplementι y = (pointCover ht).discMap.app (op R) := by
  let p : PUnit.{u + 1} → (testScheme R ⟶ X) := fun _ => constantPoint x R
  obtain ⟨e, -, he, -⟩ := exists_discEquiv ht (p := p) rfl
  have h := (isDiscInclusion_discInclusion p).top_le_preimage (graphsComplementOpens y) (by
    intro z hz
    rw [support_graphsIdeal, Set.iUnion_const] at hz
    refine (mem_graphsComplementOpens y z).2 fun i ⟨s, hs⟩ => hy i ⟨s, ?_⟩
    refine Eq.trans ?_ ((IsUniformizerAt.fst_eq_iff_mem_range x R z).2 hz)
    rw [← hs]
    exact (congrArg (fun f => f s) (Limits.pullback.lift_fst (f := X.hom)
      (g := (testScheme R).hom) (y i).left (𝟙 _)
      ((Over.w (y i)).trans (Category.id_comp _).symm))).symm)
  refine exists_comp_eq_of_range_subset (graphsComplementι y) ?_
  rintro _ ⟨z, rfl⟩
  refine (Scheme.Opens.range_ι _).ge ?_
  have h' : (algHomEquivSpec e.toAlgHom ≫ discι p).left z ∈ graphsComplementOpens y :=
    h (Set.mem_univ ((algHomEquivSpec e.toAlgHom).left z))
  rw [he] at h'
  exact h'

end SatakeTheory.MainEquivalence

end
