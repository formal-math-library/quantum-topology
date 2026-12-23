import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Exhaustion
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularCells
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictMap
import Canon.TensorCat.TC.Presentation.Proofs.Strings.Globular

/-!
# Cells of braided tensor categories as labelled cells

The cells of a sub-4-category of `BrTens` in a diagram of spaces are labelled cells of its space
over one point.  They exhaust this space when they do so as labelled cells, and those in the
globular part have the given ones as images.

## Main definitions and results

* `PrTensor.Labelling.labels`, `PrTensor.Labelling.ofStrict`: the cells as labelled cells.
* `PrTensor.Labelling.isExhaustive_ofStrict`, `PrTensor.Labelling.isExhaustive_of_ofStrict`: they
  exhaust the space.
* `PrTensor.Labelling.map_ofStrict_globular`: the cells in the globular part.
-/

universe u a

noncomputable section

open CategoryTheory Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open ComparisonTheorems.TCPresentation (CellLabels Cells ofHom)
open BraidedDualizability.BrTensModel

namespace PrTensor.Labelling

section Images

variable {n : ℕ} {O : Type u} {H : O → O → CellLabels.{u} n}

/-- The images of labelled cells are given ones when those of the objects and of the cells between
them are. -/
theorem map_eq {W X : MultiSimplicialSpace.{a} (n + 1)} (φ : W ⟶ X) {c : Cells (.cons O H) W}
    {d : Cells (.cons O H) X} (e : ∀ i, (c.1 i).map φ = d.1 i)
    (h : ∀ i j, HEq ((c.2 i j).map (ofHom (mapHom φ (c.1 i) (c.1 j)))) (d.2 i j)) :
    c.map (ofHom φ) = d := by
  obtain ⟨g, d⟩ := d
  obtain rfl := funext e
  exact congrArg (Sigma.mk _) (funext fun i ↦ funext fun j ↦ eq_of_heq (h i j))

/-- The images of labelled cells between objects that agree with given ones are the given ones. -/
theorem map_heq {X : MultiSimplicialSpace.{a} (n + 1 + 1)} {x x' y y' : X.Object} (hx : x = x')
    (hy : y = y') {W : MultiSimplicialSpace.{a} (n + 1)} (φ : W ⟶ Hom x y)
    {c : Cells (.cons O H) W} {d : Cells (.cons O H) (Hom x' y')}
    (e : ∀ i, (c.1 i).map φ = homOfEq hx.symm hy.symm (d.1 i))
    (h : ∀ i j, HEq ((c.2 i j).map (ofHom (mapHom φ (c.1 i) (c.1 j)))) (d.2 i j)) :
    HEq (c.map (ofHom φ)) d := by
  subst hx hy
  exact heq_of_eq (map_eq φ e h)

/-- The images of labelled points between objects that agree with given ones are the given
ones. -/
theorem map_last_heq {X : MultiSimplicialSpace.{a} 1} {x x' y y' : X.Object} (hx : x = x')
    (hy : y = y') {W : MultiSimplicialSpace.{a} 0} (φ : W ⟶ Hom x y) {c : Cells (.last O) W}
    {d : Cells (.last O) (Hom x' y')}
    (e : ∀ i, Object.map φ (c i) = homOfEq hx.symm hy.symm (d i)) : HEq (c.map (ofHom φ)) d := by
  subst hx hy
  exact heq_of_eq (funext e)

end Images

variable {k : Type u} [Field k] (S : SubBrTens k)

/-- The cells of a sub-4-category of `BrTens` as labels. -/
def labels : CellLabels.{u + 2} 4 :=
  .cons S.Obj fun A B ↦ .cons (S.One A B) fun C D ↦ .cons (S.Two C D) fun M N ↦
    .cons (ULift.{u + 2} (S.Three M N)) fun F G ↦ .last (ULift.{u + 2} (F.down.1 ⟶ G.down.1))

variable {S} {X : GammaSpace.{u + 1} 4}

/-- Strict cells as labelled cells. -/
def ofStrict (K : StrictCells4 S X) : Cells (labels S) (X.level 1) :=
  ⟨K.obj, fun _ _ ↦ ⟨fun C ↦ K.one C, fun _ _ ↦ ⟨fun M ↦ K.two M, fun _ _ ↦
    ⟨fun F ↦ K.three F.down, fun _ _ η ↦ K.four η.down⟩⟩⟩⟩

/-- The images of strict cells as labelled cells. -/
theorem ofStrict_map {Y : GammaSpace.{u + 1} 4} (η : X ⟶ Y) (K : StrictCells4 S X) :
    ofStrict (K.map η) =
      (ofStrict K).map (ofHom ((Functor.curry.map η).app (SegalGamma.mk 1))) :=
  (rfl)

/-- The images of strict cells along a composite, as labelled cells. -/
theorem ofStrict_map_map {Y Z : GammaSpace.{u + 1} 4} (K : StrictCells4 S X) (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) : ofStrict ((K.map φ).map ψ) =
      (ofStrict K).map (ofHom ((Functor.curry.map (φ ≫ ψ)).app (SegalGamma.mk 1))) :=
  (ofStrict_map ψ (K.map φ)).trans ((congrArg (fun c ↦ c.map
    (ofHom ((Functor.curry.map ψ).app (SegalGamma.mk 1)))) (ofStrict_map φ K)).trans
      (Cells.map_comp (ofHom ((Functor.curry.map φ).app (SegalGamma.mk 1)))
        (ofHom ((Functor.curry.map ψ).app (SegalGamma.mk 1))) (ofStrict K)).symm)

/-- Strict cells that exhaust a space do so as labelled cells. -/
theorem isExhaustive_ofStrict {K : StrictCells4 S X} (h : K.IsExhaustive) :
    (ofStrict K).IsExhaustive :=
  ⟨h.obj_surjective, fun A B ↦ ⟨h.one_surjective A B, fun C D ↦ ⟨h.two_surjective C D, fun M N ↦
    ⟨fun c ↦ (h.three_surjective M N c).imp' ULift.up fun _ h ↦ h, fun F F' ↦
      ⟨(h.four_bijective F.down F'.down).comp Equiv.ulift.bijective, fun η ↦
        h.isWeakEquivalence_component η.down⟩⟩⟩⟩⟩

/-- Strict cells exhaust a space when they do so as labelled cells. -/
theorem isExhaustive_of_ofStrict {K : StrictCells4 S X} (h : (ofStrict K).IsExhaustive) :
    K.IsExhaustive := by
  refine ⟨h.1, fun A B ↦ (h.2 A B).1, fun {A B} C D ↦ ((h.2 A B).2 C D).1,
    fun {A B C D} M N c ↦ ?_, fun {A B C D M N} F F' ↦ ?_, fun {A B C D M N F F'} η ↦
      (((((h.2 A B).2 C D).2 M N).2 ⟨F⟩ ⟨F'⟩).2 ⟨η⟩)⟩
  · obtain ⟨F, hF⟩ := (((h.2 A B).2 C D).2 M N).1 c
    exact ⟨F.down, hF⟩
  · exact ((((h.2 A B).2 C D).2 M N).2 ⟨F⟩ ⟨F'⟩).1.comp Equiv.ulift.symm.bijective

/-- The images of the cells in the globular part are the given cells. -/
theorem map_ofStrict_globular (K : StrictCells4 S X) :
    (ofStrict K.globular).map
      (ofHom ((Functor.curry.map (globularInclusion X)).app (SegalGamma.mk 1))) = ofStrict K := by
  refine map_eq (globularLevelι X 1) (fun _ ↦ rfl) fun A B ↦ ?_
  refine map_heq rfl rfl _ (fun _ ↦ rfl) fun C D ↦ ?_
  refine map_heq rfl rfl _ (fun M ↦ map_globularLiftTwo (K.two M)) fun M N ↦ ?_
  refine map_heq (map_globularLiftTwo (K.two M)) (map_globularLiftTwo (K.two N)) _
    (fun F ↦ map_globularLiftThree (K.three F.down)) fun F F' ↦ ?_
  exact map_last_heq (map_globularLiftThree (K.three F.down))
    (map_globularLiftThree (K.three F'.down)) _ fun η ↦ map_globularLiftFour (K.four η.down)

end PrTensor.Labelling
