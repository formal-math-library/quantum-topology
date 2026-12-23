import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalFactorisation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase

/-!
# Right anodyne maps over the nerve of a category

An inclusion into a right fibration over the nerve of a category `L` is right anodyne if for every
object `l` its base change along `nerve (Under l) ⟶ nerve L` is a weak equivalence: the right
fibration of a factorisation then has contractible fibres, so the inclusion is a retract of the
right anodyne part.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1.

## Main results

* `SSet.underNerve.rightAnodyne_of_isWeakEquivalence_baseChange`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

namespace SSet.underNerve

variable {L : Type} [SmallCategory L] {K E : SSet.{0}}

/-- An inclusion into a right fibration over `nerve L` whose base changes along the nerves of the
coslice categories are weak equivalences is right anodyne. -/
theorem rightAnodyne_of_isWeakEquivalence_baseChange {p : K ⟶ nerve L} (hp : IsRightFibration_o p)
    (v : E ⟶ K) [Mono v] (hv : ∀ l : L, Canon.IsWeakEquivalence
      (baseChange.map (nerveMap (Under.forget l)) (π := v ≫ p) v rfl)) :
    rightAnodyne v := by
  obtain ⟨Z, i, q, -, hi, hq, hiq⟩ := exists_rightAnodyne_comp_isRightFibration v
  have hq' : (MorphismProperty.monomorphisms SSet.{0}).rlp q :=
    hq.rlp_of_isWeakEquivalence_vertexFibre fun σ ↦ by
      let s := σ ≫ p
      let l := nerveEquiv (yonedaEquiv s)
      let ω := nerveMap (Under.forget l)
      let hb := idVertex_forget l s rfl
      let F := vertexFibre p s
      have hqp := hq.comp hp
      have : KanComplex (F : SSet.{0}) := kanComplex_vertexFibre hp s
      have : KanComplex (F.preimage q : SSet.{0}) := kanComplex_vertexFibre hqp s
      -- the base change of the right fibration is a weak equivalence
      have hqs : Canon.IsWeakEquivalence
          (baseChange.map ω (π := q ≫ p) (π' := p) q rfl) := by
        refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_anodyne
          (anodyneExtensions_of_rightAnodyne (rightAnodyne_baseChange_map (l := l) hi
            (π := v ≫ p) (π' := q ≫ p) (by rw [reassoc_of% hiq]))))).1 ?_
        rw [baseChange.map_comp_map ω i _ q rfl v hiq rfl]
        exact hv l
      -- so are the fibres over `s`
      have hfib : Canon.IsWeakEquivalence (F.fromPreimage q) := by
        refine (Canon.IsWeakEquivalence.comp_iff_left
          (isWeakEquivalence_fibreInclusion l hp s rfl)).1 ?_
        have e : baseChange.fibreInclusion ω hb (q ≫ p) ≫
            baseChange.map ω (π := q ≫ p) (π' := p) q rfl =
              F.fromPreimage q ≫ baseChange.fibreInclusion ω hb p := rfl
        rw [← e]
        exact (isWeakEquivalence_fibreInclusion l hqp s rfl).comp hqs
      let k : (Δ[0] : SSet.{0}) ⟶ (F : SSet.{0}) := Subcomplex.lift σ (by
        rintro m - ⟨y, rfl⟩
        exact ⟨y, rfl⟩)
      have hk := isWeakEquivalence_vertexFibre_of_weakEquivalence (hq.fromPreimage F) hfib k
      let r : (vertexFibre q σ : SSet.{0}) ⟶ (vertexFibre (F.fromPreimage q) k : SSet.{0}) :=
        { app := fun m ↦ ↾fun z ↦ ⟨⟨z.1, by
            obtain ⟨y, hy⟩ := z.2
            exact ⟨y, congrArg (p.app m) hy⟩⟩, by
            obtain ⟨y, hy⟩ := z.2
            exact ⟨y, Subtype.ext hy⟩⟩
          naturality := fun _ _ _ ↦ rfl }
      have : IsIso r := ⟨⟨
        { app := fun m ↦ ↾fun z ↦ ⟨z.1.1, by
            obtain ⟨y, hy⟩ := z.2
            exact ⟨y, congrArg Subtype.val hy⟩⟩
          naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
      have := (Canon.IsWeakEquivalence.of_isIso r).comp hk
      rwa [terminal.comp_from] at this
  have := hq' v inferInstance
  let sq : CommSq i v q (𝟙 K) := ⟨by rw [hiq, Category.comp_id]⟩
  exact MorphismProperty.of_retract (P := rightAnodyne)
    { i := Arrow.homMk (𝟙 E) sq.lift (by simp)
      r := Arrow.homMk (𝟙 E) q (by simpa using hiq.symm) } hi

end SSet.underNerve
