import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadingEdges
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport

/-!
# Transports of sections given by points

A section that is given by points over the images of operations is transported along the
transformations of functors to the category whose images are read.

## Main results

* `SatakeTheory.IsTransportOf.of_whiskerLeft`: transports along a restricted transformation.
* `SatakeTheory.isTransportOf_reading`: transports of sections given by points.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {D D' O : Type w} [Category.{0} D] [Category.{0} D'] [Category.{0} O]

namespace IsTransportOf

variable {K Y : SSet.{w}} {q : Y ⟶ nerve O} {F G : D ⥤ O} {α : F ⟶ G} {s e : K ⟶ Y}

/-- **Transports along a restricted transformation** are transports at the images. -/
theorem of_whiskerLeft {P : D' ⥤ D} {t : K ⟶ nerve D'}
    (h : IsTransportOf q (Functor.whiskerLeft P α) t s e) :
    IsTransportOf q α (t ≫ nerveMap P) s e := by
  have hα : transformationFunctor (Functor.whiskerLeft P α) =
      (𝟭 (Fin 2)).prod P ⋙ transformationFunctor α := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨b, j⟩
      fin_cases b <;> rfl
    · rintro ⟨b, j⟩ ⟨b', j'⟩ ⟨g, f⟩
      have hle := leOfHom g
      obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
      fin_cases b <;> fin_cases b'
      · exact HEq.rfl
      · exact HEq.rfl
      · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
      · exact HEq.rfl
  have key : nerveHomotopy (Functor.whiskerLeft P α) = nerveMap P ▷ Δ[1] ≫ nerveHomotopy α := by
    ext n σ
    exact congrArg (fun Φ => Functor.prod'
      (SimplexCategory.toCat.map (stdSimplex.objEquiv σ.2)).toFunctor σ.1 ⋙ Φ) hα
  obtain ⟨H, hH, h'⟩ := h
  exact ⟨H, by rw [hH, key, comp_whiskerRight_assoc], h'⟩

/-- Transports along a transformation with another name for its source. -/
theorem of_eqToHom {F' : D ⥤ O} (h' : F' = F) {t : K ⟶ nerve D}
    (h : IsTransportOf q (eqToHom h' ≫ α) t s e) : IsTransportOf q α t s e := by
  subst h'
  rwa [eqToHom_refl, Category.id_comp] at h

end IsTransportOf

variable {π : O ⥤ FinPtd.{w}} {g : D ⥤ O} {B E W K : SSet.{w}} [Quasicategory B]
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}
  (h : HasOnePosition (g ⋙ π)) {ζ : imagePoints g ω ⟶ K} (hζ : ζ ≫ a = pullback.snd _ _ ≫ β)

/-- **Sections given by points are transported** along the transformations of functors to the
category whose images are read. -/
theorem isTransportOf_reading (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p) {F G : D' ⥤ D} (φ : F ⟶ G) :
    IsTransportOf (correspondenceFamily.proj ω β p) (Functor.whiskerRight φ g) (snd _ _)
      (sectionsAlong p a ◁ nerveMap F ≫ reading ω β p a h ζ hζ)
      (sectionsAlong p a ◁ nerveMap G ≫ reading ω β p a h ζ hζ) := by
  refine ⟨(α_ _ _ _).hom ≫ sectionsAlong p a ◁ nerveHomotopy φ ≫ reading ω β p a h ζ hζ,
    ?_, ?_, ?_, fun v => ?_⟩
  · rw [Category.assoc, Category.assoc, reading_proj, whiskerLeft_snd_assoc,
      nerveHomotopy_comp_nerveMap_eq_whiskerRight]
    rfl
  · rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ reading ω β p a h ζ hζ) (CartesianMonoidalCategory.hom_ext _ _ rfl ?_)
    rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerLeft_snd, ← ι₀_nerveHomotopy φ]
    rfl
  · rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ reading ω β p a h ζ hζ) (CartesianMonoidalCategory.hom_ext _ _ rfl ?_)
    rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerLeft_snd, ← ι₁_nerveHomotopy φ]
    rfl
  · have e : SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1])) =
        (((sectionsAlong p a ⊗ nerve D').σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])) :
          ((sectionsAlong p a ⊗ nerve D') ⊗ Δ[1] : SSet.{w}) _⦋1⦌) :=
      Prod.ext (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (sectionsAlong p a ⊗ nerve D').map f.op v)
        (Subsingleton.elim _ _)) rfl
    refine Eq.mp (congrArg (IsCoCartesianEdge (correspondenceFamily.proj ω β p)) ?_)
      (isCoCartesianEdge_reading h hζ hW hO hp hpart v.1 ((nerveHomotopy φ).app _
        ((nerve D').σ 0 v.2, SSet.yonedaEquiv (𝟙 Δ[1]))))
    exact (congrArg (((α_ (sectionsAlong p a) (nerve D') Δ[1]).hom ≫ sectionsAlong p a ◁
      nerveHomotopy φ ≫ reading ω β p a h ζ hζ).app _) e).symm

end SatakeTheory

end
