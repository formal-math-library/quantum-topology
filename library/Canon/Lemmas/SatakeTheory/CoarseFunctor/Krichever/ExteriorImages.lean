import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorVectors

/-!
# Exterior products along images of lists, with their vectors

## Main results

* `SatakeTheory.CoarseFunctor.exists_exteriorProduct_map_iso`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace SatakeTheory.CoarseFunctor

variable {I J : Type*} {𝒜 : I → Type*} [∀ i, Category* (𝒜 i)] {D E : Type*} [Category* D]
  [MonoidalCategory D] [Category* E] [MonoidalCategory E]

/-- **The exterior product along the image of a list**, with its vectors. -/
theorem exists_exteriorProduct_map_iso {F : ∀ i, 𝒜 i ⥤ D} (G : D ⥤ E) [G.LaxMonoidal]
    (C : ∀ i, 𝒜 i) (f : J → I) (l : List J) :
    ∃ θ : (exteriorProduct F (l.map f)).obj C ≅
        (exteriorProduct (fun j => F (f j)) l).obj fun j => C (f j),
      ∀ u : ∀ i, 𝟙_ E ⟶ G.obj ((F i).obj (C i)), exteriorVector G u (l.map f) ≫ G.map θ.hom =
        exteriorVector (F := fun j => F (f j)) G (fun j => u (f j)) l := by
  induction l with
  | nil => exact ⟨Iso.refl _, fun u => (congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)⟩
  | cons j l ih =>
    obtain ⟨θ, hθ⟩ := ih
    exact ⟨whiskerLeftIso _ θ, fun u => (vectorMul_whiskerLeft _ _ _).trans
      (congrArg (vectorMul G _) (hθ u))⟩

end SatakeTheory.CoarseFunctor
