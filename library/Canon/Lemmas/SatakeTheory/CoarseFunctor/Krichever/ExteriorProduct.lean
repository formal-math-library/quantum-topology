import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Exterior products along a list

Let `F i : 𝒜 i ⥤ D` be functors to a monoidal category, for example pullbacks of sheaves along the
coordinates of a power of a space.  The exterior product along a list of indices carries objects
`C i` to the tensor product of the objects `F i (C i)` in the order of the list.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.exteriorProduct`: the exterior product along a list.
* `SatakeTheory.CoarseFunctor.nonempty_exteriorProduct_comp_iso`: monoidal functors.
* `SatakeTheory.CoarseFunctor.nonempty_exteriorProduct_map_iso`: the image of a list.
* `SatakeTheory.CoarseFunctor.nonempty_exteriorProduct_cons_iso`: one factor more.
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory.CoarseFunctor

variable {I : Type*} {𝒜 : I → Type*} [∀ i, Category* (𝒜 i)] {D E : Type*} [Category* D]
  [MonoidalCategory D] [Category* E] [MonoidalCategory E]

/-- The exterior product along a list: `C i₁, …, C iₙ` go to `F i₁ (C i₁) ⊗ … ⊗ F iₙ (C iₙ)`. -/
def exteriorProduct (F : ∀ i, 𝒜 i ⥤ D) (l : List I) : (∀ i, 𝒜 i) ⥤ D :=
  l.foldr (fun i G => (Pi.eval 𝒜 i ⋙ F i) ⊗ G) (𝟙_ _)

/-- Isomorphic functors have isomorphic exterior products. -/
theorem nonempty_exteriorProduct_iso {F F' : ∀ i, 𝒜 i ⥤ D} (e : ∀ i, Nonempty (F i ≅ F' i))
    (l : List I) : Nonempty (exteriorProduct F l ≅ exteriorProduct F' l) := by
  induction l with
  | nil => exact ⟨Iso.refl _⟩
  | cons i l ih => exact ⟨Functor.isoWhiskerLeft (Pi.eval 𝒜 i) (e i).some ⊗ᵢ ih.some⟩

variable (F : ∀ i, 𝒜 i ⥤ D)

/-- **The exterior product along the image of a list.** -/
theorem nonempty_exteriorProduct_map_iso {J : Type*} (f : J → I) (l : List J) :
    Nonempty (exteriorProduct F (l.map f) ≅
      Pi.comap 𝒜 f ⋙ exteriorProduct (fun j => F (f j)) l) := by
  induction l with
  | nil => exact ⟨Iso.refl _⟩
  | cons j l ih => exact ⟨Iso.refl (Pi.eval 𝒜 (f j) ⋙ F (f j)) ⊗ᵢ ih.some⟩

/-- **Monoidal functors** carry exterior products to exterior products. -/
theorem nonempty_exteriorProduct_comp_iso (G : D ⥤ E) [G.Monoidal] (l : List I) :
    Nonempty (exteriorProduct F l ⋙ G ≅ exteriorProduct (fun i => F i ⋙ G) l) := by
  induction l with
  | nil => exact ⟨NatIso.ofComponents (fun _ => (Functor.Monoidal.εIso G).symm)
      (by simp [exteriorProduct])⟩
  | cons i l ih =>
    let A := Pi.eval 𝒜 i ⋙ F i
    let H := exteriorProduct F l
    let e : (A ⊗ H) ⋙ G ≅ (A ⋙ G) ⊗ (H ⋙ G) :=
      NatIso.ofComponents (fun C => (Functor.Monoidal.μIso G (A.obj C) (H.obj C)).symm)
        fun f => (Functor.OplaxMonoidal.δ_natural G (A.map f) (H.map f)).symm
    exact ⟨e ≪≫ (Iso.refl (A ⋙ G) ⊗ᵢ ih.some)⟩

/-- **One factor more**: exterior products of systems, the last factors of which are pulled back
along a monoidal functor. -/
theorem nonempty_exteriorProduct_cons_iso {J K : Type*} [Category* K] {F : ∀ i, 𝒜 i ⥤ D} {f : J → I}
    {F' : ∀ j, 𝒜 (f j) ⥤ E} {G : E ⥤ D} [G.Monoidal] (e : ∀ j, Nonempty (F (f j) ≅ F' j ⋙ G))
    (P : ∀ i, K ⥤ 𝒜 i) (i : I) (l : List J) :
    Nonempty ((P i ⋙ F i) ⊗ (Functor.pi' fun j => P (f j)) ⋙ exteriorProduct F' l ⋙ G ≅
      Functor.pi' P ⋙ exteriorProduct F (i :: l.map f)) := by
  obtain ⟨e₁⟩ := nonempty_exteriorProduct_map_iso F f l
  obtain ⟨e₂⟩ := nonempty_exteriorProduct_iso e l
  obtain ⟨e₃⟩ := nonempty_exteriorProduct_comp_iso F' G l
  let e₄ : (Functor.pi' fun j => P (f j)) ⋙ exteriorProduct F' l ⋙ G ≅
      Functor.pi' P ⋙ exteriorProduct F (l.map f) :=
    Functor.isoWhiskerLeft (Functor.pi' fun j => P (f j)) (e₃ ≪≫ e₂.symm) ≪≫
      Functor.isoWhiskerLeft (Functor.pi' P) e₁.symm
  exact ⟨Iso.refl (P i ⋙ F i) ⊗ᵢ e₄⟩

end SatakeTheory.CoarseFunctor
