/-
Bends of framed tangles, and the pure braids that pass through them.
-/
import Canon.Lemmas.Pivotal.BendTensor
import Canon.Lemmas.Tangle.BraidLift

/-!
# Pure braids pass through bends

A pair of framed tangles `c : v ⟶ w` and `d : w ⟶ v` is a *cable* if in every place of every word
all pure braids pass through it. Braids with their inverses and all pairs that begin with one letter
are cables, and cables can be composed and put side by side. So the bends that make three parallel
bands of a band of strands, with the arcs that undo them, are cables: the bends of one strand are,
and a braid takes the bends of several strands, one by one, to those of the band.

## Main definitions and results

* `TangleB.FT.IsBraid`: the morphism is a drawn braid.
* `TangleB.FT.Cables`: the cables.
* `TangleB.FT.cables_bendL`, `TangleB.FT.cables_bendR`: the bends of a band of strands.
-/

open CategoryTheory MonoidalCategory

namespace TangleB.FT

variable {v w z : FT}

/-- The morphism `f` is a braid drawn on its source. -/
def IsBraid {v w : FT} (f : v ⟶ w) : Prop :=
  ∃ (n : ℕ) (β : Braid.BraidGroup n), Draws β f

namespace IsBraid

variable {f : v ⟶ w} {g : w ⟶ z}

/-- Compositions of drawn braids are drawn braids. -/
theorem comp (hf : IsBraid f) (hg : IsBraid g) : IsBraid (f ≫ g) := by
  obtain ⟨n, β, hf⟩ := hf
  obtain ⟨n', γ, hg⟩ := hg
  obtain rfl : n = n' := hf.2.1.symm.trans hg.1
  exact ⟨n, _, hf.comp hg⟩

/-- Every pure braid passes through a drawn braid and its inverse. -/
theorem lifts (hf : IsBraid f) {g : w ⟶ v} (h : f ≫ g = 𝟙 v) : Lifts f g := by
  obtain ⟨n, β, hf⟩ := hf
  exact lifts_of_draws hf h

/-- Vertical strands on the left of a drawn braid. -/
theorem whiskerLeft (hf : IsBraid f) (u : FT) : IsBraid (u ◁ f) := by
  obtain ⟨n, β, hf⟩ := hf
  exact ⟨_, _, hf.whiskerLeft u le_rfl rfl⟩

/-- Vertical strands on the right of a drawn braid. -/
theorem whiskerRight (hf : IsBraid f) (u : FT) : IsBraid (f ▷ u) := by
  obtain ⟨n, β, hf⟩ := hf
  exact ⟨_, _, hf.whiskerRight u (by omega) rfl⟩

/-- Associators are drawn braids. -/
theorem associator_hom (u v w : FT) : IsBraid (α_ u v w).hom :=
  ⟨_, _, draws_associator_hom u v w rfl⟩

/-- Inverse associators are drawn braids. -/
theorem associator_inv (u v w : FT) : IsBraid (α_ u v w).inv :=
  ⟨_, _, draws_associator_inv u v w rfl⟩

/-- Inverse left unitors are drawn braids. -/
theorem leftUnitor_inv (v : FT) : IsBraid (λ_ v).inv :=
  ⟨_, _, draws_one v rfl⟩

/-- Right unitors are drawn braids. -/
theorem rightUnitor_hom (v : FT) : IsBraid (ρ_ v).hom :=
  ⟨_, _, draws_eqToHom (List.append_nil (α := Bool) v) rfl⟩

/-- Inverse right unitors are drawn braids. -/
theorem rightUnitor_inv (v : FT) : IsBraid (ρ_ v).inv :=
  ⟨_, _, draws_eqToHom (List.append_nil (α := Bool) v).symm rfl⟩

/-- Braidings are drawn braids. -/
theorem braiding (v w : FT) : IsBraid (β_ v w).hom := by
  obtain ⟨c, hc⟩ := exists_draws_braiding (len w) (len v)
  exact ⟨_, c, hc v w rfl rfl⟩

/-- The inverse of a drawn braid is a drawn braid. -/
theorem symm (hf : IsBraid f) {g : w ⟶ v} (h : f ≫ g = 𝟙 v) : IsBraid g := by
  obtain ⟨n, β, hf⟩ := hf
  exact ⟨n, _, hf.symm_of_comp h⟩

end IsBraid

/-- In every place of every word, pure braids pass through `c` and through `d` as pure braids. -/
def Cables {v w : FT} (c : v ⟶ w) (d : w ⟶ v) : Prop :=
  ∀ u : FT, Lifts (c ▷ u) (d ▷ u)

namespace Cables

variable {c : v ⟶ w} {d : w ⟶ v} {c' : w ⟶ z} {d' : z ⟶ w}

/-- Compositions of cables are cables. -/
theorem comp (h : Cables c d) (h' : Cables c' d') : Cables (c ≫ c') (d' ≫ d) := fun u => by
  rw [comp_whiskerRight, comp_whiskerRight]
  exact (h u).comp (h' u)

/-- A drawn braid with its inverse is a cable. -/
theorem of_isBraid (h : IsBraid c) (h' : c ≫ d = 𝟙 v) : Cables c d := fun u =>
  (h.whiskerRight u).lifts (by rw [← comp_whiskerRight, h', id_whiskerRight])

/-- Every pure braid passes through a cable. -/
theorem lifts (h : Cables c d) : Lifts c d := by
  have h1 := ((IsBraid.rightUnitor_inv v).lifts (ρ_ v).inv_hom_id).comp
    ((h (𝟙_ FT)).comp ((IsBraid.rightUnitor_hom w).lifts (ρ_ w).hom_inv_id))
  simpa using h1

/-- Vertical strands on the left of a cable: they can be braided to its right. -/
theorem whiskerLeft (h : Cables c d) (u : FT) : Cables (u ◁ c) (u ◁ d) := fun t => by
  let φ : ∀ A : FT, (u ⊗ A) ⊗ t ⟶ A ⊗ t ⊗ u := fun A =>
    (α_ u A t).hom ≫ (β_ u (A ⊗ t)).hom ≫ (α_ A t u).hom
  let ψ : ∀ A : FT, A ⊗ t ⊗ u ⟶ (u ⊗ A) ⊗ t := fun A =>
    (α_ A t u).inv ≫ (β_ u (A ⊗ t)).inv ≫ (α_ u A t).inv
  have h₁ : ∀ A, φ A ≫ ψ A = 𝟙 _ := fun A => by simp [φ, ψ]
  have h₂ : ∀ A, ψ A ≫ φ A = 𝟙 _ := fun A => by simp [φ, ψ]
  have hφ : ∀ A, IsBraid (φ A) := fun A => (IsBraid.associator_hom _ _ _).comp
    ((IsBraid.braiding _ _).comp (IsBraid.associator_hom _ _ _))
  have e : ∀ {A B : FT} (f : A ⟶ B), (u ◁ f) ▷ t = φ A ≫ f ▷ (t ⊗ u) ≫ ψ B := fun {A B} f => by
    have e' : (u ◁ f) ▷ t ≫ φ B = φ A ≫ f ▷ (t ⊗ u) := by
      simp only [φ, Category.assoc]
      rw [associator_naturality_middle_assoc, BraidedCategory.braiding_naturality_right_assoc,
        associator_naturality_left]
    rw [← reassoc_of% e', h₁, Category.comp_id]
  rw [e c, e d, ← Category.assoc (φ w)]
  exact ((hφ v).lifts (h₁ v)).comp ((h (t ⊗ u)).comp (((hφ w).symm (h₁ w)).lifts (h₂ w)))

/-- Vertical strands on the right of a cable. -/
theorem whiskerRight (h : Cables c d) (u : FT) : Cables (c ▷ u) (d ▷ u) := fun t => by
  have h1 := ((IsBraid.associator_hom v u t).lifts (α_ v u t).hom_inv_id).comp
    ((h (u ⊗ t)).comp ((IsBraid.associator_inv w u t).lifts (α_ w u t).inv_hom_id))
  rw [Category.assoc] at h1
  rwa [whiskerRight_tensor_symm, whiskerRight_tensor_symm]

/-- Two cables side by side. -/
theorem tensor {v' w' : FT} {c' : v' ⟶ w'} {d' : w' ⟶ v'} (h : Cables c d) (h' : Cables c' d') :
    Cables (c ⊗ₘ c') (d ⊗ₘ d') := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def']
  exact (h.whiskerRight v').comp (h'.whiskerLeft w)

/-- Morphisms between a letter and a word are a cable: one strand is replaced by parallel ones. -/
theorem letter (a : Bool) {T : FT} (c : of [a] ⟶ T) (d : T ⟶ of [a]) : Cables c d :=
  fun w => lifts_whiskerRight_letter a T w c d

end Cables

open Pivotal

/-- The shuffle of bends to the left is a drawn braid. -/
theorem isBraid_shuffleL (X Y X₂ Y₂ : FT) : IsBraid (shuffleL X Y X₂ Y₂) := by
  unfold shuffleL
  refine (IsBraid.associator_hom _ _ _).comp
    ((IsBraid.whiskerLeft ?_ _).comp (IsBraid.associator_inv _ _ _))
  refine ((IsBraid.associator_inv _ _ _).whiskerLeft _).comp ((IsBraid.associator_inv _ _ _).comp
    (((IsBraid.braiding _ _).whiskerRight _).comp ((IsBraid.associator_hom _ _ _).comp
      ((IsBraid.associator_hom _ _ _).comp (IsBraid.whiskerLeft ?_ _)))))
  exact ((IsBraid.associator_hom _ _ _).whiskerLeft _).comp (IsBraid.associator_inv _ _ _)

/-- The shuffle of bends to the right is a drawn braid. -/
theorem isBraid_shuffleR (X Y X₂ Y₂ : FT) : IsBraid (shuffleR X Y X₂ Y₂) := by
  unfold shuffleR
  refine (IsBraid.associator_hom _ _ _).comp
    ((IsBraid.whiskerLeft ?_ _).comp (IsBraid.associator_inv _ _ _))
  refine ((IsBraid.associator_inv _ _ _).whiskerLeft _).comp ((IsBraid.associator_inv _ _ _).comp
    (((IsBraid.braiding _ _).whiskerRight _).comp ((IsBraid.associator_hom _ _ _).comp
      ((IsBraid.associator_hom _ _ _).comp (IsBraid.whiskerLeft ?_ _)))))
  exact ((IsBraid.associator_hom _ _ _).whiskerLeft _).comp (IsBraid.associator_inv _ _ _)

/-- The bend of a band of strands is a cable, with the upper arcs on its right. -/
theorem cables_bendL : ∀ v : List Bool,
    Cables (bendL (of v) (of v)ᘁ) (unbendL (of v) (of v)ᘁ)
  | [] => Cables.of_isBraid ((IsBraid.leftUnitor_inv _).comp
      (((IsBraid.rightUnitor_inv _).whiskerRight _).comp (IsBraid.associator_hom _ _ _)))
      bendL_unit_comp_unbendL_unit
  | a :: v => by
    have key : ∀ {X Y X₂ Y₂ : FT} [ExactPairing X Y] [ExactPairing X₂ Y₂],
        Cables (bendL X Y) (unbendL X Y) → Cables (bendL X₂ Y₂) (unbendL X₂ Y₂) →
          Cables (bendL (X ⊗ X₂) (Y₂ ⊗ Y)) (unbendL (X ⊗ X₂) (Y₂ ⊗ Y)) := by
      intro X Y X₂ Y₂ _ _ h h'
      have h₁ := (h.tensor h').comp
        (.of_isBraid (isBraid_shuffleL X Y X₂ Y₂) (IsIso.hom_inv_id _))
      rwa [bendL_tensor, ← unbendL_tensor, IsIso.inv_hom_id_assoc] at h₁
    exact @key (of [a]) (of [!a]) (of v) (of v)ᘁ (strandPairing a) _ (.letter a _ _)
      (cables_bendL v)

/-- The bend to the right of a band of strands is a cable, with the upper arcs on its left. -/
theorem cables_bendR : ∀ v : List Bool,
    Cables (bendR (of v) (of v)ᘁ) (unbendR (of v) (of v)ᘁ)
  | [] => Cables.of_isBraid
      ((IsBraid.rightUnitor_inv _).comp ((IsBraid.rightUnitor_inv _).whiskerLeft _))
      bendR_unit_comp_unbendR_unit
  | a :: v => by
    have key : ∀ {X Y X₂ Y₂ : FT} [ExactPairing X Y] [ExactPairing X₂ Y₂],
        Cables (bendR X Y) (unbendR X Y) → Cables (bendR X₂ Y₂) (unbendR X₂ Y₂) →
          Cables (bendR (X ⊗ X₂) (Y₂ ⊗ Y)) (unbendR (X ⊗ X₂) (Y₂ ⊗ Y)) := by
      intro X Y X₂ Y₂ _ _ h h'
      have h₁ := (h'.tensor h).comp
        (.of_isBraid (isBraid_shuffleR X Y X₂ Y₂) (IsIso.hom_inv_id _))
      rwa [bendR_tensor, ← unbendR_tensor, IsIso.inv_hom_id_assoc] at h₁
    exact @key (of [a]) (of [!a]) (of v) (of v)ᘁ (strandPairing a) _ (.letter (!a) _ _)
      (cables_bendR v)

end TangleB.FT
