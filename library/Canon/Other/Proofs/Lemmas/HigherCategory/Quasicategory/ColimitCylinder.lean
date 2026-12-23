import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMaps

/-!
# Colimit cylinders

A cocone given by a map out of a cylinder is kept as that map and its cone point, so that
composing it with maps needs no transport.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {K K' X Y Z : SSet.{u}}

/-- A constant map takes every vertex to its value. -/
theorem const_app_vertex_o (z : X _⦋0⦌) (w : K _⦋0⦌) : (const z : K ⟶ X).app _ w = z := by
  simp [const]

/-- A map out of a cylinder, constant `z` at the end, is a colimit cocone. -/
def IsColimitCylinder (k : K ⊗ Δ[1] ⟶ X) (z : X _⦋0⦌) : Prop :=
  ∃ (F : K ⟶ X) (H : Homotopy F (const z)), H.h = k ∧
    IsColimitCocone_o (coconeSpace_o.ofHomotopy H)

/-- The cylinder of a homotopy to a constant map is colimit exactly when its cocone is. -/
theorem isColimitCylinder_iff {F : K ⟶ X} {z : X _⦋0⦌} (H : Homotopy F (const z)) :
    IsColimitCylinder H.h z ↔ IsColimitCocone_o (coconeSpace_o.ofHomotopy H) := by
  refine ⟨?_, fun h ↦ ⟨F, H, rfl, h⟩⟩
  rintro ⟨F', H', e, h⟩
  obtain rfl : F' = F := by rw [← H'.h₀, e, H.h₀]
  have : coconeSpace_o.ofHomotopy H' = coconeSpace_o.ofHomotopy H :=
    CoconeSimplex.ext rfl (congrArg (fst K Δ[0] ▷ Δ[1] ≫ ·) e)
  exact this ▸ h

/-- A homotopy to a constant map followed by a map. -/
def Homotopy.toConstPostcomp {F : K ⟶ X} {z : X _⦋0⦌} (H : Homotopy F (const z))
    (g : X ⟶ Y) : Homotopy (F ≫ g) (const (g.app _ z)) where
  h := H.h ≫ g
  rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
  h₀ := H.h₀_assoc g
  h₁ := (H.h₁_assoc g).trans (const_comp z g)

/-- Composing the cylinder is composing the cocone. -/
theorem isColimitCylinder_comp_iff {F : K ⟶ X} {z : X _⦋0⦌} (H : Homotopy F (const z))
    (g : X ⟶ Y) : IsColimitCylinder (H.h ≫ g) (g.app _ z) ↔
      IsColimitCocone_o ((coconeSpace_o.map F g).app _ (coconeSpace_o.ofHomotopy H)) :=
  (isColimitCylinder_iff (H.toConstPostcomp g)).trans
    (iff_of_eq (congrArg (IsColimitCocone_o (F := F ≫ g))
      (CoconeSimplex.ext rfl (Category.assoc _ _ _).symm)))

namespace IsColimitCylinder

variable {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}

/-- Equivalent maps send a cocone to colimits at the same time, given this for one invertible
homotopy. -/
theorem comp_iff_of_areEquivalentMaps
    (hinv : ∀ {f g : X ⟶ Y} (H : Homotopy f g), H.IsInvertible →
      ∀ {F : K ⟶ X} (η : (coconeSpace_o F) _⦋0⦌),
        IsColimitCocone_o ((coconeSpace_o.map F f).app _ η) ↔
          IsColimitCocone_o ((coconeSpace_o.map F g).app _ η))
    (hk : ∃ (F : K ⟶ X) (H : Homotopy F (const z)), H.h = k) {f g : X ⟶ Y}
    (h : AreEquivalentMaps f g) :
    IsColimitCylinder (k ≫ f) (f.app _ z) ↔ IsColimitCylinder (k ≫ g) (g.app _ z) := by
  obtain ⟨F, H, rfl⟩ := hk
  induction h with
  | rel f g hfg =>
    obtain ⟨H', hH'⟩ := hfg
    rw [isColimitCylinder_comp_iff, isColimitCylinder_comp_iff]
    exact hinv H' hH' _
  | refl f => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A colimit cylinder as a homotopy starting at its end `0`. -/
theorem exists_homotopy (hk : IsColimitCylinder k z) :
    ∃ H : Homotopy (ι₀ ≫ k) (const z), H.h = k ∧
      IsColimitCocone_o (coconeSpace_o.ofHomotopy H) := by
  obtain ⟨F, H, e, h⟩ := hk
  obtain rfl : F = ι₀ ≫ k := by rw [← H.h₀, e]
  exact ⟨H, e, h⟩

/-- A cylinder constant at the end is a colimit cylinder exactly when its restriction along a
map is, if restriction along that map preserves and reflects colimit cocones. -/
theorem precomp_iff (hk : ι₁ ≫ k = const z) (p : K' ⟶ K)
    (hp : ∀ (H : Homotopy (ι₀ ≫ k) (const z)) (H' : Homotopy (p ≫ ι₀ ≫ k) (const z)),
      H'.h = p ▷ Δ[1] ≫ H.h →
      (IsColimitCocone_o (coconeSpace_o.ofHomotopy H') ↔ IsColimitCocone_o (coconeSpace_o.ofHomotopy H))) :
    IsColimitCylinder (p ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z := by
  let H : Homotopy (ι₀ ≫ k) (const z) :=
    { h := k
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := rfl
      h₁ := hk }
  let H' : Homotopy (p ≫ ι₀ ≫ k) (const z) :=
    { h := p ▷ Δ[1] ≫ k
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := by rw [ι₀_comp_assoc]; rfl
      h₁ := by rw [ι₁_comp_assoc, hk]; rfl }
  exact (isColimitCylinder_iff H').trans ((hp H H' rfl).trans (isColimitCylinder_iff H).symm)

/-- A colimit cylinder restricts to one along a map along which colimit cocones restrict. -/
theorem precomp (hk : IsColimitCylinder k z) (p : K' ⟶ K)
    (hp : ∀ (H : Homotopy (ι₀ ≫ k) (const z)) (H' : Homotopy (p ≫ ι₀ ≫ k) (const z)),
      H'.h = p ▷ Δ[1] ≫ H.h →
      (IsColimitCocone_o (coconeSpace_o.ofHomotopy H') ↔ IsColimitCocone_o (coconeSpace_o.ofHomotopy H))) :
    IsColimitCylinder (p ▷ Δ[1] ≫ k) z := by
  obtain ⟨H, hH, -⟩ := hk.exists_homotopy
  exact (precomp_iff (by rw [← hH]; exact H.h₁) p hp).2 hk

end IsColimitCylinder

end SSet
