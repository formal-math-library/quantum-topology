import Canon.Algebra.PDG.Triangle

/-!
# Exact triangles from cones

The terms of exact triangles are, up to isomorphism, the source, target and cone of a morphism of
p-DG modules (`PDG.exists_isExactTriple`, `PDG.exists_iso_of_isExactTriple`).
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {X Y Z : DerivedCategory A}

/-- Objects isomorphic to the source, target and cone of a morphism are the terms of an exact
triangle. -/
theorem exists_isExactTriple {M N : Mod A} (u : M ⟶ N) (a : X ≅ toDerived M)
    (b : Y ≅ toDerived N) (c : Z ≅ toDerived (Mod.cone u)) :
    ∃ f' g' w', IsExactTriple (X := X) (Y := Y) (Z := Z) f' g' w' :=
  ⟨a.hom ≫ toDerivedMap u ≫ b.inv, b.hom ≫ toDerivedMap (Mod.coneIncl u) ≫ c.inv,
    c.hom ≫ toDerivedMap (Mod.coneProj u) ≫ (DerivedCategory.suspensionIso M).inv ≫
      (DerivedCategory.suspension A).map a.inv,
    M, N, u, a, b, c, by simp, by simp, by simp [← Functor.map_comp_assoc]⟩

/-- The terms of an exact triangle are those of a morphism and its cone, up to isomorphism. -/
theorem exists_iso_of_isExactTriple
    (h : ∃ f' g' w', IsExactTriple (X := X) (Y := Y) (Z := Z) f' g' w') :
    ∃ (M N : Mod A) (u : M ⟶ N), Nonempty (X ≅ toDerived M) ∧ Nonempty (Y ≅ toDerived N) ∧
      Nonempty (Z ≅ toDerived (Mod.cone u)) := by
  obtain ⟨_, _, _, M, N, u, a, b, c, -⟩ := h
  exact ⟨M, N, u, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩

end PDG
