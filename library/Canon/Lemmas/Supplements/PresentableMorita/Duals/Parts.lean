import Canon.Lemmas.Supplements.PresentableMorita.Duals.SideBySide

/-!
# Families of simplices and their parts

In a simplicial infinity-category with the Segal condition a family of simplices is put together
from a family of first edges and a family of last faces.  To compare the faces of such families it
is enough to compare maps of finite ordinals.

## Main definitions

* `Supplements.part x ψ θ`: the vertices `ψ` of the family `x`, and the vertices `θ` of its
  members.

## Main results

* `Supplements.part_congr`: parts of equal parts are equal.
* `Supplements.IsSegalFamily.exists_family`: families of simplices extend as soon as their
  first edges and their last faces do.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open SimplexCategory (δ σ mkOfLe const)

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}} {j k l m j' k' l' m' : ℕ}

/-- A part of a family of simplices: the vertices `ψ` of the family, and the vertices `θ` of its
members. -/
def part (x : Δ[m] ⟶ Φ _⦋k⦌) (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋j⦌ ⟶ ⦋k⦌) : Δ[l] ⟶ Φ _⦋j⦌ :=
  SSet.stdSimplex.map ψ ≫ x ≫ Φ.map θ.op

/-- Parts of parts. -/
theorem part_part (x : Δ[m] ⟶ Φ _⦋k⦌) (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋j⦌ ⟶ ⦋k⦌) (ψ' : ⦋l'⦌ ⟶ ⦋l⦌)
    (θ' : ⦋j'⦌ ⟶ ⦋j⦌) : part (part x ψ θ) ψ' θ' = part x (ψ' ≫ ψ) (θ' ≫ θ) := by
  rw [part, part, part, SSet.stdSimplex.map_comp, op_comp, Φ.map_comp]
  simp only [Category.assoc]

/-- Parts with all vertices of the members. -/
theorem part_left (x : Δ[m] ⟶ Φ _⦋k⦌) (ψ : ⦋l⦌ ⟶ ⦋m⦌) :
    part x ψ (𝟙 _) = SSet.stdSimplex.map ψ ≫ x := by
  rw [part, op_id, Φ.map_id, Category.comp_id]

/-- Parts with all members. -/
theorem part_right (x : Δ[m] ⟶ Φ _⦋k⦌) (θ : ⦋j⦌ ⟶ ⦋k⦌) :
    part x (𝟙 _) θ = x ≫ Φ.map θ.op :=
  (congrArg (· ≫ x ≫ Φ.map θ.op) (SSet.stdSimplex.map_id _)).trans (Category.id_comp _)

/-- The whole family. -/
theorem part_id (x : Δ[m] ⟶ Φ _⦋k⦌) : part x (𝟙 _) (𝟙 _) = x := by
  rw [part_right, op_id, Φ.map_id, Category.comp_id]

/-- Parts of equal parts are equal. -/
theorem part_congr {x : Δ[m] ⟶ Φ _⦋k⦌} {y : Δ[m'] ⟶ Φ _⦋k'⦌} {ψ : ⦋l⦌ ⟶ ⦋m⦌} {θ : ⦋j⦌ ⟶ ⦋k⦌}
    {ψ' : ⦋l⦌ ⟶ ⦋m'⦌} {θ' : ⦋j⦌ ⟶ ⦋k'⦌} (h : part x ψ θ = part y ψ' θ') (α : ⦋l'⦌ ⟶ ⦋l⦌)
    (β : ⦋j'⦌ ⟶ ⦋j⦌) {ψ₁ : ⦋l'⦌ ⟶ ⦋m⦌} {θ₁ : ⦋j'⦌ ⟶ ⦋k⦌} {ψ₂ : ⦋l'⦌ ⟶ ⦋m'⦌} {θ₂ : ⦋j'⦌ ⟶ ⦋k'⦌}
    (h₁ : α ≫ ψ = ψ₁ := by decide) (h₂ : β ≫ θ = θ₁ := by decide)
    (h₃ : α ≫ ψ' = ψ₂ := by decide) (h₄ : β ≫ θ' = θ₂ := by decide) :
    part x ψ₁ θ₁ = part y ψ₂ θ₂ := by
  subst h₁ h₂ h₃ h₄
  rw [← part_part, h, part_part]

/-- Simplices of a family, as parts. -/
theorem part_left_eq {x : Δ[m] ⟶ Φ _⦋k⦌} {ψ : ⦋l⦌ ⟶ ⦋m⦌} {y : Δ[l] ⟶ Φ _⦋k⦌}
    (h : SSet.stdSimplex.map ψ ≫ x = y) : part x ψ (𝟙 _) = part y (𝟙 _) (𝟙 _) := by
  rw [part_left, h, part_id]

/-- Faces of the members of a family, as parts. -/
theorem part_right_eq {x : Δ[m] ⟶ Φ _⦋k⦌} {θ : ⦋j⦌ ⟶ ⦋k⦌} {y : Δ[m] ⟶ Φ _⦋j⦌}
    (h : x ≫ Φ.map θ.op = y) : part x (𝟙 _) θ = part y (𝟙 _) (𝟙 _) := by
  rw [part_right, h, part_id]

/-- Parts are families. -/
theorem exists_part (y : Δ[m] ⟶ Φ _⦋k⦌) (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋j⦌ ⟶ ⦋k⦌) :
    ∃ x : Δ[l] ⟶ Φ _⦋j⦌, part x (𝟙 _) (𝟙 _) = part y ψ θ :=
  ⟨part y ψ θ, part_id _⟩

/-- The first edge of a simplex. -/
abbrev initialEdge (k : ℕ) : ⦋1⦌ ⟶ ⦋k + 2⦌ :=
  mkOfLe (n := k + 2) 0 1 (Fin.zero_le _)

namespace IsSegalFamily

variable (hΦ : IsSegalFamily Φ) (k)
include hΦ

/-- **Families of simplices extend** as soon as their first edges and their last faces do. -/
theorem exists_family {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (x : K ⟶ Φ _⦋k + 2⦌)
    (a : L ⟶ Φ _⦋1⦌) (b : L ⟶ Φ _⦋k + 1⦌)
    (h : a ≫ Φ.δ 0 = b ≫ Φ.map (const ⦋0⦌ ⦋k + 1⦌ 0).op) (ha : i ≫ a = x ≫ Φ.map (initialEdge k).op)
    (hb : i ≫ b = x ≫ Φ.δ 0) :
    ∃ z : L ⟶ Φ _⦋k + 2⦌, i ≫ z = x ∧ z ≫ Φ.map (initialEdge k).op = a ∧ z ≫ Φ.δ 0 = b :=
  hΦ.exists_extension i x a b h ha.symm hb.symm

/-- A simplex with a given first edge and a given last face. -/
theorem exists_vertex_part (a : Δ[0] ⟶ Φ _⦋1⦌) (b : Δ[0] ⟶ Φ _⦋k + 1⦌)
    (h : part a (𝟙 _) (δ 0) = part b (𝟙 _) (const ⦋0⦌ ⦋k + 1⦌ 0)) :
    ∃ z : Δ[0] ⟶ Φ _⦋k + 2⦌, part z (𝟙 _) (initialEdge k) = part a (𝟙 _) (𝟙 _) ∧
      part z (𝟙 _) (δ 0) = part b (𝟙 _) (𝟙 _) := by
  obtain ⟨z, -, hz₁, hz₂⟩ := hΦ.exists_family k (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (Subcomplex.isInitialBot.to _) a b (by rwa [part_right, part_right] at h)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨z, part_right_eq hz₁, part_right_eq hz₂⟩

/-- A morphism of simplices with given ends. -/
theorem exists_edge_part (x y : Δ[0] ⟶ Φ _⦋k + 2⦌) (a : Δ[1] ⟶ Φ _⦋1⦌) (b : Δ[1] ⟶ Φ _⦋k + 1⦌)
    (h : part a (𝟙 _) (δ 0) = part b (𝟙 _) (const ⦋0⦌ ⦋k + 1⦌ 0))
    (hxa : part a (δ 1) (𝟙 _) = part x (𝟙 _) (initialEdge k))
    (hxb : part b (δ 1) (𝟙 _) = part x (𝟙 _) (δ 0))
    (hya : part a (δ 0) (𝟙 _) = part y (𝟙 _) (initialEdge k))
    (hyb : part b (δ 0) (𝟙 _) = part y (𝟙 _) (δ 0)) :
    ∃ z : Δ[1] ⟶ Φ _⦋k + 2⦌, part z (δ 1) (𝟙 _) = part x (𝟙 _) (𝟙 _) ∧
      part z (δ 0) (𝟙 _) = part y (𝟙 _) (𝟙 _) ∧
      part z (𝟙 _) (initialEdge k) = part a (𝟙 _) (𝟙 _) ∧
      part z (𝟙 _) (δ 0) = part b (𝟙 _) (𝟙 _) := by
  rw [part_right, part_right] at h
  rw [part_left, part_right] at hxa hxb hya hyb
  obtain ⟨w, hw⟩ := boundary.exists_desc₁ ![y, x]
  have hw₀ : boundary.ι 0 ≫ w = y := hw 0
  have hw₁ : boundary.ι 1 ≫ w = x := hw 1
  obtain ⟨z, hz, hza, hzb⟩ := hΦ.exists_family k ∂Δ[1].ι w a b h
    (boundary.hom_ext fun i => by
      fin_cases i
      · exact hya.trans (congrArg (· ≫ _) hw₀.symm)
      · exact hxa.trans (congrArg (· ≫ _) hw₁.symm))
    (boundary.hom_ext fun i => by
      fin_cases i
      · exact hyb.trans (congrArg (· ≫ _) hw₀.symm)
      · exact hxb.trans (congrArg (· ≫ _) hw₁.symm))
  exact ⟨z, part_left_eq ((congrArg (boundary.ι 1 ≫ ·) hz).trans hw₁),
    part_left_eq ((congrArg (boundary.ι 0 ≫ ·) hz).trans hw₀), part_right_eq hza,
    part_right_eq hzb⟩

/-- A triangle of simplices with given sides. -/
theorem exists_triangle_part (x : Fin 3 → (Δ[1] ⟶ Φ _⦋k + 2⦌)) (a : Δ[2] ⟶ Φ _⦋1⦌)
    (b : Δ[2] ⟶ Φ _⦋k + 1⦌) (h : part a (𝟙 _) (δ 0) = part b (𝟙 _) (const ⦋0⦌ ⦋k + 1⦌ 0))
    (h₀₁ : part (x 0) (δ 0) (𝟙 _) = part (x 1) (δ 0) (𝟙 _))
    (h₀₂ : part (x 0) (δ 1) (𝟙 _) = part (x 2) (δ 0) (𝟙 _))
    (h₁₂ : part (x 1) (δ 1) (𝟙 _) = part (x 2) (δ 1) (𝟙 _))
    (ha : ∀ i, part a (δ i) (𝟙 _) = part (x i) (𝟙 _) (initialEdge k))
    (hb : ∀ i, part b (δ i) (𝟙 _) = part (x i) (𝟙 _) (δ 0)) :
    ∃ z : Δ[2] ⟶ Φ _⦋k + 2⦌, (∀ i, part z (δ i) (𝟙 _) = part (x i) (𝟙 _) (𝟙 _)) ∧
      part z (𝟙 _) (initialEdge k) = part a (𝟙 _) (𝟙 _) ∧
      part z (𝟙 _) (δ 0) = part b (𝟙 _) (𝟙 _) := by
  rw [part_right, part_right] at h
  rw [part_left, part_left] at h₀₁ h₀₂ h₁₂
  simp only [part_left, part_right] at ha hb
  obtain ⟨y, hy⟩ := boundary.exists_desc x (by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | exact h₀₁
      | exact h₀₂
      | exact h₁₂)
  obtain ⟨z, hz, hza, hzb⟩ := hΦ.exists_family k ∂Δ[2].ι y a b h
    (boundary.hom_ext fun i => (ha i).trans (congrArg (· ≫ _) (hy i).symm))
    (boundary.hom_ext fun i => (hb i).trans (congrArg (· ≫ _) (hy i).symm))
  exact ⟨z, fun i => part_left_eq ((congrArg (boundary.ι i ≫ ·) hz).trans (hy i)),
    part_right_eq hza, part_right_eq hzb⟩

/-- A triangle of simplices with a given long side. -/
theorem exists_triangle_of_long (x : Δ[1] ⟶ Φ _⦋k + 2⦌) (a : Δ[2] ⟶ Φ _⦋1⦌)
    (b : Δ[2] ⟶ Φ _⦋k + 1⦌) (h : part a (𝟙 _) (δ 0) = part b (𝟙 _) (const ⦋0⦌ ⦋k + 1⦌ 0))
    (ha : part a (δ 1) (𝟙 _) = part x (𝟙 _) (initialEdge k))
    (hb : part b (δ 1) (𝟙 _) = part x (𝟙 _) (δ 0)) :
    ∃ z : Δ[2] ⟶ Φ _⦋k + 2⦌, part z (δ 1) (𝟙 _) = part x (𝟙 _) (𝟙 _) ∧
      part z (𝟙 _) (initialEdge k) = part a (𝟙 _) (𝟙 _) ∧
      part z (𝟙 _) (δ 0) = part b (𝟙 _) (𝟙 _) := by
  rw [part_right, part_right] at h
  rw [part_left, part_right] at ha hb
  obtain ⟨z, hx, ha, hb⟩ := hΦ.exists_family k (stdSimplex.δ 1) x a b h ha hb
  exact ⟨z, part_left_eq hx, part_right_eq ha, part_right_eq hb⟩

/-- A triangle of simplices with two given sides from its first vertex. -/
theorem exists_triangle_of_source (x y : Δ[1] ⟶ Φ _⦋k + 2⦌) (a : Δ[2] ⟶ Φ _⦋1⦌)
    (b : Δ[2] ⟶ Φ _⦋k + 1⦌) (h : part a (𝟙 _) (δ 0) = part b (𝟙 _) (const ⦋0⦌ ⦋k + 1⦌ 0))
    (hxy : part x (δ 1) (𝟙 _) = part y (δ 1) (𝟙 _))
    (hxa : part a (δ 2) (𝟙 _) = part x (𝟙 _) (initialEdge k))
    (hxb : part b (δ 2) (𝟙 _) = part x (𝟙 _) (δ 0))
    (hya : part a (δ 1) (𝟙 _) = part y (𝟙 _) (initialEdge k))
    (hyb : part b (δ 1) (𝟙 _) = part y (𝟙 _) (δ 0)) :
    ∃ z : Δ[2] ⟶ Φ _⦋k + 2⦌, part z (δ 2) (𝟙 _) = part x (𝟙 _) (𝟙 _) ∧
      part z (δ 1) (𝟙 _) = part y (𝟙 _) (𝟙 _) ∧
      part z (𝟙 _) (initialEdge k) = part a (𝟙 _) (𝟙 _) ∧
      part z (𝟙 _) (δ 0) = part b (𝟙 _) (𝟙 _) := by
  rw [part_right, part_right] at h
  rw [part_left, part_left] at hxy
  rw [part_left, part_right] at hxa hxb hya hyb
  let w : (Λ[2, 0] : SSet.{u}) ⟶ Φ _⦋k + 2⦌ := horn₂₀.isPushout.desc x y hxy
  have hw₂ : horn₂₀.ι₀₁ ≫ w = x := horn₂₀.isPushout.inl_desc _ _ _
  have hw₁ : horn₂₀.ι₀₂ ≫ w = y := horn₂₀.isPushout.inr_desc _ _ _
  obtain ⟨z, hz, hza, hzb⟩ := hΦ.exists_family k Λ[2, 0].ι w a b h
    (horn₂₀.isPushout.hom_ext (hxa.trans (congrArg (· ≫ _) hw₂.symm))
      (hya.trans (congrArg (· ≫ _) hw₁.symm)))
    (horn₂₀.isPushout.hom_ext (hxb.trans (congrArg (· ≫ _) hw₂.symm))
      (hyb.trans (congrArg (· ≫ _) hw₁.symm)))
  exact ⟨z, part_left_eq ((congrArg (horn₂₀.ι₀₁ ≫ ·) hz).trans hw₂),
    part_left_eq ((congrArg (horn₂₀.ι₀₂ ≫ ·) hz).trans hw₁), part_right_eq hza, part_right_eq hzb⟩

end IsSegalFamily

/-- Simplices of the family that a simplex gives. -/
theorem part_symm_left (x : Φ _⦋k⦌ _⦋m⦌) (ψ : ⦋l⦌ ⟶ ⦋m⦌) :
    part (yonedaEquiv.symm x) ψ (𝟙 _) = yonedaEquiv.symm ((Φ _⦋k⦌).map ψ.op x) :=
  (part_left _ _).trans (yonedaEquiv_symm_naturality_left ψ x)

/-- Faces of the members of the family that a simplex gives. -/
theorem part_symm_right (x : Φ _⦋k⦌ _⦋m⦌) (θ : ⦋j⦌ ⟶ ⦋k⦌) :
    part (yonedaEquiv.symm x) (𝟙 _) θ = yonedaEquiv.symm ((Φ.map θ.op).app _ x) :=
  (part_right _ _).trans (yonedaEquiv_symm_comp _ _)

end Supplements

end
