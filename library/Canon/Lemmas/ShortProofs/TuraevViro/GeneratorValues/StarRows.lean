/-
Values read in a row across a common star.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlatValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimOrder

/-!
# Rows across a star

Two trees are each related by a slide to a tree of one band, the star, whose value is that of one
functional.  The values of the band along the two trees of the star agree in the row of the discs,
so the rows of the two outer trees agree up to the weights of the slid sides.

## Main results

* `rimSign_congr`: signs of one rim cut in two ways.
* `rows_across_star`: **the rows of the outer trees.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

/-- The signs along arcs depend on their sides alone. -/
theorem rimSign_congr {R : Type t} (pair : R → R) {arcs arcs' : List (List R)}
    (h : ∀ b, b ∈ arcs.flatten ↔ b ∈ arcs'.flatten) :
    rimSign pair arcs = rimSign pair arcs' := by
  classical
  funext b
  simp only [rimSign]
  exact decide_eq_decide.2 (by simp only [List.mem_map, h])

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {Rm κ : Type t} [Finite Rm] [Fintype κ]

open Classical in
/-- **The rows of the outer trees.**  `g₁`, `g₂` are the rows of the outer trees, `f₁`, `f₂` the
values of the band of the star along its two trees. -/
theorem rows_across_star
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {sgn : Rm → Bool} {c a₁ a₂ : List Rm}
    (ha : ∀ a ∈ a₁ ++ a₂, pair (S.next a) ≠ S.next a) (ha₂ : a₂ ≠ [])
    {T₁ T₂ : TreeShape} {σ₁ τ₁ σ₂ τ₂ : Rm → Rm} {d₁ d₂ : Rm → κ}
    (hS₁ : IsTreePathShape { S with sign := sgn } pair (c ++ a₁) b₀ T₁ σ₁ τ₁ d₁)
    (hS₂ : IsTreePathShape { S with sign := sgn } pair (c ++ a₂) b₀ T₂ σ₂ τ₂ d₂)
    {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
    {L₁ L₂ : List (Center C)} {g₁ : 𝟙_ C ⟶ (listObj id L₁).1}
    {g₂ : 𝟙_ C ⟶ (listObj id L₂).1} {m₁ m₁' m₂ m₂' : ℕ} :
    let z₁ := fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d₁ b))
    let z₂ := fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d₂ b))
    ∀ (f₁ : 𝟙_ C ⟶ (T₁.block σ₁ z₁ b₀).1) (f₂ : 𝟙_ C ⟶ (T₂.block σ₂ z₂ b₀).1)
      (e₁ : L₁ = (T₁.leaves σ₁ b₀).map z₁) (e₂ : L₂ = (T₂.leaves σ₂ b₀).map z₂),
    IsBandTreeValue k r w S pair b₀ sgn (c ++ a₁) T₁ Φ (T₁.block σ₁ z₁ b₀) f₁ →
    IsBandTreeValue k r w S pair b₀ sgn (c ++ a₂) T₂ Φ (T₂.block σ₂ z₂ b₀) f₂ →
    w ^ m₁ • (f₁ ≫ (TreeShape.flatIso σ₁ z₁ T₁ b₀).hom.f) =
      w ^ m₁' • (g₁ ≫ (eqToHom (congrArg (listObj id) e₁)).f) →
    w ^ m₂ • (f₂ ≫ (TreeShape.flatIso σ₂ z₂ T₂ b₀).hom.f) =
      w ^ m₂' • (g₂ ≫ (eqToHom (congrArg (listObj id) e₂)).f) →
    ∃ e : L₁ = L₂, w ^ (m₂ + m₁') • (g₁ ≫ (eqToHom (congrArg (listObj id) e)).f) =
      w ^ (m₁ + m₂') • g₂ := by
  intro z₁ z₂ f₁ f₂ e₁ e₂ hv₁ hv₂ h₁ h₂
  obtain ⟨e, he⟩ := IsBandTreeValue.flat_eq hdim hr hw ha ha₂ rfl rfl hS₁ hS₂ f₁ f₂ hv₁ hv₂
  subst e₁ e₂
  simp only [eqToHom_refl] at h₁ h₂
  rw [show (𝟙 (listObj id (List.map z₁ (T₁.leaves σ₁ b₀))) : _ ⟶ _).f = 𝟙 _ from rfl,
    Category.comp_id] at h₁
  rw [show (𝟙 (listObj id (List.map z₂ (T₂.leaves σ₂ b₀))) : _ ⟶ _).f = 𝟙 _ from rfl,
    Category.comp_id] at h₂
  refine ⟨e, ?_⟩
  rw [pow_add, mul_smul, ← Linear.smul_comp, ← h₁, Linear.smul_comp, Category.assoc,
    show (TreeShape.flatIso σ₁ z₁ T₁ b₀).hom.f ≫ (eqToHom (congrArg (listObj id) e)).f =
      ((TreeShape.flatIso σ₁ z₁ T₁ b₀).hom ≫ eqToHom (congrArg (listObj id) e)).f from rfl,
    he, smul_comm, h₂, ← mul_smul, ← pow_add]

end ShortProofs.TuraevViroExtended

end
