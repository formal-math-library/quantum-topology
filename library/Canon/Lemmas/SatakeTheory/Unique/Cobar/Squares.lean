import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Commutative squares of edges

Four edges of a simplicial set form a commutative square if two triangles with a common long side
have them as their other sides.  In a quasicategory these are the squares that commute in the
homotopy category.

## Main definitions and results

* `SatakeTheory.IsSquare`
* `SatakeTheory.isSquare_iff`, `SatakeTheory.IsSquare.comp`, `SatakeTheory.isSquare_product`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat

namespace SatakeTheory

variable {Z Y : SSet.{u}}

/-- The edges `p`, `q` and `r`, `s` have a common composite. -/
def IsSquare (p q r s : Z _⦋1⦌) : Prop :=
  ∃ σ τ : Z _⦋2⦌, Z.δ 2 σ = p ∧ Z.δ 0 σ = q ∧ Z.δ 2 τ = r ∧ Z.δ 0 τ = s ∧ Z.δ 1 σ = Z.δ 1 τ

/-- Maps keep squares. -/
theorem IsSquare.map {p q r s : Z _⦋1⦌} (h : IsSquare p q r s) (F : Z ⟶ Y) :
    IsSquare (F.app _ p) (F.app _ q) (F.app _ r) (F.app _ s) := by
  obtain ⟨σ, τ, rfl, rfl, rfl, rfl, h⟩ := h
  refine ⟨F.app _ σ, F.app _ τ, ?_, ?_, ?_, ?_, ?_⟩
  any_goals exact (SSet.δ_naturality_apply F _ _).symm
  rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, h]

/-- Squares are those that commute in the homotopy category. -/
theorem isSquare_iff [Quasicategory Z] {x y z w : Z _⦋0⦌} (p : Edge x y) (q : Edge y w)
    (r : Edge x z) (s : Edge z w) :
    IsSquare p.edge q.edge r.edge s.edge ↔
      HomotopyCategory.homMk p.toTruncated ≫ HomotopyCategory.homMk q.toTruncated =
        HomotopyCategory.homMk r.toTruncated ≫ HomotopyCategory.homMk s.toTruncated := by
  constructor
  · rintro ⟨σ, τ, h₁, h₂, h₃, h₄, h₅⟩
    have hs : ∀ ρ : Z _⦋2⦌, Z.δ 1 (Z.δ 1 ρ) = Z.δ 1 (Z.δ 2 ρ) := fun ρ =>
      (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl ρ).symm
    have ht : ∀ ρ : Z _⦋2⦌, Z.δ 0 (Z.δ 1 ρ) = Z.δ 0 (Z.δ 0 ρ) := fun ρ =>
      SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl ρ
    let l : Edge x w := Edge.mk (Z.δ 1 σ) (by rw [hs, h₁, p.src_eq]) (by rw [ht, h₂, q.tgt_eq])
    exact ((TwoCells.nonempty_compStruct_iff p q l).1 ⟨Edge.CompStruct.mk σ h₁ h₂ rfl⟩).trans
      ((TwoCells.nonempty_compStruct_iff r s l).1 ⟨Edge.CompStruct.mk τ h₃ h₄ h₅.symm⟩).symm
  · intro h
    obtain ⟨l, hl⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk p.toTruncated ≫ HomotopyCategory.homMk q.toTruncated)
    obtain ⟨S⟩ := (TwoCells.nonempty_compStruct_iff p q l).2 hl.symm
    obtain ⟨T⟩ := (TwoCells.nonempty_compStruct_iff r s l).2 (h.symm.trans hl.symm)
    exact ⟨S.simplex, T.simplex, S.d₂, S.d₀, T.d₂, T.d₀, S.d₁.trans T.d₁.symm⟩

/-- **Squares compose** along triangles. -/
theorem IsSquare.comp [Quasicategory Z] {e₀ e₁ e₂ : Z _⦋1⦌} {σ τ : Z _⦋2⦌}
    (h : IsSquare e₀ (Z.δ 2 τ) (Z.δ 2 σ) e₁) (h' : IsSquare e₁ (Z.δ 0 τ) (Z.δ 0 σ) e₂) :
    IsSquare e₀ (Z.δ 1 τ) (Z.δ 1 σ) e₂ := by
  have hs : ∀ ρ : Z _⦋2⦌, Z.δ 1 (Z.δ 1 ρ) = Z.δ 1 (Z.δ 2 ρ) := fun ρ =>
    (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl ρ).symm
  have ht : ∀ ρ : Z _⦋2⦌, Z.δ 0 (Z.δ 1 ρ) = Z.δ 0 (Z.δ 0 ρ) := fun ρ =>
    SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl ρ
  have hm : ∀ ρ : Z _⦋2⦌, Z.δ 0 (Z.δ 2 ρ) = Z.δ 1 (Z.δ 0 ρ) := fun ρ =>
    SSet.δ_comp_δ_apply (i := 0) (j := 1) (Fin.zero_le _) ρ
  have ends : ∀ {p q r s : Z _⦋1⦌}, IsSquare p q r s → Z.δ 1 p = Z.δ 1 r ∧ Z.δ 0 p = Z.δ 1 q ∧
      Z.δ 0 r = Z.δ 1 s ∧ Z.δ 0 q = Z.δ 0 s := by
    rintro _ _ _ _ ⟨ρ, ρ', rfl, rfl, rfl, rfl, h⟩
    exact ⟨by rw [← hs, ← hs, h], hm ρ, hm ρ', by rw [← ht, ← ht, h]⟩
  obtain ⟨a₁, a₂, a₃, a₄⟩ := ends h
  obtain ⟨b₁, b₂, b₃, b₄⟩ := ends h'
  let E₀ : Edge (Z.δ 1 e₀) (Z.δ 0 e₀) := Edge.mk' e₀
  let E₁ : Edge (Z.δ 1 e₁) (Z.δ 0 e₁) := Edge.mk' e₁
  let E₂ : Edge (Z.δ 1 e₂) (Z.δ 0 e₂) := Edge.mk' e₂
  let g₁ : Edge (Z.δ 0 e₀) (Z.δ 0 e₁) := Edge.mk (Z.δ 2 τ) a₂.symm a₄
  let g₂ : Edge (Z.δ 0 e₁) (Z.δ 0 e₂) := Edge.mk (Z.δ 0 τ) b₂.symm b₄
  let g : Edge (Z.δ 0 e₀) (Z.δ 0 e₂) := Edge.mk (Z.δ 1 τ) ((hs τ).trans a₂.symm) ((ht τ).trans b₄)
  let f₁ : Edge (Z.δ 1 e₀) (Z.δ 1 e₁) := Edge.mk (Z.δ 2 σ) a₁.symm a₃
  let f₂ : Edge (Z.δ 1 e₁) (Z.δ 1 e₂) := Edge.mk (Z.δ 0 σ) b₁.symm b₃
  let f : Edge (Z.δ 1 e₀) (Z.δ 1 e₂) := Edge.mk (Z.δ 1 σ) ((hs σ).trans a₁.symm) ((ht σ).trans b₃)
  have hg := (TwoCells.nonempty_compStruct_iff g₁ g₂ g).1 ⟨Edge.CompStruct.mk τ rfl rfl rfl⟩
  have hf := (TwoCells.nonempty_compStruct_iff f₁ f₂ f).1 ⟨Edge.CompStruct.mk σ rfl rfl rfl⟩
  have k := (isSquare_iff E₀ g₁ f₁ E₁).1 h
  have k' := (isSquare_iff E₁ g₂ f₂ E₂).1 h'
  refine (isSquare_iff E₀ g f E₂).2 ?_
  rw [← hg, ← hf, reassoc_of% k, k', Category.assoc]

/-- The pair of two edges is composed of its two sides. -/
theorem exists_triangle_product (p : Z _⦋1⦌) (q : Y _⦋1⦌) :
    ∃ σ : (Z ⊗ Y : SSet.{u}) _⦋2⦌, (Z ⊗ Y : SSet.{u}).δ 2 σ = (Z.σ 0 (Z.δ 1 p), q) ∧
      (Z ⊗ Y : SSet.{u}).δ 0 σ = (p, Y.σ 0 (Y.δ 0 q)) ∧ (Z ⊗ Y : SSet.{u}).δ 1 σ = (p, q) :=
  ⟨(Z.σ 0 p, Y.σ 1 q),
    Prod.ext (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) p)
      (SSet.δ_comp_σ_succ_apply (i := 1) q),
    Prod.ext (SSet.δ_comp_σ_self_apply (i := 0) p)
      (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl q),
    Prod.ext (SSet.δ_comp_σ_succ_apply (i := 0) p) (SSet.δ_comp_σ_self_apply (i := 1) q)⟩

/-- A pair of edges gives a square in the product. -/
theorem isSquare_product (p : Z _⦋1⦌) (q : Y _⦋1⦌) :
    IsSquare (Z := Z ⊗ Y) (Z.σ 0 (Z.δ 1 p), q) (p, Y.σ 0 (Y.δ 0 q)) (p, Y.σ 0 (Y.δ 1 q))
      (Z.σ 0 (Z.δ 0 p), q) := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := exists_triangle_product p q
  obtain ⟨τ, k₂, k₀, k₁⟩ := exists_triangle_product q p
  let b := (β_ Y Z).hom
  refine ⟨σ, b.app _ τ, h₂, h₀, ?_, ?_, ?_⟩ <;> rw [← SSet.δ_naturality_apply]
  · rw [k₂]; rfl
  · rw [k₀]; rfl
  · rw [k₁, h₁]; rfl

end SatakeTheory
