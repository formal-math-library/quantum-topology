import Canon.Lemmas.InfinityCat.CompactObjects.Transport
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Homotopies over the base of a left fibration

Two homotopies over the base of a left fibration that start at one map give a homotopy between their
ends. Its components are the quotients of theirs.

## Main results

* `SatakeTheory.MainEquivalence.exists_homotopy_of_homotopies`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.MainEquivalence

/-- **Two homotopies** over the base of a left fibration that start at one map are joined by a
homotopy of their ends. -/
theorem exists_homotopy_of_homotopies {K D A : SSet.{u}} [Quasicategory D] {p : D ⟶ A}
    (hp : leftFibrations p) {F G G' : K ⟶ D} {H H' : K ⊗ Δ[1] ⟶ D}
    (H₀ : ι₀ ≫ H = F) (H₁ : ι₁ ≫ H = G) (hH : H ≫ p = fst _ _ ≫ F ≫ p)
    (H₀' : ι₀ ≫ H' = F) (H₁' : ι₁ ≫ H' = G') (hH' : H' ≫ p = fst _ _ ≫ F ≫ p) :
    ∃ (L : K ⊗ Δ[1] ⟶ D) (L₀ : ι₀ ≫ L = G) (L₁ : ι₁ ≫ L = G'), L ≫ p = fst _ _ ≫ G ≫ p ∧
      ∀ c, HomotopyCategory.homMk (MapEdge.component H H₀ H₁ c).toTruncated ≫
          HomotopyCategory.homMk (MapEdge.component L L₀ L₁ c).toTruncated =
        HomotopyCategory.homMk (MapEdge.component H' H₀' H₁' c).toTruncated := by
  have face (i : Fin 3) : (K ◁ stdSimplex.δ i) ≫ fst K Δ[2] ≫ F ≫ p = fst _ _ ≫ F ≫ p := by
    rw [whiskerLeft_fst_assoc]
  have hG : G ≫ p = F ≫ p := by
    rw [← H₁, Category.assoc, hH, ι₁_fst_assoc]
  obtain ⟨σ, hσ, -, h₂, h₁⟩ := hp.exists_triangle_lift (⊥ : K.Subcomplex).ι (fst _ _ ≫ F ≫ p) H H'
    ((⊥ : K.Subcomplex).ι ▷ _ ≫ fst _ _ ≫ F) (hH.trans (face 2).symm) (hH'.trans (face 1).symm)
    (H₀.trans H₀'.symm) (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim)
    (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim) (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim)
  let L : K ⊗ Δ[1] ⟶ D := (K ◁ stdSimplex.δ 0) ≫ σ
  have e₀ : (ι₀ : K ⟶ _) ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) = ι₁ ≫ (K ◁ stdSimplex.δ 2) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, ι₁_snd_assoc, const_comp]
      exact congrArg const (stdSimplex.obj₀Equiv.injective rfl))
  have e₁ : (ι₁ : K ⟶ _) ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) = ι₁ ≫ (K ◁ stdSimplex.δ 1) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      simp only [Category.assoc, whiskerLeft_snd, ι₁_snd_assoc, const_comp]
      exact congrArg const (stdSimplex.obj₀Equiv.injective rfl))
  have L₀ : ι₀ ≫ L = G := by
    rw [← H₁, ← h₂, reassoc_of% e₀]
  have L₁ : ι₁ ≫ L = G' := by
    rw [← H₁', ← h₁, reassoc_of% e₁]
  refine ⟨L, L₀, L₁, ?_, fun c => ?_⟩
  · rw [Category.assoc, hσ, hG, face]
  · exact (TwoCells.nonempty_compStruct_iff _ _ _).1
      (MapEdge.nonempty_compStruct_component h₂ rfl h₁ c)

end SatakeTheory.MainEquivalence
