import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TransportFamilies

/-!
# Natural transformations with a changed end

A natural transformation between functors to an inner fibration may be composed with one over an
identity of the base without changing what it lies over.

## Main results

* `SatakeTheory.exists_changedEnd`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace SatakeTheory

variable {X S L : SSet.{u}} {q : X ⟶ S}

/-- **The end of a natural transformation changed** by one over an identity. -/
theorem exists_changedEnd [InnerFibration q] {f g j : L ⟶ X} {a b : L ⊗ Δ[1] ⟶ X}
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = j) {c : Δ[1] ⟶ S}
    (ha : a ≫ q = snd _ _ ≫ c)
    (hb : b ≫ q = SSet.const (c.app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) :
    ∃ (e : L ⊗ Δ[1] ⟶ X) (e₀ : ι₀ ≫ e = f) (e₁ : ι₁ ≫ e = j), e ≫ q = snd _ _ ≫ c ∧
      ∀ l, Nonempty (Edge.CompStruct (MapEdge.component a a₀ a₁ l) (MapEdge.component b b₀ b₁ l)
        (MapEdge.component e e₀ e₁ l)) := by
  have h₂ : (stdSimplex.δ 2 : (Δ[1] : SSet.{u}) ⟶ _) ≫ stdSimplex.σ 1 = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_succ (X := stdSimplex.{u}) (i := 1)
  have h₁ : (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ _) ≫ stdSimplex.σ 1 = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_self (X := stdSimplex.{u}) (i := 1)
  have h₀ : (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ _) ≫ stdSimplex.σ 1 =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    ext d x
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    change (1 : Fin 2).predAbove ((0 : Fin 3).succAbove (stdSimplex.asOrderHom x l)) = 1
    generalize stdSimplex.asOrderHom x l = i
    revert i
    decide
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_prism_over (q := q) a b (a₁.trans b₀.symm)
    (snd L Δ[2] ≫ stdSimplex.σ 1 ≫ c) (by
      rw [ha, whiskerLeft_snd_assoc, reassoc_of% h₂]) (by
      rw [hb, whiskerLeft_snd_assoc, reassoc_of% h₀, SSet.const_comp, SSet.comp_const])
  obtain ⟨hs, -, ht⟩ := prism_side_corners σ
  have e₀ : ι₀ ≫ L ◁ stdSimplex.δ 1 ≫ σ = f := by rw [hs, hσ₂, a₀]
  have e₁ : ι₁ ≫ L ◁ stdSimplex.δ 1 ≫ σ = j := by rw [ht, hσ₀, b₁]
  refine ⟨L ◁ stdSimplex.δ 1 ≫ σ, e₀, e₁, ?_, fun l =>
    MapEdge.nonempty_compStruct_component hσ₂ hσ₀ rfl l⟩
  rw [Category.assoc, hσ, whiskerLeft_snd_assoc, reassoc_of% h₁]

end SatakeTheory

end
