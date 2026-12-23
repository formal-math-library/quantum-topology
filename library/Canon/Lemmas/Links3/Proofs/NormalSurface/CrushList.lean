import Canon.Lemmas.Links3.Proofs.NormalSurface.Crushing
import Canon.Lemmas.NormalSurfaces.Decide.CrushList

/-!
# Crushing computed on lists

From the list of a triangulation and the list of the coordinates of a surface
`NormalSurfaces.crushList` computes the list of the triangulation that arises by crushing in the
official sense, its tetrahedra numbered in their old order.
-/

open NormalSurface TetrahedralGluing NormalSurfaces

namespace Published3.Links.Crushing

private theorem reindex_injective {σ σ' : Type*} (e : σ ≃ σ') :
    Function.Injective fun A : TetrahedralGluing σ => A.reindex e := fun A B h => by
  obtain ⟨h₁, h₂⟩ : A.partner = B.partner ∧ A.vertexMap = B.vertexMap := by
    simpa [reindex] using congrArg (fun G => G.reindex e.symm) h
  cases A; cases B; cases h₁; cases h₂; rfl

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) (x : Fin n × Fin 10 → ℕ)

/-- **Crushing on lists.** A triangulation by the tetrahedra without squares arises by crushing
exactly when its list is the computed one. -/
theorem isCrushing_iff_crushList_eq (g' : TetrahedralGluing (uncrushed (squareTypes x))) :
    IsCrushing g (squareTypes x) g' ↔
      crushList g.numberList (coordinateList x) = (g'.reindex (survivorEquiv x)).numberList := by
  rw [isCrushing_iff_eq_crush, crushList_eq]
  exact ⟨fun h => h ▸ rfl, fun h => (reindex_injective _ (numberList_injective h)).symm⟩

end Published3.Links.Crushing
