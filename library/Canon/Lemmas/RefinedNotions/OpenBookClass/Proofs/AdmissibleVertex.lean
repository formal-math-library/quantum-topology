/-
Lemmas only: vertices over given admissible circles.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ComplexDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.StageVertex

/-!
# Vertices over given circles

An admissible diagram at the basepoint of a manifold carries a vertex of the hat flavour for each
structure, which has the same handlebodies and the same circles in the manifold.

## Main results

* `RefinedNotions.OpenBookClass.exists_vertex_of_isComplexHeegaardDiagram`: the vertex.
-/

open Set Function FloerAnalysis FloerAnalysis.MOV HeegaardFloer
open Manifold3 (IsAdmissibleDiagram)
open scoped Manifold

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- **Vertices over given admissible circles.** -/
theorem exists_vertex_of_isComplexHeegaardDiagram {Y : BasedThreeManifold} {g : ℕ} (hg : 0 < g)
    {H₁ H₂ : Set Y.carrier} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {ι : S → Y.carrier} {a b : Fin (g + 1 - 1) → Circle → S} {w : S}
    (h : IsComplexHeegaardDiagram Y.orientation g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι w) ι) (hadm : IsAdmissibleDiagram univ a b {w}) (hw : ι w = Y.basepoint)
    (s : Y.SpinClass) :
    ∃ n : FloerVertex Y .hat s, n.diagram.lowerBody = H₁ ∧ n.diagram.upperBody = H₂ ∧
      (range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i)) =
        (range fun i => range (ι ∘ a i)) ∧
      (range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) =
        range fun i => range (ι ∘ b i) := by
  have hs := h.complexStructure
  have : Nonempty S := ⟨w⟩
  let A : Stage Y.toClosed := Stage.ofDiagram (ι := ι)
    (D := PointedDiagram.ofComplex (a := a) (b := b) (w' := fun _ => w) h (by omega)
      (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl) rfl h
  have hcl : closure A.side = H₁ :=
    (closure_interior_fst (M := Y.toClosed) hs.isHeegaardSplitting).1
  have hco : A.sideᶜ = H₂ := by
    show (interior H₁)ᶜ = _
    rw [interior_fst_eq hs.isHeegaardSplitting, compl_compl]
  have hA : A.IsAdmissibleFor Y.orientation .hat s := by
    refine ⟨BP.isSide_interior_fst (M := Y.toClosed) hs.isHeegaardSplitting hs.contMDiff
      hs.isEmbedding hs.injective_mfderiv hs.range_eq,
      fun h => absurd h (by simp [Flavour.hat]), fun _ _ => ?_⟩
    have key := (Manifold3.isAdmissibleDiagram_image_iff hs.isEmbedding).2 hadm
    rw [image_univ, hs.range_eq, image_singleton] at key
    rw [hcl, hco]
    exact SpinAdmissible.isWeaklyAdmissible_of_isAdmissibleDiagram key s
  refine (FurtherProofs.ContactClass.exists_vertex_over hA ?_).imp fun n hn =>
    ⟨hn.lowerBody_eq.trans hcl, hn.upperBody_eq.trans hco, hn.lower_eq, hn.upper_eq⟩
  show ι '' range (fun _ : Fin 1 => w) = _
  rw [range_const, image_singleton, hw]

end RefinedNotions.OpenBookClass

end
