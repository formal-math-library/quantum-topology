import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDegree
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CoordinateCover

/-!
# Charts of a curve on which two torus bundles are trivial

Two torus bundles on a curve have sections on the two charts of a coordinate, whose second chart may
be chosen inside any nonempty open subset.

## Main results

* `SatakeTheory.exists_twoChartCover_sections`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SplitTorus ClassicalLanglands CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- A torus bundle has a section on an open subset through given closed points. -/
private theorem exists_section (F : SchemeTorsor (scheme k Λ) X)
    (S : Finset (closedPoints X.left)) :
    ∃ (N : X.left.Opens) (_ : Nonempty N) (σ : openOver N ⟶ F.tot), σ ≫ F.proj = openι N ∧
      ∀ x ∈ S, x.1 ∈ N := by
  have := CurveBridge.isIntegral X.hom
  let _ : RightActObj (scheme k Λ) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  obtain ⟨N, hN, s, hs, hne, hS⟩ := exists_isAffineOpen_section (C := X) (M := Λ) (π := F.proj)
    F.isPullback S
  exact ⟨N, hne, openToChart hN ≫ s, by rw [Category.assoc, hs, openToChart_chartι], hS⟩

/-- **Common charts of two torus bundles.** Two torus bundles on a curve have sections on the two
charts of a coordinate, whose second chart lies in a given nonempty open subset. -/
theorem exists_twoChartCover_sections (F F' : SchemeTorsor (scheme k Λ) X) (U : X.left.Opens)
    [Nonempty U] : ∃ D : TwoChartCover X.hom, D.U₁ ≤ U ∧
      (∃ σ : openOver D.U₀ ⟶ F.tot, σ ≫ F.proj = openι D.U₀) ∧
      (∃ σ : openOver D.U₁ ⟶ F.tot, σ ≫ F.proj = openι D.U₁) ∧
      (∃ σ : openOver D.U₀ ⟶ F'.tot, σ ≫ F'.proj = openι D.U₀) ∧
      ∃ σ : openOver D.U₁ ⟶ F'.tot, σ ≫ F'.proj = openι D.U₁ := by
  have := CurveBridge.isIntegral X.hom
  have hres {F : SchemeTorsor (scheme k Λ) X} {N V : X.left.Opens} (h : V ≤ N)
      {σ : openOver N ⟶ F.tot} (hσ : σ ≫ F.proj = openι N) :
      ∃ τ : openOver V ⟶ F.tot, τ ≫ F.proj = openι V :=
    ⟨openRes h ≫ σ, by rw [Category.assoc, hσ, openRes_openι]⟩
  obtain ⟨A, _, ρ, hρ, -⟩ := exists_section F ∅
  obtain ⟨A', _, ρ', hρ', -⟩ := exists_section F' ∅
  let V : X.left.Opens := U ⊓ (A ⊓ A')
  have hV : genericPoint X.left ∈ V :=
    ⟨genericPoint_mem U, genericPoint_mem A, genericPoint_mem A'⟩
  have hfin : {x : closedPoints X.left | x.1 ∉ V}.Finite :=
    ((finite_compl_of_nonempty X.hom V ⟨_, hV⟩).preimage Subtype.val_injective.injOn).subset
      fun x hx ↦ ⟨trivial, hx⟩
  obtain ⟨N, _, σ, hσ, hN⟩ := exists_section F hfin.toFinset
  obtain ⟨N', _, σ', hσ', hN'⟩ := exists_section F' hfin.toFinset
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  have : Nonempty ↑(N ⊓ N') := ⟨⟨_, genericPoint_mem N, genericPoint_mem N'⟩⟩
  obtain ⟨D, h₀, h₁⟩ := Picard.exists_twoChartCover_le X.hom (U := N ⊓ N') (V := V) <| by
    refine top_le_iff.1 fun x _ ↦ or_iff_not_imp_right.2 fun hx ↦ ?_
    have hcl : IsClosed {x} :=
      (eq_genericPoint_or_isClosed X.hom x).resolve_left fun h ↦ hx (h ▸ hV)
    exact ⟨hN ⟨x, hcl⟩ (hfin.mem_toFinset.2 hx), hN' ⟨x, hcl⟩ (hfin.mem_toFinset.2 hx)⟩
  exact ⟨D, h₁.trans inf_le_left, hres (h₀.trans inf_le_left) hσ,
    hres (h₁.trans (inf_le_right.trans inf_le_left)) hρ, hres (h₀.trans inf_le_right) hσ',
    hres (h₁.trans (inf_le_right.trans inf_le_right)) hρ'⟩

end SatakeTheory

end
