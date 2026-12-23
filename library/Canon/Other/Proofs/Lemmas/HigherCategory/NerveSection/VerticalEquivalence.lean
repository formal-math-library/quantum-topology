import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Localisation
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalArrows

/-!
# Equivalence of sections detected on the source of vertical arrows

Two sections sending vertical arrows to equivalences are equivalent as soon as their restrictions
to the source of these arrows are.

## Main results

* `Canon.NerveSection.IsVerticalData.isEquivalentTo_of_pullback`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I D D₀ : Type} [SmallCategory I] [SmallCategory D] [SmallCategory D₀] {G : D ⥤ I}
  {F : I ⥤ SSet.{u}} {j : D₀ ⥤ D} {W : MorphismProperty D}

/-- Two sections sending the vertical arrows to equivalences are equivalent if their restrictions
to the source of these arrows are. -/
theorem IsVerticalData.isEquivalentTo_of_pullback (hV : IsVerticalData j W)
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) [j.Full] [j.Faithful]
    (hj : Function.Injective j.obj) {s t : NerveSection (nerveMap G) F}
    (hs : InvertsArrows W (𝟙 (nerve D)) s) (ht : InvertsArrows W (𝟙 (nerve D)) t)
    (h : (s.pullback (nerveMap j)).IsEquivalentTo fun {_} x ↦ (t.pullback (nerveMap j)).app x) :
    s.IsEquivalentTo fun {_} x ↦ t.app x := by
  obtain ⟨H, H₀, H₁, hH⟩ := h
  let v : Bool → NerveSection (nerveMap G) F := fun k ↦ cond k t s
  have hv : ∀ k, InvertsArrows W (𝟙 (nerve D)) (v k) := Bool.rec hs ht
  let sA : NerveSection (fst (nerve D) ((Functor.const SimplexCategoryᵒᵖ).obj Bool)
      ≫ nerveMap G) F :=
    { app := fun {m} x ↦ (v x.2).app x.1
      compat := fun {m m'} g x ↦ (v x.2).compat g x.1 }
  let sB : NerveSection ((nerveMap j ▷ (Δ[1] : SSet.{0})) ≫
      fst (nerve D) (Δ[1] : SSet.{0}) ≫ nerveMap G) F :=
    { app := fun {m} x ↦ H.app x
      compat := fun {m m'} g x ↦ H.compat g x }
  have hends : ∀ (k : Bool) {m} (x : (nerve D₀).obj m),
      H.app (m := m) (x, SSet.stdSimplex.const 1 (cond k 1 0) m) =
        (v k).app ((nerveMap j).app m x) := by
    intro k m x
    cases k
    · exact H₀ x
    · exact H₁ x
  have hvert : ∀ b : (Δ[1] : SSet.{0}) _⦋0⦌, ∃ k : Bool,
      b = SSet.stdSimplex.const 1 (cond k 1 0) _ := by
    intro b
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, b = SSet.stdSimplex.const 1 i _ :=
      ⟨SSet.stdSimplex.obj₀Equiv b, (SSet.stdSimplex.obj₀Equiv.symm_apply_apply b).symm⟩
    fin_cases i
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  obtain ⟨U, hUA, hUB, -⟩ := exists_leftExtension hF j hj intervalEnds sA sB
    (fun {m} x ↦ (heq_of_eq (hends x.2 x.1)).symm)
    (fun a ↦ hV.isLeftExtended hF (hv a))
    (fun b ↦ by
      obtain ⟨k, rfl⟩ := hvert b
      refine ⟨v k, hV.isLeftExtended hF (hv k), fun {m} x ↦ ?_⟩
      exact (heq_of_eq (hends k x)).symm.trans (app_congr_heq H (Prod.ext rfl
        (NatTrans.naturality_apply intervalEnds (m.unop.const ⦋0⦌ 0).op k))))
  have hU : ∀ k : Bool, U.atParam (SSet.stdSimplex.const 1 (cond k 1 0) _) = v k := fun k ↦
    NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq
      ((app_congr_heq U (Prod.ext rfl
        (NatTrans.naturality_apply intervalEnds (m.unop.const ⦋0⦌ 0).op k).symm)).trans
          (hUA (m := m) (x, k))))
  have hU₀ : ∀ b, InvertsArrows W (𝟙 (nerve D)) (U.atParam b) := fun b ↦ by
    obtain ⟨k, rfl⟩ := hvert b
    rw [hU k]
    exact hv k
  have hfam := hV.isFamily hF hU₀ ⟨fun b e he ↦ hU₀ b ((nerveMap j).app _ e) he, ?_⟩
  · refine ⟨U, fun {m} x ↦ eq_of_heq (hUA (m := m) (x, false)),
      fun {m} x ↦ eq_of_heq (hUA (m := m) (x, true)), fun x ↦ hfam.2 (_, _) ⟨x, rfl⟩⟩
  rintro ⟨e, b⟩ ⟨a, rfl⟩
  refine (congrArg (fun z ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' z))
    (eq_of_heq (hUB (m := op ⦋1⦌) (_, b)))).mpr ?_
  rcases interval_edge_cases b with rfl | ⟨i, rfl⟩
  · exact hH a
  · exact isEquivalenceEdge_app_degenerate H (a, SSet.stdSimplex.const 1 i _)

end Canon.NerveSection
