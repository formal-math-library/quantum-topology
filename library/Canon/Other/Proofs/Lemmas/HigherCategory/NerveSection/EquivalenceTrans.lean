import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyKan
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Equivalence of sections is symmetric and transitive

For a diagram of quasicategories equivalent sections are the ends of an edge in the Kan complex of
families, so horn fillers there reverse and compose equivalences.

## Main results

* `Canon.NerveSection.IsEquivalentTo.symm`
* `Canon.NerveSection.IsEquivalentTo.trans`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- A section as a vertex of the space of families. -/
def toVertex (s : NerveSection p F) : (familySpace p F fun _ ↦ True).obj (op ⦋0⦌) :=
  ⟨s.pullback (fst X _), fun _ ↦ trivial, fun ⟨x, b⟩ ⟨a, ha⟩ ↦ by
    obtain rfl : x = _ := ha
    exact isEquivalenceEdge_app_degenerate s a⟩

/-- Two sections are equivalent exactly when an edge of families joins them. -/
theorem isEquivalentTo_iff_exists_edge {s t : NerveSection p F} :
    s.IsEquivalentTo t.app ↔ ∃ e : (familySpace p F fun _ ↦ True).obj (op ⦋1⦌),
      (familySpace p F fun _ ↦ True).δ 1 e = toVertex s ∧
        (familySpace p F fun _ ↦ True).δ 0 e = toVertex t := by
  have hδ : ∀ (i : Fin 2) (m : SimplexCategoryᵒᵖ)
      (b : (SSet.stdSimplex.{0}.obj ⦋0⦌).obj m),
      (SSet.stdSimplex.map (SimplexCategory.δ i)).app m b =
        SSet.stdSimplex.const 1 (![1, 0] i) m := fun i m b ↦
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun k ↦ by
        have hb : (SSet.stdSimplex.objEquiv b).toOrderHom k = (0 : Fin 1) :=
          Subsingleton.elim (α := Fin 1) _ _
        show (SimplexCategory.δ i).toOrderHom ((SSet.stdSimplex.objEquiv b).toOrderHom k) = _
        rw [hb]
        fin_cases i <;> rfl)))
  refine ⟨fun ⟨H, h₀, h₁, hH⟩ ↦ ?_, fun ⟨⟨H, hH⟩, h₁, h₀⟩ ↦ ?_⟩
  · refine ⟨⟨H, fun _ ↦ trivial, fun ⟨x, b⟩ ⟨a, ha⟩ ↦ ?_⟩, ?_, ?_⟩
    · obtain rfl : x = _ := ha
      rcases interval_edge_cases b with rfl | ⟨i, rfl⟩
      · exact hH a
      · exact isEquivalenceEdge_app_degenerate H ((a, SSet.stdSimplex.const 1 i _) :
          (X ⊗ SSet.stdSimplex.{0}.obj ⦋1⦌) _⦋0⦌)
    all_goals refine Subtype.ext (NerveSection.ext (funext fun m ↦ funext fun x ↦ ?_))
    · exact eq_of_heq ((app_congr_heq H
        (x := (X ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)).app m x)
        (y := ((x.1, SSet.stdSimplex.const 1 0 m) :
        (X ⊗ SSet.stdSimplex.{0}.obj ⦋1⦌).obj m)) (Prod.ext rfl (hδ 1 m x.2))).trans
          (heq_of_eq (h₀ x.1)))
    · exact eq_of_heq ((app_congr_heq H
        (x := (X ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)).app m x)
        (y := ((x.1, SSet.stdSimplex.const 1 1 m) :
        (X ⊗ SSet.stdSimplex.{0}.obj ⦋1⦌).obj m)) (Prod.ext rfl (hδ 0 m x.2))).trans
          (heq_of_eq (h₁ x.1)))
  · have pt : ∀ m, (SSet.stdSimplex.{0}.obj ⦋0⦌).obj m := fun m ↦ SSet.stdSimplex.const 0 0 m
    refine ⟨H, fun {m} x ↦ ?_, fun {m} x ↦ ?_, fun a ↦ hH.2 _ ⟨a, rfl⟩⟩
    · exact eq_of_heq ((app_congr_heq H
        (x := ((x, SSet.stdSimplex.const 1 0 m) : (X ⊗ SSet.stdSimplex.{0}.obj ⦋1⦌).obj m))
        (y := (X ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)).app m
        ((x, pt m) : (X ⊗ _).obj m)) (Prod.ext rfl (hδ 1 m (pt m)).symm)).trans
        (heq_of_eq (congrArg (fun v : (familySpace p F fun _ ↦ True).obj (op ⦋0⦌) ↦
          v.1.app ((x, pt m) : (X ⊗ _).obj m)) h₁)))
    · exact eq_of_heq ((app_congr_heq H
        (x := ((x, SSet.stdSimplex.const 1 1 m) : (X ⊗ SSet.stdSimplex.{0}.obj ⦋1⦌).obj m))
        (y := (X ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)).app m
        ((x, pt m) : (X ⊗ _).obj m)) (Prod.ext rfl (hδ 0 m (pt m)).symm)).trans
        (heq_of_eq (congrArg (fun v : (familySpace p F fun _ ↦ True).obj (op ⦋0⦌) ↦
          v.1.app ((x, pt m) : (X ⊗ _).obj m)) h₀)))

/-- In a Kan complex edges to two vertices from a third give one between them. -/
theorem exists_edge_of_kanComplex {S : SSet.{u}} [SSet.KanComplex S] {a b : S _⦋1⦌}
    (h : S.δ 1 a = S.δ 1 b) : ∃ c, S.δ 1 c = S.δ 0 a ∧ S.δ 0 c = S.δ 0 b := by
  let f : ∀ (j : Fin 3), j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ S) := fun j _ ↦
    if j = 1 then SSet.yonedaEquiv.symm b else SSet.yonedaEquiv.symm a
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp [f] at hj hk hjk ⊢
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm h.symm
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  have hs : ∀ j hj, S.δ j (SSet.yonedaEquiv φ) = SSet.yonedaEquiv (f j hj) := fun j hj ↦ by
    rw [← hφ j hj, SSet.stdSimplex.yonedaEquiv_δ_comp]
  have h₁ : S.δ 1 (SSet.yonedaEquiv φ) = b := by simpa [f] using hs 1 (by decide)
  have h₂ : S.δ 2 (SSet.yonedaEquiv φ) = a := by simpa [f] using hs 2 (by decide)
  refine ⟨S.δ 0 (SSet.yonedaEquiv φ), ?_, ?_⟩
  · rw [← h₂]
    exact S.δ_comp_δ_apply (i := 0) (j := 1) (by decide) _ |>.symm
  · rw [← h₁]
    exact S.δ_comp_δ_apply (i := 0) (j := 0) le_rfl _ |>.symm

namespace IsEquivalentTo

variable {s t : NerveSection p F}

/-- The values of a section equivalent to a given one form a section. -/
theorem exists_eq {r : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (F.obj (chain p x).right).obj m}
    (h : s.IsEquivalentTo r) : ∃ r' : NerveSection p F, ∀ {m} (x : X.obj m), r'.app x = r x :=
  h.elim fun H hH ↦ ⟨H.atParam (SSet.stdSimplex.obj₀Equiv.symm 1), fun x ↦ hH.2.1 x⟩

/-- Equivalence of sections is symmetric for a diagram of quasicategories. -/
theorem symm (hF : ∀ i, SSet.Quasicategory (F.obj i)) (h : s.IsEquivalentTo t.app) :
    t.IsEquivalentTo s.app := by
  have := kanComplex_familySpace (p := p) hF (P := fun _ ↦ True) fun _ _ _ _ _ ↦ trivial
  let S := familySpace p F fun _ ↦ True
  obtain ⟨e, he₁, he₀⟩ := isEquivalentTo_iff_exists_edge.1 h
  have hσ₁ : S.δ 1 e = S.δ 1 (S.σ 0 (S.δ 1 e)) := (S.δ_comp_σ_succ_apply (i := 0) _).symm
  obtain ⟨c, hc₁, hc₀⟩ := exists_edge_of_kanComplex hσ₁
  exact isEquivalentTo_iff_exists_edge.2 ⟨c, hc₁.trans he₀,
    hc₀.trans ((S.δ_comp_σ_self_apply (i := 0) _).trans he₁)⟩

/-- Equivalence of sections is transitive for a diagram of quasicategories. -/
theorem trans (hF : ∀ i, SSet.Quasicategory (F.obj i)) (h : s.IsEquivalentTo t.app)
    {r : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (F.obj (chain p x).right).obj m}
    (h' : t.IsEquivalentTo r) : s.IsEquivalentTo r := by
  have := kanComplex_familySpace (p := p) hF (P := fun _ ↦ True) fun _ _ _ _ _ ↦ trivial
  obtain ⟨r', hr⟩ := h'.exists_eq
  obtain rfl : @r = fun {m} x ↦ r'.app x := funext fun m ↦ funext fun x ↦ (hr x).symm
  obtain ⟨e, he₁, he₀⟩ := isEquivalentTo_iff_exists_edge.1 (h.symm hF)
  obtain ⟨e', he'₁, he'₀⟩ := isEquivalentTo_iff_exists_edge.1 h'
  obtain ⟨c, hc₁, hc₀⟩ := exists_edge_of_kanComplex (he₁.trans he'₁.symm)
  exact isEquivalentTo_iff_exists_edge.2 ⟨c, hc₁.trans he₀, hc₀.trans he'₀⟩

end IsEquivalentTo

end Canon.NerveSection
