/-
The squares of a child that have a new face.
-/
import Canon.Lemmas.Manifold3.Pattern.CutRegionSurface

/-!
# Squares with a new face

An induced square of a child with a new face either has two opposite kept faces that the rim
crosses between and a new face beside both, or is that of a chosen edge of the fine pattern.

## Main results

* `Manifold3.Pattern.CutRegion.IsCellular.square_new_cases`: the two kinds.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} {S : CutRegion σ L}

/-- Two kept faces at opposite corners of a square with a new face are opposite across a
crossing: they are not adjacent and a middle is new. -/
def IsCrossingPair (S : CutRegion σ L) (a b c d : σ.Kept ⊕ S.New) : Prop :=
  ∃ k k' : σ.Kept, a = .inl k ∧ c = .inl k' ∧ k ≠ k' ∧ ¬ D.Adj k.1.2 k'.1.2 ∧
    ∃ n : S.New, (b = .inr n ∨ d = .inr n) ∧ S.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
      S.newFaces.childAdj.Adj (.inl k') (.inr n)

/-- **A square with a new face** is about a crossing or is that of a chosen edge. -/
theorem IsCellular.square_new_cases (hS : S.IsCellular) {a b c d : σ.Kept ⊕ S.New}
    (h : IsSquare S.newFaces.childAdj a b c d)
    (hr : a.isRight ∨ b.isRight ∨ c.isRight ∨ d.isRight) :
    S.IsCrossingPair a b c d ∨ S.IsCrossingPair b c d a ∨
      ∃ p q r r', s(p, q) ∈ S.ideal ∧
        ((S.base a = .inr p ∧ S.base c = .inr q ∧ S.base b = .inr r ∧ S.base d = .inr r') ∨
          (S.base b = .inr p ∧ S.base d = .inr q ∧ S.base a = .inr r ∧ S.base c = .inr r')) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := id h
  have key : ∀ {a b c d : σ.Kept ⊕ S.New} {s t : F ⊕ L}, S.newFaces.childAdj.Adj a b →
      S.newFaces.childAdj.Adj b c → S.newFaces.childAdj.Adj c d → S.newFaces.childAdj.Adj d a →
      a ≠ c → S.relaxGraph.Adj s t → ¬ S.labelGraph.Adj s t →
      S.base a = .inl s → S.base c = .inl t →
      (a.isRight ∨ b.isRight ∨ c.isRight ∨ d.isRight) → S.IsCrossingPair a b c d := by
    intro a b c d s t h₁ h₂ h₃ h₄ hac hadj hn ha hc hr
    obtain ⟨u, v, rfl, rfl, huv⟩ := hS.inl_of_relax hadj hn
    obtain ⟨k, rfl, hku⟩ := S.exists_kept_of_base ha
    obtain ⟨k', rfl, hk'v⟩ := S.exists_kept_of_base hc
    refine ⟨k, k', rfl, rfl, fun e => hac (congrArg Sum.inl e), hku ▸ hk'v ▸ huv, ?_⟩
    rcases b with kb | n
    · rcases d with kd | n
      · simp at hr
      · exact ⟨n, .inr rfl, h₄.symm, h₃⟩
    · exact ⟨n, .inl rfl, h₁, h₂.symm⟩
  rcases S.model_square (S.isSquare_base h) with
    ⟨s, t, r, q, ha, hb, hc, hd⟩ | ⟨s, t, hadj, hn, ⟨ha, hc⟩ | ⟨hb, hd⟩⟩ | hideal
  · exfalso
    have hm : ∀ {x y : σ.Kept ⊕ S.New} {s t : F ⊕ L}, S.newFaces.childAdj.Adj x y →
        S.base x = .inl s → S.base y = .inl t → ¬ x.isRight := by
      intro x y s t hxy hx hy hxr
      have hlab : S.labelGraph.Adj s t := by
        have := (S.childAdj_iff_model.1 hxy).2
        rw [hx, hy] at this
        exact this
      obtain ⟨u, v, rfl, -, -⟩ := S.exists_inl_of_labelGraph hlab
      obtain ⟨k, rfl, -⟩ := S.exists_kept_of_base hx
      simp at hxr
    rcases hr with hr | hr | hr | hr
    exacts [hm h₁ ha hb hr, hm h₂ hb hc hr, hm h₃ hc hd hr, hm h₄ hd ha hr]
  · exact .inl (key h₁ h₂ h₃ h₄ h₅ hadj hn ha hc hr)
  · exact .inr (.inl (key h₂ h₃ h₄ h₁ h₆ hadj hn hb hd (by tauto)))
  · exact .inr (.inr hideal)

end CutRegion

end Manifold3.Pattern

end
