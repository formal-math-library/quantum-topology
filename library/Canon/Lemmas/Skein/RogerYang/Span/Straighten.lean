/-
Every generalized framed link is isotopic to one with straight ends.
-/
import Canon.Lemmas.Skein.RogerYang.Span.StraightenFamily

/-!
# Straight ends

For charts centred at the punctures, every generalized framed link is isotopic to one all whose
ends are straight in these charts: this is the case of a constant family in
`Skein.RogerYang.Straighten.exists_straightFamily`.

## Main statements

* `Skein.RogerYang.Straighten.exists_forall_hasStraightEnd`: all ends are straightened.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RogerYang.Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {V : Set Sbar} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
  {χ : Sbar → OpenPartialHomeomorph Sbar ℂ}

/-- **All ends are straightened.**  The isotopy class of a link whose ends all lie over points
with charts has a parametrisation with straight ends, with the same punctures. -/
theorem exists_forall_hasStraightEnd (h : IsLinkParam V c a)
    (hχ : ∀ v ∈ V, IsEndChart V (χ v) v) :
    ∃ (a' : Fin m → ℝ × ℝ → Sbar × ℝ) (h' : IsLinkParam V c a'),
      LinkClass.mk (linkOf h') = LinkClass.mk (linkOf h) ∧
      (∀ k e, endPoint (a' k) e = endPoint (a k) e) ∧ ∀ k e, HasStraightEnd χ a' k e := by
  obtain ⟨a', δ, l, ζ, μ, w, hδ, -, -, hL, hpt, -, hst, -, -⟩ :=
    exists_straightFamily h.isSmoothBandDeformation_const (fun _ _ => h) hχ (fun _ _ _ _ => rfl)
      zero_lt_one
  obtain ⟨h', hm⟩ := hL 0
  exact ⟨a' 0, h', hm, hpt 0, fun k e => ⟨δ, ζ 0 k e, μ 0 k e, w 0 k e, hδ.2, by
    rw [hpt 0 k e]
    exact hst 0 k e⟩⟩

end Skein.RogerYang.Straighten
