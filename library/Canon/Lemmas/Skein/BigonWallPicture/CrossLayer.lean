/-
The layer of the crossing of two legs of a picture at the bottom of the box.
-/
import Canon.Lemmas.Skein.BigonWallPicture.Crossing
import Canon.Lemmas.Skein.BigonWallPicture.Levels
import Canon.Lemmas.Tangle.CurveCross

/-!
# The layer of the crossing of two legs

A tangle which is, near the crossing level of two crossed legs
(`Skein.Bigon.exists_crossLevel`), the legs over a list `E₀ ++ E₁` and these two legs has at
this level exactly one node: a crossing of the diagram whose first branch, the leg of larger
slope, is behind, with one strand on its left for each point of `E₀` and one on its right for
each point of `E₁` (`Skein.Bigon.exists_isLayerAt_cross`).  The two legs may be the legs of a
turn (a cap with its legs down to the bottom) or two legs of a list.
-/

open Set Filter Skein Autonomous.WordCat TangleB
open scoped Topology

noncomputable section

namespace Skein.Bigon

variable {a c : ℕ}

/-- **The layer of the crossing of two legs.**  Near the level `zc` the tangle is the legs over
`E₀ ++ E₁` and a set `K` which is the two legs over `e₀` and `e₁`; the list is in order after
the exchange of the second coordinates of `e₀` and `e₁`, and at the level `zc` the two legs lie
over one point of the plane, the leg over `e₀` behind and with the larger slope.  Then the
level `zc` carries one node, a crossing whose first branch is behind, with one strand on its
left for each point of `E₀` and one on its right for each point of `E₁`. -/
theorem exists_isLayerAt_cross {T : TangleB a c} {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ}
    {K : Set (ℝ × ℝ × ℝ)} {zc : ℝ}
    (hE : IsOrdered (E₀ ++ (e₁.1, e₀.2) :: (e₀.1, e₁.2) :: E₁)) (hw : T.width = 1)
    (hcar : ∀ᶠ z' in 𝓝 zc, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' →
      (p ∈ T.carrier ↔ p ∈ legs (E₀ ++ E₁) ∪ K))
    (hK : ∀ᶠ z' in 𝓝 zc, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' →
      (p ∈ K ↔ p = legPt e₀ z' ∨ p = legPt e₁ z'))
    (hx : (legPt e₀ zc).1 = (legPt e₁ zc).1) (hy : (legPt e₁ zc).2.1 < (legPt e₀ zc).2.1)
    (hs : (deriv (legPt e₁) zc).1 < (deriv (legPt e₀) zc).1) :
    ∃ (L R : List Bool) (s t : Bool), L.length = E₀.length ∧ R.length = E₁.length ∧
      T.IsLayerAt 0 T.width zc ⟨L, .box (false, s, t), R⟩ := by
  obtain ⟨hE', -, -, -, -⟩ := hE.of_crossed
  obtain ⟨hl, hr⟩ := hE.legPt_fst_lt_crossed zc
  have hmem : ∀ e, e = e₀ ∨ e = e₁ → ∀ᶠ z in 𝓝 zc, legPt e z ∈ T.carrier := by
    intro e he
    filter_upwards [hcar, hK] with z h1 h2
    refine (h1 _ rfl).2 (Or.inr ((h2 _ rfl).2 ?_))
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hKc := hK.self_of_nhds
  have hcarc := hcar.self_of_nhds
  obtain ⟨s, t, hcross⟩ := T.exists_isCross_of_curves (γ₀ := legPt e₀) (γ₁ := legPt e₁)
    (fun _ => rfl) (fun _ => rfl) (hasDerivAt_legPt e₀ zc).differentiableAt
    (hasDerivAt_legPt e₁ zc).differentiableAt (hmem e₀ (Or.inl rfl)) (hmem e₁ (Or.inr rfl))
    hx hy hs (fun p hp hpx hpz => by
      rcases (hcarc p hpz).1 hp with hp' | hp'
      · obtain ⟨e, he, rfl⟩ := (mem_legs_iff_of_level hpz).1 hp'
        exfalso
        rcases List.mem_append.1 he with he | he
        · exact (hl e he).1.ne hpx
        · exact (hr e he).1.ne' hpx
      · exact (hKc p hpz).1 hp')
  have hx01 := legPt_fst_mem_Ioo e₀ zc
  obtain ⟨L, R, hL, hR, hlay⟩ := exists_isLayerAt_of_legs_node (T := T)
    (g := .box (false, s, t)) hE' hcar (fun e he => (hl e he).1) (fun e he => (hr e he).1)
    (fun p hp hpz => by
      rcases (hKc p hpz).1 hp with rfl | rfl
      · rfl
      · exact hx.symm) hx01.1 (hw ▸ hx01.2) hcross
  exact ⟨L, R, s, t, hL, hR, hlay⟩

end Skein.Bigon
