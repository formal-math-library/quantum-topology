/-
The walls of wide curves of strips that do not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCurve

/-!
# Curves of strips at rest

If the strips of a wide curve do not move, then the term of order zero on the wide strip does not
depend on the time.

## Main result

* `SeibergWitten.HeegaardPlug.IsStripCurve.stripTerm_eq`
-/

open Complex Manifold SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {K ℓ : ℝ} {τ : Fin g ≃ Fin g} {a : Fin g → Bool → ℂ}
  {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {p : Fin g → Bool → ℝ}
  {F : Fin g → ℂ → ℝ × Y} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m c : Fin g → ℂ → ℝ}
  {A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ} {π₀ : ℝ × Y → ℂ}
  {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {n n' : Fin g → ℂ → ℂ} {S : Fin g → ℂ → ℂ →L[ℝ] ℂ} {X : WideCurve Y g}

/-- **The term of order zero on the wide strip** does not depend on the time, if the strips do not
move. -/
theorem IsStripCurve.stripTerm_eq {Z : StripSize g}
    (h : IsStripCurve he u K Z.r ℓ τ a G p Z.q' F E m c A A' C π₀ L₀ L₀' k' n n' S X)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hadd : ∀ i z (s : ℝ), z.re ∈ Ioo (Z.q' (τ i) false - Z.r) (Z.q' i true + Z.r) →
      m i (z + s * I) = m i z ∧ c i (z + s * I) = c i z)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X.S (s, t) = X.S (s, 0)) (t : ℝ) :
    X.stripTerm Z t = X.stripTerm Z 0 := by
  have hm (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (Z.q' (τ i) false - Z.r) (Z.q' i true + Z.r)) :
      m i z = m i z.re ∧ c i z = c i z.re := by
    simpa only [re_add_im] using hadd i z.re z.im (by rwa [ofReal_re])
  obtain ⟨D₁, m₁, c₁, h1⟩ := hX.exists_isSlowWall
  refine WideCurve.stripTerm_eq (fun i x _ t => ?_) hS t
  have hr := Z.r_pos
  have hq (i : Fin g) : Z.q' i false ≤ 0 ∧ 1 ≤ Z.q' i true := by
    obtain ⟨-, h2, h3, h4⟩ := hX.hasBarriers.left i
    obtain ⟨h5, h6, h7, -⟩ := hX.hasBarriers.right i
    exact ⟨by linarith, by linarith⟩
  -- the places where the walls do not move
  let W : Set ℝ := {x | X.m i (x, t) = X.m i (x, 0) ∧ X.c i (x, t) = X.c i (x, 0)}
  have hW : IsClosed W := (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
  have hl : Icc (Z.q' i false - Z.r) 0 ⊆ W := by
    rw [← closure_Ioo (by linarith [(hq i).1])]
    refine closure_minimal (fun x hx => ?_) hW
    obtain ⟨i, rfl⟩ := τ.surjective i
    obtain ⟨h2, h3⟩ := h.wall_left i ⟨x, t⟩ hx
    obtain ⟨h4, h5⟩ := h.wall_left i x hx
    obtain ⟨h6, h7⟩ := hm i ⟨x, t⟩ ⟨hx.1, by linarith [hx.2, (hq i).2]⟩
    exact ⟨h2.trans (h6.trans h4.symm), h3.trans (h7.trans h5.symm)⟩
  have hr : Icc 1 (Z.q' i true + Z.r) ⊆ W := by
    rw [← closure_Ioo (by linarith [(hq i).2])]
    refine closure_minimal (fun x hx => ?_) hW
    obtain ⟨h2, h3⟩ := h.wall_right i ⟨x, t⟩ hx
    obtain ⟨h4, h5⟩ := h.wall_right i x hx
    obtain ⟨h6, h7⟩ := hm i ⟨x, t⟩ ⟨by linarith [hx.1, (hq (τ i)).1], hx.2⟩
    exact ⟨h2.trans ((congrArg _ h6).trans h4.symm), h3.trans (h7.trans h5.symm)⟩
  have h2 : max (Z.q' i false - Z.r) (min x (Z.q' i true + Z.r)) ∈ W := by
    set x' := max (Z.q' i false - Z.r) (min x (Z.q' i true + Z.r)) with hx'
    have h2 : Z.q' i false - Z.r ≤ x' := le_max_left _ _
    have h3 : x' ≤ Z.q' i true + Z.r := max_le (by linarith [(hq i).1, (hq i).2]) (min_le_right _ _)
    rcases le_total x' 0 with h4 | h4
    · exact hl ⟨h2, h4⟩
    rcases le_total 1 x' with h5 | h5
    · exact hr ⟨h5, h3⟩
    · obtain ⟨h6, h7⟩ := ((h1 i).1.isThinWall t).page ⟨h4, h5⟩
      obtain ⟨h8, h9⟩ := ((h1 i).1.isThinWall 0).page ⟨h4, h5⟩
      exact ⟨h6.trans h8.symm, h7.trans h9.symm⟩
  obtain ⟨h3, h4⟩ := h.wall_behind i x t
  obtain ⟨h5, h6⟩ := h.wall_behind i x 0
  exact ⟨h3.trans (h2.1.trans h5.symm), h4.trans (h2.2.trans h6.symm)⟩

end SeibergWitten.HeegaardPlug
