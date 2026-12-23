/-
A straight wave that is level after a twist of the frame.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ThreePattern
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LineCrossings
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Remap
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Step
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.WaveClosure

/-!
# The twin of a straight wave

Let a part have multiplicity two, so that two turns `d - 1`, `d` are units in it, and let an
isotopy of the sides keep the bottom circle and carry each straight line with these two levels to
the line with the pairs of its heights exchanged. A straight wave whose exchanged heights keep a
unit level in the other part gives, closed along the bottom circle, the carried band line of that
part. So blocks moved back by the isotopy are switched along a circle with fewer crossings.

## Main definitions

* `Manifold3.SeifertIsotopy.twinHeights`: the heights with the pairs exchanged.
* `Manifold3.SeifertIsotopy.LevelFrame.IsTwist`: the action of the isotopy on straight lines.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_step_of_twin`
-/

open Set Function Topology Complex MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The heights with the two on the sides of each strip of part `i` exchanged, the left one raised
by `d` and the right one lowered by `d - 1`. -/
def twinHeights (i : Fin 3) (d : ℤ) (h : ℤ → ℝ) (m : ℤ) : ℝ :=
  if stripPart m = i then h (m + 1) - (d - 1 : ℤ) else h (m - 1) + d

variable {M : Type} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}

namespace LevelFrame

/-- The map `g` carries each polygon of period `β 0 + α 0 I` whose levels in the part `i` are
`d - 1` and `d` to the polygon of the exchanged heights, up to homotopy in the level. -/
def IsTwist (Φ : LevelFrame L A A' D D' α β) (i : Fin 3) (d : ℤ) (g : M → M) : Prop :=
  ∀ h : ℤ → ℝ, (∀ m, h (m + 2) = h m + α 0 / β 0) → (∀ m, ∀ n : ℤ, h m ≠ n) →
    (∀ m, stripPart m = i → ⌊h (m + 1)⌋ = ⌊h m⌋ + (d - 1) ∨ ⌊h (m + 1)⌋ = ⌊h m⌋ + d) →
    ∃ γ γ' : ℝ → L, (∀ t, (γ t : M) = g (Φ.chart (heightLine (β 0) h t))) ∧
      (∀ t, (γ' t : M) = Φ.chart (heightLine (β 0) (twinHeights i d h) t)) ∧
      Surface.LoopHomotopic γ γ'

end LevelFrame

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F E E' : Set M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The inverse of an isotopy of the sides is one. -/
theorem IsSideIsotopy.inv {g : M ≃ₜ M} (hg : IsSideIsotopy L A A' g) :
    IsSideIsotopy L A A' g⁻¹ := by
  obtain ⟨h, hL, hA, hA'⟩ := hg
  have e : ∀ {S : Set M}, g '' S = S → ⇑g⁻¹ '' S = S := fun {S} hS => by
    conv_lhs => rw [← hS]
    exact g.toEquiv.symm_image_image S
  exact ⟨h.inv_one, e hL, e hA, e hA'⟩

variable [T2Space M] [CompactSpace M]

namespace LevelBlocks

/-- **The twin.** A straight wave whose heights, exchanged in the part of multiplicity two, keep a
unit level in the other part lowers the crossings, given the isotopy that exchanges them. The
integral parts `n` of the heights are those of the wave, with either choice beside the spot. -/
theorem exists_step_of_twin (X : LevelBlocks o L A A') (hX : X.IsReady E E')
    (hE : IsSideDisc L A E) (hDF : X.IsFramed D F) (Φ : LevelFrame L A A' D F X.α X.β)
    (hΦ : X.IsModelFrame Φ)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    {γ : C(ℝ, L)} {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} (hw : Φ.IsWave E γ a b c) {k : ℤ} {s : ℤ → ℝ}
    (hs : Φ.IsStraightWave γ a a₁ b₁ b c k (X.β 0) (X.α 0) s) {S T : Set (ℝ × ℝ)} {N : ℕ}
    (hS : IsStripRel S) (hT : IsStripRel T) (hN : (N : ℤ) = X.β 0)
    (hy : IsStripPath S T N (waveHeights c a b (X.β 0) s)) {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) {d e : ℤ} (he : X.α j + X.β j * e = 1 ∨ X.α j + X.β j * e = -1)
    {g : M ≃ₜ M} (hg : IsSideIsotopy L A A' g) (hgD : g '' D ∩ L = D ∩ L)
    (htwist : Φ.IsTwist i d g) (below : Bool) {n : ℤ → ℤ}
    (hn : IsWaveFloors c b k (X.β 0) (X.α 0) s below n)
    (hqlev : ∀ m, stripPart m = i → n (m + 1) = n m + (d - 1) ∨ n (m + 1) = n m + d)
    (hlev : ∀ m, stripPart m = i → n (m + 3) = n m + e + (2 * d - 1)) :
    ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
      X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard := by
  -- the wave and its closure
  obtain ⟨h, γ', γ₁, hh, hh', hnat, hγ₁, hγ'c, hγ'p, hγ'i, hhom₁, hlt⟩ :=
    X.exists_circle_of_straightWave hE hDF Φ hleast hw hs hS hT hN hy below hn
  -- exchanged they are those of a band line
  have hP := X.two_le 0
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hδ⟩ := htwist h hh hh' fun m hm => by
    rw [← hnat, ← hnat]
    exact hqlev m hm
  set h₂ := twinHeights i d h with hh₂
  have hband : IsBandLine j e (X.β 0 + X.α 0 * I) (heightLine (X.β 0) h₂) := by
    refine isBandLine_heightLine (by omega) (X.blocks.isCoprime 0).symm (fun m => ?_)
      (fun m z => ?_) fun m hm => ?_
    · simp only [h₂, twinHeights, show stripPart (m + 2) = stripPart m by
        simpa using stripPart_add_two_mul m 1]
      split_ifs
      · rw [show m + 2 + 1 = m + 1 + 2 by ring, hh]; ring
      · rw [show m + 2 - 1 = m - 1 + 2 by ring, hh]; ring
    · simp only [h₂, twinHeights]
      split_ifs
      · exact fun hz => hh' (m + 1) (z + (d - 1)) (by push_cast at hz ⊢; linarith)
      · exact fun hz => hh' (m - 1) (z - d) (by push_cast at hz ⊢; linarith)
    · have hmi : stripPart m ≠ i := fun g => hij (g.symm.trans hm)
      have hm1 : stripPart (m + 1) = i := (stripPart_next hi m).2 hmi
      have hm0 : stripPart (m - 1) = i := by
        have := stripPart_next hi (m - 1)
        rw [sub_add_cancel] at this
        by_contra g
        exact hmi (this.2 g)
      simp only [h₂, twinHeights, if_pos hm1, if_neg hmi]
      rw [Int.floor_sub_intCast, Int.floor_add_intCast, ← hnat, ← hnat,
        show m + 1 + 1 = m - 1 + 3 by ring, hlev (m - 1) hm0]
      ring
  -- in the moved blocks the closure is homotopic to a band line
  obtain ⟨Ψ, hΨ, hΨc⟩ := hΦ.remap hg.inv
  have hgsymm : ∀ x, g⁻¹ (g x) = x := fun x => g.symm_apply_apply x
  have hmap : ∀ x : L, g⁻¹ (x : M) ∈ L := fun x => hg.inv.image_level.le (mem_image_of_mem _ x.2)
  have hhom : Surface.LoopHomotopic γ' fun t => ⟨g⁻¹ (δ₂ t : M), hmap _⟩ := by
    obtain ⟨G, hGc, hG0, hG1, hGp⟩ := hδ
    have e : γ₁ = fun t => ⟨g⁻¹ (δ₁ t : M), hmap _⟩ := funext fun t => Subtype.ext <| by
      show (γ₁ t : M) = g⁻¹ (δ₁ t : M)
      rw [hγ₁, hδ₁, hgsymm]
    refine (e ▸ hhom₁).trans
      ⟨fun x => ⟨g⁻¹ (G x : M), hmap _⟩,
        ((g⁻¹).continuous.comp (continuous_subtype_val.comp hGc)).subtype_mk _,
        fun t => Subtype.ext (by simp [hG0]), fun t => Subtype.ext (by simp [hG1]),
        fun r t => Subtype.ext (by simp [hGp r t])⟩
  have hDL : ⇑(g⁻¹) '' D ∩ L = D ∩ L := by
    conv_lhs => rw [← hg.inv.image_level, ← image_inter (g⁻¹).injective, ← hgD]
    rw [image_inter (g⁻¹).injective, hg.inv.image_level, ← image_comp]
    simp [hgsymm]
  have hcount : (⇑(g⁻¹) '' D ∩ E ∩ L).encard = (D ∩ E ∩ L).encard := by
    rw [inter_right_comm, hDL, inter_right_comm]
  obtain ⟨X', D₂, F₂, hX', hcores, hfr, hlt'⟩ :=
    (X.remap g⁻¹ hg.inv).exists_step_of_bandLine ⟨2, X.isOfType⟩ Ψ hj
      ((X.remap g⁻¹ hg.inv).exists_model_bandLine (hX.remap hg.inv) Ψ hΨ hj he)
      hγ'c hγ'p hγ'i hband (fun t => by rw [hΨc, ← hδ₂]) hhom (hcount.symm ▸ hlt)
  exact ⟨X', D₂, F₂, hX', fun z hz => X.coresIn_remap hg.inv z (hcores z hz), hfr, hcount ▸ hlt'⟩

end LevelBlocks

end Manifold3.SeifertIsotopy

end
