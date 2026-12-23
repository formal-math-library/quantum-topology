/-
The step at three floors and at twins of three floors.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ThreePattern
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ThreeStep
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Twin

/-!
# The step at a pattern of three floors

A circle homotopic to a polygon of three floors is a carried bottom circle by the three twist. If
the floors are a twin of three floors, the twist of the part of multiplicity two carries the
polygon to one of three floors, so the circle is the bottom circle carried by the composite of the
three twist and the inverse of that twist. Either way moved blocks have fewer crossings.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_step_of_threePattern`
-/

open Set Function Topology Complex MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {L A A' D F E E' : Set M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The composite of two isotopies of the sides is one. -/
theorem IsSideIsotopy.mul {f g : M ≃ₜ M} (hf : IsSideIsotopy L A A' f)
    (hg : IsSideIsotopy L A A' g) : IsSideIsotopy L A A' (f * g) :=
  ⟨hf.isotopic.mul_one hg.isotopic,
    by rw [show ⇑(f * g) = ⇑f ∘ ⇑g from rfl, image_comp, hg.image_level, hf.image_level],
    by rw [show ⇑(f * g) = ⇑f ∘ ⇑g from rfl, image_comp, hg.image_bottom, hf.image_bottom],
    by rw [show ⇑(f * g) = ⇑f ∘ ⇑g from rfl, image_comp, hg.image_top, hf.image_top]⟩

variable [T2Space M] [CompactSpace M]

namespace LevelBlocks

/-- **The step at a pattern of three floors.** A circle with fewer crossings that is homotopic to
the polygon of three floors, or of a twin of three floors, lowers the crossings. -/
theorem exists_step_of_threePattern (X : LevelBlocks o L A A') (hX : X.IsReady E E')
    (hDF : X.IsFramed D F) (Φ : LevelFrame L A A' D F X.α X.β) {q r : Fin 3} (hq : q ≠ 0)
    {e : ℤ} (he : X.α q + 2 * e = -1) {g : M ≃ₜ M} (hg : IsSideIsotopy L A A' g)
    (htwist : Φ.IsTwist q (e + 1) g) (hthree : Φ.HasThreeTwist q r) {h : ℤ → ℝ}
    (hh : ∀ m, h (m + 2) = h m + X.α 0 / X.β 0) (hh' : ∀ m, ∀ z : ℤ, h m ≠ z)
    {γ' γ₁ : ℝ → L} (hγ₁ : ∀ t, (γ₁ t : M) = Φ.chart (heightLine (X.β 0) h t))
    (hγ'c : Continuous γ') (hγ'p : Periodic γ' 1)
    (hγ'i : ∀ s t, γ' s = γ' t → ∃ j : ℤ, t = s + j) (hhom : Surface.LoopHomotopic γ' γ₁)
    (hlt : (Subtype.val '' range γ' ∩ E).encard < (D ∩ E ∩ L).encard)
    (hpat : IsThreePattern X.α (X.β 0) q r e fun m => ⌊h m⌋) :
    ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
      X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard := by
  rcases hpat with hthr | htwin
  · obtain ⟨g₃, θ, δ, δ₁, hg₃, hθ, hθp, hθi, hθD, hδ, hδ₁, hδh⟩ := hthree h hh hh' hthr
    have heq : γ₁ = δ := funext fun t => Subtype.ext <| by rw [hγ₁, hδ]
    exact X.exists_step_of_carried_bottom hX ⟨2, X.isOfType⟩ hDF hg₃ hθ hθp hθi hθD hγ'c hγ'p hγ'i
      hδ₁ (hhom.trans (heq ▸ hδh)) hlt
  -- the twist carries the polygon to that of the exchanged heights
  have hfloor : ∀ m, ⌊twinHeights q (e + 1) h m⌋ = twinFloors q (e + 1) (fun m => ⌊h m⌋) m :=
    fun m => by
      rw [twinHeights, twinFloors]
      split_ifs
      · rw [Int.floor_sub_intCast]
      · rw [Int.floor_add_intCast]
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hδ⟩ := htwist h hh hh' fun m hm => by
    have h1 := htwin.step_q he hm
    have h2 := twinFloors_step hq (e + 1) (fun m => ⌊h m⌋) m
    rw [if_pos hm] at h2
    omega
  obtain ⟨g₃, θ, δ, δ₃, hg₃, hθ, hθp, hθi, hθD, hδ', hδ₃, hδh⟩ :=
    hthree (twinHeights q (e + 1) h)
      (fun m => by
        simp only [twinHeights, show stripPart (m + 2) = stripPart m by
          simpa using stripPart_add_two_mul m 1]
        split_ifs
        · rw [show m + 2 + 1 = m + 1 + 2 by ring, hh]; ring
        · rw [show m + 2 - 1 = m - 1 + 2 by ring, hh]; ring)
      (fun m z => by
        simp only [twinHeights]
        split_ifs
        · exact fun hz => hh' (m + 1) (z + e) (by push_cast at hz ⊢; linarith)
        · exact fun hz => hh' (m - 1) (z - (e + 1)) (by push_cast at hz ⊢; linarith))
      (by rwa [funext hfloor])
  -- so the circle is the bottom circle carried by the composite
  have hmap : ∀ x : L, g⁻¹ (x : M) ∈ L := fun x => hg.inv.image_level.le (mem_image_of_mem _ x.2)
  set T : L → L := fun x => ⟨g⁻¹ (x : M), hmap x⟩ with hT
  have hback : γ₁ = T ∘ δ₁ := funext fun t => Subtype.ext <| by
    show (γ₁ t : M) = g⁻¹ (δ₁ t : M)
    rw [hγ₁, hδ₁]
    exact (g.symm_apply_apply _).symm
  have hline : δ₂ = δ := funext fun t => Subtype.ext <| by rw [hδ₂, hδ']
  obtain ⟨G, hGc, hG0, hG1, hGp⟩ := hδ.trans (hline ▸ hδh)
  refine X.exists_step_of_carried_bottom hX ⟨2, X.isOfType⟩ hDF (hg.inv.mul hg₃) hθ hθp hθi hθD
    hγ'c hγ'p hγ'i (γ₁ := T ∘ δ₃) (fun t => ?_) (hhom.trans (hback ▸ ?_)) hlt
  · show g⁻¹ (δ₃ t : M) = g⁻¹ (g₃ (θ t))
    rw [hδ₃]
  · exact ⟨T ∘ G, ((g⁻¹).continuous.comp (continuous_subtype_val.comp hGc)).subtype_mk _,
      fun t => by simp [hG0], fun t => by simp [hG1], fun s t => by simp [hGp s t]⟩

end LevelBlocks

end Manifold3.SeifertIsotopy

end
