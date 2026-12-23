/-
No return in the other part where the pair is crossed at the bottom.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ReturnSlots.CommutatorReturn
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.IndexTwoWaves

/-!
# No return beside a crossed pair

Two waves of one circle at the two classes of spots, one of them thin in the part of multiplicity
two and neither keeping a unit level, take both levels of that part and cross the other at least
three times. So with windings in the orbit of a commutator and none zero in that part no passage
returns between gaps in the other.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.false_of_return_crossed`
-/

open Set Function Complex MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelBlocks

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E : Set M}

omit [CompactSpace M] in
/-- **No return beside a crossed pair.** -/
theorem false_of_return_crossed (X : LevelBlocks o L A A') (Φ : LevelFrame L A A' D F X.α X.β)
    (hfE : (F ∩ E ∩ L).Finite) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r)
    {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ}
    (hM : ∀ i, i ≠ 0 → Φ.IsPartMap i (W i) (G i) (R i)) (hβq : X.β q = 2) (hβr : 3 ≤ X.β r)
    (hβ0 : 3 ≤ X.β 0) {e : ℤ} (he : X.α q + 2 * e = -1) {γ : C(ℝ, L)} {a b a' b' : ℝ}
    {c c' : ℝ → ℂ} (hw : Φ.IsWave E γ a b c) (hw' : Φ.IsWave E γ a' b' c')
    (hcl : latticeClass (c a) = latticeClass 0)
    (hcl' : latticeClass (c' a') = latticeClass (1 / 2 : ℝ))
    (hv : c b = c a + (X.β 0 + X.α 0 * I) ∨ c b = c a - (X.β 0 + X.α 0 * I))
    (hv' : c' b' = c' a' + (X.β 0 + X.α 0 * I) ∨ c' b' = c' a' - (X.β 0 + X.α 0 * I))
    (hthin : IsThinIn X.α X.β q c a b ∨ IsThinIn X.α X.β q c' a' b')
    (hlev : ∀ j d, j ≠ 0 → (X.α j + X.β j * d = 1 ∨ X.α j + X.β j * d = -1) →
      ¬IsLevelThrough d j c a b ∧ ¬IsLevelThrough d j c' a' b')
    (horbit : Φ.HasCommutatorWords γ q r W) {k : ℤ} {u w : ℝ} {z : ℝ → ℂ} (hk : stripPart k = r)
    (hz : Φ.IsPassage γ k u w z) (hu : z u ∉ spots) (hw₁ : z w ∉ spots)
    (hre : (z u).re = (z w).re)
    (hqne : ∀ x y n, Φ.IsPiece (fun t => (γ t : M)) q x y →
      HasWinding (W q) (fun t => (γ t : M)) x y n → n ≠ 0) : False := by
  have hT := hw.taut
  have hfin : (range γ ∩ Subtype.val ⁻¹' F).Finite := by
    refine Finite.of_finite_image (hfE.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨x, ⟨⟨t, rfl⟩, hxF⟩, rfl⟩
    exact ⟨⟨hxF, (hw.range_eq.le (mem_range_self t)).1⟩, (γ t).2⟩
  obtain ⟨kq, hkq⟩ : ∃ kq : ℤ, stripPart kq = q := by
    fin_cases q
    exacts [absurd rfl hq, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hlev' : ∀ {a₁ b₁ : ℝ} {c₁ : ℝ → ℂ}, Φ.IsWave E γ a₁ b₁ c₁ →
      IsThinIn X.α X.β q c₁ a₁ b₁ → (∀ d, d = e ∨ d = e + 1 → ¬IsLevelThrough d q c₁ a₁ b₁) →
      HasLevel (Φ.crossingEnds γ kq) e ∧ HasLevel (Φ.crossingEnds γ kq) (e + 1) := by
    intro a₁ b₁ c₁ h ht hl
    have key := fun d hd => h.isReturn.hasLevel_of_not_isLevelThrough hT (hM q hq) hq hβq he
      h.short.le ht hd (hl d hd) hkq
    exact ⟨by simpa [show 2 * e + 1 - (e + 1) = e by ring] using key (e + 1) (.inr rfl),
      by simpa [show 2 * e + 1 - e = e + 1 by ring] using key e (.inl rfl)⟩
  have hunit : ∀ d, d = e ∨ d = e + 1 → X.α q + X.β q * d = 1 ∨ X.α q + X.β q * d = -1 :=
    fun d hd => by rw [hβq]; omega
  obtain ⟨he₀, he₁⟩ : HasLevel (Φ.crossingEnds γ kq) e ∧
      HasLevel (Φ.crossingEnds γ kq) (e + 1) := by
    rcases hthin with h | h
    exacts [hlev' hw h fun d hd => (hlev q d hq (hunit d hd)).1,
      hlev' hw' h fun d hd => (hlev q d hq (hunit d hd)).2]
  have hrise : ∀ {p p' : ℂ}, p' = p + (X.β 0 + X.α 0 * I) ∨ p' = p - (X.β 0 + X.α 0 * I) →
      ∃ P : ℤ, 3 ≤ |P| ∧ p'.re = p.re + P := by
    rintro p p' (h | h)
    · exact ⟨X.β 0, by rw [abs_of_nonneg (by omega)]; exact hβ0, by simp [h]⟩
    · exact ⟨-X.β 0, by rw [abs_neg, abs_of_nonneg (by omega)]; exact hβ0,
        by simp [h, sub_eq_add_neg]⟩
  obtain ⟨P, hP, hdP⟩ := hrise hv
  obtain ⟨P', hP', hdP'⟩ := hrise hv'
  refine hT.false_of_return_commutator hfin hq hr hqr hM hβq hβr (X.blocks.isCoprime r) he hkq
    he₀ he₁ hqne horbit hk hz hu hw₁ hre hw.isReturn hw.short hw.left_mem hw.notMem hP hdP
    hw'.isReturn hw'.left_mem hw'.notMem hP' hdP' ?_
  rw [hcl, hcl']
  exact fun g => latticeClass_half_ne 0 (by simpa using g.symm)

end Manifold3.SeifertIsotopy.LevelBlocks

end
