/-
A straight wave with kept floors lowers the crossings of the bottom circle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightPattern
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ThreePatternStep
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Twin
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.WaveClosure

/-!
# The step at kept floors

Floors that keep a unit level in one of the parts give a band line. Floors that keep one in the
part `r` after the twist of the levels `e`, `e + 1` of the part `q` give its twin, given the
isotopy of the sides that exchanges these levels. Beside a part of multiplicity three a pattern
of three floors gives a carried bottom circle.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_step_of_keptFloors`
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_step_of_floors`
-/

open Set Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelBlocks

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E E' : Set M}

/-- **The step at kept floors.** A straight wave whose floors are kept lowers the crossings, given
the twist in the part `q`. -/
theorem exists_step_of_keptFloors (X : LevelBlocks o L A A') (hX : X.IsReady E E')
    (hE : IsSideDisc L A E) (hDF : X.IsFramed D F) (Φ : LevelFrame L A A' D F X.α X.β)
    (hΦ : X.IsModelFrame Φ)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    {γ : C(ℝ, L)} {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} (hw : Φ.IsWave E γ a b c) {k : ℤ} {s : ℤ → ℝ}
    (hs : Φ.IsStraightWave γ a a₁ b₁ b c k (X.β 0) (X.α 0) s) {S T : Set (ℝ × ℝ)} {N : ℕ}
    (hS : IsStripRel S) (hT : IsStripRel T) (hN : (N : ℤ) = X.β 0)
    (hy : IsStripPath S T N (waveHeights c a b (X.β 0) s)) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {e : ℤ}
    (htwist : ∃ g : M ≃ₜ M, IsSideIsotopy L A A' g ∧ g '' D ∩ L = D ∩ L ∧
      Φ.IsTwist q (e + 1) g)
    (below : Bool) {n : ℤ → ℤ} (hn : IsWaveFloors c b k (X.β 0) (X.α 0) s below n)
    (hkept : IsKeptFloors X.α X.β q r e n) :
    ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
      X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard := by
  rcases hkept with ⟨i, d, hi, hd, hlev⟩ | ⟨hqlev, l, hl, hlev⟩
  · exact X.exists_step_of_keptBand hX hE hDF Φ hΦ hleast hw hs hS hT hN hy below hn
      (by rcases hi with rfl | rfl <;> assumption) hd hlev
  obtain ⟨g, hg, hgD, hg'⟩ := htwist
  exact X.exists_step_of_twin hX hE hDF Φ hΦ hleast hw hs hS hT hN hy hq hr hqr hl hg hgD hg'
    below hn (fun m hm => by simpa using hqlev m hm) fun m hm => by rw [hlev m hm]; ring

/-- **The step at floors.** A straight wave whose floors are kept, or are a pattern of three floors
beside multiplicity three, lowers the crossings, given the twists. -/
theorem exists_step_of_floors (X : LevelBlocks o L A A') (hX : X.IsReady E E')
    (hE : IsSideDisc L A E) (hDF : X.IsFramed D F) (Φ : LevelFrame L A A' D F X.α X.β)
    (hΦ : X.IsModelFrame Φ)
    (hleast : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    {γ : C(ℝ, L)} {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} (hw : Φ.IsWave E γ a b c) {k : ℤ} {s : ℤ → ℝ}
    (hs : Φ.IsStraightWave γ a a₁ b₁ b c k (X.β 0) (X.α 0) s) {S T : Set (ℝ × ℝ)} {N : ℕ}
    (hS : IsStripRel S) (hT : IsStripRel T) (hN : (N : ℤ) = X.β 0)
    (hy : IsStripPath S T N (waveHeights c a b (X.β 0) s)) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {e : ℤ} (he : X.α q + 2 * e = -1)
    (htwist : ∃ g : M ≃ₜ M, IsSideIsotopy L A A' g ∧ g '' D ∩ L = D ∩ L ∧
      Φ.IsTwist q (e + 1) g)
    (hthree : X.β r = 3 → Φ.HasThreeTwist q r) (below : Bool) {n : ℤ → ℤ}
    (hn : IsWaveFloors c b k (X.β 0) (X.α 0) s below n)
    (hfl : IsKeptFloors X.α X.β q r e n ∨
      (X.β r = 3 ∧ IsThreePattern X.α (X.β 0) q r e n)) :
    ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
      X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard := by
  rcases hfl with hkept | ⟨hβr, hpat⟩
  · exact X.exists_step_of_keptFloors hX hE hDF Φ hΦ hleast hw hs hS hT hN hy hq hr hqr htwist
      below hn hkept
  obtain ⟨g, hg, -, hg'⟩ := htwist
  obtain ⟨h, γ', γ₁, hh, hh', hnat, hγ₁, hγ'c, hγ'p, hγ'i, hhom, hlt⟩ :=
    X.exists_circle_of_straightWave hE hDF Φ hleast hw hs hS hT hN hy below hn
  exact X.exists_step_of_threePattern hX hDF Φ hq he hg hg' (hthree hβr) hh hh' hγ₁ hγ'c hγ'p
    hγ'i hhom hlt (by rwa [← funext hnat])

end Manifold3.SeifertIsotopy.LevelBlocks

end
