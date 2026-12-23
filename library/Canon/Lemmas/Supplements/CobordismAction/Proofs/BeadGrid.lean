import Canon.Lemmas.Supplements.CobordismAction.BeadBall
import Canon.Lemmas.Supplements.CobordismAction.Proofs.ZigzagCorner

/-!
# The cuts of a ball with a bead

A ball with a bead is cut by planes before it, through its middle and behind it, and by levels below
it, through its middle and above it.  These cuts are good for the configuration of a cancelling
pair, and on its old data the strand through the ball is at rest.

## Main definitions

* `Supplements.ballGrid`: the cuts of a ball with a bead.

## Main results

* `Supplements.isGoodOn_ballGrid`: the cuts are good for the configuration.
* `Supplements.notMem_beadInterval`: on the old data the strand is at rest.
-/

open CobordismLow
open CobordismGeneral.Generation (cubePairIndex cubeOld cubeRegion)
open HigherBord HigherFusion
open Supplements.AxisStrand (beadInterval)

noncomputable section

namespace Supplements

/-- The cuts of a ball with a bead: in the second direction before it, through its middle and
behind it. -/
def ballGrid : BallCuts (fun i => (cubePairIndex 1 i).len) 0 :=
  .point (fun i j => if i = 1 then max (-2) (2 * (j : ℕ) - 4) else zigzagCut i j)
    (fun i j j' h => by
      dsimp only
      have h' : ((j : ℕ) : ℝ) ≤ (j' : ℕ) := by exact_mod_cast h
      split
      · exact max_le_max le_rfl (by linarith)
      · exact monotone_zigzagCut i h) 0 1

/-- The cuts of a ball in the second direction. -/
theorem ballGrid_cut_one (n : Fin 4) (s : Fin 1 → ℝ) :
    ballGrid.cut 1 n s = max (-2) (2 * (n : ℕ) - 4 : ℝ) := rfl

/-- The outer cuts of a ball in the second direction. -/
theorem abs_ballGrid_cut_one {n : Fin 4} (hn : n ≠ 2) (s : Fin 1 → ℝ) :
    |ballGrid.cut 1 n s| = 2 := by
  rw [ballGrid_cut_one]
  fin_cases n
  · norm_num
  · norm_num
  · exact absurd rfl hn
  · norm_num

/-- The cuts of a ball with a bead are a grid around a ball. -/
theorem isCorner_ballGrid : ballGrid.IsCorner where
  abs_fst_le _ := by
    change |(0 : ℝ)| ≤ 1
    norm_num
  snd_eq _ := rfl
  cut_zero _ _ := rfl
  cut_one j _ hj := by
    rw [ballGrid_cut_one]
    change _ = _ - (0 : ℝ)
    fin_cases j
    · exact absurd rfl hj
    · norm_num
    · norm_num
    · norm_num
  cut_two _ _ := rfl

/-- **The cuts of a ball with a bead** are good for a configuration of a cancelling pair. -/
theorem isGoodOn_ballGrid : ballGrid.IsGoodOn (cubeRegion 1) beadInterval := by
  intro d g hg hl s
  have hl' : (0 : Fin 1) ∈ (Local.face g).2 := Local.mem_labels.2 hl
  have hmem : ∀ i j, Local.vertexMap g i j ∈ (Local.face g).1 i := fun i j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨⟨⟨h₁, h₂⟩, -⟩, -⟩ := hg
  have hcut : ∀ j, (ballGrid.reindex (Local.vertexMap g)).cut 2 j s =
      -(7 / 2) + 7 / 2 * (Local.vertexMap g 2 j : ℕ) := fun j => rfl
  refine hasGoodCuts_ball (fun j => le_abs_zigzagCut _) (fun j => ?_) fun j => ?_
  · change |ballGrid.cut 1 (Local.vertexMap g 1 j) s| = 2 ∨
      ballGrid.cut 1 (Local.vertexMap g 1 j) s = 0 ∧ _
    by_cases h : Local.vertexMap g 1 j = (2 : Fin 4)
    · refine .inr ⟨(congrArg (fun n => ballGrid.cut 1 n s) h).trans ?_, ?_⟩
      · rw [ballGrid_cut_one]
        norm_num
      · have h' : ({2} : Finset (Fin 4)) ⊆ (Local.face g).1 1 :=
          Finset.singleton_subset_iff.2 (h ▸ hmem 1 j)
        refine (eq_zero_or_one_le (fun h => h₁ ⟨hl', h', h⟩) fun h => h₂ ⟨hl', h', h⟩).imp
          (fun h y => ?_) fun h y => ?_
        · have := h _ (hmem 2 y)
          refine (hcut y).trans ?_
          rw [this]
          norm_num
        · have : (1 : ℝ) ≤ ((Local.vertexMap g 2 y : Fin 3) : ℕ) := by
            exact_mod_cast h _ (hmem 2 y)
          refine le_of_le_of_eq ?_ (hcut y).symm
          linarith
    · exact .inl (abs_ballGrid_cut_one h s)
  · rw [hcut]
    generalize Local.vertexMap g 2 j = n
    fin_cases n
    · exact .inl (by norm_num)
    · exact .inr (.inl (by norm_num))
    · exact .inr (.inr (by norm_num))

/-- A face with a cut before the bead, one behind it and the levels around it is not among the old
data of a configuration of a cancelling pair. -/
theorem notMem_pairOld {G : Local.Face 1 Local.pairIndex} (hl : 0 ∈ G.2)
    (ha : (0 : Fin 4) ∈ G.1 0 ∨ (1 : Fin 4) ∈ G.1 0)
    (ha' : (2 : Fin 4) ∈ G.1 0 ∨ (3 : Fin 4) ∈ G.1 0)
    (hb : (0 : Fin 3) ∈ G.1 1 ∨ (1 : Fin 3) ∈ G.1 1) (hb' : (2 : Fin 3) ∈ G.1 1) :
    G ∉ Local.pairOld := by
  rintro ⟨⟨⟨⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩
  have s : ∀ {a : Fin 4}, a ∈ G.1 0 → ({a} : Finset (Fin 4)) ⊆ G.1 0 :=
    Finset.singleton_subset_iff.2
  have s' : ∀ {a : Fin 4}, (0 : Fin 4) ∈ G.1 0 → a ∈ G.1 0 → ({0, a} : Finset (Fin 4)) ⊆ G.1 0 :=
    fun h h' => Finset.insert_subset h (s h')
  rcases hb with hb | hb
  · have hB : ({0, 2} : Finset (Fin 3)) ⊆ G.1 1 :=
      Finset.insert_subset hb (Finset.singleton_subset_iff.2 hb')
    exact h₅ ⟨hl, s' (ha.resolve_right fun h => h₃ ⟨hl, s h, hB⟩)
      (ha'.resolve_left fun h => h₁ ⟨hl, s h, hB⟩), hB⟩
  · have hB : ({1, 2} : Finset (Fin 3)) ⊆ G.1 1 :=
      Finset.insert_subset hb (Finset.singleton_subset_iff.2 hb')
    have h₀ := ha.resolve_right fun h => h₂ ⟨hl, s h, hB⟩
    exact ha'.elim (fun h => h₆ ⟨hl, s' h₀ h, hB⟩) fun h => h₄ ⟨hl, s' h₀ h, hB⟩

/-- **In the old data the strand through a ball is at rest.** -/
theorem notMem_beadInterval {d : Local.Index 3} {g : Local.Index.mk 1 (cubePairIndex 1) ⟶ d}
    (hg : Local.face g ∈ cubeOld 1) (hl : Local.labelMap g 1 ≠ 0) {q : SpacePoint 0}
    (hq : q ∈ timeDomain (ballGrid.reindex (Local.vertexMap g)).intervals
      (revolutionTime (BallCuts.rate 0) (ballGrid.reindex (Local.vertexMap g)).height) Set.univ ∩
        strandTube (1 / 4) fun _ _ => 0) : q.1 2 ∉ beadInterval := by
  rintro ⟨h₁, h₂⟩
  have hl' : (0 : Fin 1) ∈ (Local.face g).2 := Local.mem_labels.2 hl
  have hmem : ∀ i j, Local.vertexMap g i j ∈ (Local.face g).1 i := fun i j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hu : ∀ x : ℝ, |x - 0| < 1 / 4 → x ^ 2 < 1 / 16 := fun x hx => by
    rw [sub_zero] at hx
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hρ := add_lt_add (hu _ hq.2.1) (hu _ hq.2.2)
  obtain ⟨h₀, ⟨h₃, h₄⟩, h₅, h₆⟩ := BallCuts.of_mem_halfPlane _ (mem_halfPlane hq.1)
  replace h₀ : 0 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 := h₀
  replace h₃ : ballGrid.cut 1 (Local.vertexMap g 1 0) q.2.1 - 1 / 4 < -q.1 2 := h₃
  replace h₄ : -q.1 2 < ballGrid.cut 1 (Local.vertexMap g 1 (Fin.last _)) q.2.1 + 1 / 4 := h₄
  replace h₅ : zigzagCut 2 (Local.vertexMap g 2 0) - 1 / 2 <
    q.1 0 ^ 2 + q.1 1 ^ 2 + cubicValue 0 1 (q.1 2) := h₅
  replace h₆ : q.1 0 ^ 2 + q.1 1 ^ 2 + cubicValue 0 1 (q.1 2) <
    zigzagCut 2 (Local.vertexMap g 2 (Fin.last _)) + 1 / 2 := h₆
  have e : cubicValue 0 1 (q.1 2) = 3 * q.1 2 ^ 2 - 2 := by
    rw [cubicValue]
    ring
  rw [e] at h₅ h₆
  have h₇ : 121 / 100 < q.1 2 ^ 2 := by nlinarith
  have h₈ : q.1 2 ^ 2 < 25 / 16 := by nlinarith
  have k₁ : ∀ n : Fin 4, ballGrid.cut 1 n q.2.1 < 0 → n = 0 ∨ n = 1 := fun n hn => by
    rw [ballGrid_cut_one] at hn
    fin_cases n <;> first | decide | exact absurd hn (by norm_num)
  have k₂ : ∀ n : Fin 4, -2 < ballGrid.cut 1 n q.2.1 → n = 2 ∨ n = 3 := fun n hn => by
    rw [ballGrid_cut_one] at hn
    fin_cases n <;> first | decide | exact absurd hn (by norm_num)
  have k₃ : ∀ n : Fin 3, zigzagCut 2 n < 7 / 2 → n = 0 ∨ n = 1 := fun n hn => by
    rw [zigzagCut_two] at hn
    fin_cases n <;> first | decide | exact absurd hn (by norm_num)
  have k₄ : ∀ n : Fin 3, 0 < zigzagCut 2 n → n = 2 := fun n hn => by
    rw [zigzagCut_two] at hn
    fin_cases n <;> first | decide | exact absurd hn (by norm_num)
  have m₁ := k₁ (Local.vertexMap g 1 0) (by linarith)
  have m₂ := k₂ (Local.vertexMap g 1 (Fin.last _)) (by linarith)
  have m₃ := k₃ (Local.vertexMap g 2 0) (by linarith)
  have m₄ := k₄ (Local.vertexMap g 2 (Fin.last _)) (by linarith)
  rcases hg with ⟨hreg, hold | hends | hends⟩
  · exact notMem_pairOld hl' (m₁.imp (fun h => h ▸ hmem 1 0) fun h => h ▸ hmem 1 0)
      (m₂.imp (fun h => h ▸ hmem 1 (Fin.last _)) fun h => h ▸ hmem 1 (Fin.last _))
      (m₃.imp (fun h => h ▸ hmem 2 0) fun h => h ▸ hmem 2 0) (m₄ ▸ hmem 2 (Fin.last _)) hold
  · have h₉ : zigzagCut 0 (Local.vertexMap g 0 0) - 1 < q.1 0 ∧
        q.1 0 < zigzagCut 0 (Local.vertexMap g 0 (Fin.last _)) + 1 := hq.1.2 0
    have h₁₀ := abs_lt.1 hq.2.1
    rw [sub_zero] at h₁₀
    have k₅ : ∀ n : Fin 2, zigzagCut 0 n < 2 → n = 0 := fun n hn => by
      rw [zigzagCut_zero] at hn
      fin_cases n <;> first | decide | exact absurd hn (by norm_num)
    have k₆ : ∀ n : Fin 2, -2 < zigzagCut 0 n → n = 1 := fun n hn => by
      rw [zigzagCut_zero] at hn
      fin_cases n <;> first | decide | exact absurd hn (by norm_num)
    have m₅ := k₅ (Local.vertexMap g 0 0) (by linarith)
    have m₆ := k₆ (Local.vertexMap g 0 (Fin.last _)) (by linarith)
    exact hends ⟨m₅ ▸ hmem 0 0, m₆ ▸ hmem 0 (Fin.last _)⟩
  · exact hends

end Supplements
