/-
The class of turned rectangles depends on the angles at the ends only.
-/
import Canon.Lemmas.Supplements.TurnedArcs.BallPush
import Canon.Lemmas.Supplements.TurnedArcs.Positive
import Canon.Lemmas.Supplements.TurnedArcs.Turned

/-!
# The angles at the ends

The class of the turned rectangles of a relative framed link does not depend on the pushes and on
the course of the angles, but on the angles at the two ends of every rectangle only.

## Main results

* `Supplements.TurnedArcs.exists_isPush_forall`: positive pushes for all rectangles.
* `Supplements.TurnedArcs.IsGermClass.turn_congr`: the class depends on the angles at the ends
  only.
-/

open scoped Manifold ContDiff Topology
open Set Skein

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

section Mix

variable {D₀ D₁ : ℝ × ℝ × W → W}

/-- The path of mixtures of two pushes is smooth. -/
theorem contMDiff_mixPush (h₀ : IsPush I D₀) (h₁ : IsPush I D₁) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))) I ∞
      fun p : ℝ × ℝ × ℝ × W => mixPush (fun _ => p.1) D₀ D₁ p.2 := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × ℝ × ℝ × W => p.2.1 := contMDiff_fst.comp contMDiff_snd
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × ℝ × ℝ × W => p.2.2.1 := contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))) I ∞
      fun p : ℝ × ℝ × ℝ × W => p.2.2.2 := contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)
  exact h₁.contMDiff.comp (hs.prodMk ((contMDiff_fst.mul hτ).prodMk
    (h₀.contMDiff.comp (hs.prodMk (((contMDiff_const.sub contMDiff_fst).mul hτ).prodMk hx)))))

end Mix

variable [IsManifold I ∞ W] {o : Manifold.Orientation I W} {k m : ℕ} {ξ : Fin k → ℝ → W}
  {a : Fin m → ℝ × ℝ → W} {D D' : Fin m → ℝ × ℝ × W → W} {θ θ' : Fin m → ℝ → ℝ} {η η' : ℝ}

/-- The collars can be made smaller. -/
theorem IsTurn.mono (h : IsTurn o ξ a D θ η) (h0 : 0 < η') (h1 : η' ≤ η) : IsTurn o ξ a D θ η' :=
  ⟨h0, h1.trans_lt h.lt, h.push, h.contDiff, fun j s hs => h.left j s (hs.trans h1),
    fun j s hs => h.right j s (by linarith), h.sin_left, h.sin_right, h.positive, h.ends,
    h.surjective⟩

/-- Off the collars and only there the angle is not a multiple of `π`. -/
theorem IsTurn.mem_of_sin (h : IsTurn o ξ a D θ η) {j : Fin m} {s : ℝ} (hs : Real.sin (θ j s) ≠ 0) :
    s ∈ Icc η (1 - η) := by
  constructor
  · by_contra h'
    exact hs (by rw [h.left j s (le_of_not_ge h'), h.sin_left])
  · by_contra h'
    exact hs (by rw [h.right j s (le_of_not_ge h'), h.sin_right])

/-- The rectangles can be turned with other pushes and angles which are as good. -/
theorem IsTurn.change (h : IsTurn o ξ a D θ η) (hD : ∀ j, IsPush I (D' j))
    (hθ : ∀ j, ContDiff ℝ ∞ (θ' j)) (h0 : ∀ j, ∀ s ≤ η, θ' j s = θ j 0)
    (h1 : ∀ j, ∀ s, 1 - η ≤ s → θ' j s = θ j 1)
    (hp : ∀ j, ∀ s ∈ Icc η (1 - η), Real.sin (θ' j s) ≠ 0 → IsPositiveAt o (D' j) (a j) s) :
    IsTurn o ξ a D' θ' η := by
  have e0 : ∀ j, θ' j 0 = θ j 0 := fun j => h0 j 0 h.pos.le
  have e1 : ∀ j, θ' j 1 = θ j 1 := fun j => h1 j 1 (by linarith [h.pos])
  refine ⟨h.pos, h.lt, hD, hθ, fun j s hs => by rw [h0 j s hs, e0], fun j s hs => by
    rw [h1 j s hs, e1], fun j => by rw [e0, h.sin_left], fun j => by rw [e1, h.sin_right],
    fun j s _ hs => hp j s ?_ hs, fun j => by rw [e0, e1]; exact h.ends j, h.surjective⟩
  constructor
  · by_contra h'
    exact hs (by rw [h0 j s (le_of_not_ge h'), h.sin_left])
  · by_contra h'
    exact hs (by rw [h1 j s (le_of_not_ge h'), h.sin_right])

variable [T2Space W] {N : Set W} {n : ℕ} {ζ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {R : Type*} [CommRing R] {A : Rˣ} {x : Directed.RelSkeinModule o N ξ R A}

/-- The class of the turned rectangles does not change with the pushes. -/
theorem IsGermClass.turn_congr_push (h : IsRelLinkParam I N ζ b a) (ht : IsTurn o ξ a D θ η)
    (ht' : IsTurn o ξ a D' θ η)
    (hx : IsGermClass o N ξ R A b (fun j => turnRect (D j) (θ j) (a j)) x) :
    IsGermClass o N ξ R A b (fun j => turnRect (D' j) (θ j) (a j)) x := by
  have key := IsGermClass.turn_of_family (o := o) (ξ := ξ) (N := N) (ζ := ζ) (η := η) (A := A)
    (b := fun _ => b) (a := fun _ => a) (D := fun u j => mixPush (fun _ => u) (D j) (D' j))
    (θ := fun _ => θ) (x := x) h.isRelFamily_const
    (fun j => contMDiff_mixPush (ht.push j) (ht'.push j))
    (fun j => (ht.contDiff j).comp contDiff_snd) fun u hu =>
      ht.change (fun j => (ht.push j).mixPush (ht'.push j) contDiff_const) ht.contDiff ht.left
        ht.right fun j s hs hsin => by
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨ht.pos.le.trans hs.1, hs.2.trans (by linarith [ht.pos])⟩
        have hn : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
          prod_mem_nhds (Icc_mem_nhds (by linarith [ht.pos, hs.1]) (by linarith [ht.pos, hs.2]))
            (Icc_mem_nhds (by norm_num) (by norm_num))
        exact isPositiveAt_mixPush (ht.push j) (ht'.push j) contDiff_const
          ((h.2.2.1 j).contMDiffAt hn) hu (fun _ => ht.positive j s hs' hsin)
          fun _ => ht'.positive j s hs' hsin
  simp only [mixPush_zero (ht'.push _), mixPush_one (ht.push _)] at key
  exact key hx

/-- There are pushes which move all the rectangles of a relative framed link to their positive sides
along the centre lines, off the ends. -/
theorem exists_isPush_forall (o : Manifold.Orientation I W) (hE : Module.finrank ℝ E = 3)
    (h : IsRelLinkParam I N ζ b a) (hη : 0 < η) :
    ∃ P : Fin m → ℝ × ℝ × W → W, ∀ j, IsPush I (P j) ∧
      ∀ s ∈ Icc η (1 - η), IsPositiveAt o (P j) (a j) s := by
  choose P hP using fun j => exists_isPush_isPositiveAt o hE h j hη
  exact ⟨P, hP⟩

/-- **The class of the turned rectangles depends on the angles at the ends only.** -/
theorem IsGermClass.turn_congr (hE : Module.finrank ℝ E = 3) (h : IsRelLinkParam I N ζ b a)
    (ht : IsTurn o ξ a D θ η) (ht' : IsTurn o ξ a D' θ' η') (h0 : ∀ j, θ' j 0 = θ j 0)
    (h1 : ∀ j, θ' j 1 = θ j 1)
    (hx : IsGermClass o N ξ R A b (fun j => turnRect (D j) (θ j) (a j)) x) :
    IsGermClass o N ξ R A b (fun j => turnRect (D' j) (θ' j) (a j)) x := by
  obtain ⟨δ, hδ, hδη, hδη'⟩ : ∃ δ, 0 < δ ∧ δ ≤ η ∧ δ ≤ η' :=
    ⟨min η η', lt_min ht.pos ht'.pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨P, hP⟩ := exists_isPush_forall o hE h hδ
  have ht := ht.mono hδ hδη
  have ht' := ht'.mono hδ hδη'
  have hl : ∀ j, ∀ s ≤ δ, θ' j s = θ j 0 := fun j s hs => by rw [ht'.left j s hs, h0]
  have hr : ∀ j, ∀ s, 1 - δ ≤ s → θ' j s = θ j 1 := fun j s hs => by rw [ht'.right j s hs, h1]
  -- the same pushes for both
  have hPt : IsTurn o ξ a P θ δ := ht.change (fun j => (hP j).1) ht.contDiff ht.left ht.right
    fun j s hs _ => (hP j).2 s hs
  have hPt' : IsTurn o ξ a P θ' δ := ht.change (fun j => (hP j).1) ht'.contDiff hl hr
    fun j s hs _ => (hP j).2 s hs
  have hx1 := IsGermClass.turn_congr_push h ht hPt hx
  refine IsGermClass.turn_congr_push h hPt' ht' ?_
  -- the angles change linearly
  have key := IsGermClass.turn_of_family (o := o) (ξ := ξ) (N := N) (ζ := ζ) (η := δ) (A := A)
    (b := fun _ => b) (a := fun _ => a) (D := fun _ => P)
    (θ := fun u j s => (1 - u) * θ j s + u * θ' j s) (x := x) h.isRelFamily_const
    (fun j => (hP j).1.contMDiff.comp contMDiff_snd)
    (fun j => ((contDiff_const.sub contDiff_fst).mul ((ht.contDiff j).comp contDiff_snd)).add
      (contDiff_fst.mul ((ht'.contDiff j).comp contDiff_snd)))
    fun u hu => ht.change (fun j => (hP j).1)
      (fun j => (contDiff_const.mul (ht.contDiff j)).add (contDiff_const.mul (ht'.contDiff j)))
      (fun j s hs => by rw [ht.left j s hs, hl j s hs]; ring)
      (fun j s hs => by rw [ht.right j s hs, hr j s hs]; ring) fun j s hs _ => (hP j).2 s hs
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at key
  exact key hx1

end Supplements.TurnedArcs
