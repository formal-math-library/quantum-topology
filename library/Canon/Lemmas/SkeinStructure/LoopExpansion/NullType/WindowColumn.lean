/-
The column of a tangle at a window of a node.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.BandGraphs
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowGraphs
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowPlace
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowWord

/-!
# The column at a window

Where a tangle shows the three lifted arcs of a node, placed in space by the abscissa, the depth
and a scale of the height, and nothing else, its column reads the four slabs of a window in the
state of the lift, and off the heights of the crossings the words at the bottom and at the top.

## Main definitions

* `SkeinStructure.NullType.columnWindow`: the window of a node, without strands at the sides.

## Main results

* `SkeinStructure.NullType.exists_windowColumn`: the words of the column.
-/

open Set Real Autonomous.WordCat TangleB Clasper
open scoped ContDiff

noncomputable section

namespace SkeinStructure.NullType

/-- The window of a node: the first two strands at the bottom are those of the bigon, the second
one downwards. -/
def columnWindow : Window where
  left := []
  first := false
  second := true
  third := false
  right := []
  inner := (true, false)

/-- The coordinates of the place of a point of a node. -/
theorem windowPlace_apply (σ : ℝ → ℝ) (p : ℝ × ℂ) :
    windowPlace σ p 0 = (windowCoord p).1 ∧ windowPlace σ p 1 = (windowCoord p).2.1 ∧
      windowPlace σ p 2 = σ (windowCoord p).2.2 := by
  simp [windowPlace]

/-- The abscissa of a point in the window is less than two in absolute value. -/
theorem abs_windowCoord_fst_lt {p : ℝ × ℂ} (h : InWindow p.2) :
    |(windowCoord p).1| < 39 / 20 := by
  have h1 := Complex.abs_im_le_norm (windowTurn p.2 - 1 / 2)
  rw [norm_windowTurn_sub] at h1
  simpa [windowCoord] using h1.trans_lt h.1

/-- The speed of a circle that follows a curve on an interval of angles. -/
theorem deriv_circle_eq {f : ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f) (L : ℝ × ℝ × ℝ →L[ℝ] ℝ)
    {g : ℝ → ℝ} {g' a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (he : ∀ s ∈ Icc a b, L (f (s / (2 * π))) = g s) (hg : HasDerivAt g g' t) :
    L (deriv f (t / (2 * π))) = 2 * π * g' := by
  have h1 : HasDerivAt (fun s => L (f (s / (2 * π))))
      (L ((1 / (2 * π)) • deriv f (t / (2 * π)))) t :=
    L.hasFDerivAt.comp_hasDerivAt t
      ((hf _).hasDerivAt.scomp t ((hasDerivAt_id t).div_const (2 * π)))
  have e := (uniqueDiffOn_Icc hab t ht).eq_deriv _ hg.hasDerivWithinAt
    ((h1.hasDerivWithinAt (s := Icc a b)).congr (fun s hs => (he s hs).symm) (he t ht).symm)
  rw [e, map_smul, smul_eq_mul]
  field_simp

variable {k : ℕ} {T : TangleB 0 k} {c : Fin 3 → Fin k} {o : ℝ × ℝ × ℝ} {η ζ : ℝ} {σ : ℝ → ℝ}
  {v : ℝ}

/-- The velocity of a placed core in the window. -/
theorem deriv_placed (hσ : Differentiable ℝ σ)
    (hp : ∀ i t, InWindow (nodeCore i t).2 → T.circle (c i) (t / (2 * π)) =
      (o.1 + η * windowPlace σ (windowLift i v (nodeCore i t)) 0,
        o.2.1 + ζ * windowPlace σ (windowLift i v (nodeCore i t)) 1,
        o.2.2 + η * windowPlace σ (windowLift i v (nodeCore i t)) 2))
    {i : Fin 3} {t : ℝ} (ht : InWindow (nodeCore i t).2) :
    (deriv (T.circle (c i)) (t / (2 * π))).1 =
        2 * π * (η * deriv (fun s => (windowCoord (nodeCore i s)).1) t) ∧
      (deriv (T.circle (c i)) (t / (2 * π))).2.2 =
        2 * π * (η * (deriv σ (windowHeight (nodeCore i t).2) *
          deriv (fun s => windowHeight (nodeCore i s).2) t)) := by
  obtain ⟨a, b, hab, -, -, -, hiff⟩ := exists_coreInterval i
  obtain ⟨n, hn⟩ := (hiff t).1 ht
  have hI : ∀ s ∈ Icc (a - n * (2 * π)) (b - n * (2 * π)), InWindow (nodeCore i s).2 :=
    fun s hs => (hiff s).2 ⟨n, by constructor <;> linarith [hs.1, hs.2]⟩
  have ht' : t ∈ Icc (a - n * (2 * π)) (b - n * (2 * π)) :=
    ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hd : Differentiable ℝ (T.circle (c i)) := (T.circle_contDiff _).differentiable (by simp)
  have hX := (hasDerivAt_windowCoord_nodeCore i t).differentiableAt.hasDerivAt
  have hH := (hasDerivAt_windowHeight_nodeCore i t).differentiableAt.hasDerivAt
  refine ⟨deriv_circle_eq hd (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (by linarith) ht'
    (g := fun s => o.1 + η * (windowCoord (nodeCore i s)).1)
    (fun s hs => ?_) ((hX.const_mul η).const_add _),
    deriv_circle_eq hd ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (by linarith) ht'
    (g := fun s => o.2.2 + η * σ (windowHeight (nodeCore i s).2))
    (fun s hs => ?_) ((((hσ _).hasDerivAt.comp t hH).const_mul η).const_add _)⟩
  all_goals
    simp [hp i s (hI s hs), windowPlace_apply, windowCoord, windowLift]

/-- The three lifted arcs as graphs over the height in the column. -/
theorem exists_isGraphBand {τ : Fin 3 → ℝ → ℝ} (hτ : IsCoreTime τ) (b : Bool) (hη : 0 < η)
    (hζ : 0 < ζ) (hσ : Differentiable ℝ σ) (hσ' : ∀ x, 0 < deriv σ x)
    (hbot : σ (-(33 / 25)) = -1) (htop : σ (58 / 25) = 1) (hσs : Function.Surjective σ)
    (hp : ∀ i t, InWindow (nodeCore i t).2 → T.circle (c i) (t / (2 * π)) =
      (o.1 + η * windowPlace σ (windowLift i (if b then 1 else 0) (nodeCore i t)) 0,
        o.2.1 + ζ * windowPlace σ (windowLift i (if b then 1 else 0) (nodeCore i t)) 1,
        o.2.2 + η * windowPlace σ (windowLift i (if b then 1 else 0) (nodeCore i t)) 2))
    (hc : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc (o.2.2 - η) (o.2.2 + η) → |j.1.1 - o.1| ≤ 3 * η →
      ∃ i t, InWindow (nodeCore i t).2 ∧ j.1 = T.circle (c i) (t / (2 * π))) :
    ∃ (P : Fin 3 → ℝ → ℝ × ℝ) (S : Fin 3 → ℝ → ℝ),
      IsGraphBand T (o.1 - 3 * η) (o.1 + 3 * η) (o.2.2 - η) (o.2.2 + η) P S ![false, false, true] ∧
      ∀ z ∈ Icc (o.2.2 - η) (o.2.2 + η), ∃ h ∈ Icc (-(33 / 25) : ℝ) (58 / 25),
        z = o.2.2 + η * σ h ∧ ∀ i, ((P i z).1, (P i z).2, z) ∈ range (T.circle (c i)) ∧
          P i z = (o.1 + η * (windowCoord (nodeCore i (τ i h))).1,
            o.2.1 + ζ * (windowCoord
              (windowLift i (if b then 1 else 0) (nodeCore i (τ i h)))).2.1) ∧
          S i z = deriv (fun s => (windowCoord (nodeCore i s)).1) (τ i h) /
            (deriv σ h * deriv (fun s => windowHeight (nodeCore i s).2) (τ i h)) := by
  set v : ℝ := if b then 1 else 0 with hv
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσ'
  let g : ℝ → ℝ := fun z => Function.surjInv hσs ((z - o.2.2) / η)
  have hg : ∀ z ∈ Icc (o.2.2 - η) (o.2.2 + η),
      g z ∈ Icc (-(33 / 25) : ℝ) (58 / 25) ∧ z = o.2.2 + η * σ (g z) := fun z hz => by
    have e : σ (g z) = (z - o.2.2) / η := Function.surjInv_eq hσs _
    refine ⟨⟨hmono.le_iff_le.1 ?_, hmono.le_iff_le.1 ?_⟩, by rw [e]; field_simp; ring⟩
    · rw [e, hbot, le_div_iff₀ hη]; linarith [hz.1]
    · rw [e, htop, div_le_iff₀ hη]; linarith [hz.2]
  let P : Fin 3 → ℝ → ℝ × ℝ := fun i z => (o.1 + η * (windowCoord (nodeCore i (τ i (g z)))).1,
    o.2.1 + ζ * (windowCoord (windowLift i v (nodeCore i (τ i (g z))))).2.1)
  let S : Fin 3 → ℝ → ℝ := fun i z =>
    deriv (fun s => (windowCoord (nodeCore i s)).1) (τ i (g z)) /
      (deriv σ (g z) * deriv (fun s => windowHeight (nodeCore i s).2) (τ i (g z)))
  -- the circle passes the graph
  have hat : ∀ z ∈ Icc (o.2.2 - η) (o.2.2 + η), ∀ i,
      T.circle (c i) (τ i (g z) / (2 * π)) = ((P i z).1, (P i z).2, z) := fun z hz i => by
    obtain ⟨hw, hH⟩ := hτ.spec i _ (hg z hz).1
    rw [hp i _ hw]
    simp only [windowPlace_apply]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [windowCoord, windowLift, hH]
    exact (hg z hz).2.symm
  have hjet : ∀ z, ∀ i, (T.circle (c i) (τ i (g z) / (2 * π)),
      deriv (T.circle (c i)) (τ i (g z) / (2 * π))) ∈ T.jets := fun z i => Or.inr ⟨_, _, rfl⟩
  refine ⟨P, S, ⟨fun z hz i => ?_, fun z hz i => ⟨_, hjet z i, hat z hz i⟩,
    fun z hz j hj hjz hjx => ?_, fun z hz i l e => ?_⟩,
    fun z hz => ⟨g z, (hg z hz).1, (hg z hz).2, fun i => ⟨⟨_, hat z hz i⟩, rfl, rfl⟩⟩⟩
  · have h := abs_lt.1 (abs_windowCoord_fst_lt (hτ.spec i _ (hg z hz).1).1)
    simp only [P]
    constructor <;> nlinarith [h.1, h.2]
  · obtain ⟨i, t, ht, e⟩ := hc j hj (hjz ▸ hz)
      (abs_le.2 ⟨by linarith [hjx.1], by linarith [hjx.2]⟩)
    have hz' : windowHeight (nodeCore i t).2 = g z := by
      refine hmono.injective (mul_left_cancel₀ hη.ne' (add_left_cancel (a := o.2.2) ?_))
      rw [← (hg z hz).2, ← hjz, e, hp i t ht]
      simp [windowPlace_apply, windowCoord, windowLift]
    have hej : j.1 = ((P i z).1, (P i z).2, z) := by
      rw [← hat z hz i, e, hp i t ht, hp i _ (hτ.spec i _ (hg z hz).1).1, hτ.nodeCore_eq ht, hz']
    obtain rfl : j = _ := T.jets_ext hj (hjet z i) (by rw [hej]; exact (hat z hz i).symm)
    obtain ⟨hw, hH⟩ := hτ.spec i _ (hg z hz).1
    obtain ⟨d1, d2⟩ := deriv_placed hσ hp hw
    have hs := coreSign_mul_deriv_pos hw.1
    have hA := hσ' (g z)
    rw [hH] at d2
    refine ⟨i, hej, ?_⟩
    dsimp only
    rw [d1, d2]
    refine ⟨?_, ?_, ?_⟩
    · have := right_ne_zero_of_mul hs.ne'
      positivity
    · fin_cases i <;> simp [coreSign] at hs <;>
        simp [mul_neg_iff, pi_pos, hη, hA, hs, hs.le, hη.le, pi_pos.le, hA.le]
    · simp only [S]
      rw [mul_div_mul_left _ _ (by positivity : (2 * π) ≠ 0), mul_div_mul_left _ _ hη.ne']
  · simp only [P, Prod.mk.injEq, add_right_inj, mul_right_inj' hη.ne',
      mul_right_inj' hζ.ne'] at e
    obtain h | ⟨q, hq, hp' | hp'⟩ := hτ.meet (hg z hz).1 e.1
    · exact h
    all_goals
      have hw := hτ.windowTurn_crossHeight q
      rw [hp', ← hq] at hw
      have := (crossDepth hp' hw.1 hw.2 b).1
    · exact absurd e.2 this
    · exact absurd e.2.symm this

/-- **The column at a window.**  A tangle that shows the lifted arcs of a node at the place `o`,
squeezed by `η` and `ζ` and with the heights in the scale `σ`, reads there the words at the bottom
and at the top of the window off the crossings, and its four slabs in the state of the lift; at
the bottom the cores pass in the order `0`, `2`, `1` from the left. -/
theorem exists_windowColumn (T : TangleB 0 k) (c : Fin 3 → Fin k) (b : Bool) (o : ℝ × ℝ × ℝ)
    (hη : 0 < η) (hζ : 0 < ζ) (hσ : Differentiable ℝ σ) (hσ' : ∀ x, 0 < deriv σ x)
    (hσs : Function.Surjective σ) (hbot : σ (-(33 / 25)) = -1) (htop : σ (58 / 25) = 1)
    (hp : ∀ i t, InWindow (nodeCore i t).2 → T.circle (c i) (t / (2 * π)) =
      (o.1 + η * windowPlace σ (windowLift i (if b then 1 else 0) (nodeCore i t)) 0,
        o.2.1 + ζ * windowPlace σ (windowLift i (if b then 1 else 0) (nodeCore i t)) 1,
        o.2.2 + η * windowPlace σ (windowLift i (if b then 1 else 0) (nodeCore i t)) 2))
    (hc : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc (o.2.2 - η) (o.2.2 + η) → |j.1.1 - o.1| ≤ 3 * η →
      ∃ i t, InWindow (nodeCore i t).2 ∧ j.1 = T.circle (c i) (t / (2 * π))) :
    (∀ z ∈ Icc (o.2.2 - η) (o.2.2 + η),
      (z ≤ o.2.2 + η * σ (-(131 / 100)) →
        T.IsLevelWord (o.1 - 3 * η) (o.1 + 3 * η) z columnWindow.bot) ∧
      (o.2.2 + η * σ (231 / 100) ≤ z →
        T.IsLevelWord (o.1 - 3 * η) (o.1 + 3 * η) z columnWindow.top)) ∧
    T.IsWordIn (o.1 - 3 * η) (o.1 + 3 * η) (o.2.2 - η) (o.2.2 + η) [] (columnWindow.slabs b) ∧
    ∀ z ∈ Icc (o.2.2 - η) (o.2.2 + η * σ (-(131 / 100))),
      ∃ p : Fin 3 → ℝ × ℝ × ℝ, StrictMono (fun j => (p j).1) ∧
        ∀ j, p j ∈ range (T.circle (c (![0, 2, 1] j))) ∧ (p j).2.2 = z ∧
          (p j).1 ∈ Ioo (o.1 - 3 * η) (o.1 + 3 * η) := by
  obtain ⟨τ, hτ⟩ := exists_isCoreTime
  obtain ⟨P, S, hband, hP⟩ := exists_isGraphBand hτ b hη hζ hσ hσ' hbot htop hσs hp hc
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσ'
  have hx₀₁ : o.1 - 3 * η ≤ o.1 + 3 * η := by linarith
  have hlt : ∀ {i l : Fin 3} {h : ℝ},
      (windowCoord (nodeCore i (τ i h))).1 < (windowCoord (nodeCore l (τ l h))).1 →
      o.1 + η * (windowCoord (nodeCore i (τ i h))).1 <
        o.1 + η * (windowCoord (nodeCore l (τ l h))).1 :=
    fun h' => by linarith [mul_lt_mul_of_pos_left h' hη]
  have hm : StrictMono crossHeight := strictMono_windowShear_crossPoint
  have hbelow : ∀ z ∈ Icc (o.2.2 - η) (o.2.2 + η), z ≤ o.2.2 + η * σ (-(131 / 100)) →
      (P 0 z).1 < (P 2 z).1 ∧ (P 2 z).1 < (P 1 z).1 := fun z hz hle => by
    obtain ⟨h, hh, hzh, hPz⟩ := hP z hz
    have hh' : ∀ i, h < crossHeight i := fun i => by
      refine lt_of_le_of_lt (hmono.le_iff_le.1 ?_) (crossHeight_mem i).1.1
      exact le_of_mul_le_mul_left (by linarith) hη
    rw [(hPz 0).2.1, (hPz 1).2.1, (hPz 2).2.1]
    exact ⟨hlt ((hτ.order_fst_snd hh).1 (hh' 0)), hlt ((hτ.order_snd_third hh).1 (hh' 2))⟩
  refine ⟨fun z hz => ⟨fun hle => ?_, fun hge => ?_⟩, ?_, fun z hz => ?_⟩
  · obtain ⟨h02, h21⟩ := hbelow z hz hle
    simpa [columnWindow, Window.bot] using hband.isLevelWord hz hx₀₁ (σ := [0, 2, 1])
      (by simp [h02, h21, h02.trans h21]) (fun i => by fin_cases i <;> simp)
  · obtain ⟨h, hh, hzh, hPz⟩ := hP z hz
    have hh' : ∀ i, crossHeight i < h := fun i => by
      refine lt_of_lt_of_le (crossHeight_mem i).1.2 (hmono.le_iff_le.1 ?_)
      exact le_of_mul_le_mul_left (by linarith) hη
    have h10 : (P 1 z).1 < (P 0 z).1 := by
      rw [(hPz 1).2.1, (hPz 0).2.1]; exact hlt ((hτ.order_fst_third hh).2 (hh' 1))
    have h02 : (P 0 z).1 < (P 2 z).1 := by
      rw [(hPz 0).2.1, (hPz 2).2.1]; exact hlt ((hτ.order_fst_snd hh).2.2 (hh' 3))
    simpa [columnWindow, Window.top] using hband.isLevelWord hz hx₀₁ (σ := [1, 0, 2])
      (by simp [h10, h02, h10.trans h02]) (fun i => by fin_cases i <;> simp)
  · let L : Fin 4 → List (Fin 3) := ![[], [2], [], [1]]
    let R : Fin 4 → List (Fin 3) := ![[1], [], [0], []]
    let E : List (GraphCrossing 3) := List.ofFn fun i : Fin 4 =>
      ⟨o.2.2 + η * σ (crossHeight i), (crossPair i).1, (crossPair i).2, L i, R i⟩
    have hz : ∀ i, o.2.2 - η < o.2.2 + η * σ (crossHeight i) ∧
        o.2.2 + η * σ (crossHeight i) < o.2.2 + η := fun i => by
      obtain ⟨⟨h0, h1⟩, -⟩ := crossHeight_mem i
      have a := hmono (show -(33 / 25) < crossHeight i by linarith)
      have a' := hmono (show crossHeight i < 58 / 25 by linarith)
      rw [hbot] at a
      rw [htop] at a'
      constructor <;> nlinarith
    have hh : ∀ i, ∀ m, ((P m (o.2.2 + η * σ (crossHeight i))) =
        (o.1 + η * (windowCoord (nodeCore m (τ m (crossHeight i)))).1,
          o.2.1 + ζ * (windowCoord (windowLift m (if b then 1 else 0)
            (nodeCore m (τ m (crossHeight i))))).2.1)) ∧
        S m (o.2.2 + η * σ (crossHeight i)) =
          deriv (fun s => (windowCoord (nodeCore m s)).1) (τ m (crossHeight i)) /
            (deriv σ (crossHeight i) *
              deriv (fun s => windowHeight (nodeCore m s).2) (τ m (crossHeight i))) := fun i m => by
      obtain ⟨h, -, e, hPz⟩ := hP _ ⟨(hz i).1.le, (hz i).2.le⟩
      obtain rfl : crossHeight i = h :=
        hmono.injective (mul_left_cancel₀ hη.ne' (add_left_cancel e))
      exact (hPz m).2
    -- the third strand at a crossing
    have n1 := hm (show (0 : Fin 4) < 1 by decide)
    have n2 := hm (show (1 : Fin 4) < 2 by decide)
    have n3 := hm (show (2 : Fin 4) < 3 by decide)
    have a0 := (hτ.order_fst_third (crossHeight_mem 0).2).1 n1
    have a1 := (hτ.order_fst_snd (crossHeight_mem 1).2).2.1 n1 (n2.trans n3)
    have a2 := (hτ.order_fst_snd (crossHeight_mem 2).2).2.1 (n1.trans n2) n3
    have a3 := (hτ.order_snd_third (crossHeight_mem 3).2).2 n3
    -- the kinds and the slopes
    have hkind : ∀ i, decide ((P (crossPair i).1 (o.2.2 + η * σ (crossHeight i))).2 <
        (P (crossPair i).2 (o.2.2 + η * σ (crossHeight i))).2) = crossFront b i := fun i => by
      have hw := hτ.windowTurn_crossHeight i
      rw [(hh i _).1, (hh i _).1, Bool.eq_iff_iff, decide_eq_true_iff,
        (crossDepth (Prod.mk.eta).symm hw.1 hw.2 b).2]
      exact (add_lt_add_iff_left _).trans (mul_lt_mul_iff_of_pos_left hζ)
    have := hband.isWordIn hx₀₁ E ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · convert this using 1
      simp only [E, List.map_ofFn, Function.comp_def, hkind]
      simp [List.ofFn_succ, L, R, crossPair, crossFront, columnWindow, Window.slabs]
    · exact List.pairwise_ofFn.2 fun i l hil =>
        add_lt_add_right (mul_lt_mul_of_pos_left (hmono (hm hil)) hη) _
    all_goals simp only [E, List.forall_mem_ofFn_iff]
    · exact hz
    · intro i
      have hw := hτ.windowTurn_crossHeight i
      have hs := crossSlope_lt (Prod.mk.eta).symm hw.1 hw.2
      rw [(hh i _).1, (hh i _).1, (hh i _).2, (hh i _).2]
      refine ⟨by rw [hτ.fst_crossHeight (Prod.mk.eta).symm], fun e => ?_, ?_⟩
      · exact (crossDepth (Prod.mk.eta).symm hw.1 hw.2 b).1
          (mul_left_cancel₀ hζ.ne' (add_left_cancel e))
      · simp only [mul_comm (deriv σ _), ← div_div]
        exact div_lt_div_of_pos_right hs (hσ' _)
    · intro i m e
      rw [(hh i _).1, (hh i _).1] at e
      obtain h | ⟨q, hq, hpq⟩ := hτ.meet (crossHeight_mem i).2
        (mul_left_cancel₀ hη.ne' (add_left_cancel e))
      · exact Or.inl h
      · obtain rfl := hm.injective hq
        exact hpq.imp (fun h => (congrArg Prod.fst h).symm) fun h => (congrArg Prod.snd h).symm
    · intro i
      refine ⟨by fin_cases i <;> simp [L], fun m => ?_⟩
      have e := hτ.fst_crossHeight (i := i) (Prod.mk.eta).symm
      rw [(hh i _).1, (hh i _).1]
      simp only [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left hη]
      fin_cases i <;> fin_cases m <;> simp [L, crossPair] at e ⊢ <;> linarith
    · intro i
      refine ⟨by fin_cases i <;> simp [R], fun m => ?_⟩
      have e := hτ.fst_crossHeight (i := i) (Prod.mk.eta).symm
      rw [(hh i _).1, (hh i _).1]
      simp only [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left hη]
      fin_cases i <;> fin_cases m <;> simp [R, crossPair] at e ⊢ <;> linarith
    · intro z hz hn i l e
      obtain ⟨h, hh', hzh, hPz⟩ := hP z hz
      rw [(hPz i).2.1, (hPz l).2.1] at e
      obtain h' | ⟨q, hq, -⟩ := hτ.meet hh' (mul_left_cancel₀ hη.ne' (add_left_cancel e))
      · exact h'
      · exact absurd (by rw [hzh, hq]) (hn q)
  · have hle : o.2.2 + η * σ (-(131 / 100)) ≤ o.2.2 + η := by
      have := hmono (show -(131 / 100) < (58 / 25 : ℝ) by norm_num)
      rw [htop] at this
      nlinarith
    obtain ⟨h02, h21⟩ := hbelow z ⟨hz.1, hz.2.trans hle⟩ hz.2
    obtain ⟨h, hh, hzh, hPz⟩ := hP z ⟨hz.1, hz.2.trans hle⟩
    refine ⟨fun j => ((P (![0, 2, 1] j) z).1, (P (![0, 2, 1] j) z).2, z),
      Fin.strictMono_iff_lt_succ.2 fun j => ?_,
      fun j => ⟨(hPz _).1, rfl, hband.inside z ⟨hz.1, hz.2.trans hle⟩ _⟩⟩
    fin_cases j <;> simpa

end SkeinStructure.NullType

end
