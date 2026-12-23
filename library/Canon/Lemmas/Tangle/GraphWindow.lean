import Canon.Lemmas.Tangle.GraphVelocity
import Canon.Lemmas.Tangle.WordBranches
import Canon.Lemmas.Tangle.GraphDiagram

/-!
# A window in which a tangle is two graphs over the height

In a rectangle `[a₀, a₁] × [b₀, b₁]` of the plane let the tangle lie on two graphs `x = X₁ z`,
`y = Y₁ z` and `x = X₂ z`, `y = Y₂ z`, with an immersed diagram.

* `TangleB.exists_isLevelWord_of_graphPair`: a level at which the two graphs have different
  abscissas, none over the sides of a window strictly inside, is regular in the window.
* `TangleB.isWordIn_nil_of_graphPair`: two disjoint graphs read the empty word.
* `TangleB.exists_isWordIn_cross_of_graphPair`: two graphs which meet over one point, with
  different slopes and depths, read one crossing.
-/

open scoped Topology
open Set Filter Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-- Near a point of the rectangle which lies on the first graph and whose abscissa or depth is
not that of the second graph at its height, the tangle lies on the first graph. -/
theorem eventually_fst_eq_of_graphPair {T : TangleB a c} {a₀ a₁ b₀ b₁ : ℝ} {X₁ X₂ Y₁ Y₂ : ℝ → ℝ}
    (hcover : ∀ P ∈ T.carrier, P.1 ∈ Icc a₀ a₁ → P.2.2 ∈ Icc b₀ b₁ →
      (P.1 = X₁ P.2.2 ∧ P.2.1 = Y₁ P.2.2) ∨ (P.1 = X₂ P.2.2 ∧ P.2.1 = Y₂ P.2.2))
    {Q : ℝ × ℝ × ℝ} (hQx : Q.1 ∈ Ioo a₀ a₁) (hQz : Q.2.2 ∈ Ioo b₀ b₁)
    (hsep : (ContinuousAt X₂ Q.2.2 ∧ Q.1 ≠ X₂ Q.2.2) ∨ (ContinuousAt Y₂ Q.2.2 ∧ Q.2.1 ≠ Y₂ Q.2.2)) :
    ∀ᶠ P in 𝓝 Q, P ∈ T.carrier → P.1 = X₁ P.2.2 := by
  have hfst : Tendsto (fun P : ℝ × ℝ × ℝ => P.1) (𝓝 Q) (𝓝 Q.1) := continuous_fst.continuousAt
  have hsnd : Tendsto (fun P : ℝ × ℝ × ℝ => P.2.1) (𝓝 Q) (𝓝 Q.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hz : Tendsto (fun P : ℝ × ℝ × ℝ => P.2.2) (𝓝 Q) (𝓝 Q.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hx' : ∀ᶠ P in 𝓝 Q, P.1 ∈ Ioo a₀ a₁ := hfst.eventually (Ioo_mem_nhds hQx.1 hQx.2)
  have hz' : ∀ᶠ P in 𝓝 Q, P.2.2 ∈ Ioo b₀ b₁ := hz.eventually (Ioo_mem_nhds hQz.1 hQz.2)
  have hoff : ∀ᶠ P in 𝓝 Q, ¬ (P.1 = X₂ P.2.2 ∧ P.2.1 = Y₂ P.2.2) := by
    rcases hsep with ⟨hc, hne⟩ | ⟨hc, hne⟩
    · have h1 : Tendsto (fun P : ℝ × ℝ × ℝ => X₂ P.2.2) (𝓝 Q) (𝓝 (X₂ Q.2.2)) := hc.tendsto.comp hz
      exact ((hfst.sub h1).eventually_ne (sub_ne_zero.2 hne)).mono fun P hP h =>
        hP (sub_eq_zero.2 h.1)
    · have h1 : Tendsto (fun P : ℝ × ℝ × ℝ => Y₂ P.2.2) (𝓝 Q) (𝓝 (Y₂ Q.2.2)) := hc.tendsto.comp hz
      exact ((hsnd.sub h1).eventually_ne (sub_ne_zero.2 hne)).mono fun P hP h =>
        hP (sub_eq_zero.2 h.2)
  filter_upwards [hx', hz', hoff] with P h1 h2 h3 hP
  rcases hcover P hP ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ with h | h
  · exact h.1
  · exact absurd h h3

/-- **A level of two graphs.**  In the rectangle `[a₀, a₁] × [b₀, b₁]` of the plane the tangle
lies on two graphs over `z`, and its diagram is immersed there.  A level strictly between `b₀`
and `b₁` at which the two graphs have different abscissas, none of them over the sides of a
window `x₀ ≤ x₁` strictly inside `[a₀, a₁]`, is regular in the window. -/
theorem exists_isLevelWord_of_graphPair {T : TangleB a c} {a₀ a₁ b₀ b₁ x₀ x₁ z : ℝ}
    {X₁ X₂ Y₁ Y₂ : ℝ → ℝ} (hb₀ : 0 ≤ b₀) (hb₁ : b₁ ≤ T.height) (ha₀ : a₀ < x₀) (ha₁ : x₁ < a₁)
    (hx : x₀ ≤ x₁) (hz : z ∈ Ioo b₀ b₁) (hX₁ : DifferentiableAt ℝ X₁ z)
    (hX₂ : DifferentiableAt ℝ X₂ z)
    (hcover : ∀ P ∈ T.carrier, P.1 ∈ Icc a₀ a₁ → P.2.2 ∈ Icc b₀ b₁ →
      (P.1 = X₁ P.2.2 ∧ P.2.1 = Y₁ P.2.2) ∨ (P.1 = X₂ P.2.2 ∧ P.2.1 = Y₂ P.2.2))
    (hproj : ∀ j ∈ T.jets, j.1.1 ∈ Icc a₀ a₁ → j.1.2.2 ∈ Icc b₀ b₁ → proj j.2 ≠ 0)
    (hwin₁ : X₁ z ≠ x₀ ∧ X₁ z ≠ x₁) (hwin₂ : X₂ z ≠ x₀ ∧ X₂ z ≠ x₁) (hne : X₁ z ≠ X₂ z) :
    ∃ l, T.IsLevelWord x₀ x₁ z l := by
  have hzI : z ∈ Icc b₀ b₁ := ⟨hz.1.le, hz.2.le⟩
  have hcar : ∀ j ∈ T.jets, j.1 ∈ T.carrier := fun j hj => by
    rw [T.carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  have hpt : ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ∈ Icc a₀ a₁ →
      (j.1.1 = X₁ z ∧ j.1.2.1 = Y₁ z) ∨ (j.1.1 = X₂ z ∧ j.1.2.1 = Y₂ z) := by
    intro j hj hjz hjx
    have h := hcover j.1 (hcar j hj) hjx (hjz ▸ hzI)
    rwa [hjz] at h
  have hclear : T.IsClearLevel x₀ x₁ z := by
    intro j hj hjz
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hpt j hj hjz (h ▸ ⟨ha₀.le, (hx.trans_lt ha₁).le⟩) with h' | h'
      · exact hwin₁.1 (h'.1.symm.trans h)
      · exact hwin₂.1 (h'.1.symm.trans h)
    · rcases hpt j hj hjz (h ▸ ⟨(ha₀.trans_le hx).le, ha₁.le⟩) with h' | h'
      · exact hwin₁.2 (h'.1.symm.trans h)
      · exact hwin₂.2 (h'.1.symm.trans h)
  have hpt' : ∀ j ∈ T.levelJets x₀ x₁ z,
      (j.1.1 = X₁ z ∧ j.1.2.1 = Y₁ z) ∨ (j.1.1 = X₂ z ∧ j.1.2.1 = Y₂ z) := fun j hj =>
    hpt j hj.1 hj.2.1 ⟨(ha₀.trans hj.2.2.1).le, (hj.2.2.2.trans ha₁).le⟩
  have hcover' : ∀ P ∈ T.carrier, P.1 ∈ Icc a₀ a₁ → P.2.2 ∈ Icc b₀ b₁ →
      (P.1 = X₂ P.2.2 ∧ P.2.1 = Y₂ P.2.2) ∨ (P.1 = X₁ P.2.2 ∧ P.2.1 = Y₁ P.2.2) :=
    fun P hP h1 h2 => (hcover P hP h1 h2).symm
  refine exists_isLevelWord_of_finite hclear ?_ ?_ ?_
  · refine Finite.of_finite_image
      ((Set.toFinite {(X₁ z, Y₁ z, z), (X₂ z, Y₂ z, z)}).subset ?_)
      fun j hj j' hj' e => T.jets_ext hj.1 hj'.1 e
    rintro P ⟨j, hj, rfl⟩
    rcases hpt' j hj with h | h
    · exact Or.inl (Prod.ext h.1 (Prod.ext h.2 hj.2.1))
    · exact Or.inr (Prod.ext h.1 (Prod.ext h.2 hj.2.1))
  · intro j hj h0
    have hjx : j.1.1 ∈ Ioo a₀ a₁ := ⟨ha₀.trans hj.2.2.1, hj.2.2.2.trans ha₁⟩
    have hjz : j.1.2.2 ∈ Ioo b₀ b₁ := by
      rw [hj.2.1]
      exact hz
    have h0' : 0 < j.1.2.2 := hb₀.trans_lt hjz.1
    have h1' : j.1.2.2 < T.height := hjz.2.trans_le hb₁
    have key : j.2.1 = 0 := by
      rcases hpt' j hj with h | h
      · have hev := eventually_fst_eq_of_graphPair hcover hjx hjz (Or.inl ⟨by
          rw [hj.2.1]
          exact hX₂.continuousAt, by
          rw [hj.2.1, h.1]
          exact hne⟩)
        have hd : HasDerivAt X₁ (deriv X₁ z) j.1.2.2 := by
          rw [hj.2.1]
          exact hX₁.hasDerivAt
        rw [snd_fst_eq_mul_of_eventually hj.1 h0' h1' hd hev, h0, mul_zero]
      · have hev := eventually_fst_eq_of_graphPair hcover' hjx hjz (Or.inl ⟨by
          rw [hj.2.1]
          exact hX₁.continuousAt, by
          rw [hj.2.1, h.1]
          exact hne.symm⟩)
        have hd : HasDerivAt X₂ (deriv X₂ z) j.1.2.2 := by
          rw [hj.2.1]
          exact hX₂.hasDerivAt
        rw [snd_fst_eq_mul_of_eventually hj.1 h0' h1' hd hev, h0, mul_zero]
    exact hproj j hj.1 ⟨hjx.1.le, hjx.2.le⟩ ⟨hjz.1.le, hjz.2.le⟩ (Prod.ext key h0)
  · intro j hj j' hj' hxx
    refine T.jets_ext hj.1 hj'.1 (Prod.ext hxx (Prod.ext ?_ (hj.2.1.trans hj'.2.1.symm)))
    rcases hpt' j hj with h | h <;> rcases hpt' j' hj' with h' | h'
    · rw [h.2, h'.2]
    · exact absurd (h.1.symm.trans (hxx.trans h'.1)) hne
    · exact absurd (h'.1.symm.trans (hxx.symm.trans h.1)) hne
    · rw [h.2, h'.2]

/-- **Two strands.**  Two disjoint graphs over `z` in a window: the window reads the empty
word. -/
theorem isWordIn_nil_of_graphPair {T : TangleB a c} {a₀ a₁ b₀ b₁ x₀ x₁ p q : ℝ}
    {X₁ X₂ Y₁ Y₂ : ℝ → ℝ} (hb₀ : 0 ≤ b₀) (hb₁ : b₁ ≤ T.height) (ha₀ : a₀ < x₀) (ha₁ : x₁ < a₁)
    (hx : x₀ ≤ x₁) (hp : b₀ < p) (hq : q < b₁) (hX₁ : ∀ z ∈ Icc p q, DifferentiableAt ℝ X₁ z)
    (hX₂ : ∀ z ∈ Icc p q, DifferentiableAt ℝ X₂ z)
    (hcover : ∀ P ∈ T.carrier, P.1 ∈ Icc a₀ a₁ → P.2.2 ∈ Icc b₀ b₁ →
      (P.1 = X₁ P.2.2 ∧ P.2.1 = Y₁ P.2.2) ∨ (P.1 = X₂ P.2.2 ∧ P.2.1 = Y₂ P.2.2))
    (hproj : ∀ j ∈ T.jets, j.1.1 ∈ Icc a₀ a₁ → j.1.2.2 ∈ Icc b₀ b₁ → proj j.2 ≠ 0)
    (hwin₁ : ∀ z ∈ Icc p q, X₁ z ≠ x₀ ∧ X₁ z ≠ x₁) (hwin₂ : ∀ z ∈ Icc p q, X₂ z ≠ x₀ ∧ X₂ z ≠ x₁)
    (hne : ∀ z ∈ Icc p q, X₁ z ≠ X₂ z) : T.IsWordIn x₀ x₁ p q [] [] :=
  isWordIn_of_forall₂_isLayerAt (zs := []) List.Pairwise.nil
    (fun _ hz => absurd hz List.not_mem_nil) List.Forall₂.nil fun z hz _ =>
      exists_isLevelWord_of_graphPair hb₀ hb₁ ha₀ ha₁ hx ⟨hp.trans_le hz.1, hz.2.trans_lt hq⟩
        (hX₁ z hz) (hX₂ z hz) hcover hproj (hwin₁ z hz) (hwin₂ z hz) (hne z hz)

/-- **A crossing.**  Two graphs over `z` in a window which meet over one point only, at the
level `z₀`, with different slopes and at different depths: the window reads one crossing.  The
first graph has the larger slope `dx / dz` and lies behind (`Y₂ z₀ < Y₁ z₀`), so the crossing
is `(false, s, t)`. -/
theorem exists_isWordIn_cross_of_graphPair {T : TangleB a c} {a₀ a₁ b₀ b₁ x₀ x₁ p q z₀ : ℝ}
    {X₁ X₂ Y₁ Y₂ : ℝ → ℝ} (hb₀ : 0 ≤ b₀) (hb₁ : b₁ ≤ T.height) (ha₀ : a₀ < x₀) (ha₁ : x₁ < a₁)
    (hp : b₀ < p) (hq : q < b₁) (hz₀ : z₀ ∈ Ioo p q)
    (hX₁ : ∀ z ∈ Icc p q, DifferentiableAt ℝ X₁ z) (hX₂ : ∀ z ∈ Icc p q, DifferentiableAt ℝ X₂ z)
    (hY₁ : ContinuousAt Y₁ z₀) (hY₂ : ContinuousAt Y₂ z₀)
    (hcover : ∀ P ∈ T.carrier, P.1 ∈ Icc a₀ a₁ → P.2.2 ∈ Icc b₀ b₁ →
      (P.1 = X₁ P.2.2 ∧ P.2.1 = Y₁ P.2.2) ∨ (P.1 = X₂ P.2.2 ∧ P.2.1 = Y₂ P.2.2))
    (hproj : ∀ j ∈ T.jets, j.1.1 ∈ Icc a₀ a₁ → j.1.2.2 ∈ Icc b₀ b₁ → proj j.2 ≠ 0)
    (hmem₁ : (X₁ z₀, Y₁ z₀, z₀) ∈ T.carrier) (hmem₂ : (X₂ z₀, Y₂ z₀, z₀) ∈ T.carrier)
    (hwin₁ : ∀ z ∈ Icc p q, x₀ < X₁ z ∧ X₁ z < x₁) (hwin₂ : ∀ z ∈ Icc p q, x₀ < X₂ z ∧ X₂ z < x₁)
    (hne : ∀ z ∈ Icc p q, z ≠ z₀ → X₁ z ≠ X₂ z) (heq : X₁ z₀ = X₂ z₀) (hY : Y₂ z₀ < Y₁ z₀)
    (hslope : deriv X₂ z₀ < deriv X₁ z₀) :
    ∃ s t, T.IsWordIn x₀ x₁ p q [] [⟨[], .box (false, s, t), []⟩] := by
  have hz₀I : z₀ ∈ Icc p q := ⟨hz₀.1.le, hz₀.2.le⟩
  have hx : x₀ ≤ x₁ := ((hwin₁ z₀ hz₀I).1.trans (hwin₁ z₀ hz₀I).2).le
  have hz₀b : z₀ ∈ Ioo b₀ b₁ := ⟨hp.trans hz₀.1, hz₀.2.trans hq⟩
  have hcover' : ∀ P ∈ T.carrier, P.1 ∈ Icc a₀ a₁ → P.2.2 ∈ Icc b₀ b₁ →
      (P.1 = X₂ P.2.2 ∧ P.2.1 = Y₂ P.2.2) ∨ (P.1 = X₁ P.2.2 ∧ P.2.1 = Y₁ P.2.2) :=
    fun P hP h1 h2 => (hcover P hP h1 h2).symm
  have hcar : ∀ j ∈ T.jets, j.1 ∈ T.carrier := fun j hj => by
    rw [T.carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  rw [T.carrier_eq_image_jets] at hmem₁ hmem₂
  obtain ⟨jA, hA, eA⟩ := hmem₁
  obtain ⟨jB, hB, eB⟩ := hmem₂
  have hA1 : jA.1.1 = X₁ z₀ := congrArg Prod.fst eA
  have hA2 : jA.1.2.1 = Y₁ z₀ := congrArg (fun P : ℝ × ℝ × ℝ => P.2.1) eA
  have hA3 : jA.1.2.2 = z₀ := congrArg (fun P : ℝ × ℝ × ℝ => P.2.2) eA
  have hB1 : jB.1.1 = X₂ z₀ := congrArg Prod.fst eB
  have hB2 : jB.1.2.1 = Y₂ z₀ := congrArg (fun P : ℝ × ℝ × ℝ => P.2.1) eB
  have hB3 : jB.1.2.2 = z₀ := congrArg (fun P : ℝ × ℝ × ℝ => P.2.2) eB
  have hAx : jA.1.1 ∈ Ioo a₀ a₁ := by
    rw [hA1]
    exact ⟨ha₀.trans (hwin₁ z₀ hz₀I).1, (hwin₁ z₀ hz₀I).2.trans ha₁⟩
  have hBx : jB.1.1 ∈ Ioo a₀ a₁ := by
    rw [hB1]
    exact ⟨ha₀.trans (hwin₂ z₀ hz₀I).1, (hwin₂ z₀ hz₀I).2.trans ha₁⟩
  have hAz : jA.1.2.2 ∈ Ioo b₀ b₁ := by
    rw [hA3]
    exact hz₀b
  have hBz : jB.1.2.2 ∈ Ioo b₀ b₁ := by
    rw [hB3]
    exact hz₀b
  have hAs : jA.2.1 = deriv X₁ z₀ * jA.2.2.2 := by
    refine snd_fst_eq_mul_of_eventually hA (hb₀.trans_lt hAz.1) (hAz.2.trans_le hb₁) ?_
      (eventually_fst_eq_of_graphPair hcover hAx hAz (Or.inr ⟨?_, ?_⟩))
    · rw [hA3]
      exact (hX₁ z₀ hz₀I).hasDerivAt
    · rw [hA3]
      exact hY₂
    · rw [hA3, hA2]
      exact hY.ne'
  have hBs : jB.2.1 = deriv X₂ z₀ * jB.2.2.2 := by
    refine snd_fst_eq_mul_of_eventually hB (hb₀.trans_lt hBz.1) (hBz.2.trans_le hb₁) ?_
      (eventually_fst_eq_of_graphPair hcover' hBx hBz (Or.inr ⟨?_, ?_⟩))
    · rw [hB3]
      exact (hX₂ z₀ hz₀I).hasDerivAt
    · rw [hB3]
      exact hY₁
    · rw [hB3, hB2]
      exact hY.ne
  have hAw : jA.2.2.2 ≠ 0 := fun h0 =>
    hproj jA hA ⟨hAx.1.le, hAx.2.le⟩ ⟨hAz.1.le, hAz.2.le⟩
      (Prod.ext (by rw [proj, hAs, h0, mul_zero]; rfl) h0)
  have hBw : jB.2.2.2 ≠ 0 := fun h0 =>
    hproj jB hB ⟨hBx.1.le, hBx.2.le⟩ ⟨hBz.1.le, hBz.2.le⟩
      (Prod.ext (by rw [proj, hBs, h0, mul_zero]; rfl) h0)
  have hclear : T.IsClearLevel x₀ x₁ z₀ := by
    intro j hj hjz
    have hpt : j.1.1 ∈ Icc a₀ a₁ → j.1.1 = X₁ z₀ ∨ j.1.1 = X₂ z₀ := fun hjx => by
      have h := hcover j.1 (hcar j hj) hjx
        (hjz ▸ ⟨hz₀b.1.le, hz₀b.2.le⟩)
      rw [hjz] at h
      exact h.imp And.left And.left
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hpt (h ▸ ⟨ha₀.le, (hx.trans_lt ha₁).le⟩) with h' | h'
      · exact (hwin₁ z₀ hz₀I).1.ne' (h'.symm.trans h)
      · exact (hwin₂ z₀ hz₀I).1.ne' (h'.symm.trans h)
    · rcases hpt (h ▸ ⟨(ha₀.trans_le hx).le, ha₁.le⟩) with h' | h'
      · exact (hwin₁ z₀ hz₀I).2.ne (h'.symm.trans h)
      · exact (hwin₂ z₀ hz₀I).2.ne (h'.symm.trans h)
  have hmem : ∀ j, j ∈ T.levelJets x₀ x₁ z₀ ↔ j ∈ ([] : List _) ∨ j = jA ∨ j = jB ∨
      j ∈ ([] : List _) := by
    intro j
    constructor
    · rintro ⟨hj, hjz, hj0, hj1⟩
      have h := hcover j.1 (hcar j hj)
        ⟨(ha₀.trans hj0).le, (hj1.trans ha₁).le⟩ (hjz ▸ ⟨hz₀b.1.le, hz₀b.2.le⟩)
      rw [hjz] at h
      rcases h with h | h
      · exact Or.inr (Or.inl (T.jets_ext hj hA
          (Prod.ext (h.1.trans hA1.symm) (Prod.ext (h.2.trans hA2.symm) (hjz.trans hA3.symm)))))
      · exact Or.inr (Or.inr (Or.inl (T.jets_ext hj hB
          (Prod.ext (h.1.trans hB1.symm) (Prod.ext (h.2.trans hB2.symm) (hjz.trans hB3.symm))))))
    · rintro (h | rfl | rfl | h)
      · exact absurd h List.not_mem_nil
      · exact ⟨hA, hA3, hA1 ▸ (hwin₁ z₀ hz₀I).1, hA1 ▸ (hwin₁ z₀ hz₀I).2⟩
      · exact ⟨hB, hB3, hB1 ▸ (hwin₂ z₀ hz₀I).1, hB1 ▸ (hwin₂ z₀ hz₀I).2⟩
      · exact absurd h List.not_mem_nil
  have hsl : jB.2.1 / jB.2.2.2 < jA.2.1 / jA.2.2.2 := by
    rw [hAs, hBs, mul_div_assoc, mul_div_assoc, div_self hAw, div_self hBw, mul_one, mul_one]
    exact hslope
  have hlayer : T.IsLayerAt x₀ x₁ z₀
      ⟨[], .box (false, decide (jA.2.2.2 < 0), decide (jB.2.2.2 < 0)), []⟩ :=
    isLayerAt_of_cross (jsL := []) (jsR := []) hclear hmem (hA1.trans (heq.trans hB1.symm))
      (by rw [hA2, hB2]; exact hY.ne') hAw hBw hsl
      (by rw [hA2, hB2]; simp [hY.le]) (by simp) (by simp) List.Pairwise.nil List.Pairwise.nil
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
  refine ⟨_, _, isWordIn_of_forall₂_isLayerAt (zs := [z₀]) (List.pairwise_singleton _ _)
    (fun z hz => ?_) (List.Forall₂.cons hlayer List.Forall₂.nil) fun z hz hzs => ?_⟩
  · rw [List.mem_singleton.1 hz]
    exact hz₀
  · have hzz : z ≠ z₀ := fun h => hzs (List.mem_singleton.2 h)
    exact exists_isLevelWord_of_graphPair hb₀ hb₁ ha₀ ha₁ hx
      ⟨hp.trans_le hz.1, hz.2.trans_lt hq⟩ (hX₁ z hz) (hX₂ z hz) hcover hproj
      ⟨(hwin₁ z hz).1.ne', (hwin₁ z hz).2.ne⟩ ⟨(hwin₂ z hz).1.ne', (hwin₂ z hz).2.ne⟩
      (hne z hz hzz)

end TangleB
