import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Avoidance

/-!
# Moving points cut off at a stage

A congruence of isotopies off the pole is asked to hold between isotopies joined off the pole, and
between a loop of rotations of one link and the isotopy at rest. An isotopy turned along a moving
point up to a stage, and along a connector there, does not depend on the connector up to it.

## Main results

* `SphereIsotopy.IsOffCongruence.rel_connector`.
-/

noncomputable section

open scoped ContDiff Topology
open Function Set Filter
open Real (smoothTransition)

namespace Canon

open SphereTurn

namespace SphereIsotopy

/-- A relation between isotopies off the pole that is an equivalence, is kept by composites,
contains isotopy off the pole and forgets the rotations of a link at rest. -/
structure IsOffCongruence (r : ∀ L L', SphereIsotopy L L' → SphereIsotopy L L' → Prop) : Prop where
  symm : ∀ {L L'} {f g : SphereIsotopy L L'}, r L L' f g → r L L' g f
  trans : ∀ {L L'} {f g h : SphereIsotopy L L'}, r L L' f g → r L L' g h → r L L' f h
  of_isIsotopicOff : ∀ {L L'} {f g : SphereIsotopy L L'}, f.IsIsotopicOff g → r L L' f g
  congr_left : ∀ {L L' L''} {f : SphereIsotopy L L'} {g g' : SphereIsotopy L' L''},
    f.AvoidsPole → g.AvoidsPole → g'.AvoidsPole → r L' L'' g g' →
      r L L'' (f.trans g) (f.trans g')
  congr_right : ∀ {L L' L''} {f f' : SphereIsotopy L L'} {g : SphereIsotopy L' L''},
    f.AvoidsPole → f'.AvoidsPole → g.AvoidsPole → r L L' f f' →
      r L L'' (f.trans g) (f'.trans g)
  turn_refl : ∀ {L} {p : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hp : (SphereIsotopy.refl L).IsPolePath p), L.AvoidsPole →
      r L L ((SphereIsotopy.refl L).turn hp.toIsRestingPath) (.refl L)

variable {L₀ L₁ : SphereLink} (f : SphereIsotopy L₀ L₁)

theorem AvoidsPole.right {f : SphereIsotopy L₀ L₁} (h : f.AvoidsPole) : L₁.AvoidsPole :=
  fun j t => by
  obtain ⟨i, rfl⟩ := f.component.surjective j
  obtain ⟨t', rfl⟩ := (f.reparam i).surjective t
  exact f.final_eq i 1 t' le_rfl ▸ h i 1 t'

/-- The link of a stage. -/
def stage (c : ℝ) : SphereLink where
  numComponents := L₀.numComponents
  curve i := f.curve i c
  norm_curve i := f.norm_curve i c
  smooth i := (f.smooth i).comp (contDiff_const.prodMk contDiff_id)
  periodic i := f.periodic i c
  deriv_ne_zero i := f.deriv_ne_zero i c
  eq_imp i j := f.eq_imp i j c

/-- The isotopy up to the time `c`, run in the first half of the time. -/
def beforeStage (c : ℝ) : SphereIsotopy L₀ (f.stage c) where
  curve i s := f.curve i (c * smoothTransition (2 * s))
  norm_curve i s := f.norm_curve i _
  smooth i := (f.smooth i).comp ((contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_fst))).prodMk contDiff_snd)
  periodic i s := f.periodic i _
  deriv_ne_zero i s := f.deriv_ne_zero i _
  eq_imp i j s := f.eq_imp i j _
  start_eq i s hs := by
    rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, f.start_eq i 0 le_rfl]
  component := Equiv.refl _
  reparam _ := .id
  final_eq i s t hs := by
    rw [smoothTransition.one_of_one_le (by linarith), mul_one]
    rfl

/-- The isotopy from the time `c`. -/
def afterStage (c : ℝ) : SphereIsotopy (f.stage c) L₁ where
  curve i s := f.curve i (c + (1 - c) * smoothTransition s)
  norm_curve i s := f.norm_curve i _
  smooth i := (f.smooth i).comp (((contDiff_const (c := c)).add ((contDiff_const (c := 1 - c)).mul
    (smoothTransition.contDiff.comp contDiff_fst))).prodMk contDiff_snd)
  periodic i s := f.periodic i _
  deriv_ne_zero i s := f.deriv_ne_zero i _
  eq_imp i j s := f.eq_imp i j _
  start_eq i s hs := by
    rw [smoothTransition.zero_of_nonpos hs, mul_zero, add_zero]
    rfl
  component := f.component
  reparam := f.reparam
  final_eq i s t hs := by
    rw [smoothTransition.one_of_one_le hs, mul_one, add_sub_cancel]
    exact f.final_eq i 1 t le_rfl

/-- The moving point `γ` goes, off the stage at the time `c`, from `p c` to the pole. -/
structure IsConnector (p : ℝ → EuclideanSpace ℝ (Fin 4)) (c : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop where
  smooth : ContDiff ℝ ∞ γ
  norm_eq : ∀ x, ‖γ x‖ = 1
  eq_of_nonpos : ∀ x, x ≤ 0 → γ x = p c
  eq_of_one_le : ∀ x, 1 ≤ x → γ x = pole
  ne_curve : ∀ x i t, f.curve i c t ≠ γ x

/-- Times of going to a stage, along a connector there and on: smooth functions such that the
connector is used only at the stage, and is done before going on. -/
structure Phases where
  /-- The progress to the stage. -/
  A : ℝ → ℝ
  /-- The progress along the connector. -/
  G : ℝ → ℝ
  /-- The progress from the stage. -/
  B : ℝ → ℝ
  smoothA : ContDiff ℝ ∞ A
  smoothG : ContDiff ℝ ∞ G
  smoothB : ContDiff ℝ ∞ B
  zeroA : ∀ s, s ≤ 0 → A s = 0
  oneA : ∀ s, 1 / 4 ≤ s → A s = 1
  zeroG : ∀ s, s ≤ 1 / 4 → G s = 0
  oneG : ∀ s, 3 / 4 ≤ s → G s = 1
  zeroB : ∀ s, s ≤ 3 / 4 → B s = 0
  oneB : ∀ s, 1 ≤ s → B s = 1

namespace Phases

/-- The times between two choices. -/
def mix (P Q : Phases) (a : ℝ) : Phases where
  A s := (1 - a) * P.A s + a * Q.A s
  G s := (1 - a) * P.G s + a * Q.G s
  B s := (1 - a) * P.B s + a * Q.B s
  smoothA := (contDiff_const.mul P.smoothA).add (contDiff_const.mul Q.smoothA)
  smoothG := (contDiff_const.mul P.smoothG).add (contDiff_const.mul Q.smoothG)
  smoothB := (contDiff_const.mul P.smoothB).add (contDiff_const.mul Q.smoothB)
  zeroA s hs := by rw [P.zeroA s hs, Q.zeroA s hs]; ring
  oneA s hs := by rw [P.oneA s hs, Q.oneA s hs]; ring
  zeroG s hs := by rw [P.zeroG s hs, Q.zeroG s hs]; ring
  oneG s hs := by rw [P.oneG s hs, Q.oneG s hs]; ring
  zeroB s hs := by rw [P.zeroB s hs, Q.zeroB s hs]; ring
  oneB s hs := by rw [P.oneB s hs, Q.oneB s hs]; ring

/-- The standard times. -/
def standard : Phases where
  A s := smoothTransition (4 * s)
  G s := smoothTransition (4 * s - 1)
  B s := smoothTransition (4 * s - 3)
  smoothA := smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  smoothG := smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  smoothB := smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  zeroA s hs := smoothTransition.zero_of_nonpos (by linarith)
  oneA s hs := smoothTransition.one_of_one_le (by linarith)
  zeroG s hs := smoothTransition.zero_of_nonpos (by linarith)
  oneG s hs := smoothTransition.one_of_one_le (by linarith)
  zeroB s hs := smoothTransition.zero_of_nonpos (by linarith)
  oneB s hs := smoothTransition.one_of_one_le (by linarith)

/-- The times of a loop at the stage: the connector is used late. -/
def late : Phases :=
  { standard with
    G := fun s => smoothTransition (8 * s - 5)
    smoothG := smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    zeroG := fun s hs => smoothTransition.zero_of_nonpos (by linarith)
    oneG := fun s hs => smoothTransition.one_of_one_le (by linarith) }

end Phases

/-- How far out and back along a connector a loop at a stage has gone. -/
def excursion (s : ℝ) : ℝ := smoothTransition (4 * s - 1) * (1 - smoothTransition (8 * s - 4))

theorem excursion_of_le {s : ℝ} (h : s ≤ 1 / 4) : excursion s = 0 := by
  simp [excursion, smoothTransition.zero_of_nonpos (show 4 * s - 1 ≤ 0 by linarith)]

theorem excursion_of_ge {s : ℝ} (h : 5 / 8 ≤ s) : excursion s = 0 := by
  simp [excursion, smoothTransition.one_of_one_le (show 1 ≤ 8 * s - 4 by linarith)]

theorem contDiff_excursion : ContDiff ℝ ∞ excursion :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_const.sub
      (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

variable {f}

section

variable (P : Phases) {p γ γ' : ℝ → EuclideanSpace ℝ (Fin 4)} {c : ℝ}

/-- The times of the isotopy that goes to the stage and on. -/
def phaseTime (c : ℝ) (s : ℝ) : ℝ := c * P.A s + (1 - c) * P.B s

/-- The moving point that follows `p` to the stage, then makes the excursion of size `a` along `γ`
and then follows `γ'` to the pole. -/
def phasePath (p γ γ' : ℝ → EuclideanSpace ℝ (Fin 4)) (c a s : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  p (c * P.A s) + (γ (a * excursion s) - p c) + (γ' (P.G s) - p c)

theorem contDiff_phaseTime : ContDiff ℝ ∞ (phaseTime P c) :=
  (contDiff_const.mul P.smoothA).add (contDiff_const.mul P.smoothB)

theorem phaseTime_of_nonpos (c : ℝ) {s : ℝ} (hs : s ≤ 0) : phaseTime P c s ≤ 0 := by
  simp [phaseTime, P.zeroA s hs, P.zeroB s (by linarith)]

theorem one_le_phaseTime (c : ℝ) {s : ℝ} (hs : 1 ≤ s) : 1 ≤ phaseTime P c s := by
  simp [phaseTime, P.oneA s (by linarith), P.oneB s hs]

/-- The isotopy run at the times of the phases. -/
def phased (f : SphereIsotopy L₀ L₁) (c : ℝ) : SphereIsotopy L₀ L₁ :=
  f.retime (phaseTime P c) (contDiff_phaseTime P) (fun _ => phaseTime_of_nonpos P c)
    fun _ => one_le_phaseTime P c

/-- The moving point of the phases misses the isotopy run at their times, if the excursion along
`γ` is done before `γ'` starts. -/
theorem isPolePath_phase (hp : f.IsPolePath p) (hf : f.AvoidsPole) (hγ : f.IsConnector p c γ)
    (hγ' : f.IsConnector p c γ') {a : ℝ} (hsep : ∀ s, a * excursion s = 0 ∨ P.G s = 0) :
    (phased P f c).IsPolePath (phasePath P p γ γ' c a) := by
  have hlow : ∀ s, s ≤ 1 / 4 → phasePath P p γ γ' c a s = p (c * P.A s) ∧
      phaseTime P c s = c * P.A s := fun s hs => by
    simp [phasePath, phaseTime, excursion_of_le hs, P.zeroG s hs, P.zeroB s (by linarith),
      hγ.eq_of_nonpos 0 le_rfl, hγ'.eq_of_nonpos 0 le_rfl]
  have hhigh : ∀ s, 3 / 4 ≤ s → phasePath P p γ γ' c a s = pole := fun s hs => by
    simp [phasePath, P.oneA s (by linarith), excursion_of_ge (show 5 / 8 ≤ s by linarith),
      P.oneG s hs, hγ.eq_of_nonpos 0 le_rfl, hγ'.eq_of_one_le 1 le_rfl]
  have hmid : ∀ s, 1 / 4 ≤ s → s ≤ 3 / 4 → phaseTime P c s = c ∧
      (phasePath P p γ γ' c a s = γ (a * excursion s) ∨
        phasePath P p γ γ' c a s = γ' (P.G s)) := fun s hs hs' => by
    refine ⟨by simp [phaseTime, P.oneA s hs, P.zeroB s hs'], ?_⟩
    rcases hsep s with h | h
    · exact .inr (by simp [phasePath, P.oneA s hs, h, hγ.eq_of_nonpos 0 le_rfl])
    · exact .inl (by simp [phasePath, P.oneA s hs, h, hγ'.eq_of_nonpos 0 le_rfl])
  refine ⟨⟨?_, fun s => ?_, fun s hs => ?_, fun s hs => hhigh s (by linarith)⟩, fun i s t => ?_⟩
  · exact (((hp.smooth.comp (contDiff_const.mul P.smoothA)).add
      ((hγ.smooth.comp (contDiff_const.mul contDiff_excursion)).sub contDiff_const))).add
        ((hγ'.smooth.comp P.smoothG).sub contDiff_const)
  · rcases le_total s (1 / 4) with h | h
    · rw [(hlow s h).1]; exact hp.norm_eq _
    rcases le_total s (3 / 4) with h' | h'
    · rcases (hmid s h h').2 with e | e <;> rw [e]
      exacts [hγ.norm_eq _, hγ'.norm_eq _]
    · rw [hhigh s h']; exact norm_pole
  · rw [(hlow s (by linarith)).1, P.zeroA s hs, mul_zero, hp.eq_of_nonpos 0 le_rfl]
  · show f.curve i (phaseTime P c s) t ≠ _
    rcases le_total s (1 / 4) with h | h
    · rw [(hlow s h).1, (hlow s h).2]; exact hp.ne_curve i _ t
    rcases le_total s (3 / 4) with h' | h'
    · rw [(hmid s h h').1]
      rcases (hmid s h h').2 with e | e <;> rw [e]
      exacts [hγ.ne_curve _ i t, hγ'.ne_curve _ i t]
    · rw [hhigh s h']; exact hf i _ t

end

/-- The isotopy turned along `p` up to the time `c` and along a connector there. -/
abbrev truncated {p γ : ℝ → EuclideanSpace ℝ (Fin 4)} {c : ℝ} (hp : f.IsPolePath p)
    (hf : f.AvoidsPole) (hγ : f.IsConnector p c γ) : SphereIsotopy L₀ L₁ :=
  (phased Phases.standard f c).turn (isPolePath_phase Phases.standard hp hf hγ hγ (a := 0)
    fun _ => .inl (zero_mul _)).toIsRestingPath

variable {r : ∀ L L', SphereIsotopy L L' → SphereIsotopy L L' → Prop}

namespace IsOffCongruence

variable (hr : IsOffCongruence r) {p γ γ' : ℝ → EuclideanSpace ℝ (Fin 4)} {c : ℝ}
  (hp : f.IsPolePath p) (hf : f.AvoidsPole)

include hr

theorem of_curve_eq {L L' : SphereLink} {g h : SphereIsotopy L L'} (hg : g.AvoidsPole)
    (e : g.curve = h.curve) : r L L' g h :=
  hr.of_isIsotopicOff (.of_curve_eq e hg)

include hp hf

/-- The connector at the stage does not matter: two differ by rotations of the stage. -/
theorem rel_connector (hγ : f.IsConnector p c γ) (hγ' : f.IsConnector p c γ') :
    r L₀ L₁ (truncated hp hf hγ') (truncated hp hf hγ) := by
  have hpath := fun (P : Phases) (δ δ' : ℝ → EuclideanSpace ℝ (Fin 4))
      (h : f.IsConnector p c δ) (h' : f.IsConnector p c δ') (a : ℝ)
      (hs : ∀ s, a * excursion s = 0 ∨ P.G s = 0) => isPolePath_phase P hp hf h h' hs
  have hlate : ∀ a s, a * excursion s = 0 ∨ Phases.late.G s = 0 := fun a s => by
    rcases le_total s (5 / 8) with h | h
    · exact .inr (smoothTransition.zero_of_nonpos (by linarith))
    · exact .inl (by rw [excursion_of_ge h, mul_zero])
  -- the connector moved late
  have h₁ : r L₀ L₁ (truncated hp hf hγ') ((phased Phases.late f c).turn
      (hpath Phases.late γ γ' hγ hγ' 0 (hlate 0)).toIsRestingPath) := by
    let Q : ℝ → Phases := fun u => Phases.standard.mix .late (smoothTransition u)
    have hQ : ∀ g : Phases → ℝ → ℝ, ContDiff ℝ ∞ (g Phases.standard) →
        ContDiff ℝ ∞ (g Phases.late) → ContDiff ℝ ∞ fun z : ℝ × ℝ =>
          (1 - smoothTransition z.1) * g Phases.standard z.2 +
            smoothTransition z.1 * g Phases.late z.2 := fun g h h' =>
      ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
        (h.comp contDiff_snd)).add
        ((smoothTransition.contDiff.comp contDiff_fst).mul (h'.comp contDiff_snd))
    have hA := hQ Phases.A Phases.standard.smoothA Phases.late.smoothA
    have hG := hQ Phases.G Phases.standard.smoothG Phases.late.smoothG
    have hB := hQ Phases.B Phases.standard.smoothB Phases.late.smoothB
    refine hr.trans (hr.of_curve_eq (avoidsPole_turn _ (hpath _ γ' γ' hγ' hγ' 0 fun _ => .inl
      (zero_mul _))) ?_) (hr.trans (hr.of_isIsotopicOff (isIsotopicOff_turn
        (F := fun u => phased (Q u) f c) (p := fun u => phasePath (Q u) p γ γ' c 0)
        (fun u => hpath (Q u) γ γ' hγ hγ' 0 fun _ => .inl (zero_mul _)) ?_ (fun _ => rfl)
        fun i => ?_)) (hr.of_curve_eq (avoidsPole_turn _ (hpath _ γ γ' hγ hγ' 0 fun _ => .inl
          (zero_mul _))) ?_))
    · funext i s t
      simp [turn, phased, retime, phaseTime, phasePath, Q, Phases.mix, hγ.eq_of_nonpos,
        hγ'.eq_of_nonpos, smoothTransition.zero_of_nonpos]
    · exact ((hp.smooth.comp ((contDiff_const (c := c)).mul hA)).add
        ((hγ.smooth.comp ((contDiff_const (c := (0 : ℝ))).mul
          (contDiff_excursion.comp contDiff_snd))).sub (contDiff_const (c := p c)))).add
        ((hγ'.smooth.comp hG).sub (contDiff_const (c := p c)))
    · exact (f.smooth i).comp (((((contDiff_const (c := c)).mul hA).add
        ((contDiff_const (c := 1 - c)).mul hB)).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
          (contDiff_snd.comp contDiff_snd))
    · funext i s t
      simp [turn, phased, retime, phaseTime, phasePath, Q, Phases.mix, smoothTransition.one]
  -- the excursion inserted
  have h₂ : r L₀ L₁ ((phased Phases.late f c).turn
      (hpath Phases.late γ γ' hγ hγ' 0 (hlate 0)).toIsRestingPath)
      ((phased Phases.late f c).turn
        (hpath Phases.late γ γ' hγ hγ' 1 (hlate 1)).toIsRestingPath) :=
    hr.of_isIsotopicOff (isIsotopicOff_turn (F := fun _ => phased Phases.late f c)
      (p := fun u => phasePath Phases.late p γ γ' c u)
      (fun u => hpath Phases.late γ γ' hγ hγ' u (hlate u))
      (((hp.smooth.comp (contDiff_const.mul (Phases.late.smoothA.comp contDiff_snd))).add
        ((hγ.smooth.comp (contDiff_fst.mul (contDiff_excursion.comp contDiff_snd))).sub
          contDiff_const)).add ((hγ'.smooth.comp (Phases.late.smoothG.comp contDiff_snd)).sub
            contDiff_const)) (fun _ => rfl)
      fun i => ((phased Phases.late f c).smooth i).comp contDiff_snd)
  -- the loop at the stage
  let q : ℝ → EuclideanSpace ℝ (Fin 4) := fun x =>
    p (c * smoothTransition (2 * x)) + (γ (smoothTransition (2 * x - 1)) - p c)
  let ℓ : ℝ → EuclideanSpace ℝ (Fin 4) := fun x =>
    γ (1 - smoothTransition (2 * x)) + (γ' (smoothTransition (2 * x - 1)) - p c)
  have hq : (f.beforeStage c).IsPolePath q := by
    have hlo : ∀ x, 2 * x ≤ 1 → q x = p (c * smoothTransition (2 * x)) := fun x hx => by
      simp [q, smoothTransition.zero_of_nonpos (show 2 * x - 1 ≤ 0 by linarith),
        hγ.eq_of_nonpos 0 le_rfl]
    have hhi : ∀ x, 1 ≤ 2 * x → q x = γ (smoothTransition (2 * x - 1)) := fun x hx => by
      simp [q, smoothTransition.one_of_one_le hx]
    refine ⟨⟨(hp.smooth.comp (contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)))).add ((hγ.smooth.comp (smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const),
      fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩, fun i x t => ?_⟩
    · rcases le_total (2 * x) 1 with h | h
      exacts [hlo x h ▸ hp.norm_eq _, hhi x h ▸ hγ.norm_eq _]
    · rw [hlo x (by linarith), smoothTransition.zero_of_nonpos (by linarith), mul_zero,
        hp.eq_of_nonpos 0 le_rfl]
    · rw [hhi x (by linarith), smoothTransition.one_of_one_le (by linarith),
        hγ.eq_of_one_le 1 le_rfl]
    · rcases le_total (2 * x) 1 with h | h
      · rw [hlo x h]; exact hp.ne_curve i _ t
      · rw [hhi x h]
        show f.curve i (c * smoothTransition (2 * x)) t ≠ _
        rw [smoothTransition.one_of_one_le h, mul_one]
        exact hγ.ne_curve _ i t
  have hℓ : (SphereIsotopy.refl (f.stage c)).IsPolePath ℓ := by
    have hlo : ∀ x, 2 * x ≤ 1 → ℓ x = γ (1 - smoothTransition (2 * x)) := fun x hx => by
      simp [ℓ, smoothTransition.zero_of_nonpos (show 2 * x - 1 ≤ 0 by linarith),
        hγ'.eq_of_nonpos 0 le_rfl]
    have hhi : ∀ x, 1 ≤ 2 * x → ℓ x = γ' (smoothTransition (2 * x - 1)) := fun x hx => by
      simp [ℓ, smoothTransition.one_of_one_le hx, hγ.eq_of_nonpos 0 le_rfl]
    refine ⟨⟨(hγ.smooth.comp (contDiff_const.sub (smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)))).add ((hγ'.smooth.comp (smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const),
      fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩, fun i x t => ?_⟩
    · rcases le_total (2 * x) 1 with h | h
      exacts [hlo x h ▸ hγ.norm_eq _, hhi x h ▸ hγ'.norm_eq _]
    · rw [hlo x (by linarith), smoothTransition.zero_of_nonpos (by linarith), sub_zero,
        hγ.eq_of_one_le 1 le_rfl]
    · rw [hhi x (by linarith), smoothTransition.one_of_one_le (by linarith),
        hγ'.eq_of_one_le 1 le_rfl]
    · rcases le_total (2 * x) 1 with h | h
      · rw [hlo x h]; exact hγ.ne_curve _ i t
      · rw [hhi x h]; exact hγ'.ne_curve _ i t
  have hX := avoidsPole_turn _ hq
  have hB : (f.afterStage c).AvoidsPole := fun i s t => hf i _ t
  have hL : (f.stage c).AvoidsPole := fun i t => hf i c t
  have hR := avoidsPole_refl hL
  have hM := avoidsPole_turn _ hℓ
  have h₃ : r L₀ L₁ ((phased Phases.late f c).turn
      (hpath Phases.late γ γ' hγ hγ' 1 (hlate 1)).toIsRestingPath)
      (((f.beforeStage c).turn hq.toIsRestingPath).trans
        (((SphereIsotopy.refl _).turn hℓ.toIsRestingPath).trans (f.afterStage c))) := by
    refine hr.of_curve_eq
      (avoidsPole_turn _ (hpath Phases.late γ γ' hγ hγ' 1 (hlate 1)))
      (funext fun i => funext fun s => funext fun t => ?_)
    simp only [turn, phased, retime, SphereIsotopy.trans, SphereIsotopy.refl, beforeStage,
      afterStage, CircleReparam.id, phaseTime, phasePath, stage, q, ℓ]
    simp only [Phases.late, Phases.standard]
    rcases le_or_gt s (1 / 2) with h | h
    · rw [if_pos h, smoothTransition.zero_of_nonpos (show 4 * s - 3 ≤ 0 by linarith),
        smoothTransition.zero_of_nonpos (show 8 * s - 5 ≤ 0 by linarith), hγ'.eq_of_nonpos 0 le_rfl]
      simp [excursion, smoothTransition.zero_of_nonpos (show 8 * s - 4 ≤ 0 by linarith),
        show 2 * (2 * s) = 4 * s by ring]
    rw [if_neg h.not_ge]
    rcases le_or_gt s (3 / 4) with h' | h'
    · rw [if_pos (show 2 * s - 1 ≤ 1 / 2 by linarith),
        smoothTransition.zero_of_nonpos (show 4 * s - 3 ≤ 0 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 4 * s by linarith)]
      simp [excursion, smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 1 by linarith),
        show 2 * (2 * (2 * s - 1)) = 8 * s - 4 by ring,
        show 8 * s - 4 - 1 = 8 * s - 5 by ring]
      rfl
    · rw [if_neg (show ¬2 * s - 1 ≤ 1 / 2 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 8 * s - 5 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 4 * s by linarith),
        excursion_of_ge (show 5 / 8 ≤ s by linarith), hγ'.eq_of_one_le 1 le_rfl]
      simp [hγ.eq_of_nonpos 0 le_rfl, turnPoint_pole_left,
        show 2 * (2 * s - 1) - 1 = 4 * s - 3 by ring]
      rfl
  have h₄ : r L₀ L₁ (((f.beforeStage c).turn hq.toIsRestingPath).trans
        (((SphereIsotopy.refl _).turn hℓ.toIsRestingPath).trans (f.afterStage c)))
      (((f.beforeStage c).turn hq.toIsRestingPath).trans
        ((SphereIsotopy.refl _).trans (f.afterStage c))) :=
    hr.congr_left hX (hM.trans hB) (hR.trans hB) (hr.congr_right hM hR hB (hr.turn_refl hℓ hL))
  have h₅ : r L₀ L₁ (truncated hp hf hγ) (((f.beforeStage c).turn hq.toIsRestingPath).trans
        ((SphereIsotopy.refl _).trans (f.afterStage c))) := by
    refine hr.of_curve_eq (avoidsPole_turn _ (hpath Phases.standard γ γ hγ hγ 0
      fun _ => .inl (zero_mul _))) (funext fun i => funext fun s => funext fun t => ?_)
    simp only [turn, phased, retime, SphereIsotopy.trans, SphereIsotopy.refl, beforeStage,
      afterStage, CircleReparam.id, phaseTime, phasePath, stage, q]
    simp only [Phases.standard, zero_mul, hγ.eq_of_nonpos 0 le_rfl, sub_self, add_zero]
    rcases le_or_gt s (1 / 2) with h | h
    · rw [if_pos h, smoothTransition.zero_of_nonpos (show 4 * s - 3 ≤ 0 by linarith)]
      simp [show 2 * (2 * s) = 4 * s by ring]
    rw [if_neg h.not_ge, smoothTransition.one_of_one_le (show 1 ≤ 4 * s by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 1 by linarith), hγ.eq_of_one_le 1 le_rfl]
    rcases le_or_gt s (3 / 4) with h' | h'
    · rw [if_pos (show 2 * s - 1 ≤ 1 / 2 by linarith),
        smoothTransition.zero_of_nonpos (show 4 * s - 3 ≤ 0 by linarith)]
      simp [turnPoint_pole_left]
      rfl
    · rw [if_neg (show ¬2 * s - 1 ≤ 1 / 2 by linarith)]
      simp [turnPoint_pole_left, show 2 * (2 * s - 1) - 1 = 4 * s - 3 by ring]
      rfl
  exact hr.trans h₁ (hr.trans h₂ (hr.trans h₃ (hr.trans h₄ (hr.symm h₅))))

end IsOffCongruence

end SphereIsotopy

end Canon

end
