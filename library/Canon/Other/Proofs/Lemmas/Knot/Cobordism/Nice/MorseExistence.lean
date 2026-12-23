import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Shift
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Displacement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Ends
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.MorsePosition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Morse position is dense

Weighted polynomial shifts that vanish at the ends put a surface with generic ends into Morse
position, all but a set of coefficients of small dimension.

## Main results

* `LinkCobordism.dimH_setOf_not_isMorsePosition_lt`.
-/

noncomputable section

open Set Filter Topology Function Module
open scoped ContDiff NNReal

namespace Canon

/-- The systems at critical levels are avoided together. -/
theorem SurfaceDegeneration.dimH_setOf_excludedAtCriticalLevels_lt {X : Type*} [MetricSpace X]
    {d : ENNReal} (bad : ∀ {k : ℕ}, SurfaceDegeneration k → Set X)
    (h : ∀ {k : ℕ} (D : SurfaceDegeneration k), D.IsExcludedAtCriticalLevels → dimH (bad D) < d) :
    dimH {a | ∃ (k : ℕ) (D : SurfaceDegeneration k),
      D.IsExcludedAtCriticalLevels ∧ a ∈ bad D} < d := by
  have h2 : ∀ f : Bool → Set X, (∀ b, dimH (f b) < d) → dimH (⋃ b, f b) < d := fun f hf => by
    rw [show (⋃ b, f b) = f true ∪ f false by ext; simp [or_comm], dimH_union]
    exact max_lt (hf _) (hf _)
  refine lt_of_le_of_lt (dimH_mono (t := bad twoCriticalAtTime ∪ bad overCritical ∪
    bad tripleAtCriticalTime ∪ (⋃ b, bad (degenerateCritical b)) ∪
    (⋃ b, bad (verticalCritical b)) ∪ (⋃ b, bad (verticalAtCriticalTime b)) ∪
    ⋃ b, ⋃ b', bad (tangencyAtCriticalTime b b')) ?_) ?_
  · rintro a ⟨k, D, hD, ha⟩
    simp only [mem_union, mem_iUnion, or_assoc]
    cases hD with
    | twoCriticalAtTime => exact .inl ha
    | overCritical => exact .inr (.inl ha)
    | tripleAtCriticalTime => exact .inr (.inr (.inl ha))
    | degenerateCritical b => exact .inr (.inr (.inr (.inl ⟨b, ha⟩)))
    | verticalCritical b => exact .inr (.inr (.inr (.inr (.inl ⟨b, ha⟩))))
    | verticalAtCriticalTime b => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨b, ha⟩)))))
    | tangencyAtCriticalTime b b' =>
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨b, b', ha⟩)))))
  · simp only [dimH_union, max_lt_iff]
    exact ⟨⟨⟨⟨⟨⟨h _ .twoCriticalAtTime, h _ .overCritical⟩, h _ .tripleAtCriticalTime⟩,
      h2 _ fun b => h _ (.degenerateCritical b)⟩, h2 _ fun b => h _ (.verticalCritical b)⟩,
      h2 _ fun b => h _ (.verticalAtCriticalTime b)⟩,
      h2 _ fun b => h2 _ fun b' => h _ (.tangencyAtCriticalTime b b')⟩

/-- A weight with compact support that vanishes at the ends and not at the inner points of a
ball. -/
theorem exists_innerWeight (R : ℝ) :
    ∃ w : SpaceTime → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∀ p, p.2 = 0 ∨ p.2 = 1 → w p = 0) ∧
      ∀ p : SpaceTime, p.2 ∈ Ioo (0 : ℝ) 1 → ‖p‖ ≤ R → w p ≠ 0 := by
  let c : ContDiffBump (0 : SpaceTime) :=
    ⟨max R 1, max R 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  refine ⟨fun p => p.2 * (1 - p.2) * c p, (contDiff_snd.mul
    (contDiff_const.sub contDiff_snd)).mul c.contDiff, ?_, ?_, fun p hp hR => ?_⟩
  · exact c.hasCompactSupport.mul_left
  · rintro p (h | h) <;> simp [h]
  · have h1 : c p = 1 := c.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact hR.trans (le_max_left R 1))
    simp [h1, hp.1.ne', (sub_pos.2 hp.2).ne']

namespace LinkCobordism

variable {L₀ L₁ : Link}

/-- For few coefficients a weighted polynomial shift moves a surface with generic ends out of
Morse position. -/
theorem dimH_setOf_not_isMorsePosition_lt (S : LinkCobordism L₀ L₁) (h₀ : S.IsGenericOver 0 univ)
    (h₁ : S.IsGenericOver 1 univ) {w : SpaceTime → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwne : ∀ p ∈ S.carrier, p.2 ∈ Ioo (0 : ℝ) 1 → w p ≠ 0) :
    dimH {α : JetCoefficients SpaceTime 4 | IsSmallShift (1 / 2) (fun p => w p • polyField α p) ∧
      ∃ T : LinkCobordism L₀ L₁, T.carrier = (fun p => p + w p • polyField α p) '' S.carrier ∧
        ¬ T.IsMorsePosition} < finrank ℝ (JetCoefficients SpaceTime 4) := by
  obtain ⟨n, θ, hθ⟩ := S.exists_surfaceCharts
  let bad : ∀ {k : ℕ}, SurfaceDegeneration k → Set (JetCoefficients SpaceTime 4) := fun {k} D =>
    {a | ∃ s ∈ (univ : Set (Fin 0 → ℝ)), ∃ (i : Fin k → Fin n) (u : Fin k → ℝ × ℝ)
      (z : Fin D.numUnknowns → ℝ), (∀ l, u l ∈ (θ (i l)).dom) ∧
      Injective (fun l => (θ (i l)).toFun (u l)) ∧
      ∀ r, D.eqs z r (fun l => surfaceJet fun y =>
        (θ (i l)).toFun (bendPlane (u l) (D.shape z l) y) +
          w ((θ (i l)).toFun (bendPlane (u l) (D.shape z l) y)) •
            polyField a ((θ (i l)).toFun (bendPlane (u l) (D.shape z l) y))) = 0}
  refine lt_of_le_of_lt (dimH_mono ?_) (SurfaceDegeneration.dimH_setOf_excludedAtCriticalLevels_lt
    bad (d := (finrank ℝ (JetCoefficients SpaceTime 4) : ENNReal)) fun {k} D hD =>
      D.dimH_setOf_occursIn_lt (SurfaceDegeneration.numUnknowns_lt_of_isExcludedAtCriticalLevels
        hD).1 (P := Fin 0 → ℝ) isOpen_univ θ
        (Φ := fun q : (Fin 0 → ℝ) × SpaceTime => q.2) contDiff_snd
        (fun _ _ => injective_id) (fun _ _ p => by
          rw [show (fun p : SpaceTime => p) = id from rfl, fderiv_id]; exact injective_id)
        (w := fun q => w q.2) (hw.comp contDiff_snd)
        (fun _ _ p hp hi => hwne p hp hi) (by
          rw [finrank_fin_fun, zero_add]
          exact (SurfaceDegeneration.numUnknowns_lt_of_isExcludedAtCriticalLevels hD).2))
  rintro α ⟨hv, T, hT, hnot⟩
  by_contra hbad
  obtain ⟨e, he, hs, hs'⟩ := hv.exists_equiv le_rfl
  rw [← he] at hT
  have hends : ∀ x, e (x, 0) = (x, 0) ∧ e (x, 1) = (x, 1) := fun x => by
    rw [he]
    exact ⟨by simpa using hv.apply_zero x, by simpa using hv.apply_one x⟩
  have hslab : ∀ p, (e p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨U, V, hU, -, hVU, hUV, hU0, hU1, hmul⟩ := exists_displacement_isotopy hv.contDiff
      fun x => NNReal.coe_le_coe.1 ((hv.norm_fderiv_le x).trans_eq (by simp))
    intro p
    have := mem_slab_iff_of_ends_fixed hU.continuous
      (fun s => (Equiv.injective ⟨U s, V s, hVU s, hUV s⟩)) hU0 (fun s x => by
        obtain ⟨c, h⟩ := hmul s
        exact ⟨by simp [h, hv.apply_zero], by simp [h, hv.apply_one]⟩) 1 p
    rwa [hU1, ← congrFun he p] at this
  have hint := snd_mem_Ioo_iff hends hslab
  let θ' : Fin n → SurfaceChart T.carrier := fun i =>
    let c := (θ i).map e hs hs' hint
    { dom := c.dom
      source := c.source
      toFun := c.toFun
      inv := c.inv
      isOpen_dom := c.isOpen_dom
      isOpen_source := c.isOpen_source
      contDiffOn_toFun := c.contDiffOn_toFun
      contDiffOn_inv := c.contDiffOn_inv
      mapsTo := fun y hy => by rw [hT]; exact c.mapsTo y hy
      left_inv := c.left_inv
      right_inv := fun p hp hpA => c.right_inv p hp (hT ▸ hpA) }
  refine hnot (isMorsePosition_of_forall_not_occursIn (ι := Fin n) (θ := θ')
    (fun {k} D hD hocc => ?_) ?_
    (h₀.map_end (Or.inl rfl) (hs.differentiable (by simp)) (hs'.differentiable (by simp)) hslab
      (fun x => (hends x).1) hT)
    (h₁.map_end (Or.inr rfl) (hs.differentiable (by simp)) (hs'.differentiable (by simp)) hslab
      (fun x => (hends x).2) hT))
  · obtain ⟨i, u, z, hu, hinj, hz⟩ := hocc
    refine hbad ⟨k, D, hD, Fin.elim0, trivial, i, u, z, hu,
      fun l l' hll => hinj (congrArg e hll), fun r => ?_⟩
    simpa [θ', SurfaceChart.map, he] using hz r
  · intro q hq hqi
    rw [hT] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨i, hi⟩ := hθ p hp ((hint p).1 hqi)
    exact ⟨i, by simpa [θ', SurfaceChart.map] using hi⟩

end LinkCobordism

end Canon
