import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath

/-!
# The crossing of a band by one point

One point of a family climbs up the middle of a band across its cocore, from the bottom of the
lower leg into the upper one, while the others stand in the upper half plane. It commutes with any
motion of the others there.

## Main definitions

* `Canon.GluingPattern.crossingPath`: the crossing.

## Main results

* `Canon.GluingPattern.homotopic_crossingPath`: the crossing commutes with motions of the others.
-/

open Set Topology Complex
open scoped unitInterval

noncomputable section

namespace Canon

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The middle of a band at height `s / 2`. -/
def bandMiddle (s : I) : handleBand :=
  ⟨1 / 2 + ((s : ℝ) / 2 : ℝ) * Complex.I, ⟨by norm_num, by norm_num⟩, by
    have := s.2.1
    simp
    linarith, by
    have := s.2.2
    simp
    linarith⟩

theorem continuous_bandMiddle : Continuous bandMiddle := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The points other than `j` of a tuple are distinct points of the upper half plane. -/
def IsBystander (j : Fin r) (w : Fin r → ℂ) : Prop :=
  InjOn w {i | i ≠ j} ∧ ∀ i, i ≠ j → 0 < (w i).im

theorem im_position_bandMiddle (a : Fin n) (s : I) :
    (P.position (P.bandMap (a, bandMiddle s))).im ≤ 0 := by
  have := s.2.1
  have := s.2.2
  rw [position_bandMap, bandPosition]
  split_ifs <;> simp [lowerEnd, upperEnd, bandMiddle] <;> linarith

/-- The family with the point `j` at the middle of the band `a` at height `s / 2` and the others at
given places in the half plane. -/
def crossingFamily (a : Fin n) {j : Fin r} {w : Fin r → ℂ} (hw : IsBystander j w) (s : I) :
    P.PointFamily r :=
  ⟨fun i => (if i = j then P.bandMap (a, bandMiddle s) else P.unfold (w i), 1), fun i l h => by
    have h' := congrArg P.position h
    dsimp only at h'
    split_ifs at h' with hi hl hl
    · exact hi.trans hl.symm
    · rw [P.position_unfold_of_im_pos (hw.2 l hl)] at h'
      have := P.im_position_bandMiddle a s
      rw [h'] at this
      linarith [hw.2 l hl]
    · rw [P.position_unfold_of_im_pos (hw.2 i hi)] at h'
      have := P.im_position_bandMiddle a s
      rw [← h'] at this
      linarith [hw.2 i hi]
    · rw [P.position_unfold_of_im_pos (hw.2 i hi), P.position_unfold_of_im_pos (hw.2 l hl)] at h'
      exact hw.1 hi hl h',
    fun _ => one_ne_zero⟩

theorem point_crossingFamily_self (a : Fin n) {j : Fin r} {w : Fin r → ℂ} (hw : IsBystander j w)
    (s : I) : (P.crossingFamily a hw s).point j = P.bandMap (a, bandMiddle s) := by
  simp [crossingFamily, PointFamily.point]

theorem position_crossingFamily_of_ne (a : Fin n) {j : Fin r} {w : Fin r → ℂ}
    (hw : IsBystander j w) (s : I) {i : Fin r} (hi : i ≠ j) :
    P.position ((P.crossingFamily a hw s).point i) = w i := by
  simp [crossingFamily, PointFamily.point, hi, P.position_unfold_of_im_pos (hw.2 i hi)]

theorem continuous_crossingFamily {Z : Type*} [TopologicalSpace Z] (a : Fin n) {j : Fin r}
    {f : Z → Fin r → ℂ} (hf : Continuous f) (hw : ∀ z, IsBystander j (f z)) {g : Z → I}
    (hg : Continuous g) : Continuous fun z => P.crossingFamily a (hw z) (g z) := by
  refine Continuous.subtype_mk (continuous_pi fun i => Continuous.prodMk ?_ continuous_const) _
  rcases eq_or_ne i j with rfl | hi
  · simp only [if_true]
    exact P.bandMap.continuous.comp (continuous_const.prodMk (continuous_bandMiddle.comp hg))
  · simp only [if_neg hi]
    exact P.continuousOn_unfold.comp_continuous ((continuous_apply i).comp hf)
      fun z => P.mem_range_position_of_im_pos ((hw z).2 i hi)

/-- The crossing of the band `a` by the point `j`. -/
def crossingPath (a : Fin n) {j : Fin r} {w : Fin r → ℂ} (hw : IsBystander j w) :
    Path (P.crossingFamily a hw 0) (P.crossingFamily a hw 1) where
  toFun := P.crossingFamily a hw
  continuous_toFun := P.continuous_crossingFamily a continuous_const (fun _ => hw) continuous_id
  source' := rfl
  target' := rfl

/-- A motion of the bystanders with the point `j` at rest. -/
def bystanderPath (a : Fin n) {j : Fin r} {w w' : Fin r → ℂ} (β : Path w w')
    (hβ : ∀ t, IsBystander j (β t)) (s : I) :
    Path (P.crossingFamily a (β.source ▸ hβ 0) s) (P.crossingFamily a (β.target ▸ hβ 1) s) where
  toFun t := P.crossingFamily a (hβ t) s
  continuous_toFun := P.continuous_crossingFamily a β.continuous hβ continuous_const
  source' := by simp [crossingFamily, β.source]
  target' := by simp [crossingFamily, β.target]

/-- The crossing commutes with motions of the bystanders. -/
theorem homotopic_crossingPath (a : Fin n) {j : Fin r} {w w' : Fin r → ℂ} (β : Path w w')
    (hβ : ∀ t, IsBystander j (β t)) :
    ((P.crossingPath a (β.source ▸ hβ 0 : IsBystander j w)).trans
        (P.bystanderPath a β hβ 1)).Homotopic
      ((P.bystanderPath a β hβ 0).trans
        (P.crossingPath a (β.target ▸ hβ 1 : IsBystander j w'))) := by
  refine trans_homotopic_trans_of_square ⟨fun x : I × I => P.crossingFamily a (hβ x.2) x.1,
    P.continuous_crossingFamily a (β.continuous.comp continuous_snd) (fun x => hβ x.2)
      continuous_fst⟩ _ _ _ _ (fun t => ?_) (fun t => ?_) (fun s => rfl) fun s => rfl
  · simp [crossingPath, crossingFamily, β.source]
    rfl
  · simp [crossingPath, crossingFamily, β.target]
    rfl

end GluingPattern

end Canon

end
