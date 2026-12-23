import Canon.Models.TangleStacking.StackingCycleIoo
import Canon.Models.TangleStacking.CircleLift
import Mathlib.GroupTheory.Perm.Cycle.Basic

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source}

variable (T₁ T₂ h) in
/-- The cycles of bands through the seam: the classes of points on one cycle. -/
abbrev StackCycleClass : Type := Quotient (Equiv.Perm.SameCycle.setoid (stackCycle T₁ T₂ h))

/-- The cycles form a finite type. -/
instance : Fintype (StackCycleClass T₁ T₂ h) := Fintype.ofFinite _

variable (T₁ T₂ h) in
/-- The number of cycles of bands through the seam. -/
def stackCycles : ℕ := Fintype.card (StackCycleClass T₁ T₂ h)

variable (T₁ T₂ h) in
/-- The chosen point of the `c`-th cycle. -/
def cycleRep (c : Fin (stackCycles T₁ T₂ h)) : CyclePoint (stackNext T₁ T₂ h) :=
  ((Fintype.equivFin (StackCycleClass T₁ T₂ h)).symm c).out

variable (T₁ T₂ h) in
/-- The annulus of the `c`-th cycle, read in the angle: the glued map of the cycle at
`x = L θ / 2π`. -/
def cycleAnn (c : Fin (stackCycles T₁ T₂ h)) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cycleGlue T₁ T₂ h (cycleRep T₁ T₂ h c)
    (cycleLen partialInj_stackNext (cycleRep T₁ T₂ h c) * (p.1 / (2 * π)), p.2)

/-- The annulus of a cycle, read in the angle, is smooth. -/
theorem contDiff_cycleAnn (c : Fin (stackCycles T₁ T₂ h)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cycleAnn T₁ T₂ h c) :=
  (contDiff_cycleGlue _).comp ((contDiff_const.mul (contDiff_fst.div_const _)).prodMk contDiff_snd)

/-- The annulus of a cycle, read in the angle, is `2π`-periodic. -/
theorem cycleAnn_periodic (c : Fin (stackCycles T₁ T₂ h)) (θ s : ℝ) :
    cycleAnn T₁ T₂ h c (θ + 2 * π, s) = cycleAnn T₁ T₂ h c (θ, s) := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have := cycleGlue_add_len (T₁ := T₁) (T₂ := T₂) (h := h) (cycleRep T₁ T₂ h c)
    (cycleLen partialInj_stackNext (cycleRep T₁ T₂ h c) * (θ / (2 * π))) s
  unfold cycleAnn
  rw [← this]
  congr 2
  field_simp

/-- The annulus of a cycle, read in the angle, has injective differential on the annulus. -/
theorem injective_fderiv_cycleAnn (c : Fin (stackCycles T₁ T₂ h)) (θ : ℝ) (s : I) :
    Function.Injective (fderiv ℝ (cycleAnn T₁ T₂ h c) (θ, (s : ℝ))) := by
  set L : ℝ := (cycleLen partialInj_stackNext (cycleRep T₁ T₂ h c) : ℝ) with hLdef
  have hL : 0 < L := by rw [hLdef]; exact_mod_cast cycleLen_pos partialInj_stackNext _
  have hπ : 0 < 2 * π := by positivity
  set φ : ℝ × ℝ → ℝ × ℝ := fun p => (L * (p.1 / (2 * π)), p.2) with hφdef
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
    (contDiff_const.mul (contDiff_fst.div_const _)).prodMk contDiff_snd
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => (2 * π * p.1 / L, p.2) :=
    ((contDiff_const.mul contDiff_fst).div_const _).prodMk contDiff_snd
  have hc : cycleAnn T₁ T₂ h c = cycleGlue T₁ T₂ h (cycleRep T₁ T₂ h c) ∘ φ := rfl
  rw [hc, fderiv_comp _ ((differentiable_of_top (contDiff_cycleGlue _)) _)
    ((differentiable_of_top hφ) _), ContinuousLinearMap.coe_comp]
  exact (injective_fderiv_cycleGlue _ _ s).comp
    (injective_fderiv_of_leftInverse ((differentiable_of_top hφ) _)
      ((differentiable_of_top hψ) _) fun p => by
        simp only [φ]
        ext
        · field_simp
        · rfl)

/-- A smooth map with injective differential, followed by the lower squeeze, has injective
differential. -/
theorem injective_fderiv_lowerSqueeze_comp {g : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {p : ℝ × ℝ}
    (hp : Function.Injective (fderiv ℝ g p)) :
    Function.Injective (fderiv ℝ (lowerSqueeze ∘ g) p) := by
  have hs : Differentiable ℝ lowerSqueeze := differentiable_of_top contDiff_lowerSqueeze
  have hu : Differentiable ℝ lowerUnsqueeze := differentiable_of_top
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.mul contDiff_snd.snd)))
  rw [fderiv_comp _ (hs _) ((differentiable_of_top hg) _), ContinuousLinearMap.coe_comp]
  exact (injective_fderiv_of_leftInverse (hs _) (hu _)
    (fun y => by simp only [lowerUnsqueeze, lowerSqueeze]; ext <;> simp; ring)).comp hp

/-- A smooth map with injective differential, followed by the upper squeeze, has injective
differential. -/
theorem injective_fderiv_upperSqueeze_comp {g : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {p : ℝ × ℝ}
    (hp : Function.Injective (fderiv ℝ g p)) :
    Function.Injective (fderiv ℝ (upperSqueeze ∘ g) p) := by
  have hs : Differentiable ℝ upperSqueeze := differentiable_of_top contDiff_upperSqueeze
  have hu : Differentiable ℝ upperUnsqueeze := differentiable_of_top
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((contDiff_const.mul
      contDiff_snd.snd).sub contDiff_const)))
  rw [fderiv_comp _ (hs _) ((differentiable_of_top hg) _), ContinuousLinearMap.coe_comp]
  exact (injective_fderiv_of_leftInverse (hs _) (hu _)
    (fun y => by simp only [upperUnsqueeze, upperSqueeze]; ext <;> simp; ring)).comp hp

variable (T₁ T₂ h) in
/-- The number of annuli of the composite. -/
def stackAnnuli : ℕ := T₁.annuli + T₂.annuli + stackCycles T₁ T₂ h

variable (T₁ T₂ h) in
/-- The kinds of annuli of the composite: of `T₁`, of `T₂`, or of a cycle. -/
abbrev AnnKind : Type := (Fin T₁.annuli ⊕ Fin T₂.annuli) ⊕ Fin (stackCycles T₁ T₂ h)

variable (T₁ T₂ h) in
/-- The numbering of the annuli of the composite by their kinds. -/
def annEquiv : Fin (stackAnnuli T₁ T₂ h) ≃ AnnKind T₁ T₂ h :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

variable (T₁ T₂ h) in
/-- The annulus of each kind on `Circle × I`. -/
def annVal : AnnKind T₁ T₂ h → Circle × I → ℝ × ℝ × ℝ
  | .inl (.inl a) => fun p => lowerSqueeze (T₁.toFun (.inr (a, p)))
  | .inl (.inr a) => fun p => upperSqueeze (T₂.toFun (.inr (a, p)))
  | .inr c => circleLift (cycleAnn T₁ T₂ h c)

/-- Each annulus of the composite is continuous. -/
theorem continuous_annVal (k : AnnKind T₁ T₂ h) : Continuous (annVal T₁ T₂ h k) := by
  rcases k with (a | a) | c
  · exact contDiff_lowerSqueeze.continuous.comp (T₁.toFun.continuous.comp
      (continuous_inr.comp (continuous_const.prodMk continuous_id)))
  · exact contDiff_upperSqueeze.continuous.comp (T₂.toFun.continuous.comp
      (continuous_inr.comp (continuous_const.prodMk continuous_id)))
  · exact continuous_circleLift (contDiff_cycleAnn c).continuous (cycleAnn_periodic c)

/-- The clause `smooth_annulus` for each annulus of the composite. -/
theorem annVal_smooth (k : AnnKind T₁ T₂ h) : ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
    (∀ (θ : ℝ) (s : I), g (θ, (s : ℝ)) = annVal T₁ T₂ h k (Circle.exp θ, s)) ∧
    ∀ (θ : ℝ) (s : I), Function.Injective (fderiv ℝ g (θ, (s : ℝ))) := by
  rcases k with (a | a) | c
  · obtain ⟨g, hg, hgeq, hinj⟩ := T₁.smooth_annulus a
    exact ⟨lowerSqueeze ∘ g, contDiff_lowerSqueeze.comp hg,
      fun θ s => by simp only [Function.comp_apply, hgeq]; rfl,
      fun θ s => injective_fderiv_lowerSqueeze_comp hg (hinj θ s)⟩
  · obtain ⟨g, hg, hgeq, hinj⟩ := T₂.smooth_annulus a
    exact ⟨upperSqueeze ∘ g, contDiff_upperSqueeze.comp hg,
      fun θ s => by simp only [Function.comp_apply, hgeq]; rfl,
      fun θ s => injective_fderiv_upperSqueeze_comp hg (hinj θ s)⟩
  · exact ⟨cycleAnn T₁ T₂ h c, contDiff_cycleAnn c,
      fun θ s => (circleLift_exp (cycleAnn_periodic c) θ s).symm, injective_fderiv_cycleAnn c⟩

/-- The annulus of a cycle at a point of the circle is the glued map of the cycle. -/
theorem annVal_inr (c : Fin (stackCycles T₁ T₂ h)) (p : Circle × I) :
    annVal T₁ T₂ h (.inr c) p = cycleGlue T₁ T₂ h (cycleRep T₁ T₂ h c)
      (cycleLen partialInj_stackNext (cycleRep T₁ T₂ h c) *
        (Complex.arg (p.1 : ℂ) / (2 * π)), (p.2 : ℝ)) := rfl

/-- Each annulus of the composite lies strictly between the planes. -/
theorem annVal_mem_Ioo (k : AnnKind T₁ T₂ h) (p : Circle × I) :
    (annVal T₁ T₂ h k p).2.2 ∈ Ioo (0 : ℝ) 1 := by
  rcases k with (a | a) | c
  · rcases T₁.mem_Ioo (.inr (a, p)) with hI | ⟨b, e, s, he⟩
    · simp only [annVal, lowerSqueeze]
      exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
    · cases he
  · rcases T₂.mem_Ioo (.inr (a, p)) with hI | ⟨b, e, s, he⟩
    · simp only [annVal, upperSqueeze]
      exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
    · cases he
  · rw [annVal_inr]
    exact cycleGlue_mem_Ioo _ _ p.2

end TangleStacking
