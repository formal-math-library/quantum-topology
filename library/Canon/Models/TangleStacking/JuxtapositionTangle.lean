import Canon.Models.TangleStacking.JuxtapositionShift

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w} (T₁ T₂ : RibbonTangle Lab)

/-- The horizontal move `(x, y, h) ↦ (x + c h, y, h)` of the right tangle. -/
def shiftPt (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1 + juxtShift T₁ T₂ p.2.2, p.2.1, p.2.2)

/-- The inverse move `(x, y, h) ↦ (x - c h, y, h)`. -/
def unshiftPt (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1 - juxtShift T₁ T₂ p.2.2, p.2.1, p.2.2)

/-- The inverse move undoes the move. -/
theorem unshiftPt_shiftPt (p : ℝ × ℝ × ℝ) : unshiftPt T₁ T₂ (shiftPt T₁ T₂ p) = p := by
  simp [unshiftPt, shiftPt]

/-- The move is injective. -/
theorem shiftPt_injective : Function.Injective (shiftPt T₁ T₂) :=
  Function.LeftInverse.injective (unshiftPt_shiftPt T₁ T₂)

/-- The move is smooth. -/
theorem contDiff_shiftPt : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shiftPt T₁ T₂) :=
  (contDiff_fst.add ((contDiff_juxtShift T₁ T₂).comp contDiff_snd.snd)).prodMk
    (contDiff_snd.fst.prodMk contDiff_snd.snd)

/-- The inverse move is smooth. -/
theorem contDiff_unshiftPt : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (unshiftPt T₁ T₂) :=
  (contDiff_fst.sub ((contDiff_juxtShift T₁ T₂).comp contDiff_snd.snd)).prodMk
    (contDiff_snd.fst.prodMk contDiff_snd.snd)

/-- A map with a differentiable left inverse has an injective differential. -/
theorem injective_fderiv_of_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {l : F → E} {p : E}
    (hf : DifferentiableAt ℝ f p) (hl : DifferentiableAt ℝ l (f p)) (h : ∀ x, l (f x) = x) :
    Function.Injective (fderiv ℝ f p) := by
  have hcomp : (fderiv ℝ l (f p)).comp (fderiv ℝ f p) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp p hl hf]
    have : l ∘ f = id := funext h
    rw [this, fderiv_id]
  intro u v huv
  have := congrArg (fderiv ℝ l (f p)) huv
  have hu := congrArg (fun L : E →L[ℝ] E => L u) hcomp
  have hv := congrArg (fun L : E →L[ℝ] E => L v) hcomp
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq] at hu hv
  rw [← hu, ← hv, this]

/-- A smooth map is differentiable. -/
theorem differentiable_of_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) : Differentiable ℝ f :=
  hf.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)

/-- A smooth map with injective differential, followed by the horizontal move, has injective
differential. -/
theorem injective_fderiv_shiftPt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ × ℝ × ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {p : E}
    (hp : Function.Injective (fderiv ℝ g p)) :
    Function.Injective (fderiv ℝ (shiftPt T₁ T₂ ∘ g) p) := by
  rw [fderiv_comp p ((differentiable_of_top (contDiff_shiftPt T₁ T₂)) _)
    ((differentiable_of_top hg) p)]
  rw [ContinuousLinearMap.coe_comp']
  exact (injective_fderiv_of_leftInverse ((differentiable_of_top (contDiff_shiftPt T₁ T₂)) _)
    ((differentiable_of_top (contDiff_unshiftPt T₁ T₂)) _) (unshiftPt_shiftPt T₁ T₂)).comp hp

/-- The map of the side-by-side tangle: `T₁` as it is, then `T₂` moved. -/
def juxtFun :
    (Fin (T₁.bands + T₂.bands) × I × I) ⊕ (Fin (T₁.annuli + T₂.annuli) × Circle × I) →
      ℝ × ℝ × ℝ
  | .inl (i, p) => Fin.addCases (motive := fun _ => ℝ × ℝ × ℝ)
      (fun b => T₁.toFun (.inl (b, p))) (fun b => shiftPt T₁ T₂ (T₂.toFun (.inl (b, p)))) i
  | .inr (j, q) => Fin.addCases (motive := fun _ => ℝ × ℝ × ℝ)
      (fun a => T₁.toFun (.inr (a, q))) (fun a => shiftPt T₁ T₂ (T₂.toFun (.inr (a, q)))) j

/-- The components of `T₁` among those of the side-by-side tangle. -/
def side₁ (y : (Fin T₁.bands × I × I) ⊕ (Fin T₁.annuli × Circle × I)) :
    (Fin (T₁.bands + T₂.bands) × I × I) ⊕ (Fin (T₁.annuli + T₂.annuli) × Circle × I) :=
  Sum.map (Prod.map (Fin.castAdd _) id) (Prod.map (Fin.castAdd _) id) y

/-- The components of `T₂` among those of the side-by-side tangle. -/
def side₂ (y : (Fin T₂.bands × I × I) ⊕ (Fin T₂.annuli × Circle × I)) :
    (Fin (T₁.bands + T₂.bands) × I × I) ⊕ (Fin (T₁.annuli + T₂.annuli) × Circle × I) :=
  Sum.map (Prod.map (Fin.natAdd _) id) (Prod.map (Fin.natAdd _) id) y

/-- On a component of `T₁` the side-by-side map is `T₁`. -/
theorem juxtFun_side₁ (y) : juxtFun T₁ T₂ (side₁ T₁ T₂ y) = T₁.toFun y := by
  rcases y with ⟨b, p⟩ | ⟨a, q⟩ <;> simp [juxtFun, side₁]

/-- On a component of `T₂` the side-by-side map is the moved `T₂`. -/
theorem juxtFun_side₂ (y) : juxtFun T₁ T₂ (side₂ T₁ T₂ y) = shiftPt T₁ T₂ (T₂.toFun y) := by
  rcases y with ⟨b, p⟩ | ⟨a, q⟩ <;> simp [juxtFun, side₂]

/-- Every component of the side-by-side tangle comes from `T₁` or from `T₂`. -/
theorem side_cover
    (x : (Fin (T₁.bands + T₂.bands) × I × I) ⊕ (Fin (T₁.annuli + T₂.annuli) × Circle × I)) :
    (∃ y, x = side₁ T₁ T₂ y) ∨ ∃ y, x = side₂ T₁ T₂ y := by
  rcases x with ⟨i, p⟩ | ⟨j, q⟩
  · induction i using Fin.addCases with
    | left b => exact Or.inl ⟨.inl (b, p), rfl⟩
    | right b => exact Or.inr ⟨.inl (b, p), rfl⟩
  · induction j using Fin.addCases with
    | left a => exact Or.inl ⟨.inr (a, q), rfl⟩
    | right a => exact Or.inr ⟨.inr (a, q), rfl⟩

/-- The side-by-side map is continuous. -/
theorem continuous_juxtFun : Continuous (juxtFun T₁ T₂) := by
  refine continuous_sum_dom.2 ⟨continuous_prod_of_discrete_left.2 fun i => ?_,
    continuous_prod_of_discrete_left.2 fun j => ?_⟩
  · induction i using Fin.addCases with
    | left b =>
      simp only [Function.comp_def, juxtFun, Fin.addCases_left]
      exact T₁.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
    | right b =>
      simp only [Function.comp_def, juxtFun, Fin.addCases_right]
      exact (contDiff_shiftPt T₁ T₂).continuous.comp (T₂.toFun.continuous.comp
        (continuous_inl.comp (continuous_const.prodMk continuous_id)))
  · induction j using Fin.addCases with
    | left a =>
      simp only [Function.comp_def, juxtFun, Fin.addCases_left]
      exact T₁.toFun.continuous.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
    | right a =>
      simp only [Function.comp_def, juxtFun, Fin.addCases_right]
      exact (contDiff_shiftPt T₁ T₂).continuous.comp (T₂.toFun.continuous.comp
        (continuous_inr.comp (continuous_const.prodMk continuous_id)))

/-- A point of `T₁` is never a point of the moved `T₂`: the separating curve lies between. -/
theorem toFun_ne_shiftPt (y) (y') : T₁.toFun y ≠ shiftPt T₁ T₂ (T₂.toFun y') := by
  intro h
  have h1 := fst_lt_juxtSep T₁ T₂ y
  have h2 := juxtSep_lt_shift T₁ T₂ y'
  have hx : (T₁.toFun y).1 = (T₂.toFun y').1 + juxtShift T₁ T₂ (T₂.toFun y').2.2 :=
    congrArg Prod.fst h
  have hh : (T₁.toFun y).2.2 = (T₂.toFun y').2.2 := congrArg (fun q => q.2.2) h
  rw [hh] at h1
  linarith

/-- The side-by-side map is injective. -/
theorem juxtFun_injective : Function.Injective (juxtFun T₁ T₂) := by
  intro x x' h
  rcases side_cover T₁ T₂ x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases side_cover T₁ T₂ x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
  · rw [juxtFun_side₁, juxtFun_side₁] at h
    rw [T₁.isEmbedding.injective h]
  · rw [juxtFun_side₁, juxtFun_side₂] at h
    exact (toFun_ne_shiftPt T₁ T₂ y y' h).elim
  · rw [juxtFun_side₂, juxtFun_side₁] at h
    exact (toFun_ne_shiftPt T₁ T₂ y' y h.symm).elim
  · rw [juxtFun_side₂, juxtFun_side₂] at h
    rw [T₂.isEmbedding.injective (shiftPt_injective T₁ T₂ h)]

section Slots

variable {α : Type*} {l₁ l₂ : List α}

/-- A place of the first word as a place of the concatenation. -/
def leftIdx (k : Fin l₁.length) : Fin (l₁ ++ l₂).length :=
  ⟨k, by rw [List.length_append]; exact Nat.lt_add_right _ k.2⟩

/-- A place of the second word as a place of the concatenation. -/
def rightIdx (k : Fin l₂.length) : Fin (l₁ ++ l₂).length :=
  ⟨l₁.length + k, by rw [List.length_append]; exact Nat.add_lt_add_left k.2 _⟩

/-- At a place of the first word, the concatenation reads the first word. -/
theorem getElem_leftIdx (k : Fin l₁.length) :
    (l₁ ++ l₂)[(leftIdx (l₂ := l₂) k : ℕ)]'(leftIdx (l₂ := l₂) k).2 = l₁[(k : ℕ)] :=
  List.getElem_append_left k.2

/-- At a place of the second word, the concatenation reads the second word. -/
theorem getElem_rightIdx (k : Fin l₂.length) :
    (l₁ ++ l₂)[(rightIdx (l₁ := l₁) k : ℕ)]'(rightIdx (l₁ := l₁) k).2 = l₂[(k : ℕ)] := by
  simp [rightIdx, List.getElem_append_right]

end Slots

/-- The slots of the side-by-side tangle: those of `T₁`, then those of `T₂` after them. -/
def juxtSlot : Fin (T₁.bands + T₂.bands) × Bool ≃
    Fin (T₁.source ++ T₂.source).length ⊕ Fin (T₁.target ++ T₂.target).length :=
  ((finSumFinEquiv.symm.prodCongr (Equiv.refl Bool)).trans (Equiv.sumProdDistrib _ _ _)).trans
    ((Equiv.sumCongr T₁.slot T₂.slot).trans ((Equiv.sumSumSumComm _ _ _ _).trans
      (Equiv.sumCongr (finSumFinEquiv.trans (finCongr List.length_append.symm))
        (finSumFinEquiv.trans (finCongr List.length_append.symm)))))

/-- A band end of `T₁` keeps its slot in the side-by-side tangle. -/
theorem juxtSlot_castAdd (b : Fin T₁.bands) (e : Bool) :
    juxtSlot T₁ T₂ (Fin.castAdd _ b, e) =
      Sum.map (leftIdx (l₂ := T₂.source)) (leftIdx (l₂ := T₂.target)) (T₁.slot (b, e)) := by
  rcases hs : T₁.slot (b, e) with k | k <;>
    simp [juxtSlot, hs, leftIdx, Fin.ext_iff]

/-- A band end of `T₂` goes to its slot after those of `T₁`. -/
theorem juxtSlot_natAdd (b : Fin T₂.bands) (e : Bool) :
    juxtSlot T₁ T₂ (Fin.natAdd _ b, e) =
      Sum.map (rightIdx (l₁ := T₁.source)) (rightIdx (l₁ := T₁.target)) (T₂.slot (b, e)) := by
  rcases hs : T₂.slot (b, e) with k | k <;>
    simp [juxtSlot, hs, rightIdx, Fin.ext_iff]

/-- The labels of the side-by-side tangle. -/
def juxtLabel : Fin (T₁.bands + T₂.bands) ⊕ Fin (T₁.annuli + T₂.annuli) → Lab :=
  Sum.elim
    (Fin.addCases (motive := fun _ => Lab) (fun b => T₁.label (.inl b))
      (fun b => T₂.label (.inl b)))
    (Fin.addCases (motive := fun _ => Lab) (fun a => T₁.label (.inr a))
      (fun a => T₂.label (.inr a)))

/-- The shift moves an end segment over slot `k` at a height within the lower straight zone to
the end segment over slot `n₁ + k`. -/
theorem shiftPt_ribbonEnd_low (k : ℕ) (d : Bool) {h : ℝ} (hh : h ≤ juxtWidth T₁ T₂ / 2)
    (s : I) : shiftPt T₁ T₂ (ribbonEnd k d h s) = ribbonEnd (T₁.source.length + k) d h s := by
  have hc : juxtShift T₁ T₂ (ribbonEnd k d h s).2.2 = T₁.source.length := juxtShift_of_le T₁ T₂ hh
  simp only [shiftPt, hc]
  simp only [ribbonEnd, Nat.cast_add, Prod.mk.injEq, and_true]
  ring

/-- The shift moves an end segment over slot `k` at a height within the upper straight zone to
the end segment over slot `m₁ + k`. -/
theorem shiftPt_ribbonEnd_high (k : ℕ) (d : Bool) {h : ℝ} (hh : 1 - juxtWidth T₁ T₂ / 2 ≤ h)
    (s : I) : shiftPt T₁ T₂ (ribbonEnd k d h s) = ribbonEnd (T₁.target.length + k) d h s := by
  have hc : juxtShift T₁ T₂ (ribbonEnd k d h s).2.2 = T₁.target.length :=
    juxtShift_of_ge T₁ T₂ hh
  simp only [shiftPt, hc]
  simp only [ribbonEnd, Nat.cast_add, Prod.mk.injEq, and_true]
  ring

/-- `T₁ ⊗ T₂`: the ribbon tangle `T₁` with the tangle `T₂` moved to its right by the horizontal
shift `juxtShift` (by the number of bottom, respectively top, ends of `T₁` near the two planes,
and beyond both tangles in between). -/
def juxt : RibbonTangle Lab where
  source := T₁.source ++ T₂.source
  target := T₁.target ++ T₂.target
  bands := T₁.bands + T₂.bands
  annuli := T₁.annuli + T₂.annuli
  toFun := ⟨juxtFun T₁ T₂, continuous_juxtFun T₁ T₂⟩
  isEmbedding :=
    ((continuous_juxtFun T₁ T₂).isClosedEmbedding (juxtFun_injective T₁ T₂)).isEmbedding
  smooth_band i := by
    induction i using Fin.addCases with
    | left b =>
      obtain ⟨g, hg, hgeq, hinj⟩ := T₁.smooth_band b
      exact ⟨g, hg, fun t s => by
        rw [hgeq]; exact (juxtFun_side₁ T₁ T₂ (.inl (b, t, s))).symm, hinj⟩
    | right b =>
      obtain ⟨g, hg, hgeq, hinj⟩ := T₂.smooth_band b
      exact ⟨shiftPt T₁ T₂ ∘ g, (contDiff_shiftPt T₁ T₂).comp hg, fun t s => by
        rw [Function.comp_apply, hgeq]; exact (juxtFun_side₂ T₁ T₂ (.inl (b, t, s))).symm,
        fun t s => injective_fderiv_shiftPt_comp T₁ T₂ hg (hinj t s)⟩
  smooth_annulus j := by
    induction j using Fin.addCases with
    | left a =>
      obtain ⟨g, hg, hgeq, hinj⟩ := T₁.smooth_annulus a
      exact ⟨g, hg, fun θ s => by
        rw [hgeq]; exact (juxtFun_side₁ T₁ T₂ (.inr (a, Circle.exp θ, s))).symm, hinj⟩
    | right a =>
      obtain ⟨g, hg, hgeq, hinj⟩ := T₂.smooth_annulus a
      exact ⟨shiftPt T₁ T₂ ∘ g, (contDiff_shiftPt T₁ T₂).comp hg, fun θ s => by
        rw [Function.comp_apply, hgeq]
        exact (juxtFun_side₂ T₁ T₂ (.inr (a, Circle.exp θ, s))).symm,
        fun θ s => injective_fderiv_shiftPt_comp T₁ T₂ hg (hinj θ s)⟩
  label := juxtLabel T₁ T₂
  slot := juxtSlot T₁ T₂
  slot_spec i e := by
    have hw := juxtWidth_pos T₁ T₂
    induction i using Fin.addCases with
    | left b =>
      rw [juxtSlot_castAdd]
      have hsp := T₁.slot_spec b e
      rcases hs : T₁.slot (b, e) with k | k
      · simp only [hs] at hsp
        obtain ⟨h1, h2⟩ := hsp
        refine ⟨?_, fun s => ?_⟩
        · show (T₁.source ++ T₂.source)[(leftIdx (l₂ := T₂.source) k : ℕ)] = _
          rw [getElem_leftIdx]
          simpa [juxtLabel] using h1
        · exact (juxtFun_side₁ T₁ T₂ (.inl (b, _, s))).trans (h2 s)
      · simp only [hs] at hsp
        obtain ⟨h1, h2⟩ := hsp
        refine ⟨?_, fun s => ?_⟩
        · show (T₁.target ++ T₂.target)[(leftIdx (l₂ := T₂.target) k : ℕ)] = _
          rw [getElem_leftIdx]
          simpa [juxtLabel] using h1
        · exact (juxtFun_side₁ T₁ T₂ (.inl (b, _, s))).trans (h2 s)
    | right b =>
      rw [juxtSlot_natAdd]
      have hsp := T₂.slot_spec b e
      rcases hs : T₂.slot (b, e) with k | k
      · simp only [hs] at hsp
        obtain ⟨h1, h2⟩ := hsp
        refine ⟨?_, fun s => ?_⟩
        · show (T₁.source ++ T₂.source)[(rightIdx (l₁ := T₁.source) k : ℕ)] = _
          rw [getElem_rightIdx]
          simpa [juxtLabel] using h1
        · refine (juxtFun_side₂ T₁ T₂ (.inl (b, _, s))).trans ?_
          rw [h2 s, shiftPt_ribbonEnd_low T₁ T₂ _ _ (by linarith)]
          rfl
      · simp only [hs] at hsp
        obtain ⟨h1, h2⟩ := hsp
        refine ⟨?_, fun s => ?_⟩
        · show (T₁.target ++ T₂.target)[(rightIdx (l₁ := T₁.target) k : ℕ)] = _
          rw [getElem_rightIdx]
          simpa [juxtLabel] using h1
        · refine (juxtFun_side₂ T₁ T₂ (.inl (b, _, s))).trans ?_
          rw [h2 s, shiftPt_ribbonEnd_high T₁ T₂ _ _ (by linarith)]
          rfl
  mem_Icc x := by
    rcases side_cover T₁ T₂ x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · show (juxtFun T₁ T₂ (side₁ T₁ T₂ y)).2.2 ∈ _
      rw [juxtFun_side₁]
      exact T₁.mem_Icc y
    · show (juxtFun T₁ T₂ (side₂ T₁ T₂ y)).2.2 ∈ _
      rw [juxtFun_side₂]
      exact T₂.mem_Icc y
  mem_Ioo x := by
    rcases side_cover T₁ T₂ x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rcases T₁.mem_Ioo y with h | ⟨b, e, s, rfl⟩
      · left
        show (juxtFun T₁ T₂ (side₁ T₁ T₂ y)).2.2 ∈ _
        rw [juxtFun_side₁]
        exact h
      · exact Or.inr ⟨Fin.castAdd _ b, e, s, rfl⟩
    · rcases T₂.mem_Ioo y with h | ⟨b, e, s, rfl⟩
      · left
        show (juxtFun T₁ T₂ (side₂ T₁ T₂ y)).2.2 ∈ _
        rw [juxtFun_side₂]
        exact h
      · exact Or.inr ⟨Fin.natAdd _ b, e, s, rfl⟩
  straight := by
    have hw := juxtWidth_pos T₁ T₂
    have hS₁ := straightAt_juxtWidth_left T₁ T₂
    have hS₂ := straightAt_juxtWidth_right T₁ T₂
    have hS₁' := hS₁.mono (half_pos hw) (by linarith)
    have hS₂' := hS₂.mono (half_pos hw) (by linarith)
    refine ⟨juxtWidth T₁ T₂ / 2, half_pos hw, fun i e t s hte => ?_, fun x hx => ?_⟩
    · induction i using Fin.addCases with
      | left b =>
        rw [juxtSlot_castAdd]
        have hb := hS₁.2.1 b e t s (by linarith)
        rcases hs : T₁.slot (b, e) with k | k
        · simp only [hs] at hb
          exact (juxtFun_side₁ T₁ T₂ (.inl (b, t, s))).trans hb
        · simp only [hs] at hb
          exact (juxtFun_side₁ T₁ T₂ (.inl (b, t, s))).trans hb
      | right b =>
        rw [juxtSlot_natAdd]
        have hb := hS₂.2.1 b e t s (by linarith)
        rcases hs : T₂.slot (b, e) with k | k
        · simp only [hs] at hb
          refine (juxtFun_side₂ T₁ T₂ (.inl (b, t, s))).trans ?_
          rw [hb, shiftPt_ribbonEnd_low T₁ T₂ _ _ hte.le]
          rfl
        · simp only [hs] at hb
          refine (juxtFun_side₂ T₁ T₂ (.inl (b, t, s))).trans ?_
          rw [hb, shiftPt_ribbonEnd_high T₁ T₂ _ _ (by linarith)]
          rfl
    · rcases side_cover T₁ T₂ x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · have hx' : (T₁.toFun y).2.2 < juxtWidth T₁ T₂ / 2 ∨
            1 - juxtWidth T₁ T₂ / 2 < (T₁.toFun y).2.2 := by
          have := juxtFun_side₁ T₁ T₂ y
          have hx'' : (juxtFun T₁ T₂ (side₁ T₁ T₂ y)).2.2 < juxtWidth T₁ T₂ / 2 ∨
              1 - juxtWidth T₁ T₂ / 2 < (juxtFun T₁ T₂ (side₁ T₁ T₂ y)).2.2 := hx
          rwa [this] at hx''
        obtain ⟨b, e, t, s, hte, rfl⟩ := hS₁'.2.2 y hx'
        exact ⟨Fin.castAdd _ b, e, t, s, hte, rfl⟩
      · have hx' : (T₂.toFun y).2.2 < juxtWidth T₁ T₂ / 2 ∨
            1 - juxtWidth T₁ T₂ / 2 < (T₂.toFun y).2.2 := by
          have := juxtFun_side₂ T₁ T₂ y
          have hx'' : (juxtFun T₁ T₂ (side₂ T₁ T₂ y)).2.2 < juxtWidth T₁ T₂ / 2 ∨
              1 - juxtWidth T₁ T₂ / 2 < (juxtFun T₁ T₂ (side₂ T₁ T₂ y)).2.2 := hx
          rw [this] at hx''
          exact hx''
        obtain ⟨b, e, t, s, hte, rfl⟩ := hS₂'.2.2 y hx'
        exact ⟨Fin.natAdd _ b, e, t, s, hte, rfl⟩

end TangleStacking
