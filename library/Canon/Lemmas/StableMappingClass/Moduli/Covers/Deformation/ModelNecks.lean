/-
The necks between two nearby model curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.ModelMap
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Necks

/-!
# The necks of a model curve

At a node of the model of `w₀` the model of a nearby `w` has a neck: two discs round the branches
if the node is kept, and an annulus if it is smoothed.

## Main definitions

* `CoverDiscs.IsModelCurve`: a stable curve with the normalisation, kept nodes and marks of a
  model curve.
* `CoverDiscs.neckSet`.

## Main results

* `CoverDiscs.IsModelCurve.isNeck_neckSet`, `CoverDiscs.IsModelMove.neckSet_inter`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The curve has the normalisation, the kept nodes and the marks of the model curve. -/
structure IsModelCurve (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8) (D : StableNodalCurve g n)
    (e : F.Carrier w hw ≃ₜ D.carrier) (ι : Fin D.nodes ≃ F.keptNode w) : Prop where
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e
  node_eq : ∀ l, D.node l = (e (F.specialPoint w hw (.inr ((ι l).1, false))),
    e (F.specialPoint w hw (.inr ((ι l).1, true))))
  mark_eq : ∀ i, D.mark i = e (F.markPoint w hw i)

/-- The neck of a node: up to radius `r` on both sides. -/
def neckSet (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8) (r : ℝ) (k : Fin C.nodes) :
    Set (F.Carrier w hw) :=
  {y | ∃ b v, v ∈ pieceDom w (.inr (k, b)) ∧ ‖v‖ ≤ r ∧ ‖(w.2.1 k).2‖ ≤ r * ‖v‖ ∧
    F.piecePatch w hw (.inr (k, b)) v = y}

variable {F}

namespace IsModelCurve

variable {w : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8} {D : StableNodalCurve g n}
  {e : F.Carrier w hw ≃ₜ D.carrier} {ι : Fin D.nodes ≃ F.keptNode w}
  (hD : F.IsModelCurve w hw D e ι)
include hD

/-- The branches are the centres of the discs of the kept nodes. -/
theorem branch_eq (l : Fin D.nodes) (b : Bool) :
    (toNodalCurve D).branch (l, b) = e (F.piecePatch w hw (.inr ((ι l).1, b)) 0) ∧
      (0 : ℂ) ∈ pieceDom w (.inr ((ι l).1, b)) := by
  have ht := (ι l).2
  have h := (F.specialPoint_markPoint_eq w hw).1 (.inr ((ι l).1, b))
  have hm := (specialValue_mem hw (F := F) (.inr ((ι l).1, b))).1
  have hv : F.specialValue w (.inr ((ι l).1, b)) = 0 := by
    simp [specialValue, halfPow, ht]
  have hs : pieceSource w (.inr ((ι l).1, b) : Cut F.crit C.nodes) = .inr ((ι l).1, b) := by
    simp [pieceSource, ht]
  rw [hs, hv] at h hm
  refine ⟨?_, hm⟩
  rw [← h]
  change (if b then (D.node l).2 else (D.node l).1) = _
  rw [hD.node_eq]
  cases b <;> rfl

/-- A branch in a model is the centre of a disc of a kept node. -/
theorem of_mem_branchSet {q : Cut F.crit C.nodes} {v : ℂ} (hv : v ∈ pieceDom w q)
    (h : e (F.piecePatch w hw q v) ∈ D.branchSet) :
    v = 0 ∧ ∃ k b, q = .inr (k, b) ∧ (w.2.1 k).2 = 0 := by
  rw [← toNodalCurve_branchSet] at h
  obtain ⟨⟨l, b⟩, hl⟩ := h
  obtain ⟨h₁, h₂⟩ := hD.branch_eq l b
  obtain ⟨rfl, rfl⟩ := F.piecePatch_inj w hw h₂ hv (e.injective (h₁.symm.trans hl))
  exact ⟨rfl, _, _, rfl, (ι l).2⟩

/-- The marks lie in no model. -/
theorem mark_ne {q : Cut F.crit C.nodes} {v : ℂ} (hv : v ∈ pieceDom w q) (i : Fin n) :
    D.mark i ≠ e (F.piecePatch w hw q v) := by
  intro h
  rw [hD.mark_eq, (F.specialPoint_markPoint_eq w hw).2] at h
  have hm := Param.norm_mark_lt hw i
  have hdisc : (F.coord (.inr i)).symm (w.2.2 i) ∈ F.markDisc i :=
    ⟨_, mem_closedBall_zero_iff.2 (hm.le.trans (by norm_num)), rfl⟩
  obtain ⟨hsub, hd⟩ := F.markDisc_subset i
  obtain ⟨s, hs, -, -⟩ :=
    (F.corePatch_eq_piecePatch_iff w hw (hsub hdisc) hv).1 (e.injective h)
  exact disjoint_left.1 (hd s) hdisc hs

/-- A disc round a kept branch is a marked disc. -/
theorem isMarkedDisc_closedBall {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) (l : Fin D.nodes)
    (b : Bool) :
    IsMarkedDisc D ((e ∘ F.piecePatch w hw (.inr ((ι l).1, b))) '' sphere 0 r)
      ((toNodalCurve D).branch (l, b))
      ((e ∘ F.piecePatch w hw (.inr ((ι l).1, b))) '' closedBall 0 r) := by
  obtain ⟨hbr, h0⟩ := hD.branch_eq l b
  have hmem : ∀ v : ℂ, ‖v‖ ≤ r → v ∈ pieceDom w (.inr ((ι l).1, b)) := fun v hv =>
    ⟨Or.inl (ι l).2, by
      simp only [pieceRadius, (ι l).2, zero_div, add_zero]
      linarith [norm_add_le v (w.2.1 (ι l).1).1, (Param.norm_node_lt hw (ι l).1).1]⟩
  have hsc : ∀ v : closedBall (0 : ℂ) 1, ‖(r : ℂ) * v‖ ≤ r := fun v => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 v.2)
  have hsurj : ∀ v : ℂ, ‖v‖ ≤ r → ∃ u : closedBall (0 : ℂ) 1, (r : ℂ) * u = v ∧
      ‖(u : ℂ)‖ = ‖v‖ / r := fun v hv => by
    have e₁ : ‖v / (r : ℂ)‖ = ‖v‖ / r := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact ⟨⟨v / r, mem_closedBall_zero_iff.2 (e₁ ▸ (div_le_one hr).2 hv)⟩,
      mul_div_cancel₀ v (Complex.ofReal_ne_zero.2 hr.ne'), e₁⟩
  refine ⟨⟨fun v => e (F.piecePatch w hw (.inr ((ι l).1, b)) ((r : ℂ) * v)),
    e.continuous.comp ((F.piecePatch w hw _).continuousOn.comp_continuous
      (continuous_const.mul continuous_subtype_val)
      fun v => by rw [source_piecePatch]; exact hmem _ (hsc v))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v v' h
    have h' := (F.piecePatch_inj w hw (hmem _ (hsc v)) (hmem _ (hsc v')) (e.injective h)).2
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h')
  · ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, mem_closedBall_zero_iff.2 (hsc v), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu, -⟩ := hsurj v (mem_closedBall_zero_iff.1 hv)
      exact ⟨u, by rw [← hu]; rfl⟩
  · ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨_, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, (hv : ‖(v : ℂ)‖ = 1), mul_one]
    · rintro ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      obtain ⟨u, hu, hu'⟩ := hsurj v hv.le
      exact ⟨u, by rw [hv, div_self hr.ne'] at hu'; exact hu', by rw [← hu]; rfl⟩
  · simp only [ContinuousMap.coe_mk, mul_zero]
    exact hbr.symm
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, Or.inl ?_⟩)
    · rintro _ ⟨⟨v, hv, rfl⟩, hsp | ⟨i, hi⟩⟩
      · obtain ⟨rfl, -⟩ := hD.of_mem_branchSet (hmem v (mem_closedBall_zero_iff.1 hv)) hsp
        exact hbr.symm
      · exact absurd hi (hD.mark_ne (hmem v (mem_closedBall_zero_iff.1 hv)) i)
    · exact hbr ▸ ⟨0, mem_closedBall_self hr.le, rfl⟩
    · exact toNodalCurve_branchSet D ▸ mem_range_self _

omit hD in
/-- The circles of a neck lie in it. -/
theorem mem_pieceDom_of_band (hw : ‖w‖ < 1 / 8) {r : ℝ} (hr' : r ≤ 1 / 2) {k : Fin C.nodes}
    (ht : (w.2.1 k).2 ≠ 0) {v : ℂ} (hv : ‖v‖ ≤ r) (hv' : ‖(w.2.1 k).2‖ ≤ r * ‖v‖) :
    v ≠ 0 ∧ v ∈ pieceDom w (.inr (k, false) : Cut F.crit C.nodes) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero, norm_le_zero_iff] at hv'
    exact ht hv'
  refine ⟨hv0, Or.inr ⟨hv0, rfl⟩, ?_⟩
  have h : ‖(w.2.1 k).2 / v‖ ≤ r := by rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 hv0)]
  have h₁ : pieceRadius w (.inr (k, false) : Cut F.crit C.nodes) v ≤
      ‖v‖ + ‖(w.2.1 k).2 / v‖ + ‖(w.2.1 k).1‖ := norm_add₃_le
  linarith [(Param.norm_node_lt hw k).1]

/-- A smoothed node leaves an annulus. -/
theorem isNeck_neckSet_of_ne {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) {k : Fin C.nodes}
    (ht : (w.2.1 k).2 ≠ 0) (hsmall : ‖(w.2.1 k).2‖ < r * r) :
    IsNeck D ((e ∘ F.piecePatch w hw (.inr (k, false))) '' sphere 0 r)
      ((e ∘ F.piecePatch w hw (.inr (k, false))) '' sphere 0 (‖(w.2.1 k).2‖ / r))
      (e '' F.neckSet w hw r k) := by
  set q : ℝ := ‖(w.2.1 k).2‖ / r with hq
  have hq0 : 0 < q := div_pos (norm_pos_iff.2 ht) hr
  have hqr : q < r := by rwa [hq, div_lt_iff₀ hr]
  let s : unitInterval → ℝ := fun τ => (1 - τ) * r + τ * q
  have hs : ∀ τ, q ≤ s τ ∧ s τ ≤ r := fun τ =>
    ⟨by nlinarith [τ.2.2], by nlinarith [τ.2.1]⟩
  have hs0 : ∀ τ, 0 < s τ := fun τ => hq0.trans_le (hs τ).1
  have hdom : ∀ v : ℂ, q ≤ ‖v‖ → ‖v‖ ≤ r →
      ‖v‖ ≤ r ∧ ‖(w.2.1 k).2‖ ≤ r * ‖v‖ ∧
        v ∈ pieceDom w (.inr (k, false) : Cut F.crit C.nodes) := by
    intro v h₁ h₂
    have h : ‖(w.2.1 k).2‖ ≤ r * ‖v‖ := by
      rw [hq, div_le_iff₀ hr] at h₁
      linarith [mul_comm r ‖v‖]
    exact ⟨h₂, h, (mem_pieceDom_of_band (hw := hw) hr' ht h₂ h).2⟩
  have hn : ∀ (ζ : Circle) (τ : unitInterval), ‖(s τ : ℂ) * ζ‖ = s τ := fun ζ τ => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (hs0 τ).le]
  have hm : ∀ p : Circle × unitInterval,
      (s p.2 : ℂ) * p.1 ∈ pieceDom w (.inr (k, false) : Cut F.crit C.nodes) := fun p =>
    (hdom _ ((hn p.1 p.2).symm ▸ (hs p.2).1) ((hn p.1 p.2).symm ▸ (hs p.2).2)).2.2
  have hsurj : ∀ v : ℂ, v ≠ 0 → ∀ τ, s τ = ‖v‖ → ∃ ζ : Circle, (s τ : ℂ) * ζ = v :=
    fun v hv0 τ hτ => ⟨circleDirection ⟨v, hv0⟩, by
      change (s τ : ℂ) * (v / ‖v‖) = v
      rw [hτ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv0))]⟩
  refine Or.inl ⟨⟨fun p => e (F.piecePatch w hw (.inr (k, false)) ((s p.2 : ℂ) * p.1)),
    e.continuous.comp ((F.piecePatch w hw _).continuousOn.comp_continuous (by fun_prop)
      fun p => by rw [source_piecePatch]; exact hm p)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨ζ, τ⟩ ⟨ζ', τ'⟩ h
    have h' := (F.piecePatch_inj w hw (hm (ζ, τ)) (hm (ζ', τ')) (e.injective h)).2
    have hτ : s τ = s τ' := (hn ζ τ).symm.trans ((congrArg norm h').trans (hn ζ' τ'))
    have hττ : (τ : ℝ) = τ' :=
      mul_right_cancel₀ (sub_ne_zero.2 hqr.ne) (by simp only [s] at hτ; linarith)
    obtain rfl := Subtype.ext hττ
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hs0 τ).ne') h')) rfl
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨h₁, h₂, h₃⟩ := hdom _ ((hn p.1 p.2).symm ▸ (hs p.2).1)
        ((hn p.1 p.2).symm ▸ (hs p.2).2)
      exact ⟨_, ⟨false, _, h₃, h₁, h₂, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, v, hv, h₁, h₂, rfl⟩, rfl⟩
      obtain ⟨hv0, rfl⟩ := hv.1.resolve_left ht
      have h₃ : q ≤ ‖v‖ := by rw [hq, div_le_iff₀ hr]; linarith [mul_comm r ‖v‖]
      let τ : unitInterval := ⟨(r - ‖v‖) / (r - q), by
        constructor
        · exact div_nonneg (by linarith) (by linarith)
        · rw [div_le_one (by linarith)]; linarith⟩
      obtain ⟨ζ, hζ⟩ := hsurj v hv0 τ (by
        simp only [s, τ]
        field_simp [sub_ne_zero.2 hqr.ne']
        ring)
      exact ⟨(ζ, τ), by simp only [ContinuousMap.coe_mk, hζ]⟩
  · ext y
    constructor
    · rintro ⟨⟨ζ, τ⟩, hτ, rfl⟩
      obtain rfl : τ = 0 := hτ
      refine ⟨_, mem_sphere_zero_iff_norm.2 ((hn ζ 0).trans ?_), rfl⟩
      simp [s, q]
    · rintro ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      obtain ⟨ζ, hζ⟩ := hsurj v (norm_ne_zero_iff.1 (by rw [hv]; exact hr.ne')) 0 (by simp [s, hv])
      exact ⟨(ζ, 0), rfl, by simp only [ContinuousMap.coe_mk, hζ]; rfl⟩
  · ext y
    constructor
    · rintro ⟨⟨ζ, τ⟩, hτ, rfl⟩
      obtain rfl : τ = 1 := hτ
      refine ⟨_, mem_sphere_zero_iff_norm.2 ((hn ζ 1).trans ?_), rfl⟩
      simp [s, q]
    · rintro ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      obtain ⟨ζ, hζ⟩ := hsurj v (norm_ne_zero_iff.1 (by rw [hv]; exact hq0.ne')) 1 (by simp [s, hv])
      exact ⟨(ζ, 1), rfl, by simp only [ContinuousMap.coe_mk, hζ]; rfl⟩
  · rw [disjoint_left]
    rintro _ ⟨_, ⟨b, v, hv, h₁, h₂, rfl⟩, rfl⟩ (h | ⟨i, hi⟩)
    · obtain ⟨-, k', b', hk, ht'⟩ := hD.of_mem_branchSet hv h
      obtain ⟨rfl, -⟩ : k = k' ∧ b = b' := by simpa using hk
      exact ht ht'
    · exact hD.mark_ne hv i hi

/-- **The necks.**  The flipped circles of radius `r` bound necks. -/
theorem isNeck_neckSet {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) {k : Fin C.nodes}
    (hsmall : ‖(w.2.1 k).2‖ < r * r) :
    IsNeck D
      ((fun u => e (F.piecePatch w hw (pieceSource w (.inr (k, false)))
        (modelFlip w (.inr (k, false)) u))) '' sphere 0 r)
      ((fun u => e (F.piecePatch w hw (pieceSource w (.inr (k, true)))
        (modelFlip w (.inr (k, true)) u))) '' sphere 0 r)
      (e '' F.neckSet w hw r k) := by
  by_cases ht : (w.2.1 k).2 = 0
  · obtain ⟨l, hl⟩ := ι.surjective ⟨k, ht⟩
    have hk : (ι l).1 = k := congrArg Subtype.val hl
    have he : ∀ b : Bool, (fun u => e (F.piecePatch w hw (pieceSource w (.inr (k, b)))
        (modelFlip w (.inr (k, b)) u))) = e ∘ F.piecePatch w hw (.inr ((ι l).1, b)) := by
      intro b
      funext u
      simp [pieceSource, modelFlip, ht, hk]
    rw [he, he]
    refine Or.inr ⟨_, _, _, _, ?_, ?_, ?_, hD.isMarkedDisc_closedBall hr hr' l false,
      hD.isMarkedDisc_closedBall hr hr' l true⟩
    · exact ⟨l, rfl⟩
    · have hmem : ∀ b (v : ℂ), ‖v‖ ≤ r → v ∈ pieceDom w (.inr ((ι l).1, b)) := fun b v hv =>
        ⟨Or.inl (ι l).2, by
          simp only [pieceRadius, (ι l).2, zero_div, add_zero]
          linarith [norm_add_le v (w.2.1 (ι l).1).1, (Param.norm_node_lt hw (ι l).1).1]⟩
      rw [disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
      have := (F.piecePatch_inj w hw (hmem true u' (mem_closedBall_zero_iff.1 hu'))
        (hmem false u (mem_closedBall_zero_iff.1 hu)) (e.injective h)).1
      simp at this
    · rw [image_comp e, image_comp e, ← image_union]
      congr 1
      ext y
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> rw [mem_closedBall_zero_iff] at hv <;>
          [refine ⟨false, v, ⟨Or.inl ?_, ?_⟩, hv, ?_, by rw [hk]⟩;
            refine ⟨true, v, ⟨Or.inl ?_, ?_⟩, hv, ?_, by rw [hk]⟩] <;>
          simp only [pieceRadius, ht, norm_zero, zero_div, add_zero] <;>
          first
            | positivity
            | linarith [norm_add_le v (w.2.1 k).1, (Param.norm_node_lt hw k).1]
      · rintro ⟨b, v, -, hv, -, rfl⟩
        cases b
        · exact Or.inl ⟨v, mem_closedBall_zero_iff.2 hv, by rw [hk]⟩
        · exact Or.inr ⟨v, mem_closedBall_zero_iff.2 hv, by rw [hk]⟩
  · have he₀ : (fun u => e (F.piecePatch w hw (pieceSource w (.inr (k, false)))
        (modelFlip w (.inr (k, false)) u))) = e ∘ F.piecePatch w hw (.inr (k, false)) := by
      funext u
      simp [pieceSource, modelFlip]
    have he₁ : (fun u => e (F.piecePatch w hw (pieceSource w (.inr (k, true)))
        (modelFlip w (.inr (k, true)) u))) =
        (e ∘ F.piecePatch w hw (.inr (k, false))) ∘ fun u => (w.2.1 k).2 / u := by
      funext u
      simp [pieceSource, modelFlip, ht]
    have hflip : (fun u : ℂ => (w.2.1 k).2 / u) '' sphere 0 r =
        sphere 0 (‖(w.2.1 k).2‖ / r) := by
      ext v
      simp only [mem_image, mem_sphere_zero_iff_norm]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [norm_div, hu]
      · intro hv
        have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by
          rw [hv]
          exact (div_pos (norm_pos_iff.2 ht) hr).ne')
        refine ⟨(w.2.1 k).2 / v, ?_, div_div_cancel₀ ht⟩
        rw [norm_div, hv, div_div_cancel₀ (norm_ne_zero_iff.2 ht)]
    rw [he₀, he₁, image_comp (e ∘ F.piecePatch w hw (.inr (k, false))), hflip]
    exact hD.isNeck_neckSet_of_ne hr hr' ht hsmall

end IsModelCurve

/-- Different nodes have disjoint necks. -/
theorem disjoint_neckSet (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8) (r : ℝ)
    {k k' : Fin C.nodes} (hk : k ≠ k') : Disjoint (F.neckSet w hw r k) (F.neckSet w hw r k') := by
  rw [disjoint_left]
  rintro _ ⟨b, v, hv, -, -, rfl⟩ ⟨b', v', hv', -, -, h⟩
  exact hk (congrArg Prod.fst (Sum.inr_injective (F.piecePatch_inj w hw hv' hv h).1)).symm

namespace IsModelMove

variable {w₀ w : Param F.crit C.nodes n} {r ε : ℝ} {G : Cut F.crit C.nodes → ℂ ≃ₜ ℂ}
  {Φ : C.carrier → C.carrier} (hM : F.IsModelMove w₀ w r ε G Φ)
include hM

/-- On a rim the map is the flip. -/
theorem modelMap_rim {k : Fin C.nodes} (ht : (w₀.2.1 k).2 = 0) (b : Bool) {u : ℂ}
    (hu : ‖u‖ = r) :
    u ∈ modelDomain w₀ r (.inr (k, b)) ∧
      F.modelMap w₀ hM.smallBase w hM.small G Φ
          (F.piecePatch w₀ hM.smallBase (.inr (k, b)) u) =
        F.piecePatch w hM.small (pieceSource w (.inr (k, b))) (modelFlip w (.inr (k, b)) u) := by
  have hp : IsNodeAt w₀ (.inr (k, b) : Cut F.crit C.nodes) := ⟨k, b, rfl, ht⟩
  have hd := (hM.node_mem_pieceDom hp hu.le).1
  refine ⟨⟨hd, fun _ => hu.ge⟩, ?_⟩
  rw [hM.modelMap_piece hd, movePiece, hM.piece_id _ hp u (hu.le.trans hM.radius_le)]

/-- A point goes to the neck only from the rims. -/
theorem neckSet_inter {y : F.Carrier w₀ hM.smallBase} (hy : y ∈ F.movedSet w₀ hM.smallBase r)
    {k : Fin C.nodes} (ht : (w₀.2.1 k).2 = 0)
    (h : F.modelMap w₀ hM.smallBase w hM.small G Φ y ∈ F.neckSet w hM.small r k) :
    ∃ b u, ‖u‖ = r ∧ F.piecePatch w₀ hM.smallBase (.inr (k, b)) u = y := by
  obtain ⟨b', v, hv, h₁, h₂, he⟩ := h
  rcases hM.exists_of_mem_movedSet hy with ⟨p, u, hu, rfl⟩ | ⟨x, hx, hs, rfl⟩
  · rw [hM.modelMap_piece hu.1] at he
    obtain ⟨hs, hf⟩ := F.piecePatch_inj w hM.small hv (hM.piece_mem p u hu) he
    rcases p with j | ⟨l, b⟩
    · simp [pieceSource] at hs
    obtain ⟨rfl, hb'⟩ : k = l ∧ _ := by simpa [pieceSource] using hs
    have hp : IsNodeAt w₀ (.inr (k, b) : Cut F.crit C.nodes) := ⟨k, b, rfl, ht⟩
    have hge := (hM.flip_ne_zero hu).2 hp
    have hle : ‖G (.inr (k, b)) u‖ ≤ r := by
      by_cases hfl : b = true ∧ (w.2.1 k).2 ≠ 0
      · rw [hf, modelFlip, if_pos hfl, norm_div, mul_div_assoc'] at h₂
        have hpos : 0 < ‖G (.inr (k, b)) u‖ := hM.radius_pos.trans_le hge
        rw [le_div_iff₀ hpos] at h₂
        exact le_of_mul_le_mul_left (by linarith [mul_comm r ‖(w.2.1 k).2‖])
          (norm_pos_iff.2 hfl.2)
      · rwa [hf, modelFlip, if_neg hfl] at h₁
    have hu' : u = G (.inr (k, b)) u :=
      (G (.inr (k, b))).injective
        (hM.piece_id _ hp _ (hle.trans hM.radius_le)).symm
    exact ⟨b, u, (congrArg norm hu').trans (le_antisymm hle hge), rfl⟩
  · rw [hM.modelMap_core hx fun s h => absurd h (hs s)] at he
    exact absurd he.symm (hM.movePiece_ne hx hs hv)

/-- The flipped circle is in the neck. -/
theorem rim_mem_neckSet {k : Fin C.nodes} (ht : (w₀.2.1 k).2 = 0) (b : Bool) {u : ℂ}
    (hu : ‖u‖ = r) :
    F.piecePatch w hM.small (pieceSource w (.inr (k, b))) (modelFlip w (.inr (k, b)) u) ∈
      F.neckSet w hM.small r k := by
  have hd := (hM.modelMap_rim ht b hu).1
  have hG := hM.piece_id _ ⟨k, b, rfl, ht⟩ u (hu.le.trans hM.radius_le)
  have hv := hM.piece_mem _ u hd
  rw [hG] at hv
  have hlt := hM.node_small k ht
  have hr := hM.radius_pos
  obtain ⟨b', hb'⟩ : ∃ b', pieceSource w (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, b') :=
    ⟨_, rfl⟩
  rw [hb'] at hv ⊢
  refine ⟨b', _, hv, ?_, ?_, rfl⟩ <;> simp only [modelFlip] <;> split_ifs with hfl
  · rw [norm_div, hu, div_le_iff₀ hr]
    exact hlt.le
  · exact hu.le
  · rw [norm_div, hu, mul_div_cancel₀ _ hr.ne']
  · rw [hu]
    exact hlt.le

end IsModelMove

end StableMappingClass.Moduli.CoverDiscs
