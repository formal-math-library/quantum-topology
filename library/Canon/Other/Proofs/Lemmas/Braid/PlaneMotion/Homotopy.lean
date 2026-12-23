import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Insert
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Homotopies of tracks

Tracks are homotopic when smooth families of tracks lead from one to the other. Homotopic tracks
put into a knot give knots that are isotopic near the slab. Concatenation and reversal respect
homotopy, and for motions they are the tracks of the motions run one after the other and backwards.
-/

noncomputable section

open Set Relation
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.PlaneMotion

variable {C S : Set ℂ} {γ δ γ' δ' : ℂ → ℝ → ℂ}

/-- Tracks of the same points that agree there are tracks. -/
lemma IsTracks.congr (h : IsTracks C S γ) (e : ∀ q ∈ S, γ q = δ q) : IsTracks C S δ where
  contDiff q hq := e q hq ▸ h.contDiff q hq
  ends q hq := e q hq ▸ h.ends q hq
  mem q hq := e q hq ▸ h.mem q hq
  injective q hq q' hq' := e q hq ▸ e q' hq' ▸ h.injective q hq q' hq'

/-- A smooth family of tracks leads from `γ` to `δ`. -/
def IsHomotopyStep (C S : Set ℂ) (γ δ : ℂ → ℝ → ℂ) : Prop :=
  ∃ Γ : ℝ → ℂ → ℝ → ℂ, (∀ q ∈ S, ContDiff ℝ ∞ fun x : ℝ × ℝ => Γ x.1 q x.2) ∧
    (∀ s, IsTracks C S (Γ s)) ∧ (∀ q ∈ S, Γ 0 q = γ q) ∧ ∀ q ∈ S, Γ 1 q = δ q

/-- Tracks joined by finitely many families of tracks. -/
def Homotopic (C S : Set ℂ) : (ℂ → ℝ → ℂ) → (ℂ → ℝ → ℂ) → Prop :=
  TransGen (IsHomotopyStep C S)

namespace IsHomotopyStep

lemma left (h : IsHomotopyStep C S γ δ) : IsTracks C S γ :=
  let ⟨_, _, hΓ, h₀, _⟩ := h
  (hΓ 0).congr h₀

lemma right (h : IsHomotopyStep C S γ δ) : IsTracks C S δ :=
  let ⟨_, _, hΓ, _, h₁⟩ := h
  (hΓ 1).congr h₁

/-- A family over `[0, 1]` gives a step. -/
theorem of_family {Γ : ℝ → ℂ → ℝ → ℂ} (hsm : ∀ q ∈ S, ContDiff ℝ ∞ fun x : ℝ × ℝ => Γ x.1 q x.2)
    (hΓ : ∀ s ∈ Icc (0 : ℝ) 1, IsTracks C S (Γ s)) (h₀ : ∀ q ∈ S, Γ 0 q = γ q)
    (h₁ : ∀ q ∈ S, Γ 1 q = δ q) : IsHomotopyStep C S γ δ :=
  ⟨fun s => Γ (smoothTransition s),
    fun q hq => (hsm q hq).comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
    fun s => hΓ _ ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩,
    fun q hq => by simpa [smoothTransition.zero] using h₀ q hq,
    fun q hq => by simpa [smoothTransition.one] using h₁ q hq⟩

lemma symm (h : IsHomotopyStep C S γ δ) : IsHomotopyStep C S δ γ :=
  let ⟨Γ, hsm, hΓ, h₀, h₁⟩ := h
  ⟨fun s => Γ (1 - s),
    fun q hq => (hsm q hq).comp (f := fun x : ℝ × ℝ => (1 - x.1, x.2))
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
    fun _ => hΓ _, fun q hq => by simpa using h₁ q hq, fun q hq => by simpa using h₀ q hq⟩

lemma of_eq (h : IsTracks C S γ) (e : ∀ q ∈ S, γ q = δ q) : IsHomotopyStep C S γ δ :=
  ⟨fun _ => γ, fun q hq => (h.contDiff q hq).comp contDiff_snd, fun _ => h, fun _ _ => rfl, e⟩

end IsHomotopyStep

namespace Homotopic

lemma of_eq (h : IsTracks C S γ) (e : ∀ q ∈ S, γ q = δ q) : Homotopic C S γ δ :=
  .single (.of_eq h e)

lemma left (h : Homotopic C S γ δ) : IsTracks C S γ := by
  induction h using TransGen.head_induction_on with
  | single h => exact h.left
  | head h _ _ => exact h.left

lemma right (h : Homotopic C S γ δ) : IsTracks C S δ := by
  cases h with
  | single h => exact h.right
  | tail _ h => exact h.right

lemma symm (h : Homotopic C S γ δ) : Homotopic C S δ γ := by
  induction h with
  | single h => exact .single h.symm
  | tail _ h ih => exact .head h.symm ih

lemma trans {ε : ℂ → ℝ → ℂ} (h : Homotopic C S γ δ) (h' : Homotopic C S δ ε) :
    Homotopic C S γ ε :=
  TransGen.trans h h'

/-- Homotopic tracks give knots that are isotopic near the slab. -/
theorem isotopicNear_insert {K : Knot} (hK : MeetsInLines K C S) (h : Homotopic C S γ δ) :
    (hK.insert h.left).IsotopicNear (slab C) (hK.insert h.right) := by
  have step : ∀ {γ δ} (h : IsHomotopyStep C S γ δ),
      (hK.insert h.left).IsotopicNear (slab C) (hK.insert h.right) := by
    intro γ δ h
    obtain ⟨Γ, hsm, hΓ, h₀, h₁⟩ := h
    have e₀ : (hK.insert (γ := γ) ((hΓ 0).congr h₀)).IsotopicNear (slab C)
        (hK.insert (hΓ 0)) :=
      .of_curve_eq (hK.insert_congr _ _ fun q hq z _ => by rw [h₀ q hq])
    have e₁ : (hK.insert (γ := δ) ((hΓ 1).congr h₁)).IsotopicNear (slab C)
        (hK.insert (hΓ 1)) :=
      .of_curve_eq (hK.insert_congr _ _ fun q hq z _ => by rw [h₁ q hq])
    exact e₀.trans ((hK.isotopicNear_insert_family hsm fun s _ => hΓ s).trans
      e₁.symm)
  induction h with
  | single h => exact step h
  | tail h h' ih => exact ih.trans (step h')

end Homotopic

/-- The tracks `γ` up to the time `a` and `δ` afterwards. -/
def concat (a : ℝ) (γ δ : ℂ → ℝ → ℂ) (q : ℂ) (z : ℝ) : ℂ :=
  γ q (z / a) + (δ q ((z - a) / (1 - a)) - q)

/-- The tracks run backwards. -/
def reverse (γ : ℂ → ℝ → ℂ) (q : ℂ) (z : ℝ) : ℂ := γ q (1 - z)

namespace IsTracks

variable (hγ : IsTracks C S γ) (hδ : IsTracks C S δ) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)

include hδ ha in
lemma concat_of_le {q : ℂ} (hq : q ∈ S) {z : ℝ} (hz : z ≤ a) :
    concat a γ δ q z = γ q (z / a) := by
  rw [concat, hδ.ends q hq _ fun h => absurd h.1 (not_lt.2
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [ha.2]))), sub_self, add_zero]

include hγ ha in
lemma concat_of_ge {q : ℂ} (hq : q ∈ S) {z : ℝ} (hz : a ≤ z) :
    concat a γ δ q z = δ q ((z - a) / (1 - a)) := by
  rw [PlaneMotion.concat, hγ.ends q hq _ fun h => absurd h.2 (not_lt.2 ((one_le_div ha.1).2 hz))]
  ring

include hγ hδ ha in
theorem concat : IsTracks C S (PlaneMotion.concat a γ δ) where
  contDiff q hq := ((hγ.contDiff q hq).comp (contDiff_id.div_const a)).add
    (((hδ.contDiff q hq).comp ((contDiff_id.sub contDiff_const).div_const _)).sub contDiff_const)
  ends q hq z hz := by
    rcases not_and_or.1 hz with h | h
    · rw [not_lt] at h
      rw [hδ.concat_of_le ha hq (h.trans ha.1.le), hγ.ends q hq _ fun h' => absurd h'.1
        (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h ha.1.le))]
    · rw [not_lt] at h
      rw [hγ.concat_of_ge ha hq (ha.2.le.trans h), hδ.ends q hq _ fun h' => absurd h'.2
        (not_lt.2 ((one_le_div (by linarith [ha.2])).2 (by linarith)))]
  mem q hq z := by
    rcases le_total z a with h | h
    · exact hδ.concat_of_le ha hq h ▸ hγ.mem q hq _
    · exact hγ.concat_of_ge ha hq h ▸ hδ.mem q hq _
  injective q hq q' hq' z e := by
    rcases le_total z a with h | h
    · rw [hδ.concat_of_le ha hq h, hδ.concat_of_le ha hq' h] at e
      exact hγ.injective q hq q' hq' _ e
    · rw [hγ.concat_of_ge ha hq h, hγ.concat_of_ge ha hq' h] at e
      exact hδ.injective q hq q' hq' _ e

include hγ in
theorem reverse : IsTracks C S (PlaneMotion.reverse γ) where
  contDiff q hq := (hγ.contDiff q hq).comp (contDiff_const.sub contDiff_id)
  ends q hq z hz := hγ.ends q hq _ fun h => hz ⟨by linarith [h.2], by linarith [h.1]⟩
  mem q hq _ := hγ.mem q hq _
  injective q hq q' hq' _ e := hγ.injective q hq q' hq' _ e

include hγ hδ ha in
/-- The time of the change does not matter. -/
theorem homotopic_concat_concat {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    Homotopic C S (PlaneMotion.concat a γ δ) (PlaneMotion.concat b γ δ) := by
  set c : ℝ → ℝ := fun s => (1 - smoothTransition s) * a + smoothTransition s * b
  have hc : ∀ s, c s ∈ Ioo (0 : ℝ) 1 := fun s => by
    have h := smoothTransition.nonneg s
    have h' := smoothTransition.le_one s
    simp only [c, mem_Ioo]
    constructor
    · nlinarith [mul_nonneg h hb.1.le, mul_nonneg (sub_nonneg.2 h') ha.1.le, ha.1, hb.1]
    · nlinarith [mul_nonneg h (sub_nonneg.2 hb.2.le), mul_nonneg (sub_nonneg.2 h')
        (sub_nonneg.2 ha.2.le), ha.2, hb.2]
  have hcs : ContDiff ℝ ∞ fun x : ℝ × ℝ => c x.1 :=
    (((contDiff_const.sub smoothTransition.contDiff).mul contDiff_const).add
      (smoothTransition.contDiff.mul contDiff_const)).comp contDiff_fst
  refine .single ⟨fun s => PlaneMotion.concat (c s) γ δ, fun q hq => ?_,
      fun s => hγ.concat hδ (hc s),
    fun q _ => by simp [c, smoothTransition.zero], fun q _ => by simp [c, smoothTransition.one]⟩
  exact ((hγ.contDiff q hq).comp (contDiff_snd.div hcs fun x => (hc x.1).1.ne')).add
    (((hδ.contDiff q hq).comp ((contDiff_snd.sub hcs).div (contDiff_const.sub hcs)
      fun x => (sub_pos.2 (hc x.1).2).ne')).sub contDiff_const)

end IsTracks

namespace Homotopic

/-- Concatenation respects homotopy. -/
theorem concat (h : Homotopic C S γ γ') (h' : Homotopic C S δ δ') {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    Homotopic C S (PlaneMotion.concat a γ δ) (PlaneMotion.concat a γ' δ') := by
  have hleft : ∀ {γ γ' δ : ℂ → ℝ → ℂ}, IsHomotopyStep C S γ γ' → IsTracks C S δ →
      IsHomotopyStep C S (PlaneMotion.concat a γ δ) (PlaneMotion.concat a γ' δ) := by
    rintro γ γ' δ ⟨Γ, hsm, hΓ, h₀, h₁⟩ hδ
    exact ⟨fun s => PlaneMotion.concat a (Γ s) δ,
      fun q hq => ((hsm q hq).comp (contDiff_fst.prodMk (contDiff_snd.div_const a))).add
        (((hδ.contDiff q hq).comp ((contDiff_snd.sub contDiff_const).div_const _)).sub
          contDiff_const),
      fun s => (hΓ s).concat hδ ha,
      fun q hq => funext fun z => by simp [PlaneMotion.concat, h₀ q hq],
      fun q hq => funext fun z => by simp [PlaneMotion.concat, h₁ q hq]⟩
  have hright : ∀ {γ δ δ' : ℂ → ℝ → ℂ}, IsHomotopyStep C S δ δ' → IsTracks C S γ →
      IsHomotopyStep C S (PlaneMotion.concat a γ δ) (PlaneMotion.concat a γ δ') := by
    rintro γ δ δ' ⟨Δ, hsm, hΔ, h₀, h₁⟩ hγ
    exact ⟨fun s => PlaneMotion.concat a γ (Δ s),
      fun q hq => ((hγ.contDiff q hq).comp (contDiff_snd.div_const a)).add
        (((hsm q hq).comp (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const _))).sub
          contDiff_const),
      fun s => hγ.concat (hΔ s) ha,
      fun q hq => funext fun z => by simp [PlaneMotion.concat, h₀ q hq],
      fun q hq => funext fun z => by simp [PlaneMotion.concat, h₁ q hq]⟩
  exact (TransGen.lift (fun x => PlaneMotion.concat a x δ)
      (fun _ _ s => hleft s h'.left) _ _ h).trans
    (TransGen.lift (fun x => PlaneMotion.concat a γ' x) (fun _ _ s => hright s h.right) _ _ h')

/-- Reversal respects homotopy. -/
theorem reverse (h : Homotopic C S γ δ) :
    Homotopic C S (PlaneMotion.reverse γ) (PlaneMotion.reverse δ) := by
  refine TransGen.lift PlaneMotion.reverse (fun γ δ => ?_) _ _ h
  rintro ⟨Γ, hsm, hΓ, h₀, h₁⟩
  exact ⟨fun s => PlaneMotion.reverse (Γ s),
    fun q hq => (hsm q hq).comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)),
    fun s => (hΓ s).reverse,
    fun q hq => funext fun z => by simp [PlaneMotion.reverse, h₀ q hq],
    fun q hq => funext fun z => by simp [PlaneMotion.reverse, h₁ q hq]⟩

end Homotopic

variable (F G : PlaneMotion)

/-- The tracks of motions run one after the other. -/
lemma tracks_trans {q : ℂ} (hq : F.toFun 1 q = q) :
    (F.trans G).tracks q = concat (1 / 2) F.tracks G.tracks q := by
  funext z
  simp only [tracks, concat]
  rw [show z / (1 / 2 : ℝ) = 2 * z by ring, show (z - 1 / 2) / (1 - 1 / 2) = 2 * z - 1 by ring]
  rcases le_total z (1 / 2) with h | h
  · rw [F.trans_toFun_of_le G h, G.before (2 * z - 1) (by linarith), sub_self, add_zero]
  · rw [F.trans_toFun_of_ge G h, F.after (2 * z) (by linarith), hq]
    ring

/-- The tracks of a motion run backwards. -/
lemma tracks_symm {q : ℂ} (hq : F.toFun 1 q = q) : F.symm.tracks q = reverse F.tracks q := by
  funext z
  simp only [tracks, reverse, symm_toFun]
  rw [show F.invFun 1 q = q from F.injective 1 (by rw [F.right_inv, hq])]

end Canon.PlaneMotion
