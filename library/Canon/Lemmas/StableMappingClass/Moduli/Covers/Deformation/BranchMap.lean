/-
Deformations of all models, nodes included.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.PieceMap

/-!
# Moving all models

At a node unsmoothed at `w₀` the model is two discs; away from the discs of radius `r` round the
branches they are carried to the new model, which is two discs or the two halves of a neck.  With
the maps at the other models this gives, for parameters near `w₀`, one family of maps.

## Main definitions

* `IsNodeAt w₀ p`, `modelDomain w₀ r p`: a disc of an unsmoothed node; what is moved.
* `modelFlip w p`: the inversion of the second half of a neck.

## Main results

* `StableMappingClass.Moduli.eventually_modelMaps`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {c N n : ℕ} {w₀ w : Param c N n}

/-- The model is a disc of a node that is not smoothed. -/
def IsNodeAt (w₀ : Param c N n) (p : Cut c N) : Prop :=
  ∃ k b, p = .inr (k, b) ∧ (w₀.2.1 k).2 = 0

/-- The part of a model that is moved: at a node, what is outside the discs of radius `r`. -/
def modelDomain (w₀ : Param c N n) (r : ℝ) (p : Cut c N) : Set ℂ :=
  {u | u ∈ pieceDom w₀ p ∧ (IsNodeAt w₀ p → r ≤ ‖u‖)}

open scoped Classical in
/-- The map of the second disc of a node to the neck that replaces it. -/
def modelFlip (w : Param c N n) : Cut c N → ℂ → ℂ
  | .inl _, v => v
  | .inr (k, b), v => if b = true ∧ (w.2.1 k).2 ≠ 0 then (w.2.1 k).2 / v else v

/-- On the annuli the maps to the models are the flipped larger roots. -/
theorem toPiece_inr (w : Param c N n) (k : Fin N) (b : Bool) (z : ℂ) :
    toPiece w (.inr (k, b)) z =
      modelFlip w (.inr (k, b)) (neckRoot (z - (w.2.1 k).1) (w.2.1 k).2) := by
  simp only [toPiece, modelFlip]

/-- The flip does nothing when no second disc is flipped. -/
theorem modelFlip_of_ne {p : Cut c N} (h : ∀ k, p = .inr (k, true) → (w.2.1 k).2 = 0) (v : ℂ) :
    modelFlip w p v = v := by
  rcases p with j | ⟨k, b⟩
  · rfl
  · simp only [modelFlip]
    exact if_neg fun hb => hb.2 (h k (by rw [hb.1]))

/-- The flip is injective. -/
theorem modelFlip_inj {p : Cut c N} {v v' : ℂ} (h : modelFlip w p v = modelFlip w p v') :
    v = v' := by
  rcases p with j | ⟨k, b⟩
  · exact h
  · simp only [modelFlip] at h
    split_ifs at h with hb
    · rw [div_eq_mul_inv, div_eq_mul_inv] at h
      exact inv_injective (mul_left_cancel₀ hb.2 h)
    · exact h

/-- **Moving a disc of a node.**  For parameters near `w₀` a diffeomorphism of small dilatation is
the transition for radii in `[5/4, 3]` and the identity on the disc of radius `1/2`. -/
theorem eventually_branchMap (hw : ‖w₀‖ < 1 / 8) {k : Fin N} (ht : (w₀.2.1 k).2 = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 w₀, ∃ G : ℂ ≃ₜ ℂ, ContDiff ℝ 1 G ∧ HasDilatationLE G univ ε ∧
      (∀ u, ‖u‖ ≤ 1 / 2 → G u = u) ∧ (∀ u, ‖G u - u‖ ≤ 1 / 16) ∧
      ∀ u, 5 / 4 ≤ ‖u + (w₀.2.1 k).1‖ → ‖u + (w₀.2.1 k).1‖ ≤ 3 →
        G u = neckRoot (u + (w₀.2.1 k).1 - (w.2.1 k).1) (w.2.1 k).2 := by
  set δ₀ := (w₀.2.1 k).1 with hδ₀
  obtain ⟨χ₀, hχ₀, hχ₀1, hχ₀c, hχ₀s⟩ := exists_annulus_cutoff (a := 9 / 8) (b := 5 / 4) (c := 3)
    (d := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let g : Param c N n → ℂ → ℂ := fun w u =>
    neckRoot (u + δ₀ - (w.2.1 k).1) (w.2.1 k).2
  let O : Set ℂ := {u | 1 < ‖u + δ₀‖}
  have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
  have hc : HasCompactSupport fun u => χ₀ (u + δ₀) :=
    hχ₀c.comp_homeomorph (Homeomorph.addRight δ₀)
  have hsub : tsupport (fun u => χ₀ (u + δ₀)) ⊆ O := fun u hu => by
    have h := tsupport_comp_subset_preimage χ₀ (f := fun u : ℂ => u + δ₀) (by fun_prop) hu
    exact lt_of_lt_of_le (by norm_num) (hχ₀s h).1
  have hdiff : ∀ᶠ w in 𝓝 w₀, DifferentiableOn ℂ (g w) O := by
    filter_upwards [eventually_norm_lt_of_lt hw] with w hwn u hu
    exact ((analyticAt_neckRoot (four_norm_lt_sub_sq hwn k hu)).comp₂
      ((analyticAt_id.add analyticAt_const).sub analyticAt_const)
      analyticAt_const).differentiableAt.differentiableWithinAt
  have hcont : ∀ u ∈ O, ContinuousAt (uncurry g) (w₀, u) := fun u hu =>
    (analyticAt_neckRoot (four_norm_lt_sub_sq hw k hu)).continuousAt.comp
      (f := fun q : Param c N n × ℂ => (q.2 + δ₀ - (q.1.2.1 k).1, (q.1.2.1 k).2)) (x := (w₀, u))
      (by fun_prop)
  have hg₀ : ∀ u ∈ O, g w₀ u = u := fun u _ => by simp [g, ht, ← hδ₀]
  filter_upwards [eventually_interpolation (χ := fun u => χ₀ (u + δ₀)) hO hdiff hcont hg₀
    (hχ₀.comp (contDiff_id.add contDiff_const)) hc hsub hε (show (0 : ℝ) < 1 / 16 by norm_num)]
    with w ⟨G, hG, hG1, hG0, hGη, hdil⟩
  refine ⟨G, hG, hdil, fun u hu => hG0 u ?_, hGη, fun u h₁ h₂ => hG1 u (hχ₀1 _ h₁ h₂)⟩
  refine image_eq_zero_of_notMem_tsupport (f := fun u => χ₀ (u + δ₀)) fun h => ?_
  have h' := (hχ₀s (tsupport_comp_subset_preimage χ₀ (f := fun u : ℂ => u + δ₀) (by fun_prop) h)).1
  have := (Param.norm_node_lt hw k).1
  linarith [norm_add_le u δ₀]

/-- **Moving all models.**  For parameters near `w₀` maps of small dilatation move what is outside
the discs of radius `r` at the nodes to the new models, agreeing with the transitions near the
rims; they are injective, and miss of the new models only the necks. -/
theorem eventually_modelMaps (hw : ‖w₀‖ < 1 / 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 w₀, ∃ G : Cut c N → ℂ ≃ₜ ℂ,
      (∀ p, ContDiff ℝ 1 (G p) ∧ HasDilatationLE (G p) univ ε) ∧
      (∀ p, IsNodeAt w₀ p → ∀ u, ‖u‖ ≤ 1 / 2 → G p u = u) ∧
      (∀ p, ∀ u ∈ modelDomain w₀ r p, 5 / 4 ≤ pieceRadius w₀ p u →
        pieceSource w (fromSide w₀ p u) = pieceSource w p ∧
          modelFlip w p (G p u) = toPiece w (fromSide w₀ p u) (fromPiece w₀ p u)) ∧
      (∀ p, ∀ u ∈ modelDomain w₀ r p, modelFlip w p (G p u) ∈ pieceDom w (pieceSource w p)) ∧
      (∀ q, ∀ y ∈ pieceDom w q, pieceRadius w q y ≤ 3 / 2 →
        (∃ p, ∃ u ∈ modelDomain w₀ r p, pieceSource w p = q ∧ modelFlip w p (G p u) = y) ∨
          ∃ k b, (w₀.2.1 k).2 = 0 ∧ q = .inr (k, b) ∧ ‖y‖ < r ∧
            ((w.2.1 k).2 = 0 ∨ ‖(w.2.1 k).2‖ < r * ‖y‖)) ∧
      ∀ p p', ∀ u ∈ modelDomain w₀ r p, ∀ u' ∈ modelDomain w₀ r p',
        pieceSource w p = pieceSource w p' →
          modelFlip w p (G p u) = modelFlip w p' (G p' u') → p = p' ∧ u = u' := by
  classical
  -- what is asked of the parameters
  have hsmall : ∀ᶠ w in 𝓝 w₀, ∀ k, ((w₀.2.1 k).2 = 0 → ‖(w.2.1 k).2‖ < r * r / 16 ∧
      ‖(w.2.1 k).1 - (w₀.2.1 k).1‖ < 1 / 16) ∧ ((w₀.2.1 k).2 ≠ 0 → (w.2.1 k).2 ≠ 0) := by
    refine eventually_all.2 fun k => ?_
    have h₁ : Continuous fun w : Param c N n => (w.2.1 k).2 := by fun_prop
    have h₂ : Continuous fun w : Param c N n => (w.2.1 k).1 - (w₀.2.1 k).1 := by fun_prop
    by_cases ht : (w₀.2.1 k).2 = 0
    · filter_upwards [h₁.norm.continuousAt.eventually_lt_const
          (show ‖(w₀.2.1 k).2‖ < r * r / 16 by rw [ht, norm_zero]; positivity),
        h₂.norm.continuousAt.eventually_lt_const
          (show ‖(w₀.2.1 k).1 - (w₀.2.1 k).1‖ < 1 / 16 by simp)] with w a b
      exact ⟨fun _ => ⟨a, b⟩, fun h => absurd ht h⟩
    · filter_upwards [h₁.continuousAt.eventually_ne ht] with w a
      exact ⟨fun h => absurd h ht, fun _ => a⟩
  have hmaps : ∀ᶠ w in 𝓝 w₀, ∀ p, ∃ G : ℂ ≃ₜ ℂ, ContDiff ℝ 1 G ∧ HasDilatationLE G univ ε ∧
      (∀ k b, p = .inr (k, b) → (w₀.2.1 k).2 = 0 → (∀ u, ‖u‖ ≤ 1 / 2 → G u = u) ∧
        (∀ u, ‖G u - u‖ ≤ 1 / 16) ∧ ∀ u, 5 / 4 ≤ ‖u + (w₀.2.1 k).1‖ →
          ‖u + (w₀.2.1 k).1‖ ≤ 3 →
            G u = neckRoot (u + (w₀.2.1 k).1 - (w.2.1 k).1) (w.2.1 k).2) ∧
      ((∀ k b, p = .inr (k, b) → (w₀.2.1 k).2 ≠ 0) →
        (∀ u ∈ pieceRoom w₀ p, 5 / 4 ≤ pieceRadius w₀ p u → pieceRadius w₀ p u ≤ 3 →
          G u = toPiece w (fromSide w₀ p u) (fromPiece w₀ p u)) ∧
        (∀ u ∈ pieceRoom w₀ p, pieceRadius w₀ p u < 3 / 2 → G u ∈ pieceDom w p) ∧
        ∀ u, G u ∈ pieceRoom w p → pieceRadius w p (G u) ≤ 3 / 2 → u ∈ pieceDom w₀ p) := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : ∀ k b, p = .inr (k, b) → (w₀.2.1 k).2 ≠ 0
    · filter_upwards [eventually_pieceMap hw hp hε] with w ⟨G, h₁, h₂, h₃⟩
      exact ⟨G, h₁, h₂, fun k b e ht => absurd ht (hp k b e), fun _ => h₃⟩
    · push Not at hp
      obtain ⟨k, b, rfl, ht⟩ := hp
      filter_upwards [eventually_branchMap hw ht hε] with w ⟨G, h₁, h₂, h₃⟩
      refine ⟨G, h₁, h₂, fun l e he _ => ?_, fun h => absurd ht (h k b rfl)⟩
      obtain ⟨rfl, rfl⟩ : k = l ∧ b = e := by simpa using he
      exact h₃
  filter_upwards [hsmall, hmaps, eventually_norm_lt_of_lt hw] with w hk hG hwn
  choose G hGd hdil hnode hreg using hG
  -- a model that is moved as a whole is its own new model
  have hsrc : ∀ p u, u ∈ pieceRoom w₀ p → ¬IsNodeAt w₀ p →
      (∀ k b, p = .inr (k, b) → (w₀.2.1 k).2 ≠ 0) ∧ pieceSource w p = p ∧
        (∀ v, modelFlip w p v = v) ∧ ∀ v, pieceSource w (fromSide w₀ p v) = p := by
    intro p u hu hn
    have hp : ∀ k b, p = .inr (k, b) → (w₀.2.1 k).2 ≠ 0 := fun k b e ht => hn ⟨k, b, e, ht⟩
    rcases p with j | ⟨k, b⟩
    · exact ⟨hp, rfl, fun v => rfl, fun v => rfl⟩
    · obtain ⟨-, rfl⟩ := hu.resolve_left (hp k b rfl)
      exact ⟨hp, by simp [pieceSource], fun v => modelFlip_of_ne (by simp) v,
        fun v => by simp [fromSide, pieceSource, (hk k).2 (hp k _ rfl)]⟩
  -- the radius after moving a point of a disc of a node
  have hrad : ∀ k b, (w₀.2.1 k).2 = 0 → ∀ v, r ≤ ‖v‖ →
      |pieceRadius w (pieceSource w (.inr (k, b))) (modelFlip w (.inr (k, b)) v) -
        ‖v + (w.2.1 k).1‖| ≤ 1 / 16 := by
    intro k b ht v hv
    have hlt := ((hk k).1 ht).1
    have hsum : pieceRadius w (pieceSource w (.inr (k, b))) (modelFlip w (.inr (k, b)) v) =
        ‖v + (w.2.1 k).2 / v + (w.2.1 k).1‖ := by
      simp only [pieceSource, pieceRadius, modelFlip]
      split_ifs with hb
      · rw [div_div_cancel₀ hb.2, add_comm ((w.2.1 k).2 / v)]
      · rfl
    have hdiv : ‖(w.2.1 k).2 / v‖ ≤ 1 / 16 := by
      rw [norm_div, div_le_iff₀ (hr.trans_le hv)]
      nlinarith
    rw [hsum]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rwa [show v + (w.2.1 k).2 / v + (w.2.1 k).1 - (v + (w.2.1 k).1) = (w.2.1 k).2 / v by ring]
  -- outside the small disc stays outside
  have hout : ∀ k b, (w₀.2.1 k).2 = 0 → ∀ u, r ≤ ‖u‖ ↔ r ≤ ‖G (.inr (k, b)) u‖ := by
    intro k b ht u
    obtain ⟨hid, hη, -⟩ := hnode _ k b rfl ht
    constructor <;> intro hu <;> by_contra hlt <;> rw [not_le] at hlt
    · have h' := hid (G (.inr (k, b)) u) (hlt.le.trans hr')
      rw [(G (.inr (k, b))).injective h'] at hlt
      exact hlt.not_ge hu
    · rw [hid u (hlt.le.trans hr')] at hu
      exact hlt.not_ge hu
  refine ⟨G, fun p => ⟨hGd p, hdil p⟩, fun p ⟨k, b, e, ht⟩ => (hnode p k b e ht).1,
    fun p u hu h5 => ?_, fun p u hu => ?_, fun q y hy hy' => ?_, fun p p' u hu u' hu' hs he => ?_⟩
  · by_cases hn : IsNodeAt w₀ p
    · obtain ⟨k, b, rfl, ht⟩ := hn
      have hR : pieceRadius w₀ (.inr (k, b)) u = ‖u + (w₀.2.1 k).1‖ := by simp [pieceRadius, ht]
      rw [hR] at h5
      have hlt : ‖u + (w₀.2.1 k).1‖ ≤ 3 := by
        have := hu.1.2
        rw [hR] at this
        linarith
      refine ⟨by simp [fromSide, ht], ?_⟩
      rw [(hnode _ k b rfl ht).2.2 u h5 hlt]
      simp only [fromSide, fromPiece, ht, if_true, toPiece_inr, zero_div, add_zero]
    · obtain ⟨hp, h₁, h₂, h₃⟩ := hsrc p u hu.1.1 hn
      rw [h₁, h₂, h₃]
      exact ⟨rfl, (hreg p hp).1 u hu.1.1 h5 (by linarith [hu.1.2])⟩
  · rcases le_or_gt (5 / 4) (pieceRadius w₀ p u) with h5 | h5
    · -- in the band the point comes from an annulus
      obtain ⟨-, -, h₃⟩ := to_fromPiece hw hu.1.1 (by linarith)
      by_cases hn : IsNodeAt w₀ p
      · obtain ⟨k, b, rfl, ht⟩ := hn
        have hR : pieceRadius w₀ (.inr (k, b)) u = ‖u + (w₀.2.1 k).1‖ := by simp [pieceRadius, ht]
        have hlt := hu.1.2
        rw [hR] at h5 hlt
        have h := toPiece_mem hwn (.inr (k, b)) (z := u + (w₀.2.1 k).1) (by linarith) hlt
        rwa [toPiece_inr, ← (hnode _ k b rfl ht).2.2 u h5 (by linarith)] at h
      · obtain ⟨hp, h₁, h₂, h₄⟩ := hsrc p u hu.1.1 hn
        rw [h₁, h₂, (hreg p hp).1 u hu.1.1 h5 (by linarith [hu.1.2])]
        have h := toPiece_mem hwn (fromSide w₀ p u) (z := fromPiece w₀ p u)
          (by rw [h₃]; linarith) (by rw [h₃]; exact hu.1.2)
        rwa [h₄] at h
    · by_cases hn : IsNodeAt w₀ p
      · obtain ⟨k, b, rfl, ht⟩ := hn
        have hR : pieceRadius w₀ (.inr (k, b)) u = ‖u + (w₀.2.1 k).1‖ := by simp [pieceRadius, ht]
        rw [hR] at h5
        have hv := (hout k b ht u).1 (hu.2 ⟨k, b, rfl, ht⟩)
        have h₁ := abs_le.1 (hrad k b ht _ hv)
        have h₂ := (hnode _ k b rfl ht).2.1 u
        have h₃ := ((hk k).1 ht).2
        refine ⟨?_, ?_⟩
        · simp only [pieceSource, pieceRoom, mem_ofPred_eq]
          by_cases hwt : (w.2.1 k).2 = 0
          · exact Or.inl hwt
          · refine Or.inr ⟨?_, by simp [hwt]⟩
            have hv0 : G (.inr (k, b)) u ≠ 0 := fun h0 => by
              rw [h0, norm_zero] at hv
              linarith
            simp only [modelFlip]
            split_ifs
            exacts [div_ne_zero hwt hv0, hv0]
        · have := norm_add₃_le (a := G (.inr (k, b)) u - u) (b := u + (w₀.2.1 k).1)
            (c := (w.2.1 k).1 - (w₀.2.1 k).1)
          rw [show G (.inr (k, b)) u - u + (u + (w₀.2.1 k).1) +
            ((w.2.1 k).1 - (w₀.2.1 k).1) = G (.inr (k, b)) u + (w.2.1 k).1 by ring] at this
          linarith [h₁.2]
      · obtain ⟨hp, h₁, h₂, -⟩ := hsrc p u hu.1.1 hn
        rw [h₁, h₂]
        exact (hreg p hp).2.1 u hu.1.1 (by linarith)
  · by_cases hn : IsNodeAt w₀ q ∨ ∃ k b, q = .inr (k, b) ∧ (w₀.2.1 k).2 = 0
    · obtain ⟨k, b, rfl, ht⟩ : ∃ k b, q = .inr (k, b) ∧ (w₀.2.1 k).2 = 0 := hn.elim id id
      have hlt := ((hk k).1 ht).1
      -- the half of the new model that contains `y`
      by_cases hcore : r ≤ ‖y‖ ∨ ((w.2.1 k).2 ≠ 0 ∧ r * ‖y‖ ≤ ‖(w.2.1 k).2‖)
      · obtain ⟨b', v, hv, hs, hf⟩ : ∃ b' v, r ≤ ‖v‖ ∧ pieceSource w (.inr (k, b')) = .inr (k, b) ∧
            modelFlip w (.inr (k, b')) v = y := by
          by_cases hwt : (w.2.1 k).2 = 0
          · exact ⟨b, y, hcore.resolve_right fun h => h.1 hwt, by simp [pieceSource, hwt],
              modelFlip_of_ne (fun l e => by
                obtain ⟨rfl, -⟩ : k = l ∧ b = true := by simpa using e
                exact hwt) y⟩
          · obtain ⟨hy0, hb⟩ := hy.1.resolve_left hwt
            subst hb
            rcases hcore with h | ⟨-, h⟩
            · exact ⟨false, y, h, by simp [pieceSource], modelFlip_of_ne (by simp) y⟩
            · refine ⟨true, (w.2.1 k).2 / y, ?_, by simp [pieceSource, hwt], ?_⟩
              · rwa [norm_div, le_div_iff₀ (norm_pos_iff.2 hy0)]
              · simp only [modelFlip, hwt, ne_eq, not_false_eq_true, and_self, if_true]
                exact div_div_cancel₀ hwt
        obtain ⟨u, rfl⟩ := (G (.inr (k, b'))).surjective v
        refine Or.inl ⟨.inr (k, b'), u, ⟨⟨?_, ?_⟩, fun _ => (hout k b' ht u).2 hv⟩, hs, hf⟩
        · exact Or.inl ht
        · rw [← hf, ← hs] at hy'
          have h₁ := abs_le.1 (hrad k b' ht _ hv)
          have h₂ := (hnode _ k b' rfl ht).2.1 u
          have h₃ := ((hk k).1 ht).2
          have := norm_add₃_le (a := u - G (.inr (k, b')) u) (b := G (.inr (k, b')) u + (w.2.1 k).1)
            (c := (w₀.2.1 k).1 - (w.2.1 k).1)
          rw [norm_sub_rev u, norm_sub_rev (w₀.2.1 k).1, show u - G (.inr (k, b')) u +
            (G (.inr (k, b')) u + (w.2.1 k).1) + ((w₀.2.1 k).1 - (w.2.1 k).1) =
            u + (w₀.2.1 k).1 by ring] at this
          simp only [pieceRadius, ht, zero_div, add_zero]
          linarith [h₁.1]
      · simp only [not_or, not_le, not_and] at hcore
        refine Or.inr ⟨k, b, ht, rfl, hcore.1, ?_⟩
        by_cases hwt : (w.2.1 k).2 = 0
        · exact Or.inl hwt
        · exact Or.inr (hcore.2 hwt)
    · simp only [not_or, not_exists, not_and] at hn
      have hp : ∀ k b, q = .inr (k, b) → (w₀.2.1 k).2 ≠ 0 := hn.2
      obtain ⟨u, rfl⟩ := (G q).surjective y
      have hu := (hreg q hp).2.2 u hy.1 hy'
      obtain ⟨-, h₁, h₂, -⟩ := hsrc q u hu.1 hn.1
      exact Or.inl ⟨q, u, ⟨hu, fun h => absurd h hn.1⟩, h₁, h₂ _⟩
  · by_cases hpp : p = p'
    · subst hpp
      exact ⟨rfl, (G p).injective (modelFlip_inj he)⟩
    · exfalso
      rcases p with j | ⟨k, b⟩ <;> rcases p' with j' | ⟨k', b'⟩ <;>
        simp only [pieceSource, reduceCtorEq] at hs
      · exact hpp hs
      · obtain ⟨rfl, hbb⟩ : k = k' ∧ _ := by simpa using hs
        have hne : b ≠ b' := fun e => hpp (by rw [e])
        by_cases ht : (w₀.2.1 k).2 = 0
        · have hv := (hout k b ht u).1 (hu.2 ⟨k, b, rfl, ht⟩)
          have hv' := (hout k b' ht u').1 (hu'.2 ⟨k, b', rfl, ht⟩)
          have hlt := ((hk k).1 ht).1
          by_cases hwt : (w.2.1 k).2 = 0
          · exact hne (by simpa [hwt] using hbb)
          have key : ∀ v v' : ℂ, r ≤ ‖v‖ → r ≤ ‖v'‖ → (w.2.1 k).2 / v ≠ v' := by
            intro v v' h₁ h₂ e
            rw [← e, norm_div, le_div_iff₀ (hr.trans_le h₁)] at h₂
            nlinarith
          cases b <;> cases b' <;> simp only [modelFlip, hwt, Bool.false_eq_true, ne_eq,
            not_false_eq_true, and_true, and_self, if_false, if_true, not_true] at he hne
          · exact key _ _ hv' hv he.symm
          · exact key _ _ hv hv' he
        · obtain ⟨-, h₁⟩ := hu.1.1.resolve_left ht
          obtain ⟨-, h₂⟩ := hu'.1.1.resolve_left ht
          exact hne (h₁.trans h₂.symm)

end StableMappingClass.Moduli
