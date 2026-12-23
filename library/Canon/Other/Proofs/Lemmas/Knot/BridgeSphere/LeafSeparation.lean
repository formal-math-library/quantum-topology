import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafShape
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.TwoSided
import Mathlib.Analysis.Convex.Contractible

/-!
# The placed leaf separates

What lies beyond the level of the saddle of a leaf is, after an inversion towards infinity, a
ball, so the placed leaf is there the zero set of a continuous function with the signs of the
function of the placed sphere near it.

## Main definitions

* `Canon.BridgeSphere.beyondLevel`: what lies beyond a level in a direction.

## Main results

* `Canon.BridgeSphere.exists_separation`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- What lies beyond the level `c` in a direction. -/
def beyondLevel (down : Bool) (c : ℝ) : Set E := {y | c < sign down * ‖y‖ ^ 2}

/-- What lies beyond a level is open. -/
lemma isOpen_beyondLevel (down : Bool) (c : ℝ) : IsOpen (beyondLevel down c) :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_norm.pow 2))

variable {down : Bool} {φ : AmbientIsotopy} {σ m : E} {D : Set E}

/-- The placed leaf separates what lies beyond the level of its saddle. -/
theorem exists_separation (hne : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0)
    (h : IsLeaf (directedHeight down φ) σ m D) :
    ∃ (Z : E → ℝ) (W : Set E), ContinuousOn Z (beyondLevel down (directedHeight down φ σ)) ∧
      (∀ y ∈ beyondLevel down (directedHeight down φ σ), Z y = 0 ↔ y ∈ φ.toFun 1 '' D) ∧
      IsOpen W ∧ φ.toFun 1 '' D ⊆ W ∧ W ⊆ beyondLevel down (directedHeight down φ σ) ∧
      ∀ y ∈ W, (0 < Z y ↔ 0 < insideFun φ y) ∧ (Z y < 0 ↔ insideFun φ y < 0) := by
  classical
  set c := directedHeight down φ σ with hc
  set U := beyondLevel down c with hU
  set A := φ.toFun 1 '' D with hA
  have hgc : Continuous (directedHeight down φ) :=
    (contDiff_const.mul (contDiff_radialHeight φ)).continuous
  have hσ0 : 0 < ‖φ.toFun 1 σ‖ := norm_pos_iff.2 (hne σ h.norm_saddle)
  have hAU : A ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact (h.of_mem hx).2
  -- the sphere near the leaf
  set G : Set E := φ.invFun 1 ⁻¹' interior {z | ‖z‖ = 1 → z ∈ D}
  have hGo : IsOpen G := isOpen_interior.preimage (φ.smooth_inv_at 1).continuous
  have hAG : A ⊆ G := by
    rintro _ ⟨x, hx, rfl⟩
    show φ.invFun 1 (φ.toFun 1 x) ∈ interior _
    rw [φ.left_inv]
    exact mem_interior_iff_mem_nhds.2 (h.eventually_mem hgc hx)
  have hG0 : ∀ y ∈ G, insideFun φ y = 0 ↔ y ∈ A := fun y hy => by
    rw [insideFun_eq_zero_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h' : φ.invFun 1 (φ.toFun 1 x) ∈ interior {z : E | ‖z‖ = 1 → z ∈ D} := hy
      rw [φ.left_inv] at h'
      exact ⟨x, interior_subset h' (by simpa using hx), rfl⟩
    · exact fun hy => image_mono (fun x hx => by simpa using (h.of_mem hx).1) hy
  -- the closed leaf
  set A' := φ.toFun 1 '' closure D
  have hA'c : IsCompact A' := h.isCompact_closure.image (φ.smooth_at 1).continuous
  have hA'U : ∀ y ∈ A', y ∈ U → y ∈ A := by
    rintro _ ⟨x, hx, rfl⟩ hy
    refine ⟨x, ((h.mem_closure_imp hgc hx).2).resolve_right fun he => ?_, rfl⟩
    have hy' : c < directedHeight down φ x := hy
    linarith [he ▸ hy']
  -- the inversion
  let J : E → E := fun x => if down then x else (‖x‖ ^ 2)⁻¹ • x
  have hJJ : ∀ x, J (J x) = x := fun x => by
    cases down
    · rcases eq_or_ne x 0 with rfl | hx
      · simp [J]
      · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
        simp only [J, Bool.false_eq_true, if_false, norm_smul, norm_inv, norm_pow, norm_norm,
          smul_smul]
        convert one_smul ℝ x using 2
        field_simp
    · simp [J]
  have hJc : ∀ x, (down = true ∨ x ≠ 0) → ContinuousAt J x := fun x hx => by
    cases down
    · have hx' : x ≠ 0 := by simpa using hx
      exact ((continuous_norm.pow 2).continuousAt.inv₀ (by simp [hx'])).smul continuousAt_id
    · exact continuousAt_id
  have hJn : ∀ x, ‖J x‖ = if down then ‖x‖ else ‖x‖⁻¹ := fun x => by
    cases down
    · rcases eq_or_ne x 0 with rfl | hx
      · simp [J]
      · simp [J, norm_smul]
        field_simp
    · simp [J]
  set ρ : ℝ := if down then ‖φ.toFun 1 σ‖ else ‖φ.toFun 1 σ‖⁻¹
  have hρ : 0 < ρ := by cases down <;> simp [ρ, hσ0, inv_pos.2 hσ0]
  have hUρ : ∀ y, y ∈ U ↔ ‖J y‖ < ρ ∧ (down = true ∨ y ≠ 0) := fun y => by
    cases down
    · simp only [hU, beyondLevel, hc, directedHeight, sign, radialHeight, Bool.false_eq_true,
        if_false, one_mul, mem_ofPred_eq, hJn, ρ, false_or]
      constructor
      · intro hy
        have h2 : ‖φ.toFun 1 σ‖ < ‖y‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hy
        exact ⟨inv_strictAnti₀ hσ0 h2, norm_pos_iff.1 (hσ0.trans h2)⟩
      · rintro ⟨h1, h2⟩
        have h3 := (inv_lt_inv₀ (norm_pos_iff.2 h2) hσ0).1 h1
        exact pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
    · simp only [hU, beyondLevel, hc, directedHeight, sign, radialHeight, if_true, mem_ofPred_eq,
        hJn, ρ, true_or, and_true, neg_one_mul, neg_lt_neg_iff]
      exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero
  let X := ↥(Metric.ball (0 : E) ρ)
  have hpc : ContractibleSpace X :=
    Convex.contractibleSpace (convex_ball _ _) ⟨0, Metric.mem_ball_self hρ⟩
  have hlpc : LocallyPathConnectedSpace X := Metric.isOpen_ball.locallyPathConnectedSpace
  have hXU : ∀ x : X, (down = true ∨ (x : E) ≠ 0) → J x ∈ U := fun x hx => by
    refine (hUρ _).2 ⟨by rw [hJJ]; exact mem_ball_zero_iff.1 x.2, hx.imp_right fun hx0 h0 => ?_⟩
    exact hx0 (by simpa [hJJ, J] using congrArg J h0)
  have hUX : ∀ y ∈ U, J y ∈ Metric.ball (0 : E) ρ := fun y hy =>
    mem_ball_zero_iff.2 ((hUρ y).1 hy).1
  let D' : Set X := {x | J x ∈ A}
  let V : Set X := {x | (down = true ∨ (x : E) ≠ 0) ∧ J x ∈ G}
  have hA0 : ∀ y ∈ A, y ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hne x (h.of_mem hx).1
  have hJA : ∀ x, J x ∈ A → down = true ∨ x ≠ 0 := fun x hx => by
    cases down
    · refine Or.inr fun h0 => hA0 _ hx ?_
      simp [J, h0]
    · exact Or.inl rfl
  have hD'V : D' ⊆ V := fun x hx => ⟨hJA x hx, hAG hx⟩
  have hVo : IsOpen V := by
    refine isOpen_iff_eventually.2 fun x ⟨hx, hxG⟩ => ?_
    have h1 : ∀ᶠ z : X in 𝓝 x, down = true ∨ (z : E) ≠ 0 := by
      rcases hx with hd | hx
      · exact Eventually.of_forall fun _ => Or.inl hd
      · exact (continuous_subtype_val.continuousAt.eventually_ne hx).mono fun _ => Or.inr
    exact h1.and (((hJc x hx).comp continuous_subtype_val.continuousAt).eventually
      (hGo.mem_nhds hxG))
  have hJon : ContinuousOn (fun x : X => J x) V := fun x hx =>
    ((hJc x hx.1).comp continuous_subtype_val.continuousAt).continuousWithinAt
  have hD'c : IsClosed D' := by
    refine isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun x hx => ?_)
    by_cases hx0 : down = true ∨ (x : E) ≠ 0
    · have hxA : J x ∉ A' := fun h' => hx (hA'U _ h' (hXU x hx0))
      filter_upwards [((hJc x hx0).comp continuous_subtype_val.continuousAt).eventually
        (hA'c.isClosed.isOpen_compl.mem_nhds hxA)] with z hz
      exact fun hzA => hz (image_mono subset_closure hzA)
    · rw [not_or, not_not] at hx0
      obtain ⟨hd, hx0⟩ := hx0
      obtain ⟨R, hR⟩ := hA'c.isBounded.subset_closedBall 0
      have : ∀ᶠ z : X in 𝓝 x, ‖(z : E)‖ < (|R| + 1)⁻¹ :=
        (continuous_norm.comp continuous_subtype_val).continuousAt.eventually
          (gt_mem_nhds (by simp [hx0]; positivity))
      filter_upwards [this] with z hz hzA
      have hz0 : (z : E) ≠ 0 := (hJA z hzA).resolve_left hd
      have h1 := mem_closedBall_zero_iff.1 (hR (image_mono subset_closure hzA))
      rw [hJn, if_neg hd] at h1
      have h2 := (lt_inv_comm₀ (norm_pos_iff.2 hz0) (by positivity)).1 hz
      linarith [le_abs_self R]
  have hD'p : IsPreconnected D' := by
    have hmap : ∀ x ∈ D, J (φ.toFun 1 x) ∈ Metric.ball (0 : E) ρ := fun x hx =>
      hUX _ (hAU ⟨x, hx, rfl⟩)
    have hcont : ContinuousOn (fun x => J (φ.toFun 1 x)) D := fun x hx => by
      refine ((hJc _ ?_).comp (φ.smooth_at 1).continuous.continuousAt).continuousWithinAt
      exact Or.inr (hA0 _ ⟨x, hx, rfl⟩)
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert h.isPreconnected.image _ hcont
    ext z
    constructor
    · rintro ⟨x, ⟨d, hd, hdx⟩, rfl⟩
      exact ⟨d, hd, by show J (φ.toFun 1 d) = (x : E); rw [hdx, hJJ]⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨⟨_, hmap d hd⟩, ⟨d, hd, (hJJ _).symm⟩, rfl⟩
  have hD'ne : D'.Nonempty :=
    ⟨⟨J (φ.toFun 1 m), hUX _ (hAU ⟨m, h.summit_mem, rfl⟩)⟩, m, h.summit_mem, (hJJ _).symm⟩
  obtain ⟨Z', W', hZ', hZ'0, hW'o, hD'W, hW'V, hW'⟩ :=
    exists_sign_of_twoSided (g := fun x : X => insideFun φ (J x)) hD'c hD'p hD'ne hVo hD'V
      ((contDiff_insideFun φ).continuous.comp_continuousOn hJon)
      fun x hx => hG0 _ hx.2
  let Z : E → ℝ := fun y => if hy : J y ∈ Metric.ball (0 : E) ρ then Z' ⟨J y, hy⟩ else 0
  have hZdef : ∀ y (hy : J y ∈ Metric.ball (0 : E) ρ), Z y = Z' ⟨J y, hy⟩ := fun y hy => dif_pos hy
  have hZc : ContinuousOn Z U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict Z = fun y : U => Z' ⟨J y, hUX y y.2⟩ :=
      funext fun y => hZdef y (hUX y y.2)
    rw [this]
    refine hZ'.comp (Continuous.subtype_mk ?_ _)
    exact continuous_iff_continuousAt.2 fun y =>
      (hJc y ((hUρ y).1 y.2).2).comp continuous_subtype_val.continuousAt
  let W : Set E := U ∩ {y | ∃ hy : J y ∈ Metric.ball (0 : E) ρ, (⟨J y, hy⟩ : X) ∈ W'}
  have hWo : IsOpen W := by
    obtain ⟨W₀, hW₀, rfl⟩ := isOpen_induced_iff.1 hW'o
    have : W = U ∩ J ⁻¹' W₀ := by
      ext y
      exact ⟨fun ⟨hy, _, hm⟩ => ⟨hy, hm⟩, fun ⟨hy, hm⟩ => ⟨hy, hUX y hy, hm⟩⟩
    rw [this]
    refine ContinuousOn.isOpen_inter_preimage (fun y hy => ?_) (isOpen_beyondLevel down c) hW₀
    exact (hJc y ((hUρ y).1 hy).2).continuousWithinAt
  refine ⟨Z, W, hZc, fun y hy => ?_, hWo, fun y hy => ?_, inter_subset_left, ?_⟩
  · rw [hZdef y (hUX y hy), hZ'0]
    show J (J y) ∈ A ↔ _
    rw [hJJ]
  · exact ⟨hAU hy, hUX y (hAU hy), hD'W (show J (J y) ∈ A by rw [hJJ]; exact hy)⟩
  · rintro y ⟨hy, hb, hm⟩
    have := hW' _ hm
    simpa [hZdef y hb, hJJ] using this

end Canon.BridgeSphere
