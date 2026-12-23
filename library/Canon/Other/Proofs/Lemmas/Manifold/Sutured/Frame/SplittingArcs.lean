import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Circles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Turn

/-!
# A disc system in general position, and a sheet that meets it in arcs

A disc system is moved by a diffeomorphism near it, homotopic to the identity in the piece, to the
system of a turned map to which a given sheet is transversal. The sheet is then swapped, keeping
the edge and the class and not losing Euler characteristic, for one that meets the discs in arcs.

Route: near the discs a field raises the turn of the map at unit speed and keeps the edge; its flow
for a small time outside a null set of turns is the diffeomorphism.

## Main results

* `Canon.Sutured.Piece.IsDiscSystem.exists_turn`
* `Canon.Sutured.Piece.IsDiscSystem.exists_swap_arcs`
-/

noncomputable section

open Set Metric Filter Function Topology MeasureTheory
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece.IsDiscSystem

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}
  {ψ φ : N → ℂ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The discs of a disc system are a cored disc system outside no cores. -/
theorem isCoredDiscSystem (hψ : P.IsDiscSystem ψ) :
    IsCoredDiscSystem P (fun i : Fin 0 => i.elim0) ψ := by
  have h := P.sheet_eq_discSet ψ
  exact ⟨hψ.contMDiff, fun i => i.elim0, fun x hx => hψ.norm_eq_one x hx.1,
    fun x hx => hψ.regular x (h.symm ▸ hx), fun x hx => hψ.transverse_edge x (h.symm ▸ hx),
    fun i => i.elim0, fun x hx => h ▸ hψ.isDisc x (h.symm ▸ hx)⟩

/-- A disc system is moved a little, by a diffeomorphism that is the identity away from it and is
homotopic to the identity in the side, to one to which a given sheet is transversal. -/
theorem exists_turn (hψ : P.IsDiscSystem ψ) (hφ : P.IsSheet φ) {U : Set N} (hU : IsOpen U)
    (hψU : P.sheet ψ ⊆ U) :
    ∃ ψ', P.IsDiscSystem ψ' ∧
      (∃ (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (H : ℝ × N → N), G '' P.sheet ψ = P.sheet ψ' ∧
        (∀ x, (0 < P.height (G x) ↔ 0 < P.height x) ∧ (P.height (G x) = 0 ↔ P.height x = 0)) ∧
        (∀ x ∉ U, G x = x) ∧ ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ P.side) ∧
        MapsTo H (Icc (0 : ℝ) 1 ×ˢ P.side) P.side ∧
        ∀ x ∈ P.side, H (0, x) = x ∧ H (1, x) = G x) ∧
      (∀ x ∈ P.sheet ψ', φ x = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, (ψ' y).im)) x)) ∧
      ∀ x ∈ P.sheet ψ', P.height x = 0 → φ x = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, (φ y).im, (ψ' y).im)) x) := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hc := hψ.contMDiff.continuous
  have hre : Continuous fun x => (ψ x).re := Complex.continuous_re.comp hc
  have hS : IsCompact (P.sheet ψ) :=
    P.isCompact_side.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨u, hu, huV⟩ := exists_turn_extension hψ.contMDiff
  obtain ⟨B, hB, hgood⟩ := hφ.exists_null_turns hu
  have hud := fun x => hu.mdifferentiableAt (n := ∞) (x := x) (by simp)
  have hhd := fun x => P.isCompactSide.contMDiff.mdifferentiableAt (n := ∞) (x := x) (by simp)
  have hσ : ∀ _ : Unit, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := fun _ => P.isCompactSide.contMDiff
  have hZ : ∀ _ : Unit, IsClosed P.edge := fun _ => P.isCompact_edge.isClosed
  -- on the turned levels the imaginary part moves with the turn
  have him : ∀ {x : N} {t : ℝ}, |t| < 1 / 4 → turnedMap ψ t x = 1 → 1 / 2 < (ψ x).re →
      ∀ (w : TangentSpace (𝓡 3) x) (c : ℝ), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x w = c →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turnedMap ψ t y).im) x w = (2 * π * c : ℝ) := by
    intro x t ht h1 hx w c hw
    rw [(huV x hx).mfderiv_eq] at hw
    rw [(hasMFDerivAt_im_turnedMap hψ.contMDiff ht h1).mfderiv]
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (ψ y)) x
    show 2 * π * D w = 2 * π * c
    rw [show D w = c from hw]
  -- on the discs the turn and the height on the edge are independent
  have hind : ∀ x ∈ P.sheet ψ, ∀ (c : ℝ) (v : Unit → ℝ),
      ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x w = c ∧
        ∀ i : Unit, x ∈ P.edge → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x w = v i := by
    intro x hx c v
    have hx1 : ψ x = 1 := hx.2
    have hx0 : turnedMap ψ 0 x = 1 := turnedMap_eq_one_iff.2 (by simpa using hx1)
    have hmd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x :=
      (Complex.imCLM.contMDiff.comp hψ.contMDiff).mdifferentiableAt (by simp)
    have hback : ∀ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x w = (2 * π * c : ℝ) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x w = c := fun w hw => by
      have h := him (t := 0) (by norm_num) hx0 (by rw [hx1]; norm_num) w _ rfl
      rw [show (fun y => (turnedMap ψ 0 y).im) = fun y => (ψ y).im by simp [turnedMap]] at h
      exact (mul_left_cancel₀ Real.two_pi_pos.ne' (hw.symm.trans h)).symm
    by_cases h0 : P.height x = 0
    · obtain ⟨w, hw₁, hw₂⟩ := exists_mfderiv_pair (hhd x) hmd (hψ.transverse_edge x hx h0) (v ())
        (2 * π * c)
      exact ⟨w, hback w hw₂, fun _ _ => hw₁⟩
    · obtain ⟨w, hw⟩ := exists_mfderiv_single (hψ.regular x hx) (2 * π * c)
      exact ⟨w, hback w hw, fun _ h => absurd h h0⟩
  obtain ⟨X, K, V, W, hX, hK, hX0, hV, hCV, hXu, hW⟩ :=
    exists_constrained_field hu hσ hS hZ hind
  set J : Set N := interior {x | ∀ (c : ℝ) (v : Unit → ℝ),
    ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x w = c ∧
      ∀ i : Unit, x ∈ P.edge → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x w = v i}
  have hSJ : P.sheet ψ ⊆ J := fun x hx =>
    mem_interior_iff_mem_nhds.2 (eventually_independent hu hσ hZ (hind x hx))
  -- the field cut down to a neighbourhood of the discs
  set V₁ : Set N := U ∩ V ∩ J ∩ (W () ∪ P.edgeᶜ)
  have hV₁ : IsOpen V₁ :=
    ((hU.inter hV).inter isOpen_interior).inter ((hW ()).1.union (hZ ()).isOpen_compl)
  have hSV₁ : P.sheet ψ ⊆ V₁ := fun x hx => ⟨⟨⟨hψU hx, hCV hx⟩, hSJ hx⟩,
    (em (x ∈ P.edge)).imp (fun h => (hW ()).2.1 ⟨hx, h⟩) id⟩
  obtain ⟨L, hL, hSL, hLV⟩ := exists_compact_between hS hV₁ hSV₁
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓡 3) (n := ⊤) hS.isClosed hSL
  obtain ⟨Q, hQ, hSQ, hρQ⟩ := eventually_nhdsSet_iff_exists.1 hρ1
  set Y : (y : N) → TangentSpace (𝓡 3) y := fun y => ρ y • X y
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) :=
    ρ.contMDiff.smul_section hX
  have hYL : ∀ y ∉ L, Y y = 0 := fun y hy => by
    show ρ y • X y = 0
    rw [hρ0 y hy]
    exact zero_smul ℝ _
  have hY1 : ∀ y ∈ Q ∩ V₁, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y (Y y) = (1 : ℝ) := fun y hy => by
    refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y) (ρ y) (X y)).trans ?_
    rw [hXu y hy.2.1.1.2, show ρ y = 1 from hρQ y hy.1]
    exact one_smul ℝ _
  set W' : Set N := W () ∪ Lᶜ
  have hW' : IsOpen W' := (hW ()).1.union hL.isClosed.isOpen_compl
  have hEW' : P.edge ⊆ W' := fun y hy =>
    (em (y ∈ L)).imp (fun hyL => (hLV hyL).2.resolve_right fun h => h hy) id
  have hY0 : ∀ y ∈ W', mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y (Y y) = (0 : ℝ) := fun y hy => by
    refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y) (ρ y) (X y)).trans ?_
    rcases hy with hy | hy
    · rw [(hW ()).2.2 y hy]
      exact mul_zero (ρ y)
    · rw [hρ0 y hy]
      exact zero_smul ℝ _
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hY hL hYL
  have hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × N => Φ p.1 p.2 :=
    contMDiff_flow_of_eq_zero hY h0 hint hL hYL
  have hγ : ∀ x, Continuous fun s => Φ s x := fun x =>
    hΦ.continuous.comp (continuous_id.prodMk continuous_const)
  have hedge : ∀ x t, P.height (Φ t x) = 0 ↔ P.height x = 0 := fun x t => by
    have h := mem_iff_of_eventually_mem (hγ x) (hZ ()) (fun t ht => ?_) t
    · rw [h0] at h
      exact h
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      ((hγ x).continuousAt.preimage_mem_nhds (hW'.mem_nhds (hEW' ht)))
    filter_upwards [Metric.ball_mem_nhds t (half_pos hr)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have := map_curve_eq_add_smul (v := (0 : ℝ)) (hint x) P.continuous_height hW'
      (fun y hy => ⟨hhd y, hY0 y hy⟩) (a := t - r / 2) (b := t + r / 2) (t₀ := t)
      ⟨by linarith, by linarith⟩
      (fun t' ht' _ => hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht'.1, ht'.2])) s ⟨by linarith, by linarith⟩
    show P.height (Φ s x) = 0
    rw [this, smul_zero, add_zero]
    exact ht
  have hside : ∀ x t, 0 ≤ P.height (Φ t x) ↔ 0 ≤ P.height x := fun x t => by
    have := (nonneg_iff_of_zero_iff (P.continuous_height.comp (hγ x))
      (fun s => by simp only [comp_apply, h0]; exact hedge x s) t).1
    simpa [h0] using this
  -- the band of small turns about the discs
  set A : Set N := P.side ∩ {x | 3 / 4 ≤ (ψ x).re}
  obtain ⟨η, hη, hη', hband⟩ : ∃ η > (0 : ℝ), η ≤ 1 / 16 ∧
      A ∩ u ⁻¹' Icc (-η) η ⊆ Q ∩ V₁ ∩ {x | 3 / 4 < (ψ x).re} := by
    have hcpt : IsCompact (A \ (Q ∩ V₁ ∩ {x | 3 / 4 < (ψ x).re})) :=
      (P.isCompact_side.inter_right (isClosed_le continuous_const hre)).diff
        ((hQ.inter hV₁).inter (isOpen_lt continuous_const hre))
    obtain ⟨m, hm, hmle⟩ := hcpt.exists_forall_le' (a := (0 : ℝ)) hu.continuous.abs.continuousOn
      fun y hy => abs_pos.2 fun h => hy.2 <| by
        have hy34 : 3 / 4 ≤ (ψ y).re := hy.1.2
        have hy1 : ψ y = 1 := Piece.eq_one_of_turn_eq_zero (hψ.norm_eq_one y hy.1.1)
          ((huV y (by linarith)).eq_of_nhds.symm.trans h)
        have hyS : y ∈ P.sheet ψ := ⟨hy.1.1, hy1⟩
        exact ⟨⟨hSQ hyS, hSV₁ hyS⟩, by show 3 / 4 < (ψ y).re; rw [hy1]; norm_num⟩
    refine ⟨min (m / 2) (1 / 16), lt_min (half_pos hm) (by norm_num), min_le_right _ _,
      fun y hy => by_contra fun hyM => ?_⟩
    have h1 : |u y| ≤ m / 2 := (abs_le.2 hy.2).trans (min_le_left _ _)
    linarith [hmle y ⟨hy.1, hyM⟩]
  have hbandre : ∀ y ∈ A ∩ u ⁻¹' Icc (-η) η, 3 / 4 < (ψ y).re := fun y hy => (hband hy).2
  have hmove : ∀ x ∈ A ∩ u ⁻¹' Icc (-η) η, ∀ s ∈ Icc (-η - u x) (η - u x),
      Φ s x ∈ A ∧ u (Φ s x) = u x + s := fun x hx s hs => by
    have h := mem_band_of_curve (K := A) (J := univ) (Z := fun _ : Unit => P.edge) (a := -η)
      (b := η) hu hσ
      ((P.isCompact_side.inter_right (isClosed_le continuous_const hre)).inter_right
        (isClosed_Icc.preimage hu.continuous)) hZ (fun _ y _ hy => hy)
      (fun y hy _ _ => ⟨hy.1.1, id⟩)
      (fun y hy => ((isOpen_lt continuous_const hre).eventually_mem (hbandre y hy)).mono
        fun z hz _ hσz _ => ⟨hσz () trivial, (show 3 / 4 < (ψ z).re from hz).le⟩)
      (fun _ y _ hy => Eventually.of_forall fun z _ hz => hz () hy) (hQ.inter hV₁)
      (fun y hy => (hband hy).1) hY1 (W := fun _ => W')
      (fun _ => ⟨hW', fun y hy => hEW' hy.2, hY0⟩) (hint x) (by rwa [h0]) s (by rwa [h0])
    rw [h0] at h
    exact ⟨h.1, h.2.1⟩
  obtain ⟨t, ⟨ht0, htη⟩, htB⟩ : ∃ t ∈ Ioo 0 η, t ∉ B := by
    by_contra! hall
    have := measure_mono_null (fun t ht => hall t ht) hB
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_zero] at this
    exact hη.not_ge this
  have ht4 : |t| < 1 / 4 := by rw [abs_of_pos ht0]; linarith
  -- the turned system
  have hturned : ∀ y ∈ P.sheet (turnedMap ψ t), y ∈ A ∧ u y = t := fun y hy => by
    have h1 : ψ y = (Circle.exp (2 * π * t) : ℂ) := turnedMap_eq_one_iff.1 hy.2
    have hre : 3 / 4 ≤ (ψ y).re := by
      rw [h1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have hb : 2 * π * t < 1 / 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
      have := Real.one_sub_sq_div_two_le_cos (x := 2 * π * t)
      nlinarith [Real.pi_pos, mul_pos Real.two_pi_pos ht0]
    refine ⟨⟨hy.1, hre⟩, ?_⟩
    rw [(huV y (by linarith)).eq_of_nhds, h1, turn_exp (ht4.trans (by norm_num))]
  have hturnedJ : ∀ y ∈ P.sheet (turnedMap ψ t), y ∈ J ∧ 1 / 2 < (ψ y).re := fun y hy => by
    obtain ⟨hyA, hyt⟩ := hturned y hy
    have h := hband ⟨hyA, by rw [mem_preimage, hyt]; exact ⟨by linarith, htη.le⟩⟩
    exact ⟨h.1.2.1.2, lt_trans (by norm_num) (show 3 / 4 < (ψ y).re from h.2)⟩
  let G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hΦ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΦ.comp (contMDiff_const.prodMk contMDiff_id) }
  have hG : G '' P.sheet ψ = P.sheet (turnedMap ψ t) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : ψ x = 1 := hx.2
      have hux : u x = 0 := by
        rw [(huV x (by rw [hx1]; norm_num)).eq_of_nhds, hx1]
        simp [turn]
      obtain ⟨hA, hut⟩ := hmove x ⟨⟨hx.1, by show 3 / 4 ≤ (ψ x).re; rw [hx1]; norm_num⟩,
        by rw [mem_preimage, hux]; exact ⟨by linarith, hη.le⟩⟩ t
        (by rw [hux]; exact ⟨by linarith, by linarith⟩)
      have hA34 : 3 / 4 ≤ (ψ (Φ t x)).re := hA.2
      rw [hux, zero_add, (huV _ (by linarith)).eq_of_nhds] at hut
      refine ⟨hA.1, turnedMap_eq_one_iff.2 ?_⟩
      show ψ (Φ t x) = _
      rw [← exp_turn (hψ.norm_eq_one _ hA.1), hut]
    · intro hy
      obtain ⟨hyA, hyt⟩ := hturned y hy
      obtain ⟨hA, hut⟩ := hmove y ⟨hyA, by rw [mem_preimage, hyt]; exact ⟨by linarith, htη.le⟩⟩
        (-t) (by rw [hyt]; exact ⟨by linarith, by linarith⟩)
      have hA34 : 3 / 4 ≤ (ψ (Φ (-t) y)).re := hA.2
      rw [hyt, add_neg_cancel, (huV _ (by linarith)).eq_of_nhds] at hut
      exact ⟨Φ (-t) y, ⟨hA.1, Piece.eq_one_of_turn_eq_zero (hψ.norm_eq_one _ hA.1) hut⟩,
        G.apply_symm_apply y⟩
  have hmd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turnedMap ψ t y).im) x := fun x =>
    (Complex.imCLM.contMDiff.comp (contMDiff_turnedMap hψ.contMDiff t)).mdifferentiableAt (by simp)
  have himt : ∀ y ∈ P.sheet (turnedMap ψ t), ∀ (w : TangentSpace (𝓡 3) y) (c : ℝ),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y w = (c / (2 * π) : ℝ) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (turnedMap ψ t z).im) y w = c := fun y hy w c hw =>
    (him ht4 hy.2 (hturnedJ y hy).2 w _ hw).trans (mul_div_cancel₀ c Real.two_pi_pos.ne')
  refine ⟨turnedMap ψ t, ⟨contMDiff_turnedMap hψ.contMDiff t, fun x hx => ?_, fun x hx hzero => ?_,
    fun x hx hx0 p => ?_, fun x hx => ?_⟩,
    ⟨G, fun p => Φ (p.1 * t) p.2, hG, fun x => ⟨?_, hedge x t⟩, fun x hx => ?_, ?_, ?_,
      fun x _ => ⟨by simp [h0], congrArg (Φ · x) (one_mul t)⟩⟩,
    fun x hx h1 p => ?_, fun x hx hx0 h1 p => ?_⟩
  · show ‖ψ x * _‖ = 1
    rw [norm_mul, hψ.norm_eq_one x hx, Circle.norm_coe, mul_one]
  · obtain ⟨w, hw, -⟩ := interior_subset (hturnedJ x hx).1 (1 / (2 * π)) 0
    have := himt x hx w 1 hw
    rw [hzero] at this
    exact zero_ne_one (α := ℝ) this
  · obtain ⟨a, b⟩ := (show ℝ × ℝ from p)
    obtain ⟨w, hw, hwh⟩ := interior_subset (hturnedJ x hx).1 (b / (2 * π)) fun _ => a
    exact ⟨w, (mfderiv_pair_apply (hhd x) (hmd x) w).trans
      (Prod.ext (hwh () hx0) (himt x hx w b hw))⟩
  · obtain ⟨y, hy, rfl⟩ := hG.superset hx
    obtain ⟨e⟩ := hψ.isDisc y hy
    rw [← hG, show (G : N → N) = G.toHomeomorph from rfl,
      ← G.toHomeomorph.image_connectedComponentIn hy]
    exact ⟨(G.toHomeomorph.image _).symm.trans e⟩
  · show 0 < P.height (Φ t x) ↔ _
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
    exact and_congr (hside x t) (not_congr (eq_comm.trans ((hedge x t).trans eq_comm)))
  · have hxL : x ∉ L := fun h => hx (hLV h).1.1.1
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hY.of_le (by simp)) (hint x) (isMIntegralCurve_const (hYL x hxL)) (h0 x)) t
  · exact (hΦ.continuous.comp
      ((continuous_fst.mul continuous_const).prodMk continuous_snd)).continuousOn
  · rintro ⟨s, x⟩ ⟨-, hx⟩
    exact (hside x _).2 hx
  · obtain ⟨hxA, hxt⟩ := hturned x hx
    obtain ⟨a, b⟩ := (show ℝ × ℝ from p)
    obtain ⟨w, hw⟩ := (hgood x hx.1 h1 (hxt.symm ▸ htB)).2.1 (a, b / (2 * π))
    have hd := hφ.contMDiff_im.mdifferentiableAt (n := ∞) (x := x) (by simp)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply hd (hud x) w).symm.trans hw)
    exact ⟨w, (mfderiv_pair_apply hd (hmd x) w).trans (Prod.ext e1 (himt x hx w b e2))⟩
  · obtain ⟨hxA, hxt⟩ := hturned x hx
    obtain ⟨a, b, c⟩ := (show ℝ × ℝ × ℝ from p)
    obtain ⟨w, hw⟩ := (hgood x hx.1 h1 (hxt.symm ▸ htB)).2.2 hx0 (a, b, c / (2 * π))
    have hd := hφ.contMDiff_im.mdifferentiableAt (n := ∞) (x := x) (by simp)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1
      ((mfderiv_pair_apply (hhd x) (hd.prodMk_space (hud x)) w).symm.trans hw)
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply hd (hud x) w).symm.trans e2)
    exact ⟨w, (mfderiv_pair_apply (hhd x) (hd.prodMk_space (hmd x)) w).trans
      (Prod.ext e1 ((mfderiv_pair_apply hd (hmd x) w).trans
        (Prod.ext e3 (himt x hx w c e4))))⟩

/-- **The swap to arcs along a disc system.** A disc system is moved a little and a sheet that
meets the edge with each component is swapped for one of the class with the same values on the
edge, no spheres and no less Euler characteristic, that meets the moved discs transversally and in
arcs only. -/
theorem exists_swap_arcs [SimplyConnectedSpace N] (hN : IsOrientableManifold 3 N)
    (hψ : P.IsDiscSystem ψ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) {U : Set N} (hU : IsOpen U)
    (hψU : P.sheet ψ ⊆ U) :
    ∃ ψ' φ', P.IsDiscSystem ψ' ∧ P.IsSheet φ' ∧ P.MeetsEdge φ' ∧ EqOn φ' φ P.edge ∧
      (∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) ∧
      (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      (∃ (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (H : ℝ × N → N), G '' P.sheet ψ = P.sheet ψ' ∧
        (∀ x, (0 < P.height (G x) ↔ 0 < P.height x) ∧ (P.height (G x) = 0 ↔ P.height x = 0)) ∧
        (∀ x ∉ U, G x = x) ∧ ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ P.side) ∧
        MapsTo H (Icc (0 : ℝ) 1 ×ˢ P.side) P.side ∧
        ∀ x ∈ P.side, H (0, x) = x ∧ H (1, x) = G x) ∧
      IsTransversal P ψ' φ' := by
  obtain ⟨ψ', hψ', hG, htr, htre⟩ := hψ.exists_turn hφ hU hψU
  rw [P.sheet_eq_discSet ψ'] at htr htre
  obtain ⟨φ', hφ', hm', hfree, heq, hθ, hχ, -, h1, h2, h3, -⟩ :=
    hψ'.isCoredDiscSystem.exists_swap_arcs hN hφ hm (fun i => i.elim0) htr htre
  rw [← P.sheet_eq_discSet ψ'] at h1 h2 h3
  exact ⟨ψ', φ', hψ', hφ', hm', heq, hθ, hfree, hχ, hG, ⟨h1, h2, h3⟩⟩

end Canon.Sutured.Piece.IsDiscSystem

end
