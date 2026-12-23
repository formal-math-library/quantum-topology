import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chart
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.PlaneGerm
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.MorseLemmaTwo

/-!
# The normal form of a surface at a Morse event

At a non-degenerate critical point over which nothing else lies and at which the surface projects
as an immersion, a vertical isotopy of space makes the surface near it the graph of a height over
a disc, at times that are the critical one plus two signed squares of the coordinates.

## Main results

* `LinkCobordism.exists_morseForm`.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.LinkCobordism

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The normal form at a non-degenerate critical point with immersed projection and nothing over
it: after the vertical isotopy the surface over the small disc at the nearby times is the graph
of the height `h`, with time the critical one plus signed squares. -/
theorem exists_morseForm {p : SpaceTime} (hcrit : T.IsNondegenerateCriticalPoint p)
    (hvert : T.HasNoVerticalTangent p)
    (halone : ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p) :
    ∃ (P : VerticalIsotopy) (σ σ' r δ : ℝ) (h : ℝ × ℝ → ℝ),
      (σ = 1 ∨ σ = -1) ∧ (σ' = 1 ∨ σ' = -1) ∧ 0 < r ∧ 0 < δ ∧ ContDiff ℝ ∞ h ∧
      P.toEquiv 1 p.1 0 = 0 ∧ P.toEquiv 1 p.1 1 = 0 ∧
      ∀ (y : R3) (τ : ℝ), |τ - p.2| ≤ δ → y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 →
        (((P.toEquiv 1).symm y, τ) ∈ T.carrier ↔
          y 2 = h (y 0, y 1) ∧ τ = p.2 + σ * y 0 ^ 2 + σ' * y 1 ^ 2) := by
  obtain ⟨⟨hp, hpcrit⟩, hint, f, hf, hf0, hfi, hfT, hfnd⟩ := hcrit
  obtain ⟨n, θ, hθ⟩ := T.exists_surfaceCharts
  obtain ⟨i, hi⟩ := hθ p hp hint
  obtain ⟨hy₀, hy₀p⟩ := (θ i).right_inv p hi hp
  set c := θ i
  set y₀ := c.inv p
  -- the time in the parameters has a non-degenerate critical point
  have hc₀ := ((c.contDiffAt_toFun hy₀).differentiableAt (by simp)).hasFDerivAt
  set g : ℝ × ℝ → ℝ := fun y => (c.toFun y).2
  have hg : ContDiffOn ℝ ∞ g c.dom := contDiff_snd.comp_contDiffOn c.contDiffOn_toFun
  have htime : ∀ v, (fderiv ℝ c.toFun y₀ v).2 = 0 := fun v => by
    refine hpcrit _ ?_
    rw [← hy₀p, c.tangentSpan_eq hy₀]
    exact ⟨v, rfl⟩
  have hg0 : fderiv ℝ g y₀ = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [show fderiv ℝ g y₀ = (ContinuousLinearMap.snd ℝ R3 ℝ).comp (fderiv ℝ c.toFun y₀) from
      ((ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt.comp y₀ hc₀).fderiv]
    simpa using htime v
  obtain ⟨k, hk, hk0, -, hfk⟩ := c.exists_lift hf (hf0.symm ▸ hi) hfT
  rw [hf0] at hk0
  change k 0 = y₀ at hk0
  have hgnd : Injective (fderiv ℝ (fderiv ℝ g) y₀) := by
    have hev : (fun y => (f y).2) =ᶠ[𝓝 0] g ∘ k := hfk.mono fun y hy => congrArg Prod.snd hy
    have hkd : HasFDerivAt k (fderiv ℝ k 0) 0 := (hk.differentiableAt (by simp)).hasFDerivAt
    have hki : Injective (fderiv ℝ k 0) := by
      have hchain : fderiv ℝ f 0 = (fderiv ℝ c.toFun y₀).comp (fderiv ℝ k 0) :=
        (((hk0.symm ▸ hc₀ : HasFDerivAt c.toFun _ (k 0)).comp 0 hkd).congr_of_eventuallyEq
          hfk).fderiv
      exact Injective.of_comp (f := fderiv ℝ c.toFun y₀) (by
        rw [← ContinuousLinearMap.coe_comp, ← hchain]; exact hfi)
    have hsurj : Surjective (fderiv ℝ k 0) :=
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ k 0).toLinearMap)).1 hki
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨b, rfl⟩ := hsurj a
    suffices fderiv ℝ (fderiv ℝ fun y => (f y).2) 0 b = 0 by
      rw [(injective_iff_map_eq_zero _).1 hfnd b this, map_zero]
    refine ContinuousLinearMap.ext fun e => ?_
    rw [hev.fderiv.fderiv_eq, fderiv_fderiv_comp_apply (g := g)
      ((hk0.symm ▸ (hg.contDiffAt (c.isOpen_dom.mem_nhds hy₀)) : ContDiffAt ℝ ∞ g (k 0)).of_le
        (WithTop.coe_le_coe.2 le_top)) (hk.of_le (WithTop.coe_le_coe.2 le_top)) (by rw [hk0, hg0]) b e,
      hk0, ha]
    rfl
  obtain ⟨ψ, σ, σ', hψ₀, hψdom, hψ0, hσ, hσ', hψs, hψs', hψg⟩ :=
    exists_morse_chart_two c.isOpen_dom hg hy₀ hg0 hgnd
  -- the shadow in the Morse coordinates
  let shd : SpaceTime →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).comp
      (ContinuousLinearMap.fst ℝ R3 ℝ)
  let turn : Bool → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun s =>
    if s then (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    else ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let O : Bool → Set (ℝ × ℝ) := fun s => turn s ⁻¹' ψ.target
  let β : Bool → ℝ × ℝ → SpaceTime := fun s w => c.toFun (ψ.symm (turn s w))
  have hO : ∀ s, IsOpen (O s) := fun s => ψ.open_target.preimage (turn s).continuous
  have hO0 : ∀ s, (0 : ℝ × ℝ) ∈ O s := fun s => by
    show turn s 0 ∈ ψ.target
    rw [map_zero, ← hψ0]
    exact ψ.map_source hψ₀
  have hψsymm : ψ.symm 0 = y₀ := by rw [← hψ0, ψ.left_inv hψ₀]
  have hβ : ∀ s, ContDiffOn ℝ ∞ (β s) (O s) := fun s =>
    c.contDiffOn_toFun.comp (hψs'.comp (turn s).contDiff.contDiffOn fun w hw => hw)
      fun w hw => hψdom (ψ.map_target hw)
  set J := fderiv ℝ (fun w => shd (c.toFun (ψ.symm w))) 0
  have hAt : ContDiffAt ℝ ∞ (fun w => c.toFun (ψ.symm w)) 0 :=
    ((c.contDiffOn_toFun.comp hψs' fun w hw => hψdom (ψ.map_target hw))).contDiffAt
      (ψ.open_target.mem_nhds (hψ0 ▸ ψ.map_source hψ₀))
  have hJinj : Injective J := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hd : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm 0) 0 :=
      ((hψs'.contDiffAt (ψ.open_target.mem_nhds (hψ0 ▸ ψ.map_source hψ₀))).differentiableAt
        (by simp)).hasFDerivAt
    have hd' : HasFDerivAt ψ (fderiv ℝ ψ y₀) y₀ :=
      ((hψs.contDiffAt (ψ.open_source.mem_nhds hψ₀)).differentiableAt (by simp)).hasFDerivAt
    have hinv : ∀ u, fderiv ℝ ψ y₀ (fderiv ℝ ψ.symm 0 u) = u := fun u => DFunLike.congr_fun
      (((hψsymm.symm ▸ hd' : HasFDerivAt ψ _ (ψ.symm 0)).comp 0 hd).congr_of_eventuallyEq
        (eventually_of_mem (ψ.open_target.mem_nhds (hψ0 ▸ ψ.map_source hψ₀))
          fun w hw => (ψ.right_inv hw).symm) |>.unique (hasFDerivAt_id 0)) u
    have hJd : J = shd.comp ((fderiv ℝ c.toFun y₀).comp (fderiv ℝ ψ.symm 0)) :=
      (shd.hasFDerivAt.comp 0
        ((hψsymm.symm ▸ hc₀ : HasFDerivAt c.toFun _ (ψ.symm 0)).comp 0 hd)).fderiv
    rw [hJd] at hv
    have hmem : fderiv ℝ c.toFun y₀ (fderiv ℝ ψ.symm 0 v) ∈ tangentSpan T.carrier p := by
      rw [← hy₀p, c.tangentSpan_eq hy₀]
      exact ⟨_, rfl⟩
    have hz := hvert _ hmem (htime _) hv
    rw [← map_zero (fderiv ℝ c.toFun y₀)] at hz
    rw [← hinv v, c.injective_fderiv hy₀ hz, map_zero]
  obtain ⟨s, hdet⟩ : ∃ s, 0 < (fderiv ℝ (fun w => shd (β s w)) 0 (1, 0)).1 *
      (fderiv ℝ (fun w => shd (β s w)) 0 (0, 1)).2 -
      (fderiv ℝ (fun w => shd (β s w)) 0 (1, 0)).2 *
      (fderiv ℝ (fun w => shd (β s w)) 0 (0, 1)).1 := by
    set D := (J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1
    have hD : D ≠ 0 := by
      intro hD0
      have h₁ : J ((J (0, 1)).2 • ((1 : ℝ), (0 : ℝ)) - (J (1, 0)).2 • ((0 : ℝ), (1 : ℝ))) = 0 := by
        rw [map_sub, map_smul, map_smul]
        refine Prod.ext ?_ ?_ <;> simp
        · linarith
        · ring
      have h₂ := congrArg Prod.fst (hJinj (h₁.trans (map_zero J).symm))
      have h₃ := congrArg Prod.snd (hJinj (h₁.trans (map_zero J).symm))
      simp at h₂ h₃
      have h₄ : J ((J (0, 1)).1 • ((1 : ℝ), (0 : ℝ)) - (J (1, 0)).1 • ((0 : ℝ), (1 : ℝ))) = 0 := by
        rw [map_sub, map_smul, map_smul]
        refine Prod.ext ?_ ?_ <;> simp
        · ring
        · simp [h₂, h₃]
      have h₅ := congrArg Prod.snd (hJinj (h₄.trans (map_zero J).symm))
      simp at h₅
      have h₆ : J (1, 0) = 0 := Prod.ext h₅ h₃
      have := congrArg Prod.fst (hJinj (h₆.trans (map_zero J).symm))
      simp at this
    have hsh : ∀ s, fderiv ℝ (fun w => shd (β s w)) 0 = J.comp (turn s) := fun s => by
      refine (HasFDerivAt.comp (g := fun w => shd (c.toFun (ψ.symm w))) 0 ?_
        (turn s).hasFDerivAt).fderiv
      rw [map_zero]
      exact ((shd.contDiff.contDiffAt.comp 0 hAt).differentiableAt (by simp)).hasFDerivAt
    rcases hD.lt_or_gt with h | h
    · refine ⟨true, ?_⟩
      have e : J (-1, 0) = -J (1, 0) := by rw [← map_neg]; simp
      simp only [hsh, ContinuousLinearMap.comp_apply, turn, if_true]
      simp [e]
      simp only [D] at h
      linarith
    · refine ⟨false, ?_⟩
      simp only [hsh, ContinuousLinearMap.comp_apply, turn, Bool.false_eq_true, if_false]
      simpa [D] using h
  obtain ⟨P₀, r₀, hr₀, hP₀⟩ := exists_vertical_isotopy_of_germ (hO s) (hO0 s)
    (shd.contDiff.comp_contDiffOn (hβ s)) hdet
  -- points of the surface over the point at nearby times are near it
  let W : Set (ℝ × ℝ) := ψ.source ∩ ψ ⁻¹' {u | u.1 ^ 2 + u.2 ^ 2 < r₀ ^ 2}
  have hW : IsOpen W :=
    ψ.continuousOn.isOpen_inter_preimage ψ.open_source (isOpen_lt (by fun_prop) continuous_const)
  have hy₀W : y₀ ∈ W := ⟨hψ₀, by simp [hψ0, hr₀]⟩
  obtain ⟨ρ, hρ, hρN⟩ : ∃ ρ > 0, ∀ q ∈ T.carrier, dist (shadowPoint q) (shadowPoint p) < ρ →
      |q.2 - p.2| < ρ → q ∈ c.source ∧ c.inv q ∈ W := by
    have hopen : IsOpen (c.source ∩ c.inv ⁻¹' W) :=
      c.contDiffOn_inv.continuousOn.isOpen_inter_preimage c.isOpen_source hW
    have hK : IsCompact (T.carrier \ (c.source ∩ c.inv ⁻¹' W)) := T.isCompact.diff hopen
    have hcont : Continuous fun q : SpaceTime => (shadowPoint q, q.2) := by
      unfold shadowPoint; fun_prop
    have hnot : (shadowPoint p, p.2) ∉ (fun q : SpaceTime => (shadowPoint q, q.2)) ''
        (T.carrier \ (c.source ∩ c.inv ⁻¹' W)) := by
      rintro ⟨q, ⟨hq, hqN⟩, hqe⟩
      obtain rfl := halone q hq (congrArg Prod.snd hqe :) (congrArg Prod.fst hqe :)
      exact hqN ⟨hi, hy₀W⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hK.image hcont).isClosed.isOpen_compl _ hnot
    refine ⟨ρ, hρ, fun q hq h₁ h₂ => ?_⟩
    by_contra hqN
    refine hball (Metric.mem_ball.2 ?_) ⟨q, ⟨hq, hqN⟩, rfl⟩
    rw [Prod.dist_eq]
    exact max_lt h₁ (by rwa [Real.dist_eq])
  -- the height, cut off, and a radius small enough
  have hβ0 : β s 0 = p := by simp [β, map_zero, hψsymm, hy₀p]
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (hO s) 0 (hO0 s)
  have hc₁ : ContinuousAt (fun w => shd (β s w)) 0 :=
    shd.continuous.continuousAt.comp
      ((hβ s).continuousOn.continuousAt ((hO s).mem_nhds (hO0 s)))
  obtain ⟨ε', hε', hεc⟩ := Metric.continuousAt_iff.1 hc₁ ρ hρ
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  set r := min (min r₀ (ε / 4)) (min (ε' / 2) 1) with hr
  have hrpos : 0 < r := by positivity
  refine ⟨P₀.symm, σ, σ', r, ρ / 2, fun w => χ w * (β s w).1 2, hσ, hσ', hrpos, by positivity,
    ?_, ?_, ?_, fun y τ hτ hy => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ Metric.ball (0 : ℝ × ℝ) ε
    · refine χ.contDiff.contDiffAt.mul ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ R3 ℝ)).contDiff.contDiffAt.comp w
          ((hβ s).contDiffAt ((hO s).mem_nhds (hεO hw)))
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      have hε2 : ε / 2 < dist w 0 := by
        rw [Metric.mem_ball, not_lt] at hw
        linarith
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds hε2)] with u (hu : ε / 2 < dist u 0)
      show χ u * _ = 0
      rw [χ.zero_of_le_dist (le_of_lt hu), zero_mul]
  all_goals
    have hback : (P₀.toEquiv 1).symm p.1 0 = 0 ∧ (P₀.toEquiv 1).symm p.1 1 = 0 := by
      let y' : R3 := !₂[0, 0, p.1 2]
      obtain ⟨-, hP0⟩ := hP₀ y' (by simp [y', sq_nonneg])
      have he : P₀.toEquiv 1 y' = p.1 := by
        ext i
        fin_cases i
        · have := congrArg Prod.fst hP0; simpa [y', hβ0, shd, Prod.mk_zero_zero] using this
        · have := congrArg Prod.snd hP0; simpa [y', hβ0, shd, Prod.mk_zero_zero] using this
        · simp [P₀.height, y']
      rw [← he, Equiv.symm_apply_apply]
      simp [y']
  · exact hback.1
  · exact hback.2
  set w : ℝ × ℝ := (y 0, y 1) with hw
  have hwle : ‖w‖ ≤ r := max_le
    (abs_le_of_sq_le_sq (le_trans (by simp [w, sq_nonneg]) hy) hrpos.le)
    (abs_le_of_sq_le_sq (le_trans (by simp [w, sq_nonneg]) hy) hrpos.le)
  have hwε : w ∈ Metric.ball (0 : ℝ × ℝ) ε :=
    mem_ball_zero_iff.2 (lt_of_le_of_lt (hwle.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (by linarith))
  have hχ : χ w = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
    (hwle.trans (((min_le_left _ _).trans (min_le_right _ _)).trans
      (by show ε / 4 ≤ ε / 3; linarith))))
  have hwO : turn s w ∈ ψ.target := hεO hwε
  obtain ⟨-, hPw⟩ := hP₀ y (hy.trans (pow_le_pow_left₀ hrpos.le
    ((min_le_left _ _).trans (min_le_left _ _)) 2))
  show (P₀.toEquiv 1 y, τ) ∈ T.carrier ↔ _
  have hshadow : shadowPoint ((P₀.toEquiv 1 y, τ) : SpaceTime) = shd (β s w) := hPw
  have hclose : dist (shd (β s w)) (shadowPoint p) < ρ := by
    have := hεc (show dist w 0 < ε' by
      rw [dist_zero_right]
      linarith [hwle.trans ((min_le_right _ _).trans (min_le_left (ε' / 2) 1))])
    rwa [hβ0] at this
  have hy' : ψ.symm (turn s w) ∈ ψ.source := ψ.map_target hwO
  have hval : (β s w).2 = p.2 + σ * y 0 ^ 2 + σ' * y 1 ^ 2 := by
    have := hψg _ hy'
    rw [ψ.right_inv hwO] at this
    show g (ψ.symm (turn s w)) = _
    rw [this, show g y₀ = p.2 from congrArg Prod.snd hy₀p]
    rcases Bool.eq_false_or_eq_true s with rfl | rfl <;> simp [turn, w]
  constructor
  · intro hmem
    obtain ⟨hsrc, hinv⟩ := hρN _ hmem (by rw [hshadow]; exact hclose)
      (by show |τ - p.2| < ρ; linarith)
    obtain ⟨hdom, hrec⟩ := c.right_inv _ hsrc hmem
    set u := ψ (c.inv (P₀.toEquiv 1 y, τ)) with hu
    -- over the small disc a point has only one pair of coordinates
    obtain ⟨hus, hu₀⟩ := hinv
    change u.1 ^ 2 + u.2 ^ 2 < r₀ ^ 2 at hu₀
    have hback : β s (turn s u) = (P₀.toEquiv 1 y, τ) := by
      have hu' : turn s (turn s u) = u := by
        rcases Bool.eq_false_or_eq_true s with rfl | rfl <;> simp [turn]
      show c.toFun (ψ.symm (turn s (turn s u))) = _
      rw [hu', hu, ψ.left_inv hus, hrec]
    let y' : R3 := !₂[(turn s u).1, (turn s u).2, y 2]
    obtain ⟨-, hPy'⟩ := hP₀ y' (by
      rcases Bool.eq_false_or_eq_true s with rfl | rfl <;> simp [y', turn] <;> linarith)
    have he : P₀.toEquiv 1 y' = P₀.toEquiv 1 y := by
      have hsh : shd (β s (turn s u)) = shd ((P₀.toEquiv 1 y, τ) : SpaceTime) := by rw [hback]
      ext j
      fin_cases j
      · exact (congrArg Prod.fst hPy').trans (by simpa [y', shd] using congrArg Prod.fst hsh)
      · exact (congrArg Prod.snd hPy').trans (by simpa [y', shd] using congrArg Prod.snd hsh)
      · simp [P₀.height, y']
    have hyy : y' = y := (P₀.toEquiv 1).injective he
    have hwu : turn s u = w := by
      rw [hw, ← hyy]
      simp [y']
    have h2 := congrArg (fun q : SpaceTime => q.1 2) hback
    have ht := congrArg Prod.snd hback
    rw [hwu] at ht h2
    refine ⟨?_, ?_⟩
    · simp only [P₀.height] at h2
      show y 2 = χ w * _
      rw [hχ, one_mul, h2]
    · rw [← hval]
      exact ht.symm
  · rintro ⟨h2, rfl⟩
    have he : ((P₀.toEquiv 1 y, p.2 + σ * y 0 ^ 2 + σ' * y 1 ^ 2) : SpaceTime) = β s w := by
      refine Prod.ext ?_ hval.symm
      ext i
      fin_cases i
      · exact congrArg Prod.fst hPw
      · exact congrArg Prod.snd hPw
      · simpa [P₀.height, hχ] using h2
    rw [he]
    exact (c.mapsTo _ (hψdom hy')).2.1

end Canon.LinkCobordism
