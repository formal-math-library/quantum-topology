/-
Families of diffeomorphisms of a surface, made the identity near a boundary circle.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CollarReading
import Canon.Lemmas.StatementNotions.OpenModuli.HeightPart
import Canon.Lemmas.StatementNotions.OpenModuli.LevelPart

/-!
# Straightening families of diffeomorphisms near a boundary circle

A family of diffeomorphisms of a surface with boundary that turns a boundary circle by a continuous
angle becomes the identity near this circle after composition with a move of the collar. Hence a
loop of diffeomorphisms which does not twist the circle is homotopic to one that is the identity
near it. The homotopy moves only the collar, and fixes the points whose half line to the circle is
always fixed.

## Main results

* `StatementNotions.OpenModuli.exists_move_eq_self_near_end`.
* `StatementNotions.OpenModuli.exists_homotopy_eq_self_near_end`.
-/

open Set Filter Topology Function Manifold
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {c : EuclideanHalfSpace 1 × Circle → S}

/-- **Straightening near a boundary circle.** -/
theorem exists_move_eq_self_near_end
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    (f : Move (𝓡∂ 2) P S) {R : ℝ} (hR : ∀ p x, R ≤ ‖p‖ → f.toFun (p, x) = x)
    {v : P × Circle → ℝ} (hv : Continuous v)
    (hvf : ∀ p y, f.toFun (p, c (halfLineMk 0, y)) =
      c (halfLineMk 0, Circle.exp (v (p, y)) * y)) :
    ∃ (N : Move (𝓡∂ 2) (ℝ × P) S) (ε : ℝ), 0 < ε ∧ (∀ p x, N.toFun ((0, p), x) = x) ∧
      (∀ p (z : EuclideanHalfSpace 1 × Circle), halfLineCoord z.1 < ε →
        N.toFun ((1, p), f.toFun (p, c z)) = c z) ∧
      (∀ q, ∀ x ∉ range c, N.toFun (q, x) = x) ∧
      (∀ s p y, N.toFun ((s, p), c (halfLineMk 0,
        Circle.exp (SmoothReparam.step 0 1 s * v (p, y)) * y)) = c (halfLineMk 0, y)) ∧
      ∀ p t y, v (p, y) = 0 → (∀ t', halfLineCoord t' ≤ halfLineCoord t →
        f.toFun (p, c (t', y)) = c (t', y)) → ∀ s, N.toFun ((s, p), c (t, y)) = c (t, y) := by
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hinv : ∀ {p x}, f.toFun (p, x) = x → f.invFun (p, x) = x := fun {p x} h => by
    conv_lhs => rw [← h]
    exact f.left_inv p x
  -- the family and its inverses preserve the circle
  have hend : ∀ p y, ∃ y', f.toFun (p, c (halfLineMk 0, y)) = c (halfLineMk 0, y') :=
    fun p y => ⟨_, hvf p y⟩
  have hend' : ∀ p y, ∃ y', f.invFun (p, c (halfLineMk 0, y)) = c (halfLineMk 0, y') :=
    fun p => exists_eq_end hc (k := fun y => f.invFun (p, c (halfLineMk 0, y)))
      (f.contMDiff_invFun.continuous.comp (continuous_const.prodMk
        (hc.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))))
      (fun y => (((member f.symm p).isLocalDiffeomorph _).isBoundaryPoint_iff (by simp)).1
        (isBoundaryPoint_end hc y))
      (t₀ := Circle.exp (v (p, 1)) * 1) (y := 1) (by
        show f.invFun (p, c (halfLineMk 0, Circle.exp (v (p, 1)) * 1)) = _
        rw [← hvf, f.left_inv])
  obtain ⟨δ, hδ, hstrip⟩ := exists_collar_strip hc hinj f hR hend hend'
  obtain ⟨Φ, a, ha, hΦ0, hΦ1, hΦend, hΦfix⟩ := exists_levelPart
    (g := fun w => (reading c f.toFun w).2) hδ
    (fun w hw => contMDiffAt_snd.comp w
      (contMDiffAt_reading hc hinj f.contMDiff_toFun (hstrip w.1 w.2 hw).1))
    (fun p t y ht => (hstrip p (t, y) ht).2.2.1) hv
    (fun p y => congrArg Prod.snd (reading_eq hinj (w := (p, (halfLineMk 0, y))) (hvf p y)))
  obtain ⟨Ψ, b, hb, hΨ0, hΨ1, hΨfix⟩ := exists_heightPart
    (h := fun w => (reading c f.invFun w).1) hδ
    (fun w hw => contMDiffAt_fst.comp w
      (contMDiffAt_reading hc hinj f.contMDiff_invFun (hstrip w.1 w.2 hw).2.1))
    (fun p y => by
      obtain ⟨y', hy'⟩ := hend' p y
      exact congrArg Prod.fst (reading_eq hinj (w := (p, (halfLineMk 0, y))) hy'))
    (fun p z hz => (hstrip p z hz).2.2.2)
    (fun p z hp _ => congrArg Prod.fst (reading_eq hinj (w := (p, z)) (hinv (hR p _ hp))))
  obtain ⟨Φ', hΦc, hΦoff, -⟩ := Move.exists_implant hinj hc Φ
  obtain ⟨Ψ', hΨc, hΨoff, -⟩ := Move.exists_implant hinj hc Ψ
  have hΦinv : ∀ {q x x'}, Φ'.toFun (q, x) = x' → Φ'.invFun (q, x') = x := fun {q x x'} h => by
    rw [← h]
    exact Φ'.left_inv q x
  -- the height of the images of a short strip
  set O : Set (P × (EuclideanHalfSpace 1 × Circle)) := {w | R < ‖w.1‖} ∪
    {w | f.toFun (w.1, c w.2) ∈ range c ∧ halfLineCoord (reading c f.toFun w).1 < b} with hO
  have hOo : IsOpen O := by
    refine (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).union
      (isOpen_iff_mem_nhds.2 fun w hw => ?_)
    have h1 : Continuous fun w : P × (EuclideanHalfSpace 1 × Circle) => f.toFun (w.1, c w.2) :=
      f.contMDiff_toFun.continuous.comp
        (continuous_fst.prodMk (hc.contMDiff.continuous.comp continuous_snd))
    have h2 : ContinuousAt (fun w => halfLineCoord (reading c f.toFun w).1) w :=
      continuous_halfLineCoord.continuousAt.comp (continuous_fst.continuousAt.comp
        (contMDiffAt_reading hc hinj f.contMDiff_toFun hw.1).continuousAt)
    filter_upwards [h1.continuousAt.preimage_mem_nhds (hc.isOpen_range.mem_nhds hw.1),
      h2.eventually_lt_const hw.2] with w' h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨e, he, hestrip⟩ := exists_uniform_strip hOo
    (fun p y => by
      refine Or.inr ⟨⟨_, (hvf p y).symm⟩, ?_⟩
      rw [reading_eq hinj (w := (p, (halfLineMk 0, y))) (hvf p y), hzero]
      exact hb) (R := R + 1) (fun p z hp => Or.inl (by show R < ‖p‖; linarith))
  have hval : ∀ q x, (Φ'.symm.mul Ψ').toFun (q, x) = Φ'.invFun (q, Ψ'.toFun (q, x)) :=
    fun _ _ => rfl
  refine ⟨Φ'.symm.mul Ψ', min (min a b) e, lt_min (lt_min ha hb) he, fun p x => ?_,
    fun p z hz => ?_, fun q x hx => ?_, fun s p y => ?_, fun p t y hy hty s => ?_⟩ <;>
    rw [hval] <;> refine hΦinv ?_
  · by_cases h : x ∈ range c
    · obtain ⟨z, rfl⟩ := h
      rw [hΦc, hΨc, hΦ0, hΨ0]
    · rw [hΦoff _ _ h, hΨoff _ _ h]
  · have hza : halfLineCoord z.1 < a :=
      lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_left _ _))
    have hzb : halfLineCoord z.1 < b :=
      lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_right _ _))
    have hrange : f.toFun (p, c z) ∈ range c ∧ halfLineCoord (reading c f.toFun (p, z)).1 < b := by
      rcases hestrip p z (lt_of_lt_of_le hz (min_le_right _ _)) with h | h
      · have h1 : f.toFun (p, c z) = c z := hR p _ (le_of_lt h)
        rw [reading_eq hinj (w := (p, z)) h1]
        exact ⟨⟨z, h1.symm⟩, hzb⟩
      · exact h
    have h1 := apply_reading (c := c) (w := (p, z)) hrange.1
    have h2 : reading c f.invFun (p, reading c f.toFun (p, z)) = z :=
      reading_eq hinj (by
        rw [h1]
        exact f.left_inv p (c z))
    rw [hΦc, hΦ1 p z hza, ← h1, hΨc, hΨ1 p _ hrange.2, h2]
  · rw [hΦoff _ _ hx, hΨoff _ _ hx]
  · rw [hΦc, hΨc, hΦend, hΨfix p _ _ fun t' ht _ => ?_]
    obtain rfl : t' = halfLineMk 0 :=
      halfLine_ext ((ht.trans_eq hzero).antisymm (halfLineCoord_nonneg _) |>.trans hzero.symm)
    obtain ⟨y', hy'⟩ := hend' p (Circle.exp (SmoothReparam.step 0 1 s * v (p, y)) * y)
    exact congrArg Prod.fst (reading_eq hinj (w := (p, (halfLineMk 0, _))) hy')
  · rw [hΦc, hΨc,
      hΦfix p t y hy (fun t' ht _ => congrArg Prod.snd
        (reading_eq hinj (w := (p, (t', y))) (hty t' ht))) s,
      hΨfix p t y (fun t' ht _ => congrArg Prod.fst
        (reading_eq hinj (w := (p, (t', y))) (hinv (hty t' ht)))) s]

/-- **Straightening a loop near a boundary circle.** -/
theorem exists_homotopy_eq_self_near_end [Nontrivial P]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    (f : Move (𝓡∂ 2) P S) {R : ℝ} (hR : ∀ p x, R ≤ ‖p‖ → f.toFun (p, x) = x)
    (hdeg : ∀ θ : P → ℝ, Continuous θ →
      (∀ p, f.toFun (p, c (halfLineMk 0, 1)) = c (halfLineMk 0, Circle.exp (θ p))) →
      ∀ p p', R ≤ ‖p‖ → R ≤ ‖p'‖ → θ p = θ p') :
    ∃ (F : Move (𝓡∂ 2) (ℝ × P) S) (ε : ℝ), 0 < ε ∧
      (∀ p x, F.toFun ((0, p), x) = f.toFun (p, x)) ∧
      (∀ p (z : EuclideanHalfSpace 1 × Circle), halfLineCoord z.1 < ε →
        F.toFun ((1, p), c z) = c z) ∧
      (∀ s p x, R ≤ ‖p‖ → F.toFun ((s, p), x) = x) ∧
      (∀ s p x, f.toFun (p, x) ∉ range c → F.toFun ((s, p), x) = f.toFun (p, x)) ∧
      ∀ t y, (∀ p t', halfLineCoord t' ≤ halfLineCoord t →
        f.toFun (p, c (t', y)) = c (t', y)) → ∀ s p, F.toFun ((s, p), c (t, y)) = c (t, y) := by
  -- the angle by which the loop turns the circle
  have hread : ∀ p y, c (halfLineMk 0, (reading c f.toFun (p, (halfLineMk 0, y))).2) =
      f.toFun (p, c (halfLineMk 0, y)) := fun p y => by
    obtain ⟨y', hy'⟩ := exists_apply_end hc f hR p y
    rw [reading_eq hinj (w := (p, (halfLineMk 0, y))) hy', hy']
  have hfar : ∀ p z, R ≤ ‖p‖ → reading c f.toFun (p, z) = z := fun p z hp =>
    reading_eq hinj (w := (p, z)) (hR p _ hp)
  obtain ⟨p₀, hp₀⟩ := NormedSpace.exists_lt_norm ℝ P R
  obtain ⟨v, hv, hvr, hv0, hvfix⟩ := exists_angle (P := P) (Z := Circle) (J := 𝓡 1)
    (r := fun w => (reading c f.toFun (w.1, (halfLineMk 0, w.2))).2 * w.2⁻¹) (p₀ := p₀)
    (fun w => (contMDiffAt_snd.comp w (ContMDiffAt.comp (g := reading c f.toFun) w
      (contMDiffAt_reading hc hinj f.contMDiff_toFun
        (w := (w.1, (halfLineMk 0, w.2))) ⟨_, hread w.1 w.2⟩)
      (contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd)))).mul
        contMDiff_snd.inv.contMDiffAt)
    fun y => by rw [hfar p₀ _ hp₀.le, mul_inv_cancel]
  have hvf : ∀ p y, f.toFun (p, c (halfLineMk 0, y)) =
      c (halfLineMk 0, Circle.exp (v (p, y)) * y) := fun p y => by
    rw [hvr, inv_mul_cancel_right, hread]
  have hvfar : ∀ p y, R ≤ ‖p‖ → v (p, y) = 0 := fun p y hp => by
    have h1 : v (p, 1) = 0 := (hdeg (fun p => v (p, 1))
      (hv.continuous.comp (continuous_id.prodMk continuous_const))
      (fun p => by rw [hvf, mul_one]) p p₀ hp hp₀.le).trans (hv0 1)
    refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun y => v (p, y)) (g₂ := fun _ => 0)
      (hv.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
      (funext fun y => ?_) 1 h1) y
    show Circle.exp (v (p, y)) = Circle.exp 0
    rw [hvr, hfar p _ hp, mul_inv_cancel, Circle.exp_zero]
  obtain ⟨N, ε, hε, hN0, hN1, hNoff, -, hNfix⟩ :=
    exists_move_eq_self_near_end hc hinj f hR hv.continuous hvf
  have hval : ∀ s p x, (N.mul (f.comap Prod.snd contDiff_snd)).toFun ((s, p), x) =
      N.toFun ((s, p), f.toFun (p, x)) := fun _ _ _ => rfl
  refine ⟨N.mul (f.comap Prod.snd contDiff_snd), ε, hε, fun p x => ?_, hN1, fun s p x hp => ?_,
    fun s p x hx => hNoff _ _ hx, fun t y hty s p => ?_⟩ <;> rw [hval]
  · exact hN0 _ _
  · rw [hR p x hp]
    by_cases h : x ∈ range c
    · obtain ⟨⟨t, y⟩, rfl⟩ := h
      exact hNfix p t y (hvfar p y hp) (fun t' _ => hR p _ hp) s
    · exact hNoff _ _ h
  · rw [hty p t le_rfl]
    refine hNfix p t y (hvfix y (fun p' => ?_) p) (hty p) s
    rw [reading_eq hinj (w := (p', (halfLineMk 0, y))) (hty p' _
      ((halfLineCoord_mk_of_nonneg le_rfl).trans_le (halfLineCoord_nonneg t))), mul_inv_cancel]

end StatementNotions.OpenModuli
