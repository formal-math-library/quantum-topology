/-
The Alexander trick for homeomorphisms of the 3-sphere that fix a cap.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.SpineCalculus.AmbientOrientation
import Mathlib.Topology.UnitInterval

/-!
# The Alexander trick on the 3-sphere

A homeomorphism of `S³` that fixes a cap `{x | x₃ < r}` about the pole `-e₃` is, in the chart from
that pole, a homeomorphism of `ℝ³` that is the identity outside a ball.  Contracting the ball to
the origin is an ambient isotopy to the identity.

## Main results

* `SpineCalculus.exists_isotopy_of_eqOn_cap`: such a homeomorphism is the end of an isotopy.
-/

noncomputable section

open Metric Set Filter Function unitInterval
open scoped Topology

namespace SpineCalculus

/-- The reflection of `S³` in the last coordinate. -/
def flipLast (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1) :=
  ⟨!₂[x.1 0, x.1 1, x.1 2, -x.1 3], by
    have h : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
    rw [mem_sphere_zero_iff_norm]
    have h2 := Knot.norm_sq_eq_sum_four x.1
    rw [h, one_pow] at h2
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [one_pow, Knot.norm_sq_eq_sum_four]
    refine Eq.trans ?_ h2.symm
    simp⟩

@[simp] theorem flipLast_flipLast (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : flipLast
  (flipLast x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [flipLast]

theorem continuous_flipLast : Continuous flipLast := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The chart of `S³` from the pole `-e₃`, backwards. -/
def capInv (y : (EuclideanSpace ℝ (Fin 3))) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := flipLast
    (Knot.stereoInv y)

/-- The chart of `S³` from the pole `-e₃`. -/
def capProj (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : (EuclideanSpace ℝ (Fin 3)) :=
    Knot.stereoProj (flipLast x).1

theorem continuous_capInv : Continuous capInv :=
  continuous_flipLast.comp Knot.continuous_stereoInv

@[simp] theorem capProj_capInv (y : (EuclideanSpace ℝ (Fin 3))) : capProj (capInv y) = y := by
  simp [capProj, capInv, Knot.stereoProj_stereoInv]

theorem capInv_apply_three_ne (y : (EuclideanSpace ℝ (Fin 3))) : (capInv y).1 3 ≠ -1 := by
  have h := Knot.stereoInv_apply_three_ne_one y
  simpa [capInv, flipLast, neg_eq_iff_eq_neg] using h

theorem capInv_capProj {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hx : x.1 3 ≠ -1) : capInv
    (capProj x) = x := by
  have h : Knot.stereoInv (capProj x) = flipLast x :=
    Subtype.ext (Knot.stereoInv_stereoProj (by simp) (by
      simpa [flipLast, neg_eq_iff_eq_neg] using hx))
  rw [capInv, h, flipLast_flipLast]

theorem continuousAt_capProj {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hx : x.1 3 ≠ -1) :
    ContinuousAt capProj x :=
  ContinuousAt.comp (g := Knot.stereoProj) (f := fun z : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    => (flipLast z).1)
    (Knot.differentiableAt_stereoProj
      (by simpa [flipLast, neg_eq_iff_eq_neg] using hx)).continuousAt
    (continuous_subtype_val.comp continuous_flipLast).continuousAt

theorem capInv_apply_three (y : (EuclideanSpace ℝ (Fin 3))) : (capInv y).1 3 = (1 - ‖y‖ ^ 2) /
    (‖y‖ ^ 2 + 1) := by
  simp [capInv, flipLast, Knot.stereoInv_apply]
  ring

/-- Over a cap the chart is outside a ball. -/
theorem exists_forall_apply_three_lt {r : ℝ} (hr : -1 < r) :
    ∃ R, 0 < R ∧ ∀ y : (EuclideanSpace ℝ (Fin 3)), R ≤ ‖y‖ → (capInv y).1 3 < r := by
  refine ⟨√(2 / (r + 1)) + 1, by positivity, fun y hy => ?_⟩
  have h2 : 2 / (r + 1) < ‖y‖ ^ 2 := by
    have h3 : √(2 / (r + 1)) < ‖y‖ := by linarith
    exact (Real.sqrt_lt (div_nonneg zero_le_two (by linarith)) (norm_nonneg y)).1 h3
  rw [div_lt_iff₀ (by linarith)] at h2
  rw [capInv_apply_three, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖y‖]

/-- **Alexander trick.** A homeomorphism of `S³` that fixes a cap about `-e₃` is isotopic to the
identity. -/
theorem exists_isotopy_of_eqOn_cap (h : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) {r : ℝ} (hr : -1 < r)
    (hh : ∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 3 < r → h x = x) :
    ∃ Φ : C((sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) × I, (sphere (0 : EuclideanSpace ℝ (Fin 4))
      1)), (∀ s, IsHomeomorph fun x => Φ (x, s)) ∧ (∀ x, Φ (x, 0) = x) ∧
      ∀ x, h x = Φ (x, 1) := by
  classical
  obtain ⟨R, hR, hRr⟩ := exists_forall_apply_three_lt hr
  -- maps of the chart that are the identity outside the ball
  have hpole : ∀ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1), (∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 3 < r → g x = x) → ∀ x :
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 3 ≠ -1 →
      (g x).1 3 ≠ -1 := fun g hg x hx e => hx (by
    have := g.injective (hg (g x) (by rw [e]; exact hr))
    rw [← this, e])
  let push : ((sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4))
    1)) → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun g y => capProj (g (capInv
      y)) - y
  let G : ((sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    → ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun g t y => y + t • push g
      (t⁻¹ • y)
  have houtk : ∀ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1), (∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 3 < r → g x = x) → ∀ y, R ≤
      ‖y‖ → push g y = 0 :=
    fun g hg y hy => by simp [push, hg _ (hRr y hy)]
  have hkc : ∀ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1), (∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 3 < r → g x = x) →
      Continuous (push g) :=
    fun g hg => continuous_iff_continuousAt.2 fun y =>
      (ContinuousAt.comp (g := capProj) (f := fun z => g (capInv z)) (continuousAt_capProj (hpole g hg _ (capInv_apply_three_ne y)))
        (g.continuous.comp continuous_capInv).continuousAt).sub continuousAt_id
  have hGout : ∀ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1), (∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 3 < r → g x = x) → ∀ (t : I)
      (y : (EuclideanSpace ℝ (Fin 3))), R ≤ ‖y‖ →
      G g t y = y := by
    intro g hg t y hy
    rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · simp [G, ht]
    · have hle : R ≤ ‖((t : ℝ)⁻¹) • y‖ := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg t.2.1]
        exact hy.trans (le_mul_of_one_le_left (norm_nonneg y)
          ((one_le_inv₀ (lt_of_le_of_ne t.2.1 (Ne.symm ht))).2 t.2.2))
      simp [G, houtk g hg _ hle]
  have hGcont : ∀ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1), (∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 3 < r → g x = x) →
      Continuous fun p : (EuclideanSpace ℝ (Fin 3)) × I => G g p.2 p.1 := by
    intro g hg
    refine continuous_fst.add (continuous_iff_continuousAt.2 fun p => ?_)
    rcases eq_or_ne (p.2 : ℝ) 0 with hp | hp
    · obtain ⟨M, hM⟩ : ∃ M, ∀ y, ‖push g y‖ ≤ M := by
        obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin 3)))
          R).exists_bound_of_continuousOn
          (hkc g hg).continuousOn
        refine ⟨max M 0, fun y => ?_⟩
        by_cases hy : ‖y‖ ≤ R
        · exact (hM y (by simpa using hy)).trans (le_max_left _ _)
        · simp [houtk g hg y (le_of_not_ge hy)]
      rw [ContinuousAt, hp, zero_smul]
      refine squeeze_zero_norm (fun q => ?_)
        (show Tendsto (fun q : (EuclideanSpace ℝ (Fin 3)) × I => (q.2 : ℝ) * M) (𝓝 p) (𝓝 0) from ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg q.2.2.1]
        exact mul_le_mul_of_nonneg_left (hM _) q.2.2.1
      · have hcM : Continuous fun q : (EuclideanSpace ℝ (Fin 3)) × I => (q.2 : ℝ) * M :=
          (continuous_subtype_val.comp continuous_snd).mul continuous_const
        have htM := hcM.tendsto p
        rw [hp, zero_mul] at htM
        exact htM
    · have hc : ContinuousAt (fun q : (EuclideanSpace ℝ (Fin 3)) × I => ((q.2 : ℝ))⁻¹ • q.1) p :=
        ((continuous_subtype_val.comp continuous_snd).continuousAt.inv₀ hp).smul continuousAt_fst
      exact (continuous_subtype_val.comp continuous_snd).continuousAt.smul
        (ContinuousAt.comp (g := push g) (hkc g hg).continuousAt hc)
  -- their extensions to the sphere
  let H : ((sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) × I → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      fun g p =>
    if p.1.1 3 = -1 then p.1 else capInv (G g p.2 (capProj p.1))
  have hH : ∀ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1), (∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 3 < r → g x = x) →
      Continuous (H g) := by
    intro g hg
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h3 : Continuous fun x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => x.1 3 := by fun_prop
    by_cases hp : p.1.1 3 = -1
    · have hfar : ∀ᶠ q in 𝓝 p, H g q = q.1 := by
        obtain ⟨s, hs, hs'⟩ : ∃ s, -1 < s ∧ ∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 3
          < s → x.1 3 ≠ -1 → R ≤ ‖capProj x‖ := by
          refine ⟨(1 - R ^ 2) / (R ^ 2 + 1), by
            rw [lt_div_iff₀ (by positivity)]; linarith, fun x hxs hx => ?_⟩
          rw [← capInv_capProj hx, capInv_apply_three,
            div_lt_div_iff₀ (by positivity) (by positivity)] at hxs
          by_contra hlt
          have := pow_lt_pow_left₀ (not_le.1 hlt) (norm_nonneg _) two_ne_zero
          nlinarith
        filter_upwards [(isOpen_lt (h3.comp continuous_fst) continuous_const).mem_nhds
          (show p.1.1 3 < s by rw [hp]; exact hs)] with q hq
        by_cases hq' : q.1.1 3 = -1
        · simp [H, hq']
        · simp [H, hq', hGout g hg q.2 _ (hs' q.1 hq hq'), capInv_capProj hq']
      exact continuousAt_fst.congr (hfar.mono fun q hq => hq.symm)
    · have hev : ∀ᶠ q in 𝓝 p, H g q = capInv (G g q.2 (capProj q.1)) :=
        mem_of_superset ((isOpen_ne_fun (h3.comp continuous_fst) continuous_const).mem_nhds hp)
          fun q hq => if_neg hq
      refine ContinuousAt.congr ?_ (hev.mono fun q hq => hq.symm)
      exact continuous_capInv.continuousAt.comp
        (ContinuousAt.comp (g := fun q : (EuclideanSpace ℝ (Fin 3)) × I => G g q.2 q.1)
          (hGcont g hg).continuousAt
          (((continuousAt_capProj hp).comp continuousAt_fst).prodMk continuousAt_snd))
  have hinv : ∀ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1), (∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 3 < r → g x = x) → ∀ (t : I)
      x,
      H g.symm (H g (x, t), t) = x := by
    intro g hg t x
    by_cases hx : x.1 3 = -1
    · simp [H, hx]
    rw [show H g (x, t) = capInv (G g t (capProj x)) from if_neg hx,
      show H g.symm (capInv (G g t (capProj x)), t) =
        capInv (G g.symm t (capProj (capInv (G g t (capProj x))))) from
          if_neg (capInv_apply_three_ne _), capProj_capInv]
    rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · simp [G, ht, capInv_capProj hx]
    · have hstep : ∀ g' : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace
        ℝ (Fin 4)) 1), ∀ y, G g' t y =
          (t : ℝ) • capProj (g' (capInv ((t : ℝ)⁻¹ • y))) := fun g' y => by
        simp [G, push, smul_sub, smul_smul, mul_inv_cancel₀ ht]
      rw [hstep g, hstep g.symm, smul_smul, inv_mul_cancel₀ ht, one_smul,
        capInv_capProj (hpole g hg _ (capInv_apply_three_ne _)), g.symm_apply_apply,
        capProj_capInv, smul_smul, mul_inv_cancel₀ ht, one_smul, capInv_capProj hx]
  have hsymm : ∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 3 < r → h.symm x = x := fun x
    hx => by
    rw [h.symm_apply_eq, hh x hx]
  refine ⟨⟨H h, hH h hh⟩, fun t => ?_, fun x => ?_, fun x => ?_⟩
  · have hc : Continuous fun x => H h (x, t) :=
      (hH h hh).comp (continuous_id.prodMk continuous_const)
    exact isHomeomorph_iff_continuous_bijective.2 ⟨hc,
      LeftInverse.injective (g := fun y => H h.symm (y, t)) (hinv h hh t),
      fun y => ⟨H h.symm (y, t), by simpa using hinv h.symm hsymm t y⟩⟩
  · by_cases hx : x.1 3 = -1
    · simp [H, hx]
    · simp [H, hx, G, capInv_capProj hx]
  · by_cases hx : x.1 3 = -1
    · simp [H, hx, hh x (by rw [hx]; exact hr)]
    · simp [H, hx, G, push, capInv_capProj hx, capInv_capProj (hpole h hh x hx)]

end SpineCalculus

end
