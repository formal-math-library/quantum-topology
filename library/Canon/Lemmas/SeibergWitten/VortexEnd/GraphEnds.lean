/-
Ends of surfaces that are graphs of holomorphic functions in a tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.AddedCore
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexSurface.PolynomialEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetGraph

/-!
# Ends that are graphs in a tube

## Main results

* `SeibergWitten.VortexEnd.exists_hasSheets_of_graphs`: surfaces that are graphs of holomorphic
  functions near a closed orbit are given by polynomials there.
-/

open Complex EmbeddedContact.Ends Filter Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {T : LinearTube e} {ν S : ℝ}
  {n : ℕ} {a : Fin n → ℂ → ℂ} {C : Set (ℝ × Y)}

/-- The sheet of a holomorphic function in the coordinates of the tube. -/
private def sheet (ν : ℝ) (a : ℂ → ℂ) (x : ℝ × ℝ) : ℂ := exp (ν * x.2 * I) * a ⟨x.1, x.2⟩

/-- The sheet is a solution of the equation of the surfaces with complex tangent planes. -/
private theorem contDiffAt_sheet {a : ℂ → ℂ} {x : ℝ × ℝ} (ha : AnalyticAt ℂ a ⟨x.1, x.2⟩) :
    ContDiffAt ℝ ∞ (sheet ν a) x ∧ fderiv ℝ (sheet ν a) x (0, 1) =
      flow ν 0 (sheet ν a x) + I * fderiv ℝ (sheet ν a) x (1, 0) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => exp (ν * x.2 * I) :=
    ((contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd)).mul contDiff_const).cexp
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ))
    (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) x := equivRealProdCLM.symm.hasFDerivAt
  refine ⟨h1.contDiffAt.mul ((ha.contDiffAt.restrict_scalars ℝ).comp x
    equivRealProdCLM.symm.contDiff.contDiffAt), ?_⟩
  have h3 : HasFDerivAt (fun x : ℝ × ℝ => (x.2 : ℂ)) (ofRealCLM.comp (.snd ℝ ℝ ℝ)) x :=
    ofRealCLM.hasFDerivAt.comp x hasFDerivAt_snd
  have h4 : HasFDerivAt (sheet ν a) _ x := ((h3.const_mul (ν : ℂ)).mul_const I).cexp.mul
    ((ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x h2)
  rw [h4.fderiv]
  have h5 : equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) =
      I * equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) := by
    apply Complex.ext <;> simp
  change exp (ν * x.2 * I) * fderiv ℂ a ⟨x.1, x.2⟩ (equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ))) +
      a ⟨x.1, x.2⟩ * (exp (ν * x.2 * I) * (I * (ν * ((1 : ℝ) : ℂ)))) =
    flow ν 0 (exp (ν * x.2 * I) * a ⟨x.1, x.2⟩) + I * (exp (ν * x.2 * I) *
      fderiv ℂ a ⟨x.1, x.2⟩ (equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ))) +
      a ⟨x.1, x.2⟩ * (exp (ν * x.2 * I) * (I * (ν * ((0 : ℝ) : ℂ)))))
  rw [h5, ← smul_eq_mul I, map_smul, flow]
  simp
  ring

/-- **Ends that are graphs of holomorphic functions** are given by polynomials. -/
theorem exists_hasSheets_of_graphs (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
    (hT : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius →
      v (T p) = ![1, 0, 0] ∧ direction he u (T p) = ![-1, 0, 0])
    (ha : IsSheets T.period (ν * T.period) S a) (h0 : ∀ j b, S < b.re → a j b ≠ 0)
    (hp : ∀ j b, a j (b + T.period * I) = exp (-(ν * T.period * I)) * a j b)
    (hd : ∀ j, ∃ δ > 0, HasDecay δ fun x : ℝ × ℝ => exp (ν * x.2 * I) * a j ⟨x.1, x.2⟩) {k : ℕ}
    (hk : ∀ p ∈ C, ∀ t, k ≠ 0 → p.2 ≠ T (t, 0))
    (hC : ∀ᶠ s : ℝ in atTop, ∀ y,
      (s, y) ∈ C ↔ ∃ j, ∃ t : ℝ, y = T (t, exp (ν * t * I) * a j ⟨s, t⟩)) :
    ∃ (c : Unit → Fin (k + n) → ℝ × ℝ → ℂ) (a' : Fin (k + n) → ℂ → ℂ),
      IsPolynomialEnd he u v (fun _ => T) (fun _ => k) C 1 c ∧ HasSheets T ν 1 S (c ()) a' ∧
        ∀ μ, HasRate μ S a n → HasRate μ S a' n := by
  have ha' {j : Fin n} {b : ℂ} (hb : S < b.re) : AnalyticAt ℂ (a j) b :=
    (ha.differentiableOn j).analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hb)
  have hinj {i j : Fin n} {x : ℝ × ℝ} (hx : S < x.1) (h : sheet ν (a i) x = sheet ν (a j) x) :
      i = j := by
    obtain ⟨c, hc, hle⟩ := ha.exists_le
    by_contra hij
    have h1 := hle i j hij ⟨x.1, x.2⟩ hx
    rw [mul_left_cancel₀ (exp_ne_zero _) h, sub_self, norm_zero] at h1
    exact h1.not_gt (mul_pos hc (norm_pos_iff.2 (h0 j _ hx)))
  have hper (j : Fin n) (s : ℝ) : Function.Periodic (fun t => sheet ν (a j) (s, t)) T.period :=
    fun t => by
    have h1 : (⟨s, t + T.period⟩ : ℂ) = ⟨s, t⟩ + T.period * I := by apply Complex.ext <;> simp
    change exp (ν * (t + T.period : ℝ) * I) * a j ⟨s, t + T.period⟩ = exp (ν * t * I) * a j ⟨s, t⟩
    rw [h1, hp, ← mul_assoc, ← exp_add]
    push_cast
    ring_nf
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((eventually_gt_atTop S).and (hC.and
    (eventually_all.2 fun j => eventually_comap.1
      (((hd j).choose_spec.2.tendsto (hd j).choose_spec.1).norm.eventually_lt_const
        (by simpa using T.radius_pos)))))
  have hr {s : ℝ} (hs : s₀ ≤ s) (j : Fin n) (t : ℝ) : ‖sheet ν (a j) (s, t)‖ < T.radius :=
    (hs₀ s hs).2.2 j (s, t) rfl
  have hmem {x : ℝ × ℝ × ℂ} (hx : s₀ ≤ x.1) (hx' : ‖x.2.2‖ < T.radius) :
      (x.1, T x.2) ∈ C ↔ ∃ j, x.2.2 = sheet ν (a j) (x.1, x.2.1) := by
    refine ((hs₀ x.1 hx).2.1 _).trans (exists_congr fun j => ⟨fun ⟨t, ht⟩ => ?_, fun h => ?_⟩)
    · obtain ⟨h1, m, h2⟩ := (T.eq_iff _ _ hx' (hr hx j t)).1 ht
      refine h1.trans ?_
      change sheet ν (a j) (x.1, t) = _
      rw [show t = x.2.1 + m * T.period from h2]
      exact (hper j x.1).int_mul m x.2.1
    · exact ⟨x.2.1, congrArg T (Prod.ext rfl h)⟩
  have hsec : ∀ᶠ s : ℝ in atTop, ∀ y, (1 * s, y) ∈ C →
      ∃ τ, IsSectionAt he u v (fun _ : Unit => T) (fun _ => k) C τ (1 * s, y) := by
    filter_upwards [eventually_gt_atTop s₀] with s hs y hy
    rw [one_mul] at hy ⊢
    obtain ⟨j, t, rfl⟩ := ((hs₀ s hs.le).2.1 y).1 hy
    refine exists_isSectionAt_of_graph (T := fun _ : Unit => T) (i := ()) (ζ := sheet ν (a j))
      (q := (s, t)) hT (hper j) ?_ (hr hs.le j t) ?_ fun _ t' hk' => hk _ hy t' hk'
    · filter_upwards [continuousAt_fst.eventually_const_lt
        (show S < ((s, t) : ℝ × ℝ).1 from (hs₀ s hs.le).1)] with x hx
      rw [(hν _).1, (hν _).2]
      exact contDiffAt_sheet (ha' hx)
    · have h1 : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, t, sheet ν (a j) (s, t)), ∀ j' ≠ j,
          x.2.2 ≠ sheet ν (a j') (x.1, x.2.1) := by
        refine eventually_all.2 fun j' => ?_
        by_cases hj : j' = j
        · exact .of_forall fun x hj' => absurd hj hj'
        have h2 : ContinuousAt (fun x : ℝ × ℝ × ℂ => sheet ν (a j') (x.1, x.2.1))
            (s, t, sheet ν (a j) (s, t)) :=
          ContinuousAt.comp (g := sheet ν (a j')) (f := fun x : ℝ × ℝ × ℂ => (x.1, x.2.1))
            (contDiffAt_sheet (ha' (hs₀ s hs.le).1)).1.continuousAt (by fun_prop)
        exact (((continuous_snd.comp continuous_snd).continuousAt.ne_iff_eventually_ne h2).1
          fun h => hj (hinj (hs₀ s hs.le).1 h.symm)).mono fun x hx _ => hx
      filter_upwards [h1, continuousAt_fst.eventually_const_lt
        (show s₀ < (s, t, sheet ν (a j) (s, t)).1 from hs),
        (continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt_const
          (hr hs.le j t)] with x h1 h2 h3
      refine (hmem h2.le h3).trans ⟨fun ⟨j', h⟩ => ?_, fun h => ⟨j, h⟩⟩
      by_cases hj : j' = j
      · rwa [← hj]
      · exact absurd h (h1 j' hj)
  have hne : ∀ᶠ s : ℝ in atTop, ∀ (j j' : Fin n) (t : ℝ) (m : ℤ), () = () →
      sheet ν (a j) (s, t) = sheet ν (a j') (s, t + m * T.period) → j = j' ∧ ((1 : ℕ) : ℤ) ∣ m := by
    filter_upwards [eventually_ge_atTop s₀] with s hs j j' t m _ h
    exact ⟨hinj (hs₀ s hs).1 (h.trans ((hper j' s).int_mul m t)), by simp⟩
  obtain ⟨c, hc, hcz⟩ := exists_isPolynomialEnd (he := he) (u := u) (v := v) (C := C)
    (T := fun _ : Unit => T) (k := fun _ => k) (i := fun _ : Fin n => ()) (q := fun _ => 1)
    (ζ := fun j => sheet ν (a j)) (ε := 1) (one_pow 2) Subsingleton.pairwise (fun _ => hT) hsec
    (fun p hp _ => hk p hp) (fun _ => one_pos) hd (fun j s t => by simpa using hper j s t) hne
    (hC.mono fun s hs y => by rw [one_mul]; exact hs y)
  have key : ∀ m : Unit → ℕ, (m = fun i' : Unit => k + ∑ j : Fin n with () = i', 1) →
      ∃ c : (i : Unit) → Fin (m i) → ℝ × ℝ → ℂ,
        IsPolynomialEnd he u v (fun _ => T) (fun _ => k) C 1 c ∧ ∀ x z,
          z ^ m () + ∑ l, c () l x * z ^ (l : ℕ) = z ^ k * ∏ j, (z - sheet ν (a j) x) := by
    rintro _ rfl
    exact ⟨c, hc, fun x z => by simpa using hcz () x z⟩
  obtain ⟨c', hc', hcz'⟩ := key (fun _ => k + n) (by simp)
  obtain ⟨a', ha', hpoly, hrate⟩ := ha.exists_core (k := k) rfl
  refine ⟨c', a', hc', ⟨by simpa using ha', fun s t z hs => ?_⟩, hrate⟩
  have h1 : ((1 : ℝ) * t : ℝ) = t := one_mul t
  have h2 : exp (ν * t * I) * exp (-(ν * t * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h3 : exp (-((k + n : ℕ) * ν * t * I)) = exp (-(ν * t * I)) ^ (k + n) := by
    rw [← exp_nat_mul]
    ring_nf
  have h4 (j : Fin n) : exp (-(ν * t * I)) * z - a j ⟨s, t⟩ =
      exp (-(ν * t * I)) * (z - sheet ν (a j) (s, t)) := by
    change _ = exp (-(ν * t * I)) * (z - exp (ν * t * I) * a j ⟨s, t⟩)
    linear_combination a j ⟨s, t⟩ * h2
  rw [hcz', hpoly, h1, h3]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_C, h4, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

end SeibergWitten.VortexEnd
