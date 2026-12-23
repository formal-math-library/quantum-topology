/-
The linear equation that removes the time component of a connection.
-/
import Canon.Lemmas.Analysis.DecayInequality
import Canon.Lemmas.Analysis.HalfLineEquation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge.JetBound

/-!
# The equation of the temporal gauge

For a smooth family `c` with imaginary values the equation `∂u/∂t = c u`, `u 0 = 1` has a smooth
family of unit solutions on the whole line.  If `c` decays exponentially with all derivatives,
then every solution of `∂v/∂t = c v + f` with decaying `f` is bounded with all derivatives.

* `FarTopology.InstantonClosed.exists_unitSolution`: the solution.
* `FarTopology.InstantonClosed.isFamilyBounded_of_linearEquation`: the bounds.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- Along an equation with imaginary coefficient `star u * v` moves by the inhomogeneous term. -/
theorem hasDerivAt_star_mul {c f : ℍ[ℝ]} {u v : ℝ → ℍ[ℝ]} {t : ℝ} (hc : c.re = 0)
    (hu : HasDerivAt u (c * u t) t) (hv : HasDerivAt v (c * v t + f) t) :
    HasDerivAt (fun s => star (u s) * v s) (star (u t) * f) t := by
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have h : HasDerivAt (fun s => star (u s)) (star (c * u t)) t := by
    simpa [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt t hu
  refine (h.mul hv).congr_deriv ?_
  rw [StarMul.star_mul, Quaternion.star_eq_neg.2 hc]
  noncomm_ring

/-- Two solutions of one equation with imaginary coefficient keep `star u * v`. -/
theorem star_mul_eq_zero_time {c : ℝ → ℍ[ℝ]} {u v : ℝ → ℍ[ℝ]} (hc : ∀ t, (c t).re = 0)
    (hu : ∀ t, HasDerivAt u (c t * u t) t) (hv : ∀ t, HasDerivAt v (c t * v t) t) (t : ℝ) :
    star (u t) * v t = star (u 0) * v 0 := by
  have h : ∀ s, HasDerivAt (fun r => star (u r) * v r) 0 s := fun s => by
    simpa using hasDerivAt_star_mul (f := 0) (hc s) (hu s) (by simpa using hv s)
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

/-- A solution that starts at one has norm one. -/
theorem norm_eq_one_of_solution {c : ℝ → ℍ[ℝ]} {u : ℝ → ℍ[ℝ]} (hc : ∀ t, (c t).re = 0)
    (h0 : u 0 = 1) (hu : ∀ t, HasDerivAt u (c t * u t) t) (t : ℝ) : ‖u t‖ = 1 := by
  have h := congrArg (fun q : ℍ[ℝ] => ‖q‖) (star_mul_eq_zero_time hc hu hu t)
  simp only [norm_mul, norm_star, h0, norm_one, mul_one] at h
  rcases mul_self_eq_one_iff.1 h with h | h
  · exact h
  · linarith [norm_nonneg (u t)]

/-- **The equation of the temporal gauge** has a smooth family of unit solutions. -/
theorem exists_unitSolution {c : ℝ → M → ℍ[ℝ]} (hc : IsSmoothFamily c)
    (hcre : ∀ t x, (c t x).re = 0) :
    ∃ u : ℝ → M → ℍ[ℝ], IsSmoothFamily u ∧ (∀ x, u 0 x = 1) ∧ (∀ t x, ‖u t x‖ = 1) ∧
      ∀ t x, HasDerivAt (fun s => u s x) (c t x * u t x) t := by
  choose u h0 hu using fun x => LinearEquationLine.exists_solution (contDiff_time hc x).continuous
  refine ⟨fun t x => u x t, ?_, h0,
    fun t x => norm_eq_one_of_solution (hcre · x) (h0 x) (hu x) t, fun t x => hu x t⟩
  rintro ⟨t₀, x₀⟩
  set n := |t₀| + 1 with hn
  -- the solution from the time `-n`, where the theorem for the half line applies
  choose v hv0 hv using fun x => LinearEquationLine.exists_solution
    ((contDiff_time hc x).continuous.comp (continuous_id.sub continuous_const) :
      Continuous fun s => c (s - n) x)
  have hvs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => v p.2 p.1)
      (Ici 0 ×ˢ univ) :=
    HalfLineEquation.contMDiffOn_solution isOpen_univ (β := fun t x => c (t - n) x)
      (u := fun t x => v x t)
      (hc.comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd)).contMDiffOn
      (fun x _ => hv0 x) fun t _ x _ => (hv x t).hasDerivWithinAt
  have hkey : ∀ t x, u x t = v x (t + n) * star (v x n) := by
    intro t x
    have hw : ∀ s, HasDerivAt (fun r => v x (r + n) * star (v x n))
        (c s x * (v x (s + n) * star (v x n))) s := fun s => by
      rw [← mul_assoc]
      simpa using ((hv x (s + n)).comp_add_const s n).mul_const (star (v x n))
    have h := star_mul_eq_zero_time (hcre · x) (hu x) hw t
    have hvn := norm_eq_one_of_solution (fun s => hcre (s - n) x) (hv0 x) (hv x) n
    have hun := norm_eq_one_of_solution (hcre · x) (h0 x) (hu x) t
    rw [h0, zero_add, star_one, one_mul, Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, hvn, one_mul, Quaternion.coe_one] at h
    have h2 : u x t * star (u x t) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hun, one_mul,
        Quaternion.coe_one]
    calc u x t = u x t * (star (u x t) * (v x (t + n) * star (v x n))) := by rw [h, mul_one]
      _ = _ := by rw [← mul_assoc, h2, one_mul]
  have hn0 : 0 ≤ n := by positivity
  have hn' : 0 < t₀ + n := by linarith [neg_abs_le t₀]
  have hsh : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × M => v p.2 (p.1 + n)) (Ioi (-n) ×ˢ univ) :=
    hvs.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd).contMDiffOn
      fun p hp => ⟨le_of_lt (by linarith [show -n < p.1 from hp.1] : (0 : ℝ) < p.1 + n), trivial⟩
  have hvn : IsSmoothFamily fun (_ : ℝ) x => v x n :=
    contMDiffOn_univ.1 (hvs.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
      fun p _ => ⟨hn0, trivial⟩)
  have hprod : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × M => v p.2 (p.1 + n) * star (v p.2 n)) (Ioi (-n) ×ˢ univ) :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ]) (n := ∞)).contMDiff.comp_contMDiffOn
      (hsh.prodMk_space (isSmoothFamily_star hvn).contMDiffOn)
  exact (hprod.congr fun p _ => hkey p.1 p.2).contMDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨by simp only [mem_Ioi]; linarith, trivial⟩)

/-- A curve with exponentially small velocity at both ends stays near its value at zero. -/
theorem norm_sub_zero_time_le {z z' : ℝ → ℍ[ℝ]} {C δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ t, HasDerivAt z (z' t) t) (hb : ∀ t, ‖z' t‖ ≤ C * Real.exp (-δ * |t|)) (t : ℝ) :
    ‖z t - z 0‖ ≤ 2 * (C / δ) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0)) (Real.exp_pos _)
  have key : ∀ (w w' : ℝ → ℍ[ℝ]), (∀ s, HasDerivAt w (w' s) s) →
      (∀ s, 0 ≤ s → ‖w' s‖ ≤ C * Real.exp (-δ * s)) → ∀ s, 0 ≤ s → ‖w s - w 0‖ ≤ 2 * (C / δ) := by
    intro w w' hw hwb s hs
    obtain ⟨L, -, hL⟩ := DecayInequality.exists_limit_of_deriv_exp_bound (c := w) (T := 0) hδ
      (fun r _ => (hw r).hasDerivWithinAt)
      (fun r _ => (hw r).continuousAt.continuousWithinAt) hwb
    refine (norm_sub_le_norm_sub_add_norm_sub _ L _).trans ?_
    have h0 := hL 0 le_rfl
    rw [mul_zero, Real.exp_zero, mul_one, norm_sub_rev] at h0
    have h1 : Real.exp (-δ * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith [(hL s hs).trans (mul_le_of_le_one_right (div_nonneg hC hδ.le) h1)]
  rcases le_total 0 t with ht | ht
  · exact key z z' hz (fun s hs => (hb s).trans_eq (by rw [abs_of_nonneg hs])) t ht
  · have h := key (fun s => z (-s)) (fun s => -z' (-s))
      (fun s => by simpa [Function.comp_def] using (hz (-s)).scomp s (hasDerivAt_id s).neg)
      (fun s hs => by
        rw [norm_neg]
        exact (hb (-s)).trans_eq (by rw [abs_neg, abs_of_nonneg hs]))
      (-t) (neg_nonneg.2 ht)
    simpa using h

/-- **Solutions are bounded with all derivatives**: for a coefficient that decays exponentially
with all derivatives, a solution of `∂v/∂t = c v + f` is bounded to the order to which `f`
decays. -/
theorem isFamilyBounded_of_linearEquation [CompactSpace M] {c : ℝ → M → ℍ[ℝ]} {δ : ℝ} (hδ : 0 < δ)
    (hc : IsSmoothFamily c) (hcre : ∀ t x, (c t x).re = 0)
    (hcb : ∀ n, IsFamilyBounded e univ (fun t => Real.exp (-δ * |t|)) n c) (n : ℕ)
    {v f : ℝ → M → ℍ[ℝ]} (hv : IsSmoothFamily v) (hf : IsSmoothFamily f)
    (hvd : ∀ t x, HasDerivAt (fun s => v s x) (c t x * v t x + f t x) t)
    (hfb : IsFamilyBounded e univ (fun t => Real.exp (-δ * |t|)) n f) :
    IsFamilyBounded e univ (fun _ => 1) n v := by
  induction n generalizing v f with
  | zero =>
    obtain ⟨u, -, hu0, hu1, hu⟩ := exists_unitSolution hc hcre
    obtain ⟨C, hC, hfb⟩ := hfb
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (contMDiff_slice hv 0).continuous.continuousOn
    refine ⟨|B| + 2 * (C / δ), by positivity, fun t _ x => ?_⟩
    have hz := norm_sub_zero_time_le (z := fun s => star (u s x) * v s x) hδ
      (fun s => hasDerivAt_star_mul (hcre s x) (hu s x) (hvd s x))
      (fun s => by
        rw [norm_mul, norm_star, hu1, one_mul]
        exact hfb s trivial x) t
    simp only [hu0, star_one, one_mul] at hz
    have h2 : ‖star (u t x) * v t x‖ = ‖v t x‖ := by rw [norm_mul, norm_star, hu1, one_mul]
    rw [mul_one, ← h2]
    linarith [norm_le_insert' (star (u t x) * v t x) (v 0 x), hB x trivial, le_abs_self B]
  | succ n ih =>
    have hvn : IsFamilyBounded e univ (fun _ => 1) n v := ih hv hf hvd hfb.1
    have hexp : ∀ t : ℝ, 0 ≤ Real.exp (-δ * |t|) := fun t => (Real.exp_pos _).le
    refine ⟨hvn, ?_, fun a => ?_⟩
    · rw [show familyTimeDeriv v = fun t x => c t x * v t x + f t x from
        funext fun t => funext fun x => (hvd t x).deriv]
      refine IsFamilyBounded.add (isSmoothFamily_mul hc hv) hf ?_ ?_
      · exact ((hcb n).mul hexp hc hv hvn).mono subset_rfl fun t _ => by
          rw [mul_one]; exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
      · exact hfb.1.mono subset_rfl fun t _ =>
          Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
    · have hca := isSmoothFamily_familyFrameDeriv (e := e) hc a
      have hfa := isSmoothFamily_familyFrameDeriv (e := e) hf a
      have hg : IsSmoothFamily fun t x =>
          familyFrameDeriv e a c t x * v t x + familyFrameDeriv e a f t x :=
        (isSmoothFamily_mul hca hv).add hfa
      refine ih (isSmoothFamily_familyFrameDeriv hv a) hg (fun t x => ?_)
        (IsFamilyBounded.add (isSmoothFamily_mul hca hv) hfa ?_ (hfb.2.2 a))
      · refine (hasDerivAt_deriv_family (e := e) hv a t x).congr_deriv ?_
        rw [show (fun y => deriv (fun s => v s y) t) = fun y => c t y * v t y + f t y from
          funext fun y => (hvd t y).deriv]
        show e.deriv a (fun y => c t y * v t y + f t y) x = _
        rw [e.deriv_fun_add a (((contMDiff_slice (isSmoothFamily_mul hc hv) t) x).mdifferentiableAt
            (by simp)) ((contMDiff_slice hf t x).mdifferentiableAt (by simp)),
          e.deriv_fun_mul a ((contMDiff_slice hc t x).mdifferentiableAt (by simp))
            ((contMDiff_slice hv t x).mdifferentiableAt (by simp))]
        simp only [familyFrameDeriv]
        abel
      · exact (((hcb (n + 1)).2.2 a).mul hexp hca hv hvn).mono subset_rfl fun t _ => by rw [mul_one]

end FarTopology.InstantonClosed

end
