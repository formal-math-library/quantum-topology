/-
Periodic maps of the plane near a fixed point.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.TubeSign
import Canon.Lemmas.Topology.CircleWindingComp

/-!
# Periodic maps of the plane near a fixed point

The direction of `T w - z` from that of `w - z` has no winding about a fixed point `z` of a
periodic map `T` which is a rotation in a chart at `z`. So it is `exp` of a real function, whose
sum along an orbit is constant. Near `z` the sum is the angle of the rotation and at a second
fixed point it is a multiple of the period, so there is no second fixed point. In the same way
a map of winding one about a fixed point is no reflection there in any chart.

## Main results

* `Complex.eq_of_isFixedPt_of_rotation`: the fixed point is unique.
* `Complex.not_eventually_reflection`: winding one excludes reflections.
* `Circle.winding_dir_pow_mul_exp`: the winding of a power of the direction times an exponential.
-/

open Set Metric Function Filter Topology
open scoped ComplexConjugate

namespace Circle

/-- A power of the direction from the centre, times an exponential, winds by the exponent. -/
theorem winding_dir_pow_mul_exp {c : ℂ} {R : ℝ} (hR : 0 < R) {l : ℂ → ℝ}
    (hl : ContinuousOn l (sphere c R)) (d : ℤ) :
    winding (fun y => Circle.exp (l y) * Jordan.dir (y - c) ^ d) c R = d := by
  have hdir : ContinuousOn (fun y => Jordan.dir (y - c)) (sphere c R) :=
    (continuousOn_dir_sub c).mono fun y hy => ne_of_mem_sphere hy hR.ne'
  rw [winding_mul_zpow hR.le (g := fun y => Circle.exp (l y))
    (Circle.exp.continuous.comp_continuousOn hl) hdir,
    winding_dir_sub_of_mem_ball (mem_ball_self hR),
    winding_eq_degree hR.le (g := fun y => Circle.exp (l y))
      (Circle.exp.continuous.comp_continuousOn hl),
    degree_eq_of_lift (F := fun t => l (c + R * Circle.exp t)) (d := 0) (t := 0)
      (hl.comp_continuous (by fun_prop) fun t => add_mul_mem_sphere hR.le _) (fun t => rfl)
      (by simp)]
  simp

end Circle

namespace Complex

open Circle (winding)

variable {χ : ℂ → ℂ} {z : ℂ}

/-- The direction of an open embedding from its value at the centre winds once, either way, on
every circle. -/
theorem winding_dir_embedding (hχ : IsOpenEmbedding χ) (h0 : χ 0 = z) {ρ : ℝ} (hρ : 0 < ρ) :
    winding (fun x => Jordan.dir (χ x - z)) 0 ρ = 1 ∨
      winding (fun x => Jordan.dir (χ x - z)) 0 ρ = -1 := by
  have hc := hχ.continuous.continuousOn (s := closedBall (0 : ℂ) ρ)
  subst h0
  rcases isOrientationPreservingAt_or_conj isOpen_univ hχ.continuous.continuousOn
    hχ.injective.injOn (mem_univ (0 : ℂ)) with h | h
  · exact Or.inl (NormalSurfaces.SeifertClass.winding_dir_sub_eq hρ hc hχ.injective.injOn
      (Or.inl ⟨rfl, h⟩))
  · exact Or.inr (NormalSurfaces.SeifertClass.winding_dir_sub_eq hρ hc hχ.injective.injOn
      (Or.inr ⟨rfl, h⟩))

/-- A map continuous off the centre, read along a small circle of a chart at the centre, has the
winding of the map times that of the chart. -/
theorem degree_comp_chart {W : ℂ → Circle} (hW : ContinuousOn W {z}ᶜ)
    (hχ : IsOpenEmbedding χ)
    (h0 : χ 0 = z) {r : ℝ} (hr : 0 < r) :
    ∃ R > 0, winding (fun x => W (χ x)) 0 r =
      winding W z R * winding (fun x => Jordan.dir (χ x - z)) 0 r := by
  have hne : ∀ x ∈ sphere (0 : ℂ) r, χ x ≠ z := fun x hx e =>
    ne_of_mem_sphere hx hr.ne' (hχ.injective (e.trans h0.symm))
  obtain ⟨R, hR⟩ := ((isCompact_sphere (0 : ℂ) r).image hχ.continuous).isBounded
    |>.subset_closedBall z
  refine ⟨max R 1, by positivity, ?_⟩
  have hdir : ContinuousOn (fun x => Jordan.dir (χ x - z)) (sphere (0 : ℂ) r) :=
    Jordan.continuousOn_dir.comp (hχ.continuous.continuousOn.sub continuousOn_const)
      fun x hx => sub_ne_zero.2 (hne x hx)
  rw [Circle.winding_eq_degree hr.le (g := fun x => W (χ x))
      (hW.comp hχ.continuous.continuousOn hne),
    Circle.winding_eq_degree hr.le hdir]
  refine Circle.degree_comp_direction_eq (γ := fun u : Circle => χ (0 + r * u))
    (lt_max_of_lt_right one_pos)
    (hW.mono fun y hy => hy.2) (hχ.continuous.comp (by fun_prop))
    (fun u => ⟨closedBall_subset_closedBall (le_max_left R 1)
      (hR (mem_image_of_mem χ (Circle.add_mul_mem_sphere hr.le u))),
      hne _ (Circle.add_mul_mem_sphere hr.le u)⟩) fun u => ?_
  exact (Jordan.norm_mul_dir (sub_ne_zero.2 (hne _ (Circle.add_mul_mem_sphere hr.le u)))).symm

/-- All circles about the only singular point have one winding. -/
theorem winding_eq_of_punctured {W : ℂ → Circle} (hW : ContinuousOn W {z}ᶜ) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) : winding W z r = winding W z R := by
  have key : ∀ s, min r R ≤ s → winding W z (min r R) = winding W z s := fun s hs =>
    Circle.winding_eq_of_continuousOn_annulus (lt_min hr hR).le hs (hW.mono fun y hy (e : y = z) =>
      hy.2 (e ▸ mem_ball_self (lt_min hr hR)))
  exact (key r (min_le_left _ _)).symm.trans (key R (min_le_right _ _))

/-- **No second fixed point.** A periodic map of the plane that is a non-trivial rotation in a
chart at a fixed point has no other fixed point. -/
theorem eq_of_isFixedPt_of_rotation {T : ℂ → ℂ} (hT : Continuous T) {n : ℕ} {k : ℤ}
    (hn : 0 < n) (hk : ¬ (n : ℤ) ∣ k) (hper : ∀ w, T^[n] w = w) (hχ : IsOpenEmbedding χ)
    (h0 : χ 0 = z)
    (hrot : ∀ x, T (χ x) = χ (Circle.exp (2 * Real.pi * k / n) * x))
    {z' : ℂ} (hz' : T z' = z') : z' = z := by
  by_contra hne'
  set θ : ℝ := 2 * Real.pi * k / n with hθ
  have hTz : T z = z := by simpa [h0] using hrot 0
  have hinj : Injective T := fun v w h => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← hper v, ← hper w, iterate_succ_apply, iterate_succ_apply, h]
  have hTne : ∀ {w}, w ≠ z → T w ≠ z := fun hw e => hw (hinj (e.trans hTz.symm))
  have hine : ∀ {w} (j : ℕ), w ≠ z → T^[j] w ≠ z := fun j hw e =>
    hw (hinj.iterate j (e.trans (iterate_fixed hTz j).symm))
  -- the change of the direction has no winding
  let F : ℂ → Circle := fun w => Jordan.dir (T w - z) * Jordan.dir (w - z) ^ (-1 : ℤ)
  have hF : ContinuousOn F {z}ᶜ :=
    (Jordan.continuousOn_dir.comp (hT.continuousOn.sub continuousOn_const)
      fun w hw => sub_ne_zero.2 (hTne hw)).mul
      ((continuous_zpow (-1)).comp_continuousOn (Circle.continuousOn_dir_sub z))
  have hrad : ∀ u : Circle, χ ((u : ℂ)) ≠ z := fun u e =>
    Circle.coe_ne_zero u (hχ.injective (e.trans h0.symm))
  let f : C(Circle, Circle) := ⟨fun u => Jordan.dir (χ (u : ℂ) - z),
    Jordan.continuousOn_dir.comp_continuous ((hχ.continuous.comp continuous_subtype_val).sub
      continuous_const) fun u => sub_ne_zero.2 (hrad u)⟩
  obtain ⟨a, ha⟩ := Circle.exists_lift f
  set D := Circle.degree f
  have hD : D = 1 ∨ D = -1 := by
    have h := winding_dir_embedding hχ h0 one_pos
    have hc : ContinuousOn (fun x => Jordan.dir (χ x - z)) (sphere (0 : ℂ) 1) :=
      Jordan.continuousOn_dir.comp (hχ.continuous.continuousOn.sub continuousOn_const)
        fun x hx => sub_ne_zero.2 fun e =>
          ne_of_mem_sphere hx one_ne_zero (hχ.injective (e.trans h0.symm))
    rwa [Circle.winding_eq_degree zero_le_one hc,
      show (⟨_, Circle.continuous_loop zero_le_one hc⟩ : C(Circle, Circle)) = f from
        ContinuousMap.ext fun u => by simp [f]] at h
  have hw0 : ∀ r > 0, winding F z r = 0 := fun r hr => by
    obtain ⟨R, hR, e⟩ := degree_comp_chart hF hχ h0 one_pos
    have hrd : winding (fun x => F (χ x)) 0 1 = 0 := by
      rw [Circle.winding_eq_degree zero_le_one (g := fun x => F (χ x))
        (hF.comp hχ.continuous.continuousOn fun x hx e =>
          ne_of_mem_sphere hx one_ne_zero (hχ.injective (e.trans h0.symm)))]
      refine Circle.degree_eq_of_lift (F := fun t => a (θ + t) - a t) (d := 0) (t := 0)
        (by fun_prop) (fun t => ?_) ?_
      · simp [F, f, Circle.exp_sub, ha, hrot, Circle.exp_add, div_eq_mul_inv]
      · have h1 := Circle.lift_add_two_pi a.continuous ha θ
        have h2 := Circle.lift_add_two_pi a.continuous ha 0
        simp only [zero_add] at h2 ⊢
        rw [h1, h2]
        push_cast
        ring_nf
    rw [hrd] at e
    rcases winding_dir_embedding hχ h0 one_pos with h | h <;> rw [h] at e <;>
      rw [winding_eq_of_punctured hF hr hR] <;> linarith
  -- a path to the second fixed point and a disc it avoids
  obtain ⟨γ, hγ⟩ : ∃ γ : Path (χ 1) z', ∀ s, γ s ≠ z := by
    have hpc : IsPathConnected ({z}ᶜ : Set ℂ) :=
      isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) z
    obtain ⟨γ, hγ⟩ := hpc.joinedIn (χ 1)
      (fun e => one_ne_zero (hχ.injective (e.trans h0.symm)))
      z' hne'
    exact ⟨γ, hγ⟩
  obtain ⟨r, hr, hout⟩ : ∃ r > 0, ∀ w ∈ (⋃ j ∈ Finset.range n, T^[j] '' range γ) ∪
      range (fun u : Circle => χ u), r ≤ dist w z := by
    have hK : IsCompact ((⋃ j ∈ Finset.range n, T^[j] '' range γ) ∪
        range fun u : Circle => χ u) :=
      ((Finset.range n).isCompact_biUnion fun j _ =>
        (isCompact_range γ.continuous).image (hT.iterate j)).union
        (isCompact_range (f := fun u : Circle => χ u)
          (hχ.continuous.comp (by fun_prop : Continuous fun u : Circle => (u : ℂ))))
    have hz : z ∉ (⋃ j ∈ Finset.range n, T^[j] '' range γ) ∪
        range fun u : Circle => χ u := by
      rintro (h | ⟨u, hu⟩)
      · obtain ⟨j, -, _, ⟨s, rfl⟩, hs⟩ := mem_iUnion₂.1 h
        exact hine j (hγ s) hs
      · exact hrad u hu
    obtain ⟨r, hr, hsub⟩ := nhds_basis_ball.mem_iff.1 (hK.isClosed.isOpen_compl.mem_nhds hz)
    exact ⟨r, hr, fun w hw => not_lt.1 fun hlt => hsub (mem_ball.2 hlt) hw⟩
  -- the angle off the disc
  obtain ⟨G, hG, hGF⟩ := Circle.exists_extension_disc hr
    (hF.mono fun y hy => ne_of_mem_sphere hy hr.ne') (hw0 r hr)
  have hGc : Continuous G := by
    refine continuousOn_univ.1 ?_
    rw [← union_compl_self (closedBall z r)]
    refine hG.union_of_isClosed ?_ isClosed_closedBall (t := (ball z r)ᶜ)
      isOpen_ball.isClosed_compl
      |>.mono ?_
    · have hsub : (ball z r)ᶜ ⊆ ({z}ᶜ : Set ℂ) :=
        compl_subset_compl.2 (singleton_subset_iff.2 (mem_ball_self hr))
      exact (hF.mono hsub).congr hGF
    · exact union_subset_union_right _ (compl_subset_compl.2 ball_subset_closedBall)
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨G, hGc⟩ : C(ℂ, Circle)) z (Circle.exp_surjective (G z)).choose
    (Circle.exp_surjective (G z)).choose_spec
  have hlF : ∀ w, r ≤ dist w z → Circle.exp (l w) = F w := fun w hw =>
    (congrFun hl w).trans (hGF fun hb => (mem_ball.1 hb).not_ge hw)
  -- the sum along the orbit is constant
  let σ : unitInterval → ℝ := fun s => ∑ j ∈ Finset.range n, l (T^[j] (γ s))
  have hσc : Continuous σ := continuous_finsetSum _ fun j _ =>
    l.continuous.comp ((hT.iterate j).comp γ.continuous)
  have hσ : ∀ s, Circle.exp (σ s) = Circle.exp 0 := fun s => by
    have key : ∀ m ≤ n, Circle.exp (∑ j ∈ Finset.range m, l (T^[j] (γ s))) =
        Jordan.dir (T^[m] (γ s) - z) * (Jordan.dir (γ s - z))⁻¹ := fun m => by
      induction m with
      | zero => intro; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, Circle.exp_add, ih (by omega),
          hlF _ (hout _ (Or.inl (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm,
            mem_image_of_mem _ (mem_range_self s)⟩))), iterate_succ_apply']
        simp only [F, zpow_neg, zpow_one]
        rw [mul_comm (Jordan.dir (T (T^[m] (γ s)) - z)), ← mul_assoc,
          mul_comm _ (Jordan.dir (T^[m] (γ s) - z))⁻¹,
          ← mul_assoc, inv_mul_cancel, one_mul, mul_comm]
    rw [key n le_rfl, hper, mul_inv_cancel, Circle.exp_zero]
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq hσc continuous_const hσ
  -- near `z` it is the angle, at `z'` a multiple of the period
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ t : ℝ,
      l (χ (Circle.exp t)) = a (θ + t) - a t + N * (2 * Real.pi) :=
    Circle.exists_int_of_exp_eq (F := fun t => l (χ (Circle.exp t)))
      (G := fun t => a (θ + t) - a t)
      (l.continuous.comp (hχ.continuous.comp (by fun_prop))) (by fun_prop) fun t => by
      rw [hlF _ (hout _ (Or.inr (mem_range_self (Circle.exp t))))]
      simp [F, f, Circle.exp_sub, ha, hrot, Circle.exp_add, div_eq_mul_inv]
  have horbit : ∀ j : ℕ, T^[j] (χ 1) = χ (Circle.exp (j * θ)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', ih, hrot, ← Circle.coe_mul, ← Circle.exp_add]
      push_cast
      ring_nf
  have h₀ : σ 0 = a (n * θ) - a 0 + n * (N * (2 * Real.pi)) := by
    have hstep : ∀ m : ℕ, ∑ j ∈ Finset.range m, l (T^[j] (χ 1)) =
        a (m * θ) - a 0 + m * (N * (2 * Real.pi)) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, horbit, hN,
          show θ + (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ by
          push_cast; ring]
        push_cast
        ring
    simp only [σ, γ.source]
    exact hstep n
  obtain ⟨M, hM⟩ : ∃ M : ℤ, l z' = M * (2 * Real.pi) := by
    have h := hlF z' (by
      simpa using hout z' (Or.inl (mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hn,
        ⟨z', ⟨1, γ.target⟩, rfl⟩⟩)))
    rw [show F z' = 1 by simp [F, hz']] at h
    exact Circle.exp_eq_one.1 h
  have h₁ : σ 1 = n * (M * (2 * Real.pi)) := by
    simp only [σ, γ.target, iterate_fixed hz', Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hM]
  have hak : a ((n : ℝ) * θ) = a 0 + k * D * (2 * Real.pi) := by
    have := Circle.lift_add_int_mul a.continuous ha 0 k
    rw [zero_add] at this
    rw [← this, hθ]
    congr 1
    field_simp
  have heq : ((k * D + n * N : ℤ) : ℝ) = ((n * M : ℤ) : ℝ) := by
    have e0 := (hm 0).symm.trans (h₀.trans (by rw [hak]))
    have e1 := (hm 1).symm.trans h₁
    push_cast
    nlinarith [Real.two_pi_pos]
  have hdvd : (n : ℤ) ∣ k * D := ⟨M - N, by linarith [(Int.cast_inj.1 heq)]⟩
  rcases hD with e | e <;> rw [e] at hdvd
  · exact hk (by simpa using hdvd)
  · exact hk (by simpa using hdvd)

/-- **No reflection.** A map of winding one about a fixed point is in no chart at the point a
rotation of the conjugation. -/
theorem not_eventually_reflection {h : ℂ → ℂ} (hh : Continuous h) (hi : Injective h)
    (hz : h z = z) {R : ℝ} (hR : 0 < R)
    (hwind : winding (fun y => Jordan.dir (h y - z)) z R = 1) (hχ : IsOpenEmbedding χ)
    (h0 : χ 0 = z) (c : Circle) : ¬ ∀ᶠ x in 𝓝 0, h (χ x) = χ (c * conj x) := by
  intro hev
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.eventually_iff.1 hev
  let W : ℂ → Circle := fun y => Jordan.dir (h y - z)
  have hW : ContinuousOn W {z}ᶜ := Jordan.continuousOn_dir.comp
    (hh.continuousOn.sub continuousOn_const) fun y hy => sub_ne_zero.2 fun e =>
      hy (hi (e.trans hz.symm))
  obtain ⟨R', hR', e⟩ := degree_comp_chart hW hχ h0 hε
  rw [← winding_eq_of_punctured hW hR hR', hwind, one_mul] at e
  have hc : ContinuousOn (fun x => Jordan.dir (χ x - z)) (sphere (0 : ℂ) ε) :=
    Jordan.continuousOn_dir.comp (hχ.continuous.continuousOn.sub continuousOn_const)
      fun x hx => sub_ne_zero.2 fun e' =>
        ne_of_mem_sphere hx hε.ne' (hχ.injective (e'.trans h0.symm))
  have hflip : winding (fun x => W (χ x)) 0 ε =
      -winding (fun x => Jordan.dir (χ x - z)) 0 ε := by
    let g : C(Circle, Circle) := ⟨fun u => c * u⁻¹, by fun_prop⟩
    have hg : Circle.degree g = -1 := by
      obtain ⟨e₀, he₀⟩ := Circle.exp_surjective c
      refine Circle.degree_eq_of_lift (F := fun t => e₀ - t) (d := -1) (t := 0) (by fun_prop)
        (fun t => by simp [g, Circle.exp_sub, he₀, div_eq_mul_inv]) ?_
      simp
      ring
    rw [Circle.winding_eq_degree hε.le hc, Circle.winding_eq_degree hε.le (g := fun x => W (χ x))
      (hW.comp hχ.continuous.continuousOn fun x hx e' =>
        ne_of_mem_sphere hx hε.ne' (hχ.injective (e'.trans h0.symm))),
      ← mul_neg_one, ← hg, ← Circle.degree_comp]
    congr 1
    ext1 u
    show Jordan.dir (h (χ (0 + ε * u)) - z) = Jordan.dir (χ (0 + ε * (c * u⁻¹ : Circle)) - z)
    rw [hsub (sphere_subset_closedBall (Circle.add_mul_mem_sphere hε.le u))]
    simp [← Circle.coe_inv_eq_conj]
    ring_nf
  rw [hflip] at e
  rcases winding_dir_embedding hχ h0 hε with h' | h' <;> rw [h'] at e <;> norm_num at e

end Complex
