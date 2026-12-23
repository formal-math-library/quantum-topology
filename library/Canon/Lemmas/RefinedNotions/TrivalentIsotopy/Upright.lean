/-
Framed graphs in the cube can be moved so that their coupons are upright.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.GraphIsotopy
import Canon.Lemmas.RibbonGraph.Surface.SquareMotion

/-!
# Upright coupons

The coupons of a framed graph in the cube may lie in any position in space. Each of them is shrunk
into a small ball about its centre and then turned there until it is upward. A motion of space
carries the rest of the graph along. So every framed graph in the cube is moved to one that belongs
to a ribbon diagram.

## Main results

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `exists_uprightSquares`: disjoint squares are moved to upright squares.
* `exists_uprightMotion`: the motion of space for a framed graph.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Function
open scoped ContDiff Topology Quaternion

universe v u

noncomputable section

namespace RefinedNotions.TrivalentIsotopy

/-- The image of a smooth map under smoothly moving rotations is smooth. -/
theorem contDiff_quatTurn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {h : P → ℍ[ℝ]}
    {f : P → ℝ × ℝ × ℝ} (hh : ContDiff ℝ ∞ h) (h0 : ∀ p, h p ≠ 0) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p => quatTurn (h p) (f p) :=
  contDiff_iff_contDiffAt.2 fun p => ContDiffAt.comp
    (g := fun z : ℍ[ℝ] × ℝ × ℝ × ℝ => quatTurn z.1 z.2) (f := fun p => (h p, f p)) p
    (contDiffAt_quatTurn (h0 p)) (hh.prodMk hf).contDiffAt

/-- A rotation at most doubles the largest coordinate. -/
theorem norm_quatTurn_le {g : ℍ[ℝ]} (hg : g ≠ 0) (w : ℝ × ℝ × ℝ) : ‖quatTurn g w‖ ≤ 2 * ‖w‖ := by
  have h := pairing_quatTurn_self hg w
  have h1 := norm_fst_le w
  have h2 := (norm_fst_le w.2).trans (norm_snd_le w)
  have h3 := (norm_snd_le w.2).trans (norm_snd_le w)
  simp only [pairing, Real.norm_eq_abs] at h h1 h2 h3
  have h4 : w.1 * w.1 ≤ ‖w‖ * ‖w‖ := by nlinarith [abs_mul_abs_self w.1, abs_nonneg w.1]
  have h5 : w.2.1 * w.2.1 ≤ ‖w‖ * ‖w‖ := by nlinarith [abs_mul_abs_self w.2.1, abs_nonneg w.2.1]
  have h6 : w.2.2 * w.2.2 ≤ ‖w‖ * ‖w‖ := by nlinarith [abs_mul_abs_self w.2.2, abs_nonneg w.2.2]
  have key {a b c : ℝ} (habc : a * a + b * b + c * c ≤ 3 * (‖w‖ * ‖w‖)) : |a| ≤ 2 * ‖w‖ :=
    abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg b, mul_self_nonneg c, norm_nonneg w])
      (by positivity)
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_)
  · exact key (b := (quatTurn g w).2.1) (c := (quatTurn g w).2.2) (by linarith)
  · exact key (b := (quatTurn g w).1) (c := (quatTurn g w).2.2) (by linarith)
  · exact key (b := (quatTurn g w).1) (c := (quatTurn g w).2.1) (by linarith)

/-- The centre of the unit square. -/
def squareCentre : ℝ × ℝ :=
  ((1 : ℝ) / 2, (1 : ℝ) / 2)

/-- A square is contracted into itself by the fraction `m`, up to the time `1 / 2`, and then turned
about its centre by the quaternion `g`. -/
def turnedSquare (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (g : ℍ[ℝ]) (m : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  κ squareCentre + quatTurn (tiltQuat g (2 * z.1 - 1))
    (κ (squareContract (m * Real.smoothTransition (2 * z.1)) z.2) - κ squareCentre)

variable {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {g : ℍ[ℝ]} {m : ℝ}

/-- The square moves smoothly. -/
theorem contDiff_turnedSquare (hκ : ContDiff ℝ ∞ κ)
    (hg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • (1 : ℍ[ℝ]) + r • g ≠ 0) :
    ContDiff ℝ ∞ (turnedSquare κ g m) := by
  have h0 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => m * Real.smoothTransition (2 * z.1) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst))
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
      squareContract (m * Real.smoothTransition (2 * z.1)) z.2 := by
    unfold squareContract
    exact contDiff_const.add ((contDiff_const.sub h0).smul (contDiff_snd.sub contDiff_const))
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => tiltQuat g (2 * z.1 - 1) :=
    (contDiff_tiltQuat g).comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
      κ (squareContract (m * Real.smoothTransition (2 * z.1)) z.2) - κ squareCentre :=
    (hκ.comp h1).sub contDiff_const
  unfold turnedSquare
  exact contDiff_const.add (contDiff_quatTurn h2 (fun _ => tiltQuat_ne_zero hg _) h3)

/-- The differential of the square at a time. -/
theorem fderiv_turnedSquare (hκ : ContDiff ℝ ∞ κ) (t : ℝ) (q w : ℝ × ℝ) :
    fderiv ℝ (fun q => turnedSquare κ g m (t, q)) q w =
      (1 - m * Real.smoothTransition (2 * t)) • quatTurn (tiltQuat g (2 * t - 1))
        (fderiv ℝ κ (squareContract (m * Real.smoothTransition (2 * t)) q) w) := by
  rw [show (fun q => turnedSquare κ g m (t, q)) = fun q => κ squareCentre +
    quatTurnCLM (tiltQuat g (2 * t - 1)) (κ (squareContract (m * Real.smoothTransition (2 * t)) q) -
      κ squareCentre) from rfl]
  generalize m * Real.smoothTransition (2 * t) = a
  generalize tiltQuat g (2 * t - 1) = Q
  have hc : HasFDerivAt (squareContract a) ((1 - a) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    (((hasFDerivAt_id q).sub_const _).const_smul (1 - a)).const_add _
  have h1 : HasFDerivAt (fun q => κ (squareContract a q) - κ squareCentre)
      ((fderiv ℝ κ (squareContract a q)).comp ((1 - a) • ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
    (((hκ.differentiable (by simp)) _).hasFDerivAt.comp q hc).sub_const _
  have h2 : HasFDerivAt (fun q => quatTurnCLM Q (κ (squareContract a q) - κ squareCentre))
      ((quatTurnCLM Q).comp _) q := (quatTurnCLM Q).hasFDerivAt.comp q h1
  rw [(h2.const_add _).fderiv]
  simp

/-- Before half of the time the square is contracted only. -/
theorem turnedSquare_of_le {t : ℝ} (ht : t ≤ 1 / 2) (q : ℝ × ℝ) :
    turnedSquare κ g m (t, q) = κ (squareContract (m * Real.smoothTransition (2 * t)) q) := by
  rw [turnedSquare, tiltQuat_of_nonpos g (by linarith), quatTurn_one, add_sub_cancel]

/-- After half of the time the square is turned only. -/
theorem turnedSquare_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) (q : ℝ × ℝ) :
    turnedSquare κ g m (t, q) = κ squareCentre +
      quatTurn (tiltQuat g (2 * t - 1)) (κ (squareContract m q) - κ squareCentre) := by
  rw [turnedSquare, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- A contraction is injective. -/
theorem squareContract_injective {a : ℝ} (ha : a ≠ 1) : Function.Injective (squareContract a) :=
  fun _ _ h => sub_left_injective (smul_right_injective _ (sub_ne_zero.2 ha.symm)
    (add_right_injective _ h))

/-- **Disjoint squares are moved to upright squares** through disjoint squares. -/
theorem exists_uprightSquares {ι : Type*} [Fintype ι] {κ : ι → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ c, ContDiff ℝ ∞ (κ c)) (himm : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (κ c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c q = κ c' q' → c = c' ∧ q = q')
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hκO : ∀ c, ∀ q ∈ unitSquare, κ c q ∈ O) :
    ∃ K : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, (∀ c, ContDiff ℝ ∞ (K c)) ∧
      (∀ c t, ∀ q ∈ unitSquare, Injective (fderiv ℝ (fun q => K c (t, q)) q)) ∧
      (∀ t c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, K c (t, q) = K c' (t, q') →
        c = c' ∧ q = q') ∧
      (∀ c t, ∀ q ∈ unitSquare, K c (t, q) ∈ O) ∧ (∀ c q, K c (0, q) = κ c q) ∧
      ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => K c (1, q)) q (0, 1)).2.2 := by
  have h0 : squareCentre ∈ unitSquare := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [squareCentre]
  -- the turns
  have hturn (c : ι) : ∃ g : ℍ[ℝ], (∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • (1 : ℍ[ℝ]) + r • g ≠ 0) ∧
      0 < (quatTurn g (fderiv ℝ (κ c) squareCentre (0, 1))).2.2 := by
    obtain ⟨g, a, ha, hg, hga⟩ := exists_turn_onto (n := fderiv ℝ (κ c) squareCentre (0, 1))
      fun h => by simpa using himm c _ h0 (h.trans (map_zero _).symm)
    refine ⟨star g, fun r hr h => hg r hr (star_injective ?_), ?_⟩
    · rw [star_add, Quaternion.star_smul, Quaternion.star_smul, star_one, star_zero]
      exact h
    · rw [hga]
      simpa using ha
  choose g hg hgup using hturn
  -- disjoint balls about the centres
  obtain ⟨δ, hδ, hδO, hδd⟩ : ∃ δ > 0, (∀ c, Metric.ball (κ c squareCentre) δ ⊆ O) ∧
      ∀ c c', c ≠ c' → δ + δ ≤ dist (κ c squareCentre) (κ c' squareCentre) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c, Metric.ball (κ c squareCentre) δ ⊆ O :=
      eventually_all.2 fun c => by
        obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO _ (hκO c _ h0)
        filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ using (Metric.ball_subset_ball hδ.2.le).trans h
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c c', c ≠ c' →
        δ + δ ≤ dist (κ c squareCentre) (κ c' squareCentre) :=
      eventually_all.2 fun c => eventually_all.2 fun c' => by
        by_cases h : c = c'
        · exact Eventually.of_forall fun δ h' => absurd h h'
        · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 fun h' =>
            h (hinj c c' _ h0 _ h0 h').1))] with δ hδ _
          linarith [hδ.2]
    obtain ⟨δ, ⟨h3, h4⟩, hδ⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, h3, h4⟩
  -- the contraction
  obtain ⟨m, hm0, hm1, hmδ, hmup⟩ : ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧
      (∀ c, ∀ q ∈ unitSquare, ‖κ c (squareContract m q) - κ c squareCentre‖ < δ / 2) ∧
      ∀ c, ∀ q ∈ unitSquare,
        0 < (quatTurn (g c) (fderiv ℝ (κ c) (squareContract m q) (0, 1))).2.2 := by
    have h1 (c : ι) : ∀ᶠ p in 𝓝 squareCentre, ‖κ c p - κ c squareCentre‖ < δ / 2 ∧
        0 < (quatTurnCLM (g c) (fderiv ℝ (κ c) p (0, 1))).2.2 := by
      have h2 : Continuous fun p => ‖κ c p - κ c squareCentre‖ :=
        ((hκ c).continuous.sub continuous_const).norm
      have h3 : Continuous fun p => (quatTurnCLM (g c) (fderiv ℝ (κ c) p (0, 1))).2.2 :=
        ((quatTurnCLM (g c)).continuous.comp
          (((hκ c).continuous_fderiv (by simp)).clm_apply continuous_const)).snd.snd
      exact (h2.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)).and
        (continuousAt_const.eventually_lt h3.continuousAt (hgup c))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h1)
    have h3 : 0 < min ε 1 / 2 := half_pos (lt_min hε one_pos)
    have h4 {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
        dist (squareContract (1 - min ε 1 / 2) q) squareCentre < ε := by
      have h5 : ‖q - squareCentre‖ ≤ 1 := by
        obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hq
        refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;>
          simp only [squareCentre, Prod.fst_sub, Prod.snd_sub] <;> linarith
      rw [dist_eq_norm, squareContract, ← squareCentre, add_sub_cancel_left, sub_sub_cancel,
        norm_smul, Real.norm_of_nonneg h3.le]
      nlinarith [min_le_left ε 1]
    exact ⟨1 - min ε 1 / 2, by linarith [min_le_right ε 1], by linarith,
      fun c q hq => (h2 (h4 hq) c).1, fun c q hq => (h2 (h4 hq) c).2⟩
  have hlt (t : ℝ) : m * Real.smoothTransition (2 * t) < 1 :=
    (mul_le_of_le_one_right hm0 (Real.smoothTransition.le_one _)).trans_lt hm1
  have hmem (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
      squareContract (m * Real.smoothTransition (2 * t)) q ∈ unitSquare :=
    squareContract_mem ⟨mul_nonneg hm0 (Real.smoothTransition.nonneg _), (hlt t).le⟩ hq
  have hturn (c : ι) (s : ℝ) : Function.Injective (quatTurn (tiltQuat (g c) s)) := fun y z h => by
    rw [← quatTurn_star_quatTurn (tiltQuat_ne_zero (hg c) s) y, h,
      quatTurn_star_quatTurn (tiltQuat_ne_zero (hg c) s)]
  have hball {t : ℝ} (ht : 1 / 2 ≤ t) (c : ι) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
      turnedSquare (κ c) (g c) m (t, q) ∈ Metric.ball (κ c squareCentre) δ := by
    rw [turnedSquare_of_ge ht, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (norm_quatTurn_le (tiltQuat_ne_zero (hg c) _) _).trans_lt (by linarith [hmδ c q hq])
  refine ⟨fun c => turnedSquare (κ c) (g c) m, fun c => contDiff_turnedSquare (hκ c) (hg c),
    fun c t q hq w w' h => ?_, fun t c c' q hq q' hq' h => ?_, fun c t q hq => ?_, fun c q => ?_,
    fun c q hq => ?_⟩
  · rw [fderiv_turnedSquare (hκ c), fderiv_turnedSquare (hκ c)] at h
    exact himm c _ (hmem t hq) (hturn c _ (smul_right_injective _ (sub_pos.2 (hlt t)).ne' h))
  · beta_reduce at h
    rcases le_total t (1 / 2) with ht | ht
    · rw [turnedSquare_of_le ht, turnedSquare_of_le ht] at h
      obtain ⟨rfl, h1⟩ := hinj c c' _ (hmem t hq) _ (hmem t hq') h
      exact ⟨rfl, squareContract_injective (hlt t).ne h1⟩
    · obtain rfl : c = c' := by
        by_contra hc
        have h1 := hball ht c hq
        rw [h] at h1
        have h2 := hball ht c' hq'
        rw [Metric.mem_ball] at h1 h2
        linarith [hδd c c' hc, dist_triangle_left (κ c squareCentre) (κ c' squareCentre)
          (turnedSquare (κ c') (g c') m (t, q'))]
      rw [turnedSquare_of_ge ht, turnedSquare_of_ge ht, add_right_inj] at h
      have h1 := sub_left_injective (hturn c _ h)
      have h2 := squareContract_mem ⟨hm0, hm1.le⟩ hq
      exact ⟨rfl, squareContract_injective hm1.ne
        (hinj c c _ h2 _ (squareContract_mem ⟨hm0, hm1.le⟩ hq') h1).2⟩
  · beta_reduce
    rcases le_total t (1 / 2) with ht | ht
    · rw [turnedSquare_of_le ht]
      exact hκO c _ (hmem t hq)
    · exact hδO c (hball ht c hq)
  · exact (turnedSquare_of_le (by norm_num) q).trans (by simp [squareContract])
  · rw [fderiv_turnedSquare (hκ c), tiltQuat_of_one_le _ (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
    exact mul_pos (sub_pos.2 hm1) (hmup c q hq)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **Every framed graph in the cube can be moved so that its coupons are upright**, by a motion of
space in the open cube. -/
theorem exists_uprightMotion {Γ : RibbonGraphB} {x : Γ.Colouring C}
    {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsFramedGraph A B x γ ν κ) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily openCube Θ ∧
      ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Θ 1 (κ c q)) q (0, 1)).2.2 := by
  obtain ⟨K, hK, hKimm, hKinj, hKO, hK0, hKup⟩ := exists_uprightSquares h.plaque_contDiff
    h.plaque_immersion (fun c c' q hq q' hq' => h.plaque_injective c c' q q' hq hq')
    isOpen_openCube' h.plaque_mem_openCube
  obtain ⟨Θ, τ, hΘ, -, -, hτ1, hmove⟩ := exists_squareMotion hK hKimm hKinj isOpen_openCube' hKO
  refine ⟨Θ, hΘ, fun c q hq => lt_of_lt_of_eq (hKup c q hq) (congrArg (fun f => (f (0, 1)).2.2)
    (Diagram.fderiv_eq_of_eqOn_unitSquare
      (((hK c).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      (((hΘ.contDiff 1).comp (h.plaque_contDiff c)).differentiable (by simp))
        (fun q hq => ?_) hq))⟩
  have h1 := hmove c 1 q hq
  rw [hK0, hτ1] at h1
  exact h1.symm

end RefinedNotions.TrivalentIsotopy
