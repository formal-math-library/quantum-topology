/-
A positive frame over the lower side of a height flow, given at the bottom.
-/
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.Sutured.DiagramOfField.Reach
import Canon.Lemmas.Sutured.GeneratorSpinc.FlowFrame
import Canon.Lemmas.Sutured.GeneratorSpinc.LowerLift

/-!
# Frames over the lower side

The points which never leave the lower side of a height flow are boundary points, saddles and
finitely many orbits that end at saddles.  Each of these orbits begins below a low level or at a
saddle lower down.  So a frame given at the bottom and at the saddles extends along the orbits,
as the positive frames at one point are path connected, and the flow spreads it over the lower
side.

## Main results

* `Sutured.exists_path_isPositiveFrame`: paths of positive frames at a point.
* `Sutured.IsHeightFlow.exists_frame_below`: the frame over the lower side.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

/-- Three-space, the model of the tangent spaces. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Every point has a positive frame. -/
theorem exists_isPositiveFrame_at (p : M) :
    ∃ u : Fin 3 → TangentSpace (𝓡∂ 3) p, IsPositiveFrame o p u := by
  let s : Fin 3 → TangentSpace (𝓡∂ 3) p := fun i => (EuclideanSpace.single i (1 : ℝ) : E3)
  have h : frameDet ![s 0, s 1, s 2] = 1 := by
    show spaceDet ![(EuclideanSpace.single 0 (1 : ℝ) : E3), EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1] = 1
    simp [spaceDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  rcases isPositiveFrame_or_neg (o := o) (h.trans_ne one_ne_zero) with h1 | h1
  exacts [⟨_, h1⟩, ⟨_, h1⟩]

/-- The positive frames at a point are path connected. -/
theorem exists_path_isPositiveFrame {p : M} {u₀ u₁ : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (h₀ : IsPositiveFrame o p u₀) (h₁ : IsPositiveFrame o p u₁) {a b : ℝ} (hab : a < b) :
    ∃ γ : ℝ → Fin 3 → TangentSpace (𝓡∂ 3) p, (∀ i, Continuous fun t => (show E3 from γ t i)) ∧
      γ a = u₀ ∧ γ b = u₁ ∧ ∀ t, IsPositiveFrame o p (γ t) := by
  set σ := o.sign spaceBasis.orientation p with hσdef
  have hσ : σ * σ = 1 := by
    rw [hσdef]
    unfold Manifold.Orientation.sign
    split_ifs <;> norm_num
  set k : Fin 3 → ℝ := fun j => if j = 2 then σ else 1
  have hk : ∀ j, k j * k j = 1 := fun j => by
    simp only [k]
    split_ifs <;> simp [hσ]
  let B : (Fin 3 → E3) → Matrix (Fin 3) (Fin 3) ℝ := fun u => Matrix.of fun i j => u j i * k j
  let U : Matrix (Fin 3) (Fin 3) ℝ → Fin 3 → E3 := fun A j => WithLp.toLp 2 fun i => A i j * k j
  have hBU : ∀ u, U (B u) = u := fun u => funext fun j => PiLp.ext fun i => by
    simp [U, B, mul_assoc, hk]
  have hdet : ∀ u : Fin 3 → E3, (B u).det = σ * spaceDet u := fun u => by
    simp [B, k, spaceDet, Module.Basis.det_apply, Matrix.det_fin_three,
      Module.Basis.toMatrix_apply]
    ring
  have hmem : ∀ {u : Fin 3 → TangentSpace (𝓡∂ 3) p}, IsPositiveFrame o p u →
      B u ∈ Matrix.DetPos (Fin 3) := fun {u} hu => by
    exact lt_of_lt_of_eq ((isPositiveFrame_iff_det p u).1 hu)
      (hdet fun i => (show E3 from u i)).symm
  have hj : JoinedIn (Matrix.DetPos (Fin 3)) (B u₀) (B u₁) :=
    (Matrix.joinedIn_detPos_one (hmem h₀)).trans (Matrix.joinedIn_detPos_one (hmem h₁)).symm
  set P := hj.somePath
  refine ⟨fun t => U (P.extend ((t - a) / (b - a))), fun j => ?_, ?_, ?_, fun t => ?_⟩
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (((continuous_apply j).comp ((continuous_apply i).comp
        (P.continuous_extend.comp (by fun_prop)))).mul continuous_const))
  · show U (P.extend ((a - a) / (b - a))) = u₀
    rw [sub_self, zero_div, P.extend_zero]
    exact hBU u₀
  · show U (P.extend ((b - a) / (b - a))) = u₁
    rw [div_self (sub_ne_zero.2 hab.ne'), P.extend_one]
    exact hBU u₁
  · refine (isPositiveFrame_iff_det p _).2 ?_
    show 0 < σ * spaceDet (U (P.extend ((t - a) / (b - a))))
    obtain ⟨A, hA, hAe⟩ : ∃ A ∈ Matrix.DetPos (Fin 3), P.extend ((t - a) / (b - a)) = A :=
      ⟨_, hj.somePath_mem _, rfl⟩
    have hUB : B (U A) = A := by
      ext i j
      simp [U, B, mul_assoc, hk]
    rw [hAe, ← hdet, hUB]
    exact hA

variable [T2Space M] [CompactSpace M] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
  {Θ : ℝ → M → M} {ι : Type*} [Finite ι] {a : ι → M}

namespace IsHeightFlow

variable (h : IsHeightFlow v g Θ)
include h

omit [T2Space M] [CompactSpace M] in
/-- An orbit with a limit, closed off by it at one end, is compact. -/
theorem isCompact_insert_tail {x p : M} (T : ℝ) (hp : Tendsto (fun t => Θ t x) atTop (𝓝 p)) :
    IsCompact (insert p ((fun t => Θ t x) '' Ici T)) := by
  have hc : Tendsto (fun t : ℝ => Θ (T + |t|) x) (cocompact ℝ) (𝓝 p) := by
    refine hp.comp (tendsto_atTop_add_const_left _ T ?_)
    exact tendsto_norm_cocompact_atTop.congr Real.norm_eq_abs
  have := hc.isCompact_insert_range_of_cocompact
    ((h.continuous_orbit x).comp (by fun_prop : Continuous fun t : ℝ => T + |t|))
  refine (congrArg IsCompact (congrArg (insert p) (Set.ext fun y => ?_))).mp this
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨T + |t|, le_add_of_nonneg_right (abs_nonneg t), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - T, by simp [abs_of_nonneg (sub_nonneg.2 (mem_Ici.1 ht))]⟩

/-- The differentials of time maps compose. -/
theorem mfderiv_time_add {q : M} (hq : q ∈ (𝓡∂ 3).interior M) (s t : ℝ)
    (u : TangentSpace (𝓡∂ 3) q) :
    (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (s + t)) q u) =
      (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ s) (Θ t q)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ t) q u)) := by
  rw [show Θ (s + t) = Θ s ∘ Θ t from funext (h.map_add s t)]
  exact mfderiv_comp_apply q
    ((h.contMDiffAt_time s ((h.mem_interior_iff t q).2 hq)).mdifferentiableAt (by simp))
    ((h.contMDiffAt_time t hq).mdifferentiableAt (by simp)) u

/-- A frame on the lift of an orbit piece with given ends. -/
theorem exists_frame_along {x : M} (hx : x ∈ (𝓡∂ 3).interior M) {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁)
    {e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q} (h₀ : IsPositiveFrame o (Θ τ₀ x) (e (Θ τ₀ x)))
    (h₁ : IsPositiveFrame o (Θ τ₁ x) (e (Θ τ₁ x))) :
    ∃ F : ∀ t : ℝ, Fin 3 → TangentSpace (𝓡∂ 3) (Θ t x),
      (∀ i, Continuous fun t => (⟨Θ t x, F t i⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      F τ₀ = e (Θ τ₀ x) ∧ F τ₁ = e (Θ τ₁ x) ∧ ∀ t, IsPositiveFrame o (Θ t x) (F t) := by
  let pull : ℝ → Fin 3 → TangentSpace (𝓡∂ 3) x := fun τ i =>
    (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (-τ)) (Θ τ x) (e (Θ τ x) i))
  have hpull : ∀ τ, IsPositiveFrame o (Θ τ x) (e (Θ τ x)) → IsPositiveFrame o x (pull τ) :=
    fun τ hτp => (isPositiveFrame_congr (h.flow_neg_flow τ x) fun i => rfl).1
      (h.isPositiveFrame_mfderiv_time ((h.mem_interior_iff τ x).2 hx) hτp (-τ))
  have hback : ∀ τ i, (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ τ) x (pull τ i)) =
      (show E3 from e (Θ τ x) i) := fun τ i => by
    have h1 := h.mfderiv_time_add ((h.mem_interior_iff τ x).2 hx) τ (-τ) (e (Θ τ x) i)
    have h2 := h.mfderiv_time_zero (Θ τ x) (e (Θ τ x) i)
    rw [add_neg_cancel] at h1
    rw [h.flow_neg_flow] at h1
    exact h1.symm.trans h2
  obtain ⟨γ, hγ, hγ₀, hγ₁, hγp⟩ := exists_path_isPositiveFrame (hpull τ₀ h₀) (hpull τ₁ h₁) hτ
  refine ⟨fun t i => mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ t) x (γ t i), fun i => ?_, ?_, ?_, fun t =>
    h.isPositiveFrame_mfderiv_time hx (hγp t) t⟩
  · refine continuous_iff_continuousAt.2 fun t =>
      h.continuousAt_mfderiv_time (π := fun _ => x) (u := fun t => γ t i) continuousAt_id ?_ hx
    exact ((FiberBundle.totalSpaceMk_isInducing E3 (TangentSpace (𝓡∂ 3) : M → Type _)
      x).continuous.comp (hγ i)).continuousAt
  · funext i
    show mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ τ₀) x (γ τ₀ i) = e (Θ τ₀ x) i
    rw [hγ₀]
    exact hback τ₀ i
  · funext i
    show mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ τ₁) x (γ τ₁ i) = e (Θ τ₁ x) i
    rw [hγ₁]
    exact hback τ₁ i

/-- An orbit that ends at a saddle meets every level below the saddle which is above the low
level and the lower saddles. -/
theorem exists_time_level (hz : ∀ q, v q = 0 → -1 < g q → g q ≤ 0 → q ∈ range a)
    {c l : ℝ} (hc : -1 < c) {q : M} {i : ι} (hq0 : v q ≠ 0) (hqc : c ≤ g q) (hq : g q ≤ 0)
    (hto : Tendsto (fun t => Θ t q) atTop (𝓝 (a i))) (hlc : c < l) (hla : l < g (a i))
    (hll : ∀ j, g (a j) < g (a i) → g (a j) < l) : ∃ s, g (Θ s q) = l := by
  have hgc := h.contMDiff_height.continuous
  obtain ⟨s₁, hs₁⟩ : ∃ s, l ≤ g (Θ s q) :=
    (((hgc.tendsto _).comp hto).eventually (eventually_ge_nhds hla)).exists
  obtain ⟨s₀, hs₀⟩ : ∃ s, g (Θ s q) ≤ l := by
    rcases h.exists_time_or_tendsto_atBot hq0 hqc ((finite_range a).subset fun p hp =>
        hz p hp.1 (hc.trans_le hp.2.1) (hp.2.2.trans hq)) with ⟨s, hs⟩ | ⟨p, hp0, hp, hlim⟩
    · exact ⟨s, hs.trans_le hlc.le⟩
    · obtain ⟨j, rfl⟩ := hz p hp0 (hc.trans_le hp.1) (hp.2.trans hq)
      have h1 : g q < g (a i) := by
        have h2 : g (Θ 0 q) < g (Θ 1 q) := h.strictMono_height hq0 one_pos
        rw [h.map_zero] at h2
        exact h2.trans_le ((h.monotone_height q).ge_of_tendsto ((hgc.tendsto _).comp hto) 1)
      exact (((hgc.tendsto _).comp hlim).eventually
        (eventually_le_nhds (hll j (hp.2.trans_lt h1)))).exists
  obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ s₀) (mem_univ s₁)
    (hgc.comp (h.continuous_orbit q)).continuousOn ⟨hs₀, hs₁⟩
  exact ⟨s, hs⟩

/-- An orbit that ends at a saddle is near the saddles and the low level outside a bounded
time. -/
theorem exists_orbit_ends (hz : ∀ q, v q = 0 → -1 < g q → g q ≤ 0 → q ∈ range a) {C U : Set M}
    (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U) (haC : range a ⊆ C) {c : ℝ} (hc : -1 < c)
    (hca : ∀ i, c < g (a i)) (hcC : {q | g q ≤ c} ⊆ C) {x : M} {i : ι} (hx0 : v x ≠ 0)
    (hxc : c ≤ g x) (hx : g x ≤ 0) (hxt : Tendsto (fun t => Θ t x) atTop (𝓝 (a i))) :
    ∃ τ₀ τ₁ : ℝ, τ₀ < τ₁ ∧ (∀ t ≤ τ₀, Θ t x ∈ U) ∧ (∀ t, τ₁ ≤ t → Θ t x ∈ U) ∧
      (∀ t, τ₀ < t → c < g (Θ t x)) ∧ IsClosed (C ∪ (fun t => Θ t x) '' Iic τ₀) := by
  have hgc := h.contMDiff_height.continuous
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    (hxt.eventually (hU.mem_nhds (hCU (haC (mem_range_self i)))))
  rcases h.exists_time_or_tendsto_atBot hx0 hxc ((finite_range a).subset fun p hp =>
      hz p hp.1 (hc.trans_le hp.2.1) (hp.2.2.trans hx)) with ⟨s, hs⟩ | ⟨p, hp0, hp, hlim⟩
  · have hle : ∀ t ≤ s, g (Θ t x) ≤ c := fun t ht => (h.monotone_height x ht).trans hs.le
    refine ⟨s, max T₁ (s + 1), lt_max_of_lt_right (lt_add_one s),
      fun t ht => hCU (hcC (hle t ht)), fun t ht => hT₁ t (le_of_max_le_left ht),
      fun t ht => ?_, ?_⟩
    · have h1 : g (Θ s x) < g (Θ t x) := h.strictMono_height hx0 ht
      rwa [hs] at h1
    · rwa [union_eq_left.2 (by rintro _ ⟨t, ht, rfl⟩; exact hcC (hle t ht))]
  · obtain ⟨j, rfl⟩ := hz p hp0 (hc.trans_le hp.1) (hp.2.trans hx)
    obtain ⟨T₀, hT₀⟩ := eventually_atBot.1
      (hlim.eventually (hU.mem_nhds (hCU (haC (mem_range_self j)))))
    refine ⟨T₀, max T₁ (T₀ + 1), lt_max_of_lt_right (lt_add_one T₀), hT₀,
      fun t ht => hT₁ t (le_of_max_le_left ht), fun t _ => ?_, ?_⟩
    · exact (hca j).trans_le ((h.monotone_height x).le_of_tendsto ((hgc.tendsto _).comp hlim) t)
    · have h1 := h.neg.isCompact_insert_tail (-T₀)
        (show Tendsto (fun t => Θ (-t) x) atTop (𝓝 (a j)) from hlim.comp tendsto_neg_atTop_atBot)
      have h2 : (fun t => Θ (-t) x) '' Ici (-T₀) = (fun t => Θ t x) '' Iic T₀ := by
        rw [← image_image (fun t => Θ t x) (fun t => -t), image_neg_Ici, neg_neg]
      rw [h2] at h1
      rw [show C ∪ (fun t => Θ t x) '' Iic T₀ = C ∪ insert (a j) ((fun t => Θ t x) '' Iic T₀) by
        rw [union_insert, insert_eq_of_mem]
        exact Or.inl (haC (mem_range_self j))]
      exact hC.union h1.isClosed

/-- **A frame over the lower side.**  A frame which is positive at the boundary points of the
lower side agrees there with one which is positive on all of the lower side. -/
theorem exists_frame_below (ha : Injective a) (hsad : ∀ i, v (a i) = 0 ∧ g (a i) < 0 ∧ ∃ k Φ,
      IsSaddleChart v (a i) k Φ)
    (hz : ∀ q, v q = 0 → -1 < g q → g q ≤ 0 → q ∈ range a)
    {e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q}
    (he : ∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M))
    (hpos : ∀ q ∈ (𝓡∂ 3).boundary M, g q ≤ 0 → IsPositiveFrame o q (e q)) :
    ∃ f : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q,
      (∀ i, Continuous fun q => (⟨q, f q i⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ q, g q ≤ 0 → IsPositiveFrame o q (f q)) ∧
      ∀ q ∈ (𝓡∂ 3).boundary M, g q ≤ 0 → f q = e q := by
  classical
  have hgc := h.contMDiff_height.continuous
  choose k Φ hΦ using fun i => (hsad i).2.2
  have hai : ∀ i, a i ∈ (𝓡∂ 3).interior M := fun i => (hΦ i).subset_interior (hΦ i).mem
  have hbi : ∀ {q}, q ∈ (𝓡∂ 3).interior M → q ∉ (𝓡∂ 3).boundary M := fun {q} hq => by
    rwa [← ModelWithCorners.compl_boundary] at hq
  have hg1 : ∀ i, -1 < g (a i) := fun i => (abs_lt.1 (h.abs_lt_one _ (hai i))).1
  have hbot : ∀ q, g q ≤ -1 → IsPositiveFrame o q (e q) := fun q hq => by
    refine hpos q ?_ (by linarith)
    rw [← ModelWithCorners.compl_interior]
    exact fun hi => absurd (abs_lt.1 (h.abs_lt_one q hi)).1 hq.not_gt
  have hopen : ∀ {d : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q},
      (∀ i, Continuous fun q => (⟨q, d q i⟩ : TangentBundle (𝓡∂ 3) M)) →
        IsOpen {q | IsPositiveFrame o q (d q)} := fun {d} hd =>
    isOpen_iff_mem_nhds.2 fun q hq => eventually_isPositiveFrame (π := id) (v := d)
      (fun i => (hd i).continuousAt) hq
  -- a low level
  obtain ⟨c, hc1, hca, hce⟩ : ∃ c : ℝ, -1 < c ∧ (∀ i, c < g (a i)) ∧
      ∀ q, g q ≤ c → IsPositiveFrame o q (e q) := by
    obtain ⟨b, hb, hbq⟩ := (hopen he).isClosed_compl.isCompact.exists_forall_le'
      hgc.continuousOn (a := -1) fun q hq => not_le.1 fun hle => hq (hbot q hle)
    have hev : ∀ᶠ c in 𝓝 (-1 : ℝ), (∀ i, c < g (a i)) ∧ c < b :=
      (eventually_all.2 fun i => eventually_lt_nhds (hg1 i)).and (eventually_lt_nhds hb)
    obtain ⟨c, hc⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (-1 : ℝ)) (s := Ioi (-1 : ℝ)))).exists
    exact ⟨c, hc.2, hc.1.1, fun q hq => by_contra fun hn => (hbq q hn).not_gt (hq.trans_lt hc.1.2)⟩
  set B : Set M := (𝓡∂ 3).boundary M ∩ {q | g q ≤ 0}
  have hBc : IsClosed B :=
    (Brouwer.isClosed_manifoldBoundary (𝓡∂ 3)).inter (isClosed_le hgc continuous_const)
  set C₀ : Set M := B ∪ {q | g q ≤ c}
  have hC₀ : IsClosed C₀ := hBc.union (isClosed_le hgc continuous_const)
  have haC₀ : ∀ i, a i ∉ C₀ := fun i hi => hi.elim (fun hB => hbi (hai i) hB.1) (hca i).not_ge
  -- frames at the saddles
  set C : Set M := C₀ ∪ range a
  have hC : IsClosed C := hC₀.union (finite_range a).isClosed
  choose P hP using fun q : M => exists_isPositiveFrame_at (o := o) q
  let σ : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q := fun q => if q ∈ range a then P q else e q
  have hσe : ∀ q ∈ C₀, σ q = e q := fun q hq => if_neg fun ⟨i, hi⟩ => haC₀ i (hi ▸ hq)
  have hσpos : ∀ q ∈ C, IsPositiveFrame o q (σ q) := fun q hq => by
    by_cases hqa : q ∈ range a
    · simp only [σ, if_pos hqa]; exact hP q
    · rw [hσe q (hq.resolve_right hqa)]
      exact (hq.resolve_right hqa).elim (fun hB => hpos q hB.1 hB.2) (hce q)
  choose e₁ he₁ he₁σ using fun i => Manifold.exists_continuous_tangent_extension (p := id)
    continuous_id hC (σ := fun q => σ q i)
      (((he i).continuousOn.congr fun q hq => congrArg (Bundle.TotalSpace.mk q)
        (congrFun (hσe q hq) i)).union_of_isClosed ((finite_range a).continuousOn _) hC₀
          (finite_range a).isClosed)
  have he₁C : ∀ q ∈ C, (fun i => e₁ i q) = σ q := fun q hq => funext fun i => he₁σ i q hq
  set U₁ : Set M := {q | IsPositiveFrame o q fun i => e₁ i q}
  have hU₁ : IsOpen U₁ := hopen (d := fun q i => e₁ i q) he₁
  have hCU₁ : C ⊆ U₁ := fun q hq => by
    show IsPositiveFrame o q fun i => e₁ i q
    rw [he₁C q hq]
    exact hσpos q hq
  -- a level under each saddle
  obtain ⟨l, hlc, hla, hll⟩ : ∃ l : ι → ℝ, (∀ i, c < l i) ∧ (∀ i, l i < g (a i)) ∧
      ∀ i j, g (a j) < g (a i) → g (a j) < l i := by
    have hex : ∀ i, ∃ l, c < l ∧ l < g (a i) ∧ ∀ j, g (a j) < g (a i) → g (a j) < l := fun i => by
      have hev : ∀ᶠ l in 𝓝 (g (a i)), c < l ∧ ∀ j, g (a j) < g (a i) → g (a j) < l :=
        (eventually_gt_nhds (hca i)).and
          (eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hji => eventually_gt_nhds hji)
      obtain ⟨l, hl⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (a := g (a i)) (s := Iio (g (a i))))).exists
      exact ⟨l, hl.1.1, hl.2, hl.1.2⟩
    choose l hl using hex
    exact ⟨l, fun i => (hl i).1, fun i => (hl i).2.1, fun i => (hl i).2.2⟩
  set P' : ι → Set M := fun i => {q | v q ≠ 0 ∧ g q = l i ∧ Tendsto (fun t => Θ t q) atTop (𝓝 (a i))}
  have hP'f : ∀ i, (P' i).Finite := fun i =>
    ((hΦ i).finite_descending_level h (hsad i).1 (l i)).1
  have : ∀ i, Finite (P' i) := fun i => (hP'f i).to_subtype
  set J := Σ i, P' i
  set X : J → M := fun j => j.2.1
  have hX : ∀ j, v (X j) ≠ 0 ∧ g (X j) = l j.1 ∧
      Tendsto (fun t => Θ t (X j)) atTop (𝓝 (a j.1)) := fun j => j.2.2
  have hXi : ∀ j t, Θ t (X j) ∈ (𝓡∂ 3).interior M := fun j t => (h.mem_interior_iff t _).2
    (((hΦ j.1).finite_descending_level h (hsad j.1).1 (l j.1)).2 _ (hX j).2.2)
  have hlt : ∀ j t, g (Θ t (X j)) < g (a j.1) := fun j t => by
    have h1 : g (Θ t (X j)) < g (Θ (t + 1) (X j)) := h.strictMono_height (hX j).1 (lt_add_one t)
    exact h1.trans_le
      ((h.monotone_height (X j)).ge_of_tendsto ((hgc.tendsto _).comp (hX j).2.2) _)
  -- the two ends of each orbit
  choose τ₀ τ₁ hτ hlow hhigh habove hclosed using fun j =>
    h.exists_orbit_ends hz hC hU₁ hCU₁ subset_union_right hc1 hca
      (fun q hq => Or.inl (Or.inr hq)) (hX j).1 (by rw [(hX j).2.1]; exact (hlc _).le)
      (by rw [(hX j).2.1]; linarith [hla j.1, (hsad j.1).2.1]) (hX j).2.2
  have hinj : ∀ j j' t t', Θ t (X j) = Θ t' (X j') → j = j' ∧ t = t' := fun j j' t t' he' => by
    have h1 : X j' = Θ (t - t') (X j) := by
      rw [show t - t' = -t' + t by ring, h.map_add, he', h.flow_neg_flow]
    have h2 : a j'.1 = a j.1 := by
      refine tendsto_nhds_unique (hX j').2.2 ?_
      rw [h1]
      simpa [comp_def, h.map_add] using
        (hX j).2.2.comp (tendsto_atTop_add_const_right atTop (t - t') tendsto_id)
    obtain ⟨i, x, hx⟩ := j
    obtain ⟨i', x', hx'⟩ := j'
    have hl : g (Θ (t - t') x) = g (Θ 0 x) → t = t' := fun e =>
      sub_eq_zero.1 ((h.strictMono_height hx.1).injective e)
    simp only [X] at h1 h2
    -- two saddles at one point are one
    rcases eq_or_ne i i' with rfl | hii
    · obtain rfl := hl (by rw [← h1, h.map_zero, hx'.2.1, hx.2.1])
      rw [sub_self, h.map_zero] at h1
      exact ⟨by subst h1; rfl, rfl⟩
    · exact absurd (ha h2.symm) hii
  -- the frame along the orbits
  set C₂ : Set M := C ∪ ⋃ j, ((C ∪ (fun t => Θ t (X j)) '' Iic (τ₀ j)) ∪
    (C ∪ (fun t => Θ t (X j)) '' Ici (τ₁ j)))
  have hC₂ : IsClosed C₂ := hC.union <| isClosed_iUnion_of_finite fun j => (hclosed j).union <| by
    have h1 := h.isCompact_insert_tail (τ₁ j) (hX j).2.2
    rw [show C ∪ (fun t => Θ t (X j)) '' Ici (τ₁ j) =
        C ∪ insert (a j.1) ((fun t => Θ t (X j)) '' Ici (τ₁ j)) by
      rw [union_insert, insert_eq_of_mem]
      exact Or.inl (Or.inr (mem_range_self j.1))]
    exact hC.union h1.isClosed
  have hC₂U : C₂ ⊆ U₁ := by
    refine union_subset hCU₁ (iUnion_subset fun j => union_subset (union_subset hCU₁ ?_)
      (union_subset hCU₁ ?_)) <;> rintro _ ⟨t, ht, rfl⟩
    exacts [hlow j t ht, hhigh j t ht]
  choose F hF hF₀ hF₁ hFp using fun j => h.exists_frame_along (o := o) (x := X j)
    (by simpa [h.map_zero] using hXi j 0) (hτ j) (e := fun q i => e₁ i q)
    (hlow j (τ₀ j) le_rfl) (hhigh j (τ₁ j) le_rfl)
  set A : J → Set M := fun j => (fun t => Θ t (X j)) '' Icc (τ₀ j) (τ₁ j)
  have hAc : ∀ j, IsClosed (A j) := fun j =>
    (isCompact_Icc.image (h.continuous_orbit (X j))).isClosed
  have hlev : ∀ j t, levelTime g Θ (l j.1) (Θ t (X j)) = -t := fun j t =>
    h.levelTime_eq (h.field_flow_ne_zero (hX j).1 t) (by rw [h.flow_neg_flow]; exact (hX j).2.1)
  let G : M → Fin 3 → E3 := fun q i =>
    if hq : q ∈ ⋃ j, A j then
      F (mem_iUnion.1 hq).choose (-levelTime g Θ (l (mem_iUnion.1 hq).choose.1) q) i
    else e₁ i q
  let σ₂ : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q := G
  have hσA : ∀ j, ∀ t ∈ Icc (τ₀ j) (τ₁ j), ∀ i,
      (show E3 from σ₂ (Θ t (X j)) i) = (show E3 from F j t i) := fun j t ht i => by
    have hq : Θ t (X j) ∈ ⋃ j, A j := mem_iUnion.2 ⟨j, t, ht, rfl⟩
    obtain ⟨t', -, ht'⟩ := (mem_iUnion.1 hq).choose_spec
    obtain ⟨hj, -⟩ := hinj _ _ _ _ ht'
    show G (Θ t (X j)) i = _
    refine (dif_pos hq).trans ?_
    rw [hj, hlev, neg_neg]
  have hend : ∀ j, ∀ t ∈ Icc (τ₀ j) (τ₁ j), Θ t (X j) ∈ C₂ → t = τ₀ j ∨ t = τ₁ j := by
    intro j t ht hq
    have hCt : Θ t (X j) ∈ C → t = τ₀ j := fun hq => by
      rcases hq with (hqB | hqc) | ⟨i, hi⟩
      · exact absurd hqB.1 (hbi (hXi j t))
      · exact le_antisymm (not_lt.1 fun hlt' => hqc.not_gt (habove j t hlt')) ht.1
      · exact absurd (hi ▸ (hsad i).1) (h.field_flow_ne_zero (hX j).1 t)
    rcases hq with hq | hq
    · exact Or.inl (hCt hq)
    obtain ⟨j', (hq | ⟨t', ht', he'⟩) | (hq | ⟨t', ht', he'⟩)⟩ := mem_iUnion.1 hq
    · exact Or.inl (hCt hq)
    · obtain ⟨rfl, rfl⟩ := hinj j' j t' t he'
      exact Or.inl (le_antisymm ht' ht.1)
    · exact Or.inl (hCt hq)
    · obtain ⟨rfl, rfl⟩ := hinj j' j t' t he'
      exact Or.inr (le_antisymm ht.2 ht')
  have hσC₂ : ∀ q ∈ C₂, ∀ i, (show E3 from σ₂ q i) = (show E3 from e₁ i q) := fun q hq i => by
    by_cases hqA : q ∈ ⋃ j, A j
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hqA
      rw [hσA j t ht i]
      rcases hend j t ht hq with rfl | rfl
      exacts [congrFun (hF₀ j) i, congrFun (hF₁ j) i]
    · exact dif_neg hqA
  -- the closed pieces
  set S : Option J → Set M := fun o => o.elim C₂ A
  have hSc : ∀ o, IsClosed (S o) := fun o => by cases o; exacts [hC₂, hAc _]
  have hσcont : ∀ i, ContinuousOn (fun q => (⟨q, σ₂ q i⟩ : TangentBundle (𝓡∂ 3) M))
      (⋃ o, S o) := fun i => by
    refine (locallyFinite_of_finite S).continuousOn_iUnion hSc ?_
    rintro (_ | j)
    · exact (he₁ i).continuousOn.congr fun q hq =>
        congrArg (Bundle.TotalSpace.mk q) (hσC₂ q hq i)
    · have hlc : ContinuousOn (fun q => -levelTime g Θ (l j.1) q) (A j) := by
        rintro _ ⟨t, -, rfl⟩
        exact ((h.continuousAt_levelTime (h.field_flow_ne_zero (hX j).1 t)
          ⟨-t, by rw [h.flow_neg_flow]; exact (hX j).2.1⟩).neg).continuousWithinAt
      refine ((hF j i).comp_continuousOn hlc).congr ?_
      rintro _ ⟨t, ht, rfl⟩
      show (⟨Θ t (X j), σ₂ (Θ t (X j)) i⟩ : TangentBundle (𝓡∂ 3) M) =
        ⟨Θ (-levelTime g Θ (l j.1) (Θ t (X j))) (X j),
          F j (-levelTime g Θ (l j.1) (Θ t (X j))) i⟩
      rw [show -levelTime g Θ (l j.1) (Θ t (X j)) = t by rw [hlev, neg_neg]]
      exact congrArg (Bundle.TotalSpace.mk (Θ t (X j))) (hσA j t ht i)
  choose e₂ he₂ he₂σ using fun i => Manifold.exists_continuous_tangent_extension (p := id)
    continuous_id (isClosed_iUnion_of_finite hSc) (hσcont i)
  set U₂ : Set M := {q | IsPositiveFrame o q fun i => e₂ i q}
  have hU₂ : IsOpen U₂ := hopen (d := fun q i => e₂ i q) he₂
  have hC₂U₂ : ∀ q ∈ C₂, q ∈ U₂ := fun q hq => (isPositiveFrame_congr rfl fun i =>
    (he₂σ i q (mem_iUnion.2 ⟨none, hq⟩)).trans (hσC₂ q hq i)).2 (hC₂U hq)
  have hAU₂ : ∀ j, ∀ t ∈ Icc (τ₀ j) (τ₁ j), Θ t (X j) ∈ U₂ := fun j t ht =>
    (isPositiveFrame_congr rfl fun i =>
      (he₂σ i _ (mem_iUnion.2 ⟨some j, t, ht, rfl⟩)).trans (hσA j t ht i)).2 (hFp j t)
  have hcore : ∀ q ∈ {q | g q ≤ 0}, (∀ n : ℕ, Θ n q ∈ {q | g q ≤ 0}) → q ∈ U₂ := fun q hq hstay => by
    by_cases hqc : g q ≤ c
    · exact hC₂U₂ q (Or.inl (Or.inl (Or.inr hqc)))
    by_cases hqi : q ∈ (𝓡∂ 3).interior M
    swap
    · exact hC₂U₂ q (Or.inl (Or.inl (Or.inl
        ⟨by rwa [← ModelWithCorners.compl_interior], hq⟩)))
    rcases h.eq_saddle_or_mem_descending hz hqi hstay with hqa | ⟨i, m, t, x, ⟨hx0, -, hxt⟩, rfl⟩
    · exact hC₂U₂ q (Or.inl (Or.inr hqa))
    have hy0 := h.field_flow_ne_zero hx0 t
    have hyt : Tendsto (fun s => Θ s (Θ t x)) atTop (𝓝 (a i)) := by
      simpa [comp_def, h.map_add] using
        hxt.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
    obtain ⟨s, hs⟩ := h.exists_time_level hz hc1 hy0 (not_le.1 hqc).le hq hyt (hlc i) (hla i)
      (hll i)
    have hmem : Θ s (Θ t x) ∈ P' i := ⟨h.field_flow_ne_zero hy0 s, hs, by
      simpa [comp_def, h.map_add] using
        hyt.comp (tendsto_atTop_add_const_right atTop s tendsto_id)⟩
    obtain ⟨j, hj⟩ : ∃ j : J, X j = Θ s (Θ t x) := ⟨⟨i, ⟨_, hmem⟩⟩, rfl⟩
    have hqj : Θ t x = Θ (-s) (X j) := by rw [hj, h.flow_neg_flow]
    rw [hqj]
    rcases le_or_gt (-s) (τ₀ j) with h1 | h1
    · exact hC₂U₂ _ (Or.inr (mem_iUnion.2 ⟨j, Or.inl (Or.inr ⟨-s, h1, rfl⟩)⟩))
    rcases le_or_gt (τ₁ j) (-s) with h2 | h2
    · exact hC₂U₂ _ (Or.inr (mem_iUnion.2 ⟨j, Or.inr (Or.inr ⟨-s, h2, rfl⟩)⟩))
    exact hAU₂ j (-s) ⟨h1.le, h2.le⟩
  -- over the whole side
  have hdown : ∀ q ∈ {q | g q ≤ 0}, ∀ t ≤ (0 : ℝ), Θ t q ∈ {q | g q ≤ 0} := fun q hq t ht => by
    have h1 := h.monotone_height q ht
    simp only [h.map_zero] at h1
    exact h1.trans hq
  obtain ⟨f, hf, hfp, hfB⟩ := h.exists_frame_of_core (isClosed_le hgc continuous_const).isCompact
    hdown hBc (fun q hq hqb => ⟨hqb, hq⟩)
    (fun q hq t ht => ⟨h.mem_boundary_flow hq.1 t, hdown q hq.2 t ht⟩) hU₂
    (fun q hq => hC₂U₂ q (Or.inl (Or.inl (Or.inl hq)))) hcore (e := fun q i => e₂ i q) he₂
    fun q hq => hq
  refine ⟨f, hf, hfp, fun q hq hqg => ?_⟩
  have hqC₀ : q ∈ C₀ := Or.inl ⟨hq, hqg⟩
  rw [hfB q hqg ⟨hq, hqg⟩, ← hσe q hqC₀, ← he₁C q (Or.inl hqC₀)]
  exact funext fun i =>
    (he₂σ i q (mem_iUnion.2 ⟨none, Or.inl (Or.inl hqC₀)⟩)).trans (hσC₂ q (Or.inl (Or.inl hqC₀)) i)

end IsHeightFlow

end Sutured
