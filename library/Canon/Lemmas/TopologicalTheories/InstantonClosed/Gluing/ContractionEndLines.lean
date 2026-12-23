/-
The half-lines at the broken solutions of a contraction from half-lines near their spliced paths.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionModuli
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPoints
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLineData
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# The broken half-lines of a contraction

A moduli space of a contraction holds parameters and paths.  For each exceptional solution broken
against a trajectory let a half-line of its points be uniformly near the spliced paths, with
parameters tending to that of the exceptional solution.  Its paths tend at each time to those of
the solution and in the moving times to the trajectory.  So far out it is injective once it is so
at short distances, it leaves the compact sets, and two such half-lines are disjoint.  If the
pieces of broken limits with a moving trajectory are an exceptional solution and a trajectory of
index one, the sequences near such limits go out along the half-lines.

* `FarTopology.InstantonClosed.exists_injOn_of_moved`,
  `FarTopology.InstantonClosed.exists_disjoint_of_moved`,
  `FarTopology.InstantonClosed.exists_disjoint_of_tendsto`,
  `FarTopology.InstantonClosed.eventually_notMem_of_limits`: half-lines of points read as paths.
* `FarTopology.InstantonClosed.eq_of_gaugeTransform_solution_eq`: transformed exceptional
  solutions determine the class of their start and the solution.
* `FarTopology.InstantonClosed.exists_brokenHalfLines`: the half-lines.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

namespace FarTopology.InstantonClosed

section Paths

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {V : Type*} [NormedAddCommGroup V]
  {X : Type*} {v : X → C(ℝ × M, V)} {E E' : ℝ → X} {P : ℝ → C(ℝ × M, V)}

/-- Paths uniformly near paths which on moved times are one path are near it there. -/
theorem eventually_dist_curry_le (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ q, ‖v (E T) q - P T q‖ ≤ ε)
    {S : Set ℝ} {τ : ℝ → ℝ → ℝ} {p : ℝ → C(M, V)}
    (hP : ∀ᶠ T in atTop, ∀ t ∈ S, ∀ x, P T (τ T t, x) = p t x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t ∈ S, dist ((v (E T)).curry (τ T t)) (p t) ≤ ε := by
  filter_upwards [hEP ε hε, hP] with T hT hPT t ht
  refine (ContinuousMap.dist_le hε.le).2 fun x => ?_
  rw [dist_eq_norm, ContinuousMap.curry_apply, ← hPT t ht x]
  exact hT (τ T t, x)

/-- At a time at which far out the paths are one value they tend to it. -/
theorem tendsto_curry_of_eventually_eq
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ q, ‖v (E T) q - P T q‖ ≤ ε) {t : ℝ} {p : C(M, V)}
    (hP : ∀ᶠ T in atTop, ∀ x, P T (t, x) = p x) :
    Tendsto (fun T => (v (E T)).curry t) atTop (𝓝 p) :=
  Metric.tendsto_nhds.2 fun ε hε => (eventually_dist_curry_le hEP (S := {t}) (τ := fun _ s => s)
    (p := fun _ => p) (hP.mono fun T h s hs x => by rw [mem_singleton_iff.1 hs]; exact h x)
    (half_pos hε)).mono fun T h => lt_of_le_of_lt (h t rfl) (half_lt_self hε)

/-- **The half-line is injective far out** if it is so at distances up to `η` and in the times
moved by `κ T` has uniformly the slices of a path with a limit at `-∞` other than a value. -/
theorem exists_injOn_of_moved {κ η T₀ : ℝ} (σ : ℝ) (hκ : κ ≠ 0) (hη : 0 < η)
    (hshort : ∀ T, T₀ ≤ T → ∀ T', T < T' → T' ≤ T + η → E T ≠ E T') {p : ℝ → C(M, V)}
    {q : C(M, V)} (hq : Tendsto p atBot (𝓝 q)) (hne : ∃ t, p t ≠ q)
    (hE : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K,
      dist ((v (E T)).curry (σ * (t + κ * T))) (p t) ≤ ε) :
    ∃ T₁, InjOn E (Ici T₁) := by
  by_contra hcon
  push Not at hcon
  have hpair : ∀ n : ℕ, ∃ a ≥ (n : ℝ), ∃ b ≥ (n : ℝ), E a = E b ∧ |κ| * η ≤ κ * a - κ * b := by
    intro n
    obtain ⟨a, ha, b, hb, hab, hlt⟩ : ∃ a ≥ max T₀ n, ∃ b ≥ max T₀ n, E a = E b ∧ a < b := by
      have h := hcon (max T₀ n)
      unfold InjOn at h
      push Not at h
      obtain ⟨a, ha, b, hb, hab, hne'⟩ := h
      rcases hne'.lt_or_gt with h | h
      · exact ⟨a, ha, b, hb, hab, h⟩
      · exact ⟨b, hb, a, ha, hab.symm, h⟩
    have hfar : η ≤ b - a := le_of_lt (lt_of_not_ge fun h =>
      hshort a ((le_max_left _ _).trans ha) b hlt (by linarith) hab)
    rcases hκ.lt_or_gt with h | h
    · exact ⟨a, (le_max_right _ _).trans ha, b, (le_max_right _ _).trans hb, hab, by
        rw [abs_of_neg h]; nlinarith⟩
    · exact ⟨b, (le_max_right _ _).trans hb, a, (le_max_right _ _).trans ha, hab.symm, by
        rw [abs_of_pos h]; nlinarith⟩
  choose a ha b hb hab hd using hpair
  have hat : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_natCast_atTop_atTop
  have hbt : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_natCast_atTop_atTop
  obtain ⟨t, ht⟩ := hne
  refine ht (eq_of_almost_periodic (η := |κ| * η) (by positivity) hd hq (fun K ε hε => ?_) t)
  filter_upwards [hat.eventually (hE K (ε / 2) (half_pos hε)),
    hbt.eventually (hE K (ε / 2) (half_pos hε))] with n hn hn' r hr hrd
  have h1 := hn r hr
  have h2 := hn' _ hrd
  rw [← hab n, show r + (κ * a n - κ * b n) + κ * b n = r + κ * a n by ring] at h2
  linarith [dist_triangle_left (p r) (p (r + (κ * a n - κ * b n)))
    ((v (E (a n))).curry (σ * (r + κ * a n)))]

/-- **Paths which are no translates give disjoint half-lines**, far out, when the half-lines have
in their moved times uniformly their slices. -/
theorem exists_disjoint_of_moved {κ : ℝ} (σ : ℝ) {p p' : ℝ → C(M, V)} {q : C(M, V)}
    (hp' : Continuous p') (hq : Tendsto p atBot (𝓝 q)) (hq' : Tendsto p' atBot (𝓝 q))
    (hne : ∃ t, p t ≠ q) (hne' : ∃ t, p' t ≠ q)
    (hE : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K,
      dist ((v (E T)).curry (σ * (t + κ * T))) (p t) ≤ ε)
    (hE' : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K,
      dist ((v (E' T)).curry (σ * (t + κ * T))) (p' t) ≤ ε)
    (hno : ¬∃ c, ∀ t, p t = p' (t + c)) : ∃ T, Disjoint (E '' Ici T) (E' '' Ici T) := by
  by_contra hcon
  push Not at hcon
  have hmeet : ∀ n : ℕ, ∃ s ≥ (n : ℝ), ∃ s' ≥ (n : ℝ), E s = E' s' := fun n => by
    obtain ⟨_, ⟨s, hs, rfl⟩, s', hs', h⟩ := Set.not_disjoint_iff.1 (hcon n)
    exact ⟨s, hs, s', hs', h.symm⟩
  choose s hs s' hs' heq using hmeet
  have hst : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_natCast_atTop_atTop
  have hst' : Tendsto s' atTop atTop := tendsto_atTop_mono hs' tendsto_natCast_atTop_atTop
  refine hno (exists_translate_eq (d := fun n => κ * s n - κ * s' n) hp' hq hq' hne hne'
    fun K ε hε => ?_)
  filter_upwards [hst.eventually (hE K (ε / 2) (half_pos hε)),
    hst'.eventually (hE' K (ε / 2) (half_pos hε))] with n hn hn' t ht htd
  have h1 := hn t ht
  have h2 := hn' _ htd
  rw [← heq n, show t + (κ * s n - κ * s' n) + κ * s' n = t + κ * s n by ring] at h2
  linarith [dist_triangle_left (p t) (p' (t + (κ * s n - κ * s' n)))
    ((v (E (s n))).curry (σ * (t + κ * s n)))]

/-- **Moved paths with different limits at `-∞` give disjoint half-lines**, far out. -/
theorem exists_disjoint_of_moved_ends {κ : ℝ} (σ : ℝ) {p p' : ℝ → C(M, V)} {q q' : C(M, V)}
    (hq : Tendsto p atBot (𝓝 q)) (hq' : Tendsto p' atBot (𝓝 q')) (hne : q ≠ q')
    (hE : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K,
      dist ((v (E T)).curry (σ * (t + κ * T))) (p t) ≤ ε)
    (hE' : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K,
      dist ((v (E' T)).curry (σ * (t + κ * T))) (p' t) ≤ ε) :
    ∃ T, Disjoint (E '' Ici T) (E' '' Ici T) := by
  by_contra hcon
  push Not at hcon
  refine hne (eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hE 0 (ε / 2) (half_pos hε)).and (hE' 0 (ε / 2) (half_pos hε)))
  obtain ⟨_, ⟨s, hs, rfl⟩, s', hs', h⟩ := Set.not_disjoint_iff.1 (hcon N)
  rw [zero_add]
  refine le_of_tendsto (hq.dist (hq'.comp
    (tendsto_atBot_add_const_right _ (κ * s - κ * s') tendsto_id))) ?_
  filter_upwards [eventually_le_atBot (0 : ℝ), eventually_le_atBot (-(κ * s - κ * s'))]
    with t ht ht'
  have h1 := (hN s hs).1 t ht
  have h2 := (hN s' hs').2 (t + (κ * s - κ * s')) (by linarith)
  rw [h, show t + (κ * s - κ * s') + κ * s' = t + κ * s by ring] at h2
  simp only [Function.comp_apply, id_eq]
  linarith [dist_triangle_left (p t) (p' (t + (κ * s - κ * s')))
    ((v (E s)).curry (σ * (t + κ * s)))]

omit [TopologicalSpace M] [CompactSpace M] in
/-- Readings with different limits along two half-lines separate them. -/
theorem exists_disjoint_of_tendsto {Y : Type*} [TopologicalSpace Y] [T2Space Y] (w : X → Y)
    {y y' : Y} (hE : Tendsto (fun T => w (E T)) atTop (𝓝 y))
    (hE' : Tendsto (fun T => w (E' T)) atTop (𝓝 y')) (hne : y ≠ y') :
    ∃ T, Disjoint (E '' Ici T) (E' '' Ici T) := by
  obtain ⟨U, W, hU, hW, hyU, hyW, hUW⟩ := t2_separation hne
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hE.eventually (hU.mem_nhds hyU)).and (hE'.eventually (hW.mem_nhds hyW)))
  refine ⟨T, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
  have h1 := (hT s' hs').2
  simp only [h] at h1
  exact hUW.le_bot ⟨(hT s hs).1, h1⟩

omit [CompactSpace M] in
/-- **The half-line leaves the compact sets** if at each time its slices tend to those of a path
which no point has at all times. -/
theorem eventually_notMem_of_limits [TopologicalSpace X] (hv : Continuous v) {p : ℝ → C(M, V)}
    (hE : ∀ t, Tendsto (fun T => (v (E T)).curry t) atTop (𝓝 (p t)))
    (hne : ∀ x, ∃ t, (v x).curry t ≠ p t) {S : Set X} (hS : IsCompact S) :
    ∀ᶠ T in atTop, E T ∉ S := by
  by_contra hcon
  have hfr : ∃ᶠ T in atTop, E T ∈ S :=
    (not_eventually.1 hcon).mono fun T hT => not_not.1 hT
  obtain ⟨x, -, hx⟩ := hS.exists_mapClusterPt_of_frequently hfr
  obtain ⟨t, ht⟩ := hne x
  refine ht (ContinuousMap.ext fun y => ?_)
  have hc : Continuous fun z : X => (v z).curry t y :=
    ((continuous_eval_const (F := C(ℝ × M, V)) (t, y)).comp hv).congr fun _ => rfl
  exact eq_of_nhds_neBot ((hx.continuousAt_comp hc.continuousAt).neBot.mono
    (inf_le_inf le_rfl (((continuous_eval_const y).tendsto _).comp (hE t))))

end Paths

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → ℝ → OrientedFrame o}
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- A path of connections as a path of slices. -/
theorem exists_curry_eq [CompactSpace M] {L : ℝ → Form M} (hL : IsSmoothPath L) :
    ∃ p : ℝ → C(M, Fin 3 → ℍ[ℝ]), Continuous p ∧ ∀ t x i, p t x i = L t i x :=
  ⟨fun t => (⟨fun q i => L q.1 i q.2, continuous_pi fun i => (hL i).continuous⟩ :
      C(ℝ × M, Fin 3 → ℍ[ℝ])).curry t, ContinuousMap.continuous _, fun _ _ _ => rfl⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] in
/-- Slices of a path approaching a form uniformly tend to it. -/
theorem tendsto_curry_of_norm_sub_le [CompactSpace M] {L : ℝ → Form M} {γ : Form M}
    {l : Filter ℝ} (h : ∀ ε > 0, ∀ᶠ t in l, ∀ i x, ‖L t i x - γ i x‖ ≤ ε)
    {p : ℝ → C(M, Fin 3 → ℍ[ℝ])} (hp : ∀ t x i, p t x i = L t i x) {q : C(M, Fin 3 → ℍ[ℝ])}
    (hq : ∀ x i, q x i = γ i x) : Tendsto p l (𝓝 q) :=
  Metric.tendsto_nhds.2 fun ε hε => (h (ε / 2) (half_pos hε)).mono fun t ht =>
    lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun x => by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (half_pos hε).le).2 fun i => ?_
      rw [Pi.sub_apply, hp, hq]
      exact ht i x) (half_lt_self hε)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Transforms by a gauge transformation tend with the forms. -/
theorem tendsto_gaugeTransform_apply {L : ℝ → Form M} {γ : Form M} {l : Filter ℝ} {i : Fin 3}
    {x : M} (f : OrientedFrame o) (g : M → ℍ[ℝ])
    (h : Tendsto (fun t => L t i x) l (𝓝 (γ i x))) :
    Tendsto (fun t => gaugeTransform f g (L t) i x) l (𝓝 (gaugeTransform f g γ i x)) :=
  ((h.const_mul _).mul_const _).add_const _

omit [MeasurableSpace M] [BorelSpace M] in
/-- A gauge transformation constant in time keeps a path smooth where the frames are smooth. -/
theorem isSmoothPath_gaugeTransform_frame {G : ℝ → OrientedFrame o}
    (hG : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (G p.1) p.2 a b)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {L : ℝ → Form M} (hL : IsSmoothPath L) :
    IsSmoothPath fun t => gaugeTransform (G t) g (L t) := fun a => by
  have hc : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      IsSmoothFamily fun (_ : ℝ) (x : M) => f x := fun hf => hf.comp contMDiff_snd
  have hsg := (star_mem_gaugeGroup hg).1
  have hdg : IsSmoothFamily fun t x => ∑ b, e.transition (G t) x a b • e.deriv b g x :=
    contMDiff_finsetSum fun b _ => (hG a b).smul (hc (e.contMDiff_deriv b hg.1))
  have h' : IsSmoothFamily fun t x => star (g x) * L t a x * g x +
      star (g x) * ∑ b, e.transition (G t) x a b • e.deriv b g x :=
    (contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
      ((hc hsg).prodMk_space (hL a))).prodMk_space (hc hg.1))).add
        (contDiff_mul.comp_contMDiff ((hc hsg).prodMk_space hdg))
  refine Eq.mp (congrArg IsSmoothFamily (funext fun t => funext fun x => ?_)) h'
  simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, deriv_eq_sum_transition e (G t)]

omit [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A translate has the orbit of the path. -/
theorem translationOrbit_comp_add (A : ℝ → Form M) (r : ℝ) :
    translationOrbit (fun t => A (t + r)) = translationOrbit A :=
  Set.ext fun B => ⟨fun ⟨k, hk⟩ => ⟨k + r, by simp [hk, add_assoc]⟩,
    fun ⟨k, hk⟩ => ⟨k - r, by simp [hk, add_assoc]⟩⟩

/-- **Transformed exceptional solutions determine the class of their start and the solution.** -/
theorem eq_of_gaugeTransform_solution_eq {R : ℝ} (hFT : ∀ t, R ≤ |t| → F 0 t = e)
    {b b' : IrreducibleCriticalClass P π} {h h' : M → ℍ[ℝ]} (hh : h ∈ gaugeGroup M)
    (hh' : h' ∈ gaugeGroup M) {L L' : ℝ → Form M}
    (hL : IsExpSmall e (Iic 0) fun t => ((0 : M → ℍ[ℝ]), L t - d.rep b))
    (hL' : IsExpSmall e (Iic 0) fun t => ((0 : M → ℍ[ℝ]), L' t - d.rep b'))
    (heq : ∀ t, gaugeTransform (F 0 t) h (L t) = gaugeTransform (F 0 t) h' (L' t)) :
    b = b' ∧ L = L' := by
  have hend : gaugeTransform e h (d.rep b) = gaugeTransform e h' (d.rep b') := by
    funext i x
    refine tendsto_nhds_unique (l := atBot) ((tendsto_gaugeTransform_apply e h
      (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hL i x)).congr'
        ((eventually_le_atBot (-|R|)).mono fun t ht => ?_))
      (tendsto_gaugeTransform_apply e h'
        (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hL' i x))
    have hR : R ≤ |t| := (le_abs_self R).trans ((le_neg.2 ht).trans (neg_le_abs t))
    rw [← hFT t hR]
    exact congrFun (congrFun (heq t) i) x
  obtain rfl := eq_of_gauge_reps_eq d hh hh' hend
  refine ⟨rfl, funext fun t => ?_⟩
  have h1 := heq t
  rw [gaugeTransform_eq_of_rep_eq d hh' hh hend.symm] at h1
  have h2 := congrArg (gaugeTransform (F 0 t) fun x => star (h x)) h1
  rwa [gaugeTransform_star_gaugeTransform hh, gaugeTransform_star_gaugeTransform hh] at h2

variable [T2Space M] [CompactSpace M]

/-- **The broken half-lines.**  For each exceptional solution broken against a trajectory let
there be a half-line uniformly near the spliced paths, with parameters tending to the exceptional
one, injective at short distances, with what comes near the broken solution far out on it, and
with a function that grows along it and moves along the curves `G` with the product of the signs;
let trajectories join distinct classes and the pieces of broken limits with a moving trajectory be
exceptional and of index one.  Then the half-lines are continuous, injective, leave the compact
sets, are disjoint far out, and take every sequence near such a limit. -/
theorem exists_brokenHalfLines [Finite (IrreducibleCriticalClass P π)] {R : ℝ}
    (hF : ∀ r a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F r p.1) p.2 a b)
    (hFT : ∀ r t, R ≤ |t| → F r t = e)
    (hW : ∀ b b', (exceptionalSolutions H K T c F d b b').Finite)
    (hO : ∀ b b', (trajectoryOrbits d b b').Finite)
    (hne : ∀ b b', (trajectoryOrbits d b b').Nonempty → b ≠ b')
    (G : parametrisedModuli H K T c F d a z → ℝ → parametrisedModuli H K T c F d a z)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (w : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → ℝ × (ℝ → Form M) → ℤ)
    (hbefore : ∀ b, ∀ O ∈ trajectoryOrbits d a b, ∀ x ∈ exceptionalSolutions H K T c F d b z,
      ∃ (E : ℝ → parametrisedModuli H K T c F d a z) (Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ]))
        (φ : ℝ → parametrisedModuli H K T c F d a z → ℝ) (τ₀ : ℝ) (A : ℝ → Form M) (h : M → ℍ[ℝ]),
        (A, h) ∈ indexOneTrajectories d a b ∧ translationOrbit A = O ∧
        ContinuousOn E (Ici τ₀) ∧
        (∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (F x.1 r) h (x.2 r)) τ (t + τ) i y) ∧
        (∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε) ∧
        Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1) ∧
        (∃ η > 0, ∃ τ₁, ∀ τ, τ₁ ≤ τ → ∀ τ', τ < τ' → τ' ≤ τ + η → E τ ≠ E τ') ∧
        (∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S S' : ℕ → ℝ) (r : ℝ),
          Tendsto (fun n => (u n).1.1) atTop (𝓝 x.1) → Tendsto S atTop atTop →
          (∀ ε > 0, ∀ᶠ n in atTop, ∀ q, ‖(u n).1.2 q - Q (S n) q‖ ≤ ε) →
          Tendsto S' atTop atTop →
          (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
            (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
              e.iteratedDeriv v (formVelocity^[j] (fun q => preglue (gaugeTransform e h (d.rep b))
                (fun q => A (q + r)) (fun q => gaugeTransform (F x.1 q) h (x.2 q))
                (S' n) (q + S' n)) t i) y‖ ≤ ε) →
          ∀ τ, ∀ᶠ n in atTop, u n ∈ E '' Ioi τ) ∧
        (∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ, φ τ (E τ) < φ τ (E τ')) ∧
        ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => φ τ (G (E τ) r)) q 0 ∧
          (s a b O * w b z x = 1 ∧ 0 < q ∨ s a b O * w b z x = -1 ∧ q < 0))
    (hafter : ∀ b, ∀ x ∈ exceptionalSolutions H K T c F d a b, ∀ O ∈ trajectoryOrbits d b z,
      ∃ (E : ℝ → parametrisedModuli H K T c F d a z) (Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ]))
        (φ : ℝ → parametrisedModuli H K T c F d a z → ℝ) (τ₀ : ℝ) (A : ℝ → Form M)
        (h g : M → ℍ[ℝ]),
        (A, h) ∈ indexOneTrajectories d b z ∧ translationOrbit A = O ∧ g ∈ gaugeGroup M ∧
        IsPathSolution e (F x.1) (contractionGradient H K T c x.1) (d.rep a)
          (gaugeTransform e g (d.rep b)) x.2 ∧
        ContinuousOn E (Ici τ₀) ∧
        (∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e g (d.rep b)) x.2
          (fun r => gaugeTransform e g (A r)) τ (t - τ) i y) ∧
        (∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε) ∧
        Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1) ∧
        (∃ η > 0, ∃ τ₁, ∀ τ, τ₁ ≤ τ → ∀ τ', τ < τ' → τ' ≤ τ + η → E τ ≠ E τ') ∧
        (∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S S' : ℕ → ℝ) (r : ℝ),
          Tendsto (fun n => (u n).1.1) atTop (𝓝 x.1) → Tendsto S atTop atTop →
          (∀ ε > 0, ∀ᶠ n in atTop, ∀ q, ‖(u n).1.2 q - Q (S n) q‖ ≤ ε) →
          Tendsto S' atTop atTop →
          (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
            (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
              e.iteratedDeriv v (formVelocity^[j] (fun q => preglue (gaugeTransform e g (d.rep b))
                x.2 (fun q => gaugeTransform e g (A (q + r))) (S' n) (q - S' n)) t i) y‖ ≤ ε) →
          ∀ τ, ∀ᶠ n in atTop, u n ∈ E '' Ioi τ) ∧
        (∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ, φ τ (E τ) < φ τ (E τ')) ∧
        ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => φ τ (G (E τ) r)) q 0 ∧
          (w a b x * s b z O = 1 ∧ 0 < q ∨ w a b x * s b z O = -1 ∧ q < 0))
    (hsplit : ∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M),
      ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
      (∃ t, L t ≠ d.rep a) → IsFlowLine P π (d.rep a) η L →
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) η
        (gaugeTransform e k (d.rep z)) L' →
      (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
        (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
          e.iteratedDeriv v (formVelocity^[j]
            (fun q => preglue η L L' (S n / 2) (q + S n / 2)) t i) y‖ ≤ ε) →
      ∃ b, ∃ h ∈ gaugeGroup M, η = gaugeTransform e h (d.rep b) ∧ HasIndexOne P π L ∧
        (r₀, fun t => gaugeTransform (F r₀ t) (fun y => star (h y)) (L' t)) ∈
          exceptionalSolutions H K T c F d b z)
    (hsplit' : ∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M),
      ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
      (∃ t, L' t ≠ gaugeTransform e k (d.rep z)) →
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) (d.rep a) η L →
      IsFlowLine P π η (gaugeTransform e k (d.rep z)) L' →
      (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
        (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
          e.iteratedDeriv v (formVelocity^[j]
            (fun q => preglue η L L' (S n / 2) (q - S n / 2)) t i) y‖ ≤ ε) →
      ∃ b, ∃ h ∈ gaugeGroup M, η = gaugeTransform e h (d.rep b) ∧
        (r₀, L) ∈ exceptionalSolutions H K T c F d a b ∧
        HasIndexOne P π fun t => gaugeTransform e (fun y => star (h y)) (L' t)) :
    ∃ (f : (Σ b, exceptionalSolutions H K T c F d a b × trajectoryOrbits d b z) ⊕
          (Σ b, trajectoryOrbits d a b × exceptionalSolutions H K T c F d b z) →
        ℝ → parametrisedModuli H K T c F d a z)
      (φ : _ → ℝ → parametrisedModuli H K T c F d a z → ℝ) (τ₀ : ℝ),
      (∀ i, ContinuousOn (f i) (Ici τ₀)) ∧ (∀ i, InjOn (f i) (Ici τ₀)) ∧
      (∀ i, ∀ S, IsCompact S → ∀ᶠ τ in atTop, f i τ ∉ S) ∧
      (Pairwise fun i j => ∃ τ, Disjoint (f i '' Ici τ) (f j '' Ici τ)) ∧
      (∀ i, ∃ l ∈ Ioo (0 : ℝ) 1, Tendsto (fun τ => (f i τ).1.1) atTop (𝓝 l)) ∧
      (∀ i, ∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ, φ i τ (f i τ) < φ i τ (f i τ')) ∧
      (∀ i, ∀ᶠ τ in atTop, ∃ q,
        HasDerivAt (fun r => φ i τ (G (f i τ) r)) q 0 ∧
          (Sum.elim (fun p => w a p.1 p.2.1.1 * s p.1 z p.2.2.1)
              (fun p => s a p.1 p.2.1.1 * w p.1 z p.2.2.1) i = 1 ∧ 0 < q ∨
            Sum.elim (fun p => w a p.1 p.2.1.1 * s p.1 z p.2.2.1)
              (fun p => s a p.1 p.2.1.1 * w p.1 z p.2.2.1) i = -1 ∧ q < 0)) ∧
      (∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M),
        ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M,
        Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
        (∃ t, L t ≠ d.rep a) → IsFlowLine P π (d.rep a) η L →
        IsPathSolution e (F r₀) (contractionGradient H K T c r₀) η
          (gaugeTransform e k (d.rep z)) L' →
        (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
          (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv v (formVelocity^[j]
              (fun q => preglue η L L' (S n / 2) (q + S n / 2)) t i) y‖ ≤ ε) →
        ∀ τ, τ₀ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ) ∧
      ∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M),
        ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M,
        Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
        (∃ t, L' t ≠ gaugeTransform e k (d.rep z)) →
        IsPathSolution e (F r₀) (contractionGradient H K T c r₀) (d.rep a) η L →
        IsFlowLine P π η (gaugeTransform e k (d.rep z)) L' →
        (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
          (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv v (formVelocity^[j]
              (fun q => preglue η L L' (S n / 2) (q - S n / 2)) t i) y‖ ≤ ε) →
        ∀ τ, τ₀ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ := by
  have : ∀ b b', Finite (exceptionalSolutions H K T c F d b b') := fun b b' => (hW b b').to_subtype
  have : ∀ b b', Finite (trajectoryOrbits d b b') := fun b b' => (hO b b').to_subtype
  set I := Σ b, trajectoryOrbits d a b × exceptionalSolutions H K T c F d b z
  set J := Σ b, exceptionalSolutions H K T c F d a b × trajectoryOrbits d b z
  choose E₁ Q₁ φ₁ τ₁ A₁ h₁ hA₁ hO₁ hc₁ hQ₁ hEQ₁ hl₁ hs₁ hu₁ hlt₁ hd₁ using fun i : I =>
    hbefore i.1 i.2.1.1 i.2.1.2 i.2.2.1 i.2.2.2
  choose E₂ Q₂ φ₂ τ₂ A₂ h₂ g₂ hA₂ hO₂ hg₂ hx₂ hc₂ hQ₂ hEQ₂ hl₂ hs₂ hu₂ hlt₂ hd₂ using
    fun i : J => hafter i.1 i.2.1.1 i.2.1.2 i.2.2.1 i.2.2.2
  set v : parametrisedModuli H K T c F d a z → C(ℝ × M, Fin 3 → ℍ[ℝ]) := fun x => x.1.2
  have hv : Continuous v := continuous_snd.comp continuous_subtype_val
  have hpar : Continuous fun x : parametrisedModuli H K T c F d a z => x.1.1 :=
    continuous_fst.comp continuous_subtype_val
  choose g₀ hg₀ hsol₁ using fun i : I => i.2.2.2.2
  -- the pieces as paths of slices
  choose p₁ hp₁c hp₁ using fun i : I => exists_curry_eq (hA₁ i).2.1.2.1
  choose q₁ hq₁c hq₁ using fun i : I =>
    exists_curry_eq (isSmoothPath_gaugeTransform_frame (hF i.2.2.1.1) (hA₁ i).1 (hsol₁ i).1.2.1)
  choose q₂ hq₂c hq₂ using fun i : J => exists_curry_eq (hx₂ i).2.1
  choose p₂ hp₂c hp₂ using fun i : J => exists_curry_eq
    (isSmoothPath_gaugeTransform_frame (e := e) (G := fun _ => e)
      (fun a b => (contMDiff_transition e e a b).comp contMDiff_snd) (hg₂ i) (hA₂ i).2.1.2.1)
  obtain ⟨ρa, hρa⟩ : ∃ q : C(M, Fin 3 → ℍ[ℝ]), ∀ y i, q y i = d.rep a i y :=
    ⟨⟨_, continuous_pi fun i => ((isConnection_rep d a) i).1.continuous⟩, fun _ _ => rfl⟩
  have hne₁ : ∀ i : I, a ≠ i.1 := fun i => hne _ _ ⟨_, i.2.1.2⟩
  have hne₂ : ∀ i : J, i.1 ≠ z := fun i => hne _ _ ⟨_, i.2.2.2⟩
  -- the limits at fixed times
  have hlim₁ : ∀ i t, Tendsto (fun τ => (v (E₁ i τ)).curry t) atTop (𝓝 (q₁ i t)) := fun i t =>
    tendsto_curry_of_eventually_eq (hEQ₁ i) ((eventually_ge_atTop (1 - t)).mono fun τ hτ y =>
      funext fun k => by
        rw [hQ₁, hq₁, preglue_of_ge _ _ _ τ (by linarith), add_sub_cancel_right])
  have hlim₂ : ∀ i t, Tendsto (fun τ => (v (E₂ i τ)).curry t) atTop (𝓝 (q₂ i t)) := fun i t =>
    tendsto_curry_of_eventually_eq (hEQ₂ i) ((eventually_ge_atTop (t + 1)).mono fun τ hτ y =>
      funext fun k => by
        rw [hQ₂, hq₂, preglue_of_le _ _ _ τ (by linarith), sub_add_cancel])
  -- the moving times
  have hmov₁ : ∀ i K, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t ≤ K,
      dist ((v (E₁ i τ)).curry (1 * (t + -2 * τ))) (p₁ i t) ≤ ε := fun i K ε hε =>
    eventually_dist_curry_le (hEQ₁ i) (S := Iic K) (τ := fun τ t => 1 * (t + -2 * τ))
      ((eventually_ge_atTop (K + 1)).mono fun τ hτ t ht y => funext fun k => by
        rw [hQ₁, hp₁, one_mul, preglue_of_le _ _ _ τ (by linarith [mem_Iic.1 ht]),
          show t + -2 * τ + τ + τ = t by ring]) hε
  have hmov₂ : ∀ i K, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t ≤ K,
      dist ((v (E₂ i τ)).curry (-1 * (t + -2 * τ))) (p₂ i (-t)) ≤ ε := fun i K ε hε =>
    eventually_dist_curry_le (hEQ₂ i) (S := Iic K) (τ := fun τ t => -1 * (t + -2 * τ))
      (p := fun t => p₂ i (-t))
      ((eventually_ge_atTop (K + 1)).mono fun τ hτ t ht y => funext fun k => by
        rw [hQ₂, hp₂, preglue_of_ge _ _ _ τ (by linarith [mem_Iic.1 ht]),
          show -1 * (t + -2 * τ) - τ - τ = -t by ring]) hε
  have hbot₁ : ∀ i, Tendsto (p₁ i) atBot (𝓝 ρa) := fun i => tendsto_curry_of_norm_sub_le
    (fun _ h => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
      (hA₁ i).2.1.2.2.2.1 h) (hp₁ i) hρa
  have hcz : ∀ i : J, IsConnection (gaugeTransform e (h₂ i) (d.rep z)) := fun i =>
    isConnection_gaugeTransform e (hA₂ i).1 (isConnection_rep d z)
  have hflow₂ : ∀ i : J, IsFlowLine P π (gaugeTransform e (g₂ i) (d.rep i.1))
      (gaugeTransform e (g₂ i) (gaugeTransform e (h₂ i) (d.rep z)))
      fun t => gaugeTransform e (g₂ i) (A₂ i t) := fun i =>
    isFlowLine_gaugeTransform (hg₂ i) (isConnection_rep d _) (hcz i) (hA₂ i).2.1
  choose ρz hρz using fun i : J => (⟨⟨_, continuous_pi fun k =>
      ((isConnection_gaugeTransform e (hg₂ i) (hcz i)) k).1.continuous⟩, fun _ _ => rfl⟩ :
    ∃ q : C(M, Fin 3 → ℍ[ℝ]), ∀ y k,
      q y k = gaugeTransform e (g₂ i) (gaugeTransform e (h₂ i) (d.rep z)) k y)
  have hbot₂ : ∀ i, Tendsto (fun t => p₂ i (-t)) atBot (𝓝 (ρz i)) := fun i =>
    (tendsto_curry_of_norm_sub_le (fun _ h => eventually_norm_sub_le_of_isExpSmall
      (Ici_mem_atTop 0) tendsto_abs_atTop_atTop (hflow₂ i).2.2.2.2 h) (hp₂ i) (hρz i)).comp
      tendsto_neg_atBot_atTop
  -- the trajectories move
  have hmove₁ : ∀ i, ∃ t, p₁ i t ≠ ρa := fun i => by
    by_contra hcon
    push Not at hcon
    refine hne₁ i (eq_of_gaugeTransform_rep_eq d (hA₁ i).1 (funext fun k => funext fun y =>
      tendsto_nhds_unique (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
        (hA₁ i).2.1.2.2.2.2 k y) (tendsto_const_nhds.congr fun t => ?_))).symm
    rw [← hp₁ i t y k, hcon t, hρa]
  have hmove₂ : ∀ i, ∃ t, p₂ i (-t) ≠ ρz i := fun i => by
    by_contra hcon
    push Not at hcon
    refine hne₂ i (eq_of_gauge_reps_eq d (hg₂ i) (mul_mem_gaugeGroup (hA₂ i).1 (hg₂ i)) ?_)
    rw [gaugeTransform_mul e (hA₂ i).1 (hg₂ i)]
    funext k y
    refine tendsto_nhds_unique (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
      (hflow₂ i).2.2.2.1 k y) (tendsto_const_nhds.congr fun t => ?_)
    rw [← hp₂ i t y k, ← neg_neg t, hcon (-t), hρz]
  -- injective far out
  have hinj₁ : ∀ i, ∃ τ', InjOn (E₁ i) (Ici τ') := fun i => by
    obtain ⟨η, hη, τ', hτ'⟩ := hs₁ i
    exact exists_injOn_of_moved (v := v) 1 (κ := -2) (by norm_num) hη hτ' (hbot₁ i) (hmove₁ i)
      (hmov₁ i)
  have hinj₂ : ∀ i, ∃ τ', InjOn (E₂ i) (Ici τ') := fun i => by
    obtain ⟨η, hη, τ', hτ'⟩ := hs₂ i
    exact exists_injOn_of_moved (v := v) (-1) (κ := -2) (by norm_num) hη hτ' (hbot₂ i) (hmove₂ i)
      (hmov₂ i)
  choose σ₁ hσ₁ using hinj₁
  choose σ₂ hσ₂ using hinj₂
  obtain ⟨τ₀, hτ₀⟩ := Finite.exists_le (Sum.elim (fun i : J => max (τ₂ i) (σ₂ i))
    fun i : I => max (τ₁ i) (σ₁ i))
  refine ⟨Sum.elim E₂ E₁, Sum.elim φ₂ φ₁, τ₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact (hc₂ i).mono (Ici_subset_Ici.2 ((le_max_left _ _).trans (hτ₀ (.inl i))))
    · exact (hc₁ i).mono (Ici_subset_Ici.2 ((le_max_left _ _).trans (hτ₀ (.inr i))))
  · rintro (i | i)
    · exact (hσ₂ i).mono (Ici_subset_Ici.2 ((le_max_right _ _).trans (hτ₀ (.inl i))))
    · exact (hσ₁ i).mono (Ici_subset_Ici.2 ((le_max_right _ _).trans (hτ₀ (.inr i))))
  · -- the limits have other ends than the points
    rintro (i | i) S hS
    · refine eventually_notMem_of_limits hv (hlim₂ i) (fun x => ?_) hS
      obtain ⟨B, g, hg, hB, -, hxB⟩ := x.2.2
      by_contra hcon
      push Not at hcon
      refine hne₂ i (eq_of_gauge_reps_eq d (hg₂ i) hg (funext fun k => funext fun y =>
        tendsto_nhds_unique (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
          (hx₂ i).2.2.2.2 k y) ((tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
          hB.2.2.2.2 k y).congr fun t => ?_)))
      rw [← hxB, ← hq₂ i t y k, ← hcon t]
      rfl
    · refine eventually_notMem_of_limits hv (hlim₁ i) (fun x => ?_) hS
      obtain ⟨B, g, -, hB, -, hxB⟩ := x.2.2
      by_contra hcon
      push Not at hcon
      refine hne₁ i (eq_of_gaugeTransform_rep_eq d (hA₁ i).1 (funext fun k => funext fun y =>
        tendsto_nhds_unique ((tendsto_gaugeTransform_apply e (h₁ i) (tendsto_of_isExpSmall
          (Iic_mem_atBot 0) tendsto_abs_atBot_atTop (hsol₁ i).1.2.2.2.1 k y)).congr'
          ((eventually_le_atBot (-|R|)).mono fun t ht => ?_))
          (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
            hB.2.2.2.1 k y))).symm
      have hFt := hFT i.2.2.1.1 t ((le_abs_self R).trans ((le_neg.2 ht).trans (neg_le_abs t)))
      refine (congrArg (fun f => gaugeTransform f (h₁ i) (i.2.2.1.2 t) k y) hFt.symm).trans ?_
      rw [← hxB, ← hq₁ i t y k, ← hcon t]
      rfl
  · have hpieces : ∀ i j : I, i.2.2.1.1 = j.2.2.1.1 →
        (∀ t, q₁ i t = q₁ j t) → i.1 = j.1 ∧ i.2.2.1.2 = j.2.2.1.2 := fun i j hr hq => by
      refine eq_of_gaugeTransform_solution_eq (F := fun _ => F i.2.2.1.1) (R := R)
        (fun t => hFT _ t) (hA₁ i).1 (hA₁ j).1 (hsol₁ i).1.2.2.2.1 (hsol₁ j).1.2.2.2.1
        fun t => funext fun k => funext fun y => ?_
      conv_rhs => rw [hr, ← hq₁ j t y k, ← hq t, hq₁]
    have hcross : ∀ (i : I) (j : J), ∃ τ, Disjoint (E₁ i '' Ici τ) (E₂ j '' Ici τ) := fun i j => by
      obtain ⟨t, ht⟩ : ∃ t, q₁ i t ≠ q₂ j t := by
        by_contra hcon
        push Not at hcon
        refine hne₁ i (eq_of_gaugeTransform_rep_eq d (hA₁ i).1 (funext fun k => funext fun y =>
          tendsto_nhds_unique ((tendsto_gaugeTransform_apply e (h₁ i) (tendsto_of_isExpSmall
            (Iic_mem_atBot 0) tendsto_abs_atBot_atTop (hsol₁ i).1.2.2.2.1 k y)).congr'
            ((eventually_le_atBot (-|R|)).mono fun t ht => ?_))
            (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
              (hx₂ j).2.2.2.1 k y))).symm
        have hFt := hFT i.2.2.1.1 t ((le_abs_self R).trans ((le_neg.2 ht).trans (neg_le_abs t)))
        refine (congrArg (fun f => gaugeTransform f (h₁ i) (i.2.2.1.2 t) k y) hFt.symm).trans ?_
        rw [← hq₁ i t y k, hcon t, hq₂]
      exact exists_disjoint_of_tendsto (fun x => (v x).curry t) (hlim₁ i t) (hlim₂ j t) ht
    rintro (i | i) (j | j) hij
    · by_cases hr : i.2.1.1.1 = j.2.1.1.1
      swap
      · exact exists_disjoint_of_tendsto (fun x => x.1.1) (hl₂ i) (hl₂ j) hr
      by_cases hq : ∀ t, q₂ i t = q₂ j t
      swap
      · obtain ⟨t, ht⟩ := not_forall.1 hq
        exact exists_disjoint_of_tendsto (fun x => (v x).curry t) (hlim₂ i t) (hlim₂ j t) ht
      obtain ⟨b, ⟨⟨r, L⟩, hx⟩, O⟩ := i
      obtain ⟨b', ⟨⟨r', L'⟩, hx'⟩, O'⟩ := j
      obtain rfl : r = r' := hr
      have hLL : L = L' := funext fun t => funext fun k => funext fun y =>
        (hq₂ ⟨b, ⟨(r, L), hx⟩, O⟩ t y k).symm.trans
          ((congrArg (fun q : C(M, Fin 3 → ℍ[ℝ]) => q y k) (hq t)).trans (hq₂ _ t y k))
      subst hLL
      set i : J := ⟨b, ⟨(r, L), hx⟩, O⟩ with hidef
      set j : J := ⟨b', ⟨(r, L), hx'⟩, O'⟩ with hjdef
      have hend : gaugeTransform e (g₂ i) (d.rep b) = gaugeTransform e (g₂ j) (d.rep b') :=
        funext fun k => funext fun y => tendsto_nhds_unique
          (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop (hx₂ i).2.2.2.2 k y)
          (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop (hx₂ j).2.2.2.2 k y)
      obtain rfl : b = b' := eq_of_gauge_reps_eq d (hg₂ i) (hg₂ j) hend
      have hgg := gaugeTransform_eq_of_rep_eq d (hg₂ i) (hg₂ j) hend
      by_cases hz : ρz i = ρz j
      swap
      · exact exists_disjoint_of_moved_ends (v := v) (-1) (κ := -2) (hbot₂ i) (hbot₂ j) hz
          (hmov₂ i) (hmov₂ j)
      refine exists_disjoint_of_moved (v := v) (-1) (κ := -2) ((hp₂c j).comp continuous_neg)
        (hbot₂ i) (hz ▸ hbot₂ j) (hmove₂ i) (hz ▸ hmove₂ j) (hmov₂ i) (hmov₂ j) ?_
      rintro ⟨c', hc'⟩
      have hAA : A₂ i = fun t => A₂ j (t + -c') := funext₃ fun t k y => by
        have h1 : gaugeTransform e (g₂ i) (A₂ i t) = gaugeTransform e (g₂ i) (A₂ j (t + -c')) := by
          funext k y
          rw [hgg e (A₂ j (t + -c')), ← hp₂ i t y k, ← hp₂ j _ y k,
            show t + -c' = -(-t + c') by ring]
          have h := congrArg (fun q : C(M, Fin 3 → ℍ[ℝ]) => q y k) (hc' (-t))
          simpa only [Function.comp_apply, neg_neg] using h
        have h2 := congrArg (gaugeTransform e fun x => star (g₂ i x)) h1
        rw [gaugeTransform_star_gaugeTransform (hg₂ i),
          gaugeTransform_star_gaugeTransform (hg₂ i)] at h2
        rw [h2]
      refine hij (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subtype.ext ?_)))))
      show O.1 = O'.1
      rw [← hO₂ i, ← hO₂ j, hAA, translationOrbit_comp_add]
    · obtain ⟨τ, hτ⟩ := hcross j i
      exact ⟨τ, hτ.symm⟩
    · exact hcross i j
    · by_cases hr : i.2.2.1.1 = j.2.2.1.1
      swap
      · exact exists_disjoint_of_tendsto (fun x => x.1.1) (hl₁ i) (hl₁ j) hr
      by_cases hq : ∀ t, q₁ i t = q₁ j t
      swap
      · obtain ⟨t, ht⟩ := not_forall.1 hq
        exact exists_disjoint_of_tendsto (fun x => (v x).curry t) (hlim₁ i t) (hlim₁ j t) ht
      obtain ⟨hb, hL⟩ := hpieces i j hr hq
      refine exists_disjoint_of_moved (v := v) 1 (κ := -2) (hp₁c j) (hbot₁ i) (hbot₁ j)
        (hmove₁ i) (hmove₁ j) (hmov₁ i) (hmov₁ j) ?_
      rintro ⟨c', hc'⟩
      have hAA : A₁ i = fun t => A₁ j (t + c') := funext fun t => funext fun k => funext fun y => by
        exact (hp₁ i t y k).symm.trans ((congrArg (fun q : C(M, Fin 3 → ℍ[ℝ]) => q y k)
          (hc' t)).trans (hp₁ j _ y k))
      have hOO : translationOrbit (A₁ i) = translationOrbit (A₁ j) := by
        rw [hAA, translationOrbit_comp_add]
      rw [hO₁, hO₁] at hOO
      obtain ⟨b, O, x⟩ := i
      obtain ⟨b', O', x'⟩ := j
      obtain rfl : b = b' := hb
      exact hij (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq
        (Prod.ext (Subtype.ext hOO) (Subtype.ext (Prod.ext hr hL))))))
  · rintro (i | i)
    · exact ⟨_, i.2.1.2.1, hl₂ i⟩
    · exact ⟨_, i.2.2.2.1, hl₁ i⟩
  · rintro (i | i)
    exacts [hlt₂ i, hlt₁ i]
  · rintro (i | i)
    exacts [hd₂ i, hd₁ i]
  · intro u S L L' r₀ hr₀ η hη k hk hu hS hmove hL hL' hnear τ _
    obtain ⟨b, hh, hhG, rfl, hone, hx⟩ := hsplit u S L L' r₀ hr₀ η hη k hk hu hS hmove hL hL' hnear
    have hmem : (L, hh) ∈ indexOneTrajectories d a b := ⟨hhG, hL, hone⟩
    set i : I := ⟨b, ⟨translationOrbit L, mem_trajectoryOrbits_iff.2 ⟨(L, hh), hmem, rfl⟩⟩, ⟨_, hx⟩⟩
    obtain ⟨⟨r, hr⟩, hgk⟩ := exists_translate_of_orbit_eq d (hA₁ i) hmem (hO₁ i).symm
    have hback : (fun t => gaugeTransform (F r₀ t) (h₁ i) (i.2.2.1.2 t)) = L' := funext fun t => by
      rw [← hgk]
      simpa using gaugeTransform_star_gaugeTransform (e := F r₀ t) (star_mem_gaugeGroup hhG) (L' t)
    rw [hgk e (d.rep b)] at hnear
    have hS₂ : Tendsto (fun n => S n / 2) atTop atTop := hS.atTop_div_const two_pos
    have hjets : ∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t m y, ‖e.iteratedDeriv v
        (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t m) y -
          e.iteratedDeriv v (formVelocity^[j] (fun q =>
            preglue (gaugeTransform e (h₁ i) (d.rep b)) (fun q => A₁ i (q + r))
              (fun q => gaugeTransform (F r₀ q) (h₁ i) (i.2.2.1.2 q))
              (S n / 2) (q + S n / 2)) t m) y‖ ≤ ε := by
      rw [hback]
      simpa only [← hr] using hnear
    refine (hu₁ i u (fun n => S n / 2 + r / 2) (fun n => S n / 2) r hu
      (tendsto_atTop_add_const_right _ _ hS₂) (fun ε hε => ?_) hS₂ hjets τ).mono
      fun n hn => mem_iUnion.2 ⟨.inr i, hn⟩
    have hLexp := (isPathSolution_gaugeTransform (hF r₀) (hFT r₀) (hA₁ i).1
      (fun t B hB => contractionGradient_gaugeTransform H K T c (hA₁ i).1 r₀ t hB)
      (isConnection_rep d b) (isConnection_gaugeTransform e (hg₀ i) (isConnection_rep d z))
      (hsol₁ i).1).2.2.2.1
    filter_upwards [hjets 0 [] (ε / 2) (half_pos hε), hS₂.eventually
      (eventually_norm_preglue_shift_sub_le (β := gaugeTransform e (h₁ i) (d.rep b)) (A := A₁ i)
        (A' := fun q => gaugeTransform (F r₀ q) (h₁ i) (i.2.2.1.2 q))
        (fun _ h => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
          (hA₁ i).2.1.2.2.2.2 h)
        (fun _ h => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
          hLexp h) (r / 2) (r / 2) (half_pos hε))] with n hn hn' ⟨t, y⟩
    refine (pi_norm_le_iff_of_nonneg hε.le).2 fun m => ?_
    have h1 := hn t m y
    simp only [Function.iterate_zero, id_eq] at h1
    have h2 := hn' (t + S n / 2) m y
    simp only [add_halves, sub_self, add_zero] at h2
    rw [Pi.sub_apply, hQ₁, show t + (S n / 2 + r / 2) = t + S n / 2 + r / 2 by ring]
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε
  · intro u S L L' r₀ hr₀ η hη k hk hu hS hmove hL hL' hnear τ _
    obtain ⟨b, hh, hhG, rfl, hx, hone⟩ :=
      hsplit' u S L L' r₀ hr₀ η hη k hk hu hS hmove hL hL' hnear
    have hs := star_mem_gaugeGroup hhG
    have hflow := isFlowLine_gaugeTransform hs
      (isConnection_gaugeTransform e hhG (isConnection_rep d b))
      (isConnection_gaugeTransform e hk (isConnection_rep d z)) hL'
    rw [gaugeTransform_star_gaugeTransform hhG, ← gaugeTransform_mul e hk hs] at hflow
    set L₀ : ℝ → Form M := fun t => gaugeTransform e (fun y => star (hh y)) (L' t)
    have hback : (fun t => gaugeTransform e hh (L₀ t)) = L' := funext fun t => by
      simpa using gaugeTransform_star_gaugeTransform (e := e) hs (L' t)
    have hmem : (L₀, fun y => k y * star (hh y)) ∈ indexOneTrajectories d b z :=
      ⟨mul_mem_gaugeGroup hk hs, hflow, hone⟩
    set i : J := ⟨b, ⟨(r₀, L), hx⟩, ⟨translationOrbit L₀,
      mem_trajectoryOrbits_iff.2 ⟨_, hmem, rfl⟩⟩⟩
    obtain ⟨⟨r, hr⟩, -⟩ := exists_translate_of_orbit_eq d (hA₂ i) hmem (hO₂ i).symm
    have hgk := gaugeTransform_eq_of_rep_eq d hhG (hg₂ i) (funext fun m => funext fun y =>
      tendsto_nhds_unique (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
        hL.2.2.2.2 m y) (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
        (hx₂ i).2.2.2.2 m y))
    rw [← hback] at hnear
    simp only [hgk, hr] at hnear
    have hS₂ : Tendsto (fun n => S n / 2) atTop atTop := hS.atTop_div_const two_pos
    refine (hu₂ i u (fun n => S n / 2 + -(r / 2)) (fun n => S n / 2) r hu
      (tendsto_atTop_add_const_right _ _ hS₂) (fun ε hε => ?_) hS₂ hnear τ).mono
      fun n hn => mem_iUnion.2 ⟨.inl i, hn⟩
    filter_upwards [hnear 0 [] (ε / 2) (half_pos hε), hS₂.eventually
      (eventually_norm_preglue_shift_sub_le (β := gaugeTransform e (g₂ i) (d.rep b)) (A := L)
        (A' := fun q => gaugeTransform e (g₂ i) (A₂ i q))
        (fun _ h => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
          (hx₂ i).2.2.2.2 h)
        (fun _ h => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
          (hflow₂ i).2.2.2.1 h) (-(r / 2)) (r / 2) (half_pos hε))] with n hn hn' ⟨t, y⟩
    refine (pi_norm_le_iff_of_nonneg hε.le).2 fun m => ?_
    have h1 := hn t m y
    simp only [Function.iterate_zero, id_eq] at h1
    have h2 := hn' (t - S n / 2) m y
    simp only [add_neg_cancel, sub_neg_eq_add, add_halves, add_zero] at h2
    rw [Pi.sub_apply, hQ₂, show t - (S n / 2 + -(r / 2)) = t - S n / 2 + r / 2 by ring]
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε

end FarTopology.InstantonClosed

end
