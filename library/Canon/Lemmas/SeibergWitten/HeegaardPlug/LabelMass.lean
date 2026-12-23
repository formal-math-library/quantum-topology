/-
The mass of paths of pairs near a generator that belongs to a Heegaard diagram.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.FloerAnalysis.GenericCurves.FlatTuples
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BoxMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines

/-!
# The mass near a generator

The masses of a sequence of solutions that are near a generator `[x, k]` of a Heegaard diagram on
long intervals of time are bounded at all points on the lines through the surface, outside the plug
and near the short orbit. For there are few zeros on some of these lines, and the mass does not grow
much along the lines.

## Main definition

* `SeibergWitten.HeegaardPlug.PathSequence.IsSteadyOver`: sequences along the lines of one field.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugSequence.isBoundedAt`: the masses are bounded.
* `SeibergWitten.HeegaardPlug.IsLevelSequence.isBoundedAt`: the same for sequences that leave a
  generator.
-/

open Complex EmbeddedContact Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The points of a tuple in both tori are crossings. -/
theorem mem_circleSet_of_mem {S : Type*} [TopologicalSpace S] {g : ℕ} {a b : Fin g → Circle → S}
    {x : SymmetricProductSpace S g}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {p : S}
    (hp : p ∈ points x) : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b :=
  ⟨mem_circleSet_of_mem_torus hx.1 hp, mem_circleSet_of_mem_torus hx.2 hp⟩

/-- Points with the same complex time have the same time up to multiples of `T`. -/
theorem exists_eq_add_mul_of_exp_eq {T h t h' t' : ℝ} (hT : T ≠ 0)
    (h1 : exp (2 * π / T * (h + t * I)) = exp (2 * π / T * (h' + t' * I))) :
    ∃ m : ℤ, t = t' + m * T := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1
  have h2 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT
  have h3 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h4 : (h + t * I : ℂ) = h' + t' * I + m * T * I := by
    field_simp at hm
    linear_combination hm
  exact ⟨m, by simpa using congrArg im h4⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L ε : ℝ} {x : SymmetricProductSpace S g} {k : ℕ}

theorem chartDisc_mono {p : S} {ε ε' : ℝ} (h : ε ≤ ε') : chartDisc p ε ⊆ chartDisc p ε' :=
  image_mono (ball_subset_ball h)

section

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {P : PathSequence o} {n : ℕ}
  {s : ℝ}

theorem PlugField.mem_slice {y : M} {h t : ℝ} (hy : F.winding y = exp (2 * π / T * (h + t * I))) :
    y ∈ F.slice t := by
  refine ⟨Real.exp (2 * π / T * h), (Real.exp_pos _).le, hy.trans ?_⟩
  push_cast
  rw [← exp_add, mul_add]

theorem PlugField.IsFine.notMem_closedBall (hε : F.IsFine ε)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {p q : S}
    (hp : p ∈ points x) (hq : q ∈ chartDisc p (3 * ε)) : q ∉ c.symm '' closedBall 0 1 :=
  disjoint_left.1 (hε.disjoint_basepoint p (mem_circleSet_of_mem hx hp)) hq

/-- On the middle parts of the lines through the surface the zeros are near the points of the
tuple. -/
theorem IsNearLabel.notMem_page (h : IsNearLabel P F ε x k n s) (hε : F.IsFine ε)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {y : S × ℝ}
    (hy : y ∈ F.page.source) (ht : y.2 ∈ Icc (11 / 8) (13 / 8)) (hw : ε ≤ ‖F.winding (F.page y)‖)
    (hp : ∀ p ∈ points x, y.1 ∉ chartDisc p ε) : (s, F.page y) ∉ P.smallSet n := by
  refine h.notMem s (by simp) _ (.inl (.inl (mem_iUnion₂.2 ⟨y.2, ht,
    PlugField.mem_slice (F.winding_page y hy)⟩))) hw fun p hp' q hq t' ht' h1 => hp p hp' ?_
  have h2 := hε.notMem_closedBall hx hp' (chartDisc_mono (by linarith [hε.pos]) hq)
  rwa [F.page.injOn hy (PlugField.mem_page_source_of_mem_Ioo
    (fun h : q = _ => h2 ⟨0, mem_closedBall_self one_pos.le, h.symm⟩) ht') h1]

/-- There are no zeros near the boundary of the tube. -/
theorem IsNearLabel.notMem_short [T2Space S] (h : IsNearLabel P F ε x k n s) (hε : F.IsFine ε)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hct : closedBall 0 1 ⊆ c.target) (hT : 6 < T) (hTi : Irrational T) {p : ℝ × ℂ}
    (hp : F.short.radius / 4 ≤ ‖p.2‖) (hp' : ‖p.2‖ ≤ F.short.radius / 2) :
    (s, F.short p) ∉ P.smallSet n := by
  have hr := F.short.radius_pos
  refine h.notMem s (by simp) _ (.inr ⟨p, hp', rfl⟩) (le_of_not_gt fun h1 => ?_)
    fun p₀ hp₀ q hq t' ht' h1 => PlugField.page_ne_short hT hTi hct (hε.notMem_closedBall hx hp₀
      (chartDisc_mono (by linarith [hε.pos]) hq)) ht' (by linarith) h1.symm
  obtain ⟨p', hp1, hp2⟩ := hε.mem_short _ h1.le
  have hp1' : ‖p'.2‖ < F.short.radius / 4 := hp1
  rw [((F.short.eq_iff p' p (by linarith) (by linarith)).1 hp2).1] at hp1'
  exact hp1'.not_ge hp

end

variable [MeasurableSpace M] [BorelSpace M]

/-- The paths of the sequence `P` are steady on the lines of the field `F` of the plug outside the
plug, near the short orbit, and through the surface at the times in `J`. These are also the lines of
their own fields. -/
structure PathSequence.IsSteadyOver (P : PathSequence o) {thin : Set (S × ℝ)}
    (F : PlugField o ι a b c thin T L) (D : ℝ) (J : Set ℝ) : Prop where
  isLineChart_page : P.IsLineChart D (F.page.restr (univ ×ˢ J))
  isLineChart_back : P.IsLineChart D F.back
  isSteadyAt_short (p : ℝ × ℂ) (hp : ‖p.2‖ < F.short.radius) : P.IsSteadyAt D (F.short p)
  mfderiv_turn (n : ℕ) (q : ℂ × ℝ) (hq : ‖q.1‖ < F.short.radius) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => F.short (F.turn q)) q (0, 1) =
      (P.field n).vector ((P.field n).field (F.short (F.turn q))) (F.short (F.turn q))

namespace PathSequence.IsSteadyOver

variable [T2Space M] [CompactSpace M] {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {D t₀ : ℝ} {P : PathSequence o} {J : Set ℝ}

/-- The mass along the lines in the tube. -/
theorem isBoundedAt_turn (h : P.IsSteadyOver F D J) {w : ℂ} (hw : ‖w‖ < F.short.radius)
    {s : ℝ} (hs : P.IsBoundedAt (F.short (F.turn (w, s)))) (t : ℝ) :
    P.IsBoundedAt (F.short (F.turn (w, t))) := by
  refine PathSequence.IsBoundedAt.of_line (γ := fun s => F.short (F.turn (w, s))) (D := D)
    hs (fun s' _ => .of_forall fun q => ?_) fun s' _ => h.isSteadyAt_short _ ?_
  · have h1 := (F.isLocalDiffeomorphAt_turn (q := (w, q.2)) hw).contMDiffAt.mdifferentiableAt
      (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (fun s : ℝ => (w, s)) q.2
      ((0 : ℝ →L[ℝ] ℂ).prod (.id ℝ ℝ)) := ((hasFDerivAt_const w q.2).prodMk
        (hasFDerivAt_id q.2)).hasMFDerivAt
    rw [← h.mfderiv_turn q.1 (w, q.2) hw]
    exact (h1.hasMFDerivAt.comp q.2 h2).congr_mfderiv
      (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm)
  · exact (F.norm_turn _).trans_lt hw

section

variable [T2Space S] (hε : F.IsFine ε)
  (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (hct : closedBall 0 1 ⊆ c.target) (hT : 6 < T) (hTi : Irrational T)
  (hn : ∀ᶠ n in atTop, ∀ s ∈ Ioo (t₀ - 2) (t₀ + 2), IsNearLabel P F ε x k n s)

include hε hx hct hT hTi hn

/-- The mass near the short orbit. -/
theorem isBoundedAt_short (h : P.IsSteadyOver F D J) {p : ℝ × ℂ}
    (hp : ‖p.2‖ ≤ F.short.radius / 4) : P.IsBoundedAt (F.short p) := by
  have hr := F.short.radius_pos
  obtain ⟨⟨w, s⟩, rfl⟩ := F.turnDiffeomorph.surjective p
  change ‖(F.turn (w, s)).2‖ ≤ _ at hp
  rw [F.norm_turn] at hp
  refine h.isBoundedAt_turn (hp.trans_lt (by linarith)) (s := 0) ?_ s
  have hU : IsOpen {q : ℂ × ℝ | ‖q.1‖ < F.short.radius ∧ |q.2| < 1 / 2} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  refine PathSequence.isBoundedAt_of_discDensity (f := fun q => F.short (F.turn q)) (D := D)
    (R₀ := F.short.radius / 4) (R := F.short.radius / 2) (δ := 1 / 4) (C := k) hU
    F.injOn_turn (fun q hq => F.isLocalDiffeomorphAt_turn hq.1) (fun q hq => ?_)
    (fun q hq => h.isSteadyAt_short _ ((F.norm_turn q).trans_lt hq.1)) (by norm_num)
    (fun q hq => ⟨?_, ?_⟩) t₀ (by positivity) (by linarith) ?_ ?_ hp
  · filter_upwards [tendsto_snd.eventually (hU.mem_nhds hq)] with r hr
      using h.mfderiv_turn r.1 r.2 hr.1
  · exact (mem_closedBall_zero_iff.1 hq.1).trans_lt (by linarith)
  · exact (abs_le.2 hq.2).trans_lt (by norm_num)
  · filter_upwards [hn] with n hn t ht q hq hq'
    exact (hn t ht).notMem_short hε hx hct hT hTi (by rwa [F.norm_turn])
      (by rw [F.norm_turn]; exact mem_closedBall_zero_iff.1 hq.1)
  · filter_upwards [hn] with n hn t ht
    rw [← (hn t ht).integral_short]
    simp [PlugField.turn]

/-- The mass where the complex time is small. -/
theorem isBoundedAt_of_norm_winding_le (h : P.IsSteadyOver F D J) {y : M}
    (hy : ‖F.winding y‖ ≤ ε) : P.IsBoundedAt y := by
  obtain ⟨p, hp, rfl⟩ := hε.mem_short _ hy
  exact h.isBoundedAt_short hε hx hct hT hTi hn (le_of_lt hp)

/-- The mass outside the plug. -/
theorem isBoundedAt_back (h : P.IsSteadyOver F D J) {q : ℂ × ℝ}
    (hq : q ∈ F.back.source) : P.IsBoundedAt (F.back q) := by
  obtain ⟨w, t⟩ := q
  have hb := F.back_source
  have h3 : (w, (3 : ℝ)) ∈ F.back.source := by
    rw [hb]
    exact ⟨⟨by norm_num, by linarith⟩, fun h => by norm_num at h⟩
  refine h.isLineChart_back.isBoundedAt_line (s := 3) (fun s hs => ?_) ?_
  · rw [hb] at hq ⊢
    have h1 : t ∈ Ioo (1 / 2) (T + 1 / 2) := hq.1
    obtain h2 | h2 := mem_uIcc.1 hs
    · exact ⟨⟨by linarith, h2.2.trans_lt h1.2⟩, fun h3 : s ≤ 5 / 2 => by linarith⟩
    · exact ⟨⟨h1.1.trans_le h2.1, by linarith⟩, fun h3 => hq.2 (h2.1.trans h3)⟩
  obtain h1 | h1 := le_or_gt ‖F.winding (F.back (w, 3))‖ ε
  · exact h.isBoundedAt_of_norm_winding_le hε hx hct hT hTi hn h1
  have hV : {q : ℂ × ℝ | ε < ‖F.winding (F.back q)‖ ∧ q.2 ∈ Ioo (11 / 4) (13 / 4) ∧
      q ∈ F.back.source} ∈ 𝓝 (w, (3 : ℝ)) := by
    filter_upwards [(F.contMDiff_winding.continuous.continuousAt.comp
      (F.back.continuousAt h3)).norm.eventually_const_lt h1, F.back.open_source.mem_nhds h3,
      (isOpen_Ioo.preimage continuous_snd).mem_nhds (x := (w, (3 : ℝ))) (s := Prod.snd ⁻¹'
        Ioo (11 / 4) (13 / 4)) ⟨by norm_num, by norm_num⟩] with q h4 h5 h6 using ⟨h4, h6, h5⟩
  refine h.isLineChart_back.isBoundedAt_of_notMem t₀ h3 hV ?_
  filter_upwards [hn] with n hn t ht y ⟨hy, hy', hyb⟩
  refine (hn t ht).notMem t (by simp) _ (.inl (.inr (mem_iUnion₂.2 ⟨y.2, Ioo_subset_Icc_self hy',
    PlugField.mem_slice (F.winding_back y hyb)⟩))) hy.le fun p₀ hp₀ q hq t' ht' h4 => ?_
  have h5 := hε.notMem_closedBall hx hp₀ (chartDisc_mono (by linarith [hε.pos]) hq)
  have h6 := F.winding_page (q, t') (PlugField.mem_page_source_of_mem_Ioo
    (fun h : q = _ => h5 ⟨0, mem_closedBall_self one_pos.le, h.symm⟩) ht')
  rw [← h4, F.winding_back y hyb] at h6
  obtain ⟨m, hm⟩ := exists_eq_add_mul_of_exp_eq (by linarith) h6
  have h7 : (0 : ℝ) < m := pos_of_mul_pos_left (b := T) (by linarith [ht'.2, hy'.1]) (by linarith)
  have h8 : (1 : ℝ) ≤ m := by exact_mod_cast h7
  nlinarith [ht'.1, hy'.2]

/-- The mass in the tube about the short orbit. -/
theorem isBoundedAt_tube (h : P.IsSteadyOver F D J) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < F.short.radius) : P.IsBoundedAt (F.short p) := by
  obtain ⟨⟨w, s⟩, rfl⟩ := F.turnDiffeomorph.surjective p
  change ‖(F.turn (w, s)).2‖ < _ at hp
  obtain rfl | hw := eq_or_ne w 0
  · refine h.isBoundedAt_short hε hx hct hT hTi hn ?_
    change ‖(F.turn (0, s)).2‖ ≤ _
    rw [F.norm_turn, norm_zero]
    exact div_nonneg F.short.radius_pos.le (by norm_num)
  rw [F.norm_turn] at hp
  obtain ⟨k₀, hk₀, h1⟩ := F.exists_winding_turn hT hTi
  set z := log (w / k₀)
  have hz : exp z = w / k₀ := exp_log (div_ne_zero hw hk₀)
  refine h.isBoundedAt_turn hp (s := 3 - T / (2 * π) * z.im) ?_ s
  have h2 := F.mem_back _ ⟨T / (2 * π) * z.re, 3⟩ ⟨by norm_num, by linarith⟩
    ((h1 (w, 3 - T / (2 * π) * z.im) hp).trans ?_)
  · rw [← F.back.right_inv h2]
    exact h.isBoundedAt_back hε hx hct hT hTi hn (F.back.map_target h2)
  · have h4 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    have h5 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [mul_div_assoc, ← hz, ← exp_add, mk_eq_add_mul_I]
    congr 1
    push_cast
    field_simp
    linear_combination -(T : ℂ) * re_add_im z

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] (hJ : IsOpen J) (hJ' : Icc (11 / 8) (13 / 8) ⊆ J)
include hJ hJ'

/-- The mass near the lines of the points of the tuple. -/
theorem isBoundedAt_page_of_mem (h : P.IsSteadyOver F D J) {p : S} (hp : p ∈ points x) {z : ℂ}
    (hz : z ∈ closedBall (chartAt ℂ p p) ε) :
    P.IsBoundedAt (F.page ((chartAt ℂ p).symm z, 3 / 2)) := by
  have hε0 := hε.pos
  have hpc := mem_circleSet_of_mem hx hp
  set C := closedBall (0 : ℂ) (2 * ε) ×ˢ Icc (-(1 / 8) : ℝ) (1 / 8)
  have h1 {q : ℂ × ℝ} (hq : q ∈ C) : chartAt ℂ p p + q.1 ∈ ball (chartAt ℂ p p) (3 * ε) := by
    have h2 := mem_closedBall_zero_iff.1 hq.1
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    linarith
  have h2 {q : ℂ × ℝ} (hq : q ∈ C) : (chartAt ℂ p).symm (chartAt ℂ p p + q.1) ∉
      c.symm '' closedBall 0 1 := hε.notMem_closedBall hx hp ⟨_, h1 hq, rfl⟩
  have h3 {q : ℂ × ℝ} (hq : q ∈ C) : 3 / 2 + q.2 ∈ Icc (11 / 8 : ℝ) (13 / 8) :=
    ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have h3' {q : ℂ × ℝ} (hq : q ∈ C) : 3 / 2 + q.2 ∈ Ioo (1 : ℝ) 2 :=
    ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have h4 {q : ℂ × ℝ} (hq : q ∈ C) : lineChart p (3 / 2) q ∈ F.page.source :=
    PlugField.mem_page_source_of_mem_Ioo
      (fun h => h2 hq ⟨0, mem_closedBall_self one_pos.le, h.symm⟩) (h3' hq)
  have h4' {q : ℂ × ℝ} (hq : q ∈ C) :
      lineChart p (3 / 2) q ∈ (F.page.restr (univ ×ˢ J)).source :=
    (F.page.restr_source' _ (isOpen_univ.prod hJ)).ge ⟨h4 hq, trivial, hJ' (h3 hq)⟩
  have h5 := h.isLineChart_page.isBoundedAt_of_discDensity (p := p) (t := 3 / 2) (R₀ := ε)
    (R := 2 * ε) (δ := 1 / 8) (C := 1) (w := z - chartAt ℂ p p) t₀ hε0 (by linarith) (by norm_num)
    (fun q hq => ⟨mem_lineChart_source.2 (hε.ball_subset p hpc (h1 hq)), h4' hq⟩) ?_ ?_
    (mem_closedBall_iff_norm.1 hz)
  · simpa [lineChart_apply] using h5
  · filter_upwards [hn] with n hn t ht q hq hq'
    refine (hn t ht).notMem_page hε hx (h4 hq) (h3 hq) (le_of_not_gt fun h6 => ?_)
      fun p₁ hp₁ h6 => ?_
    · obtain ⟨p', hp', h7⟩ := hε.mem_short _ h6.le
      have h8 : ‖p'.2‖ < F.short.radius / 4 := hp'
      exact PlugField.page_ne_short hT hTi hct (h2 hq) (h3' hq)
        (by linarith [F.short.radius_pos]) h7.symm
    · obtain rfl | h7 := eq_or_ne p₁ p
      · obtain ⟨z', hz', h8⟩ := h6
        have h9 : z' ∈ ball (chartAt ℂ p₁ p₁) (3 * ε) := ball_subset_ball (by linarith) hz'
        rw [(chartAt ℂ p₁).symm.injOn (hε.ball_subset _ hpc h9) (hε.ball_subset _ hpc (h1 hq)) h8,
          mem_ball_iff_norm, add_sub_cancel_left] at hz'
        exact hz'.not_ge hq'
      · exact disjoint_left.1 (hε.disjoint p₁ p (mem_circleSet_of_mem hx hp₁) hpc h7)
          (chartDisc_mono (by linarith) h6) ⟨_, h1 hq, rfl⟩
  · filter_upwards [hn] with n hn t ht
    refine Eq.trans ?_ ((hn t ht).integral_page p hp)
    simp [lineChart_apply]

/-- The mass on the lines through the surface. -/
theorem isBoundedAt_page (h : P.IsSteadyOver F D J) (hJc : J.OrdConnected) {q : S × ℝ}
    (hq : q ∈ F.page.source) (hqJ : q.2 ∈ J) : P.IsBoundedAt (F.page q) := by
  obtain ⟨p, t⟩ := q
  have hJs : (F.page.restr (univ ×ˢ J)).source = F.page.source ∩ univ ×ˢ J :=
    F.page.restr_source' _ (isOpen_univ.prod hJ)
  have h0 : (3 / 2 : ℝ) ∈ J := hJ' ⟨by norm_num, by norm_num⟩
  have hb := F.page_source
  rw [hb] at hq
  obtain ⟨hp, ht, ha, hb'⟩ := hq
  have h3 : (p, (3 / 2 : ℝ)) ∈ F.page.source :=
    PlugField.mem_page_source_of_mem_Ioo hp ⟨by norm_num, by norm_num⟩
  refine h.isLineChart_page.isBoundedAt_line (s := 3 / 2) (fun s hs => hJs.ge ⟨?_, trivial,
    hJc.uIcc_subset h0 hqJ hs⟩) ?_
  · rw [hb]
    have h1 : t ∈ Ioo (3 / 4) (9 / 4) := ht
    obtain h2 | h2 := mem_uIcc.1 hs
    · exact ⟨hp, ⟨by linarith, h2.2.trans_lt h1.2⟩, fun h3 : s ≤ 1 => by linarith,
        fun h3 => hb' (h3.trans h2.2)⟩
    · exact ⟨hp, ⟨h1.1.trans_le h2.1, by linarith⟩, fun h3 => ha (h2.1.trans h3),
        fun h3 : 2 ≤ s => by linarith⟩
  obtain h1 | h1 := le_or_gt ‖F.winding (F.page (p, 3 / 2))‖ ε
  · exact h.isBoundedAt_of_norm_winding_le hε hx hct hT hTi hn h1
  by_cases h2 : ∃ p₀ ∈ points x, p ∈ (chartAt ℂ p₀).symm '' closedBall (chartAt ℂ p₀ p₀) ε
  · obtain ⟨p₀, hp₀, z, hz, rfl⟩ := h2
    exact h.isBoundedAt_page_of_mem hε hx hct hT hTi hn hJ hJ' hp₀ hz
  have hV : {q : S × ℝ | ε < ‖F.winding (F.page q)‖ ∧ q.2 ∈ Ioo (11 / 8) (13 / 8) ∧
      q ∈ F.page.source ∧ ∀ p₀ ∈ points x, q.1 ∉ chartDisc p₀ ε} ∈ 𝓝 (p, (3 / 2 : ℝ)) := by
    have h4 : ∀ᶠ q in 𝓝 p, ∀ p₀ ∈ {p₀ | p₀ ∈ points x}, q ∉ chartDisc p₀ ε := by
      refine (eventually_all_finite (points x).finite_toSet).2 fun p₀ hp₀ => ?_
      have h5 : closedBall (chartAt ℂ p₀ p₀) ε ⊆ (chartAt ℂ p₀).target :=
        (closedBall_subset_ball (by linarith [hε.pos])).trans
          (hε.ball_subset p₀ (mem_circleSet_of_mem hx hp₀))
      filter_upwards [((isCompact_closedBall _ _).image_of_continuousOn
        ((chartAt ℂ p₀).continuousOn_symm.mono h5)).isClosed.isOpen_compl.mem_nhds
          fun h => h2 ⟨p₀, hp₀, h⟩] with q hq hq' using hq (image_mono ball_subset_closedBall hq')
    filter_upwards [(F.contMDiff_winding.continuous.continuousAt.comp
      (F.page.continuousAt h3)).norm.eventually_const_lt h1, F.page.open_source.mem_nhds h3,
      (isOpen_Ioo.preimage continuous_snd).mem_nhds (x := (p, (3 / 2 : ℝ))) (s := Prod.snd ⁻¹'
        Ioo (11 / 8) (13 / 8)) ⟨by norm_num, by norm_num⟩, continuousAt_fst.eventually h4]
      with q h5 h6 h7 h8 using ⟨h5, h7, h6, h8⟩
  refine h.isLineChart_page.isBoundedAt_of_notMem t₀ (hJs.ge ⟨h3, trivial, h0⟩) hV ?_
  filter_upwards [hn] with n hn t ht y ⟨hy, hy', hyb, hyx⟩
  exact (hn t ht).notMem_page hε hx hyb (Ioo_subset_Icc_self hy') hy.le hyx

end

end PathSequence.IsSteadyOver

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {D : ℝ} {P : PathSequence o} [CompactSpace M]

/-- The lines of a sequence for the plug. -/
theorem IsPlugSequence.isSteadyOver (h : IsPlugSequence F A D P) : P.IsSteadyOver (F 0) D univ where
  isLineChart_page := by
    rw [univ_prod_univ, OpenPartialHomeomorph.restr_univ]
    exact h.isLineChart_page
  isLineChart_back := h.isLineChart_back
  isSteadyAt_short p hp := h.isSteadyAt (.inr ⟨p, hp, rfl⟩)
  mfderiv_turn n _ hq := h.mfderiv_turn n hq

variable [T2Space M]

/-- **Near a generator** the masses are bounded at all visible points. -/
theorem IsPlugSequence.isBoundedAt [RiemannSurface S] (h : IsPlugSequence F A D P) {ε : ℝ}
    (hε : (F 0).IsFine ε) (hct : closedBall 0 2 ⊆ c.target) (hT : 6 < T) (hTi : Irrational T)
    {x : SymmetricProductSpace S g}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k : ℕ} {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop atTop)
    (hn : ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 (ρ n), IsNearLabel P (F 0) ε x k n s) {y : M}
    (hy : y ∈ (F 0).visible) : P.IsBoundedAt y := by
  have hS := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hct' := (closedBall_subset_closedBall one_le_two).trans hct
  have hn' : ∀ᶠ n in atTop, ∀ s ∈ Ioo (3 - 2 : ℝ) (3 + 2), IsNearLabel P (F 0) ε x k n s := by
    filter_upwards [hn, hρ.eventually_ge_atTop 5] with n hn hρ s hs
      using hn s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain (hy | hy) | ⟨p, hp, rfl⟩ := hy
  · rw [← (F 0).page.right_inv hy]
    exact h.isSteadyOver.isBoundedAt_page hε hx hct' hT hTi hn' isOpen_univ (subset_univ _)
      ordConnected_univ ((F 0).page.map_target hy) trivial
  · rw [← (F 0).back.right_inv hy]
    exact h.isSteadyOver.isBoundedAt_back hε hx hct' hT hTi hn' ((F 0).back.map_target hy)
  · exact h.isSteadyOver.isBoundedAt_tube hε hx hct' hT hTi hn' hp

/-- The masses of a sequence that leaves a generator. -/
theorem IsLevelSequence.isBoundedAt [RiemannSurface S]
    (h : IsLevelSequence F A D P ε x k) (hD : IsPlugDiagram a b c T) {y : M}
    (hy : y ∈ (F 0).visible) : P.IsBoundedAt y := by
  obtain ⟨ρ, hρ, hn⟩ := h.exists_isNearLabel
  exact h.toIsPlugSequence.isBoundedAt h.isFine hD.closedBall_subset hD.lt hD.irrational
    h.mem_torus hρ hn hy

end SeibergWitten.HeegaardPlug
