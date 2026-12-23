import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Skein.SLnCut.TwistBall
import Canon.Lemmas.Skein.SLnCut.TwistProfile
import Canon.Lemmas.Skein.SLnCut.WallRelations

/-!
# A full turn at a crossing does not change the sum over lifts

On the strand through a crossing, a full turn and back around the crossing and a full turn and
back beside it both differ by a positive twist in a ball off the wall from one and the same web.
By the twist relation they have one sum over lifts, and the second web has that of the web
without turns.

## Main results

* `Skein.SLnCut.isTwistInvariant_of_twist`: for functions with a twist relation.
* `Skein.SLnCut.isTwistInvariant_mk`: for classes of stated webs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle Real

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WebPicture

/-- A full twist on the interval of radius `h` about `p`, in turns. -/
def stepAt (p h x : ℝ) : ℝ :=
  smoothTransition (((x - p) / h + 1) / 2)

/-- A step of a twist is continuous. -/
theorem continuous_stepAt (p h : ℝ) : Continuous (stepAt p h) :=
  smoothTransition.continuous.comp ((((continuous_id.sub continuous_const).div_const h).add
    continuous_const).div_const 2)

/-- Before its interval a step is `0`. -/
theorem stepAt_of_le {p h x : ℝ} (hh : 0 < h) (hx : x ≤ p - h) : stepAt p h x = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  have : (x - p) / h ≤ -1 := by rw [div_le_iff₀ hh]; linarith
  linarith

/-- After its interval a step is `1`. -/
theorem stepAt_of_ge {p h x : ℝ} (hh : 0 < h) (hx : p + h ≤ x) : stepAt p h x = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have : 1 ≤ (x - p) / h := by rw [le_div_iff₀ hh]; linarith
  linarith

/-- Off the interval of a step it is an integer. -/
theorem exists_int_stepAt {p h x : ℝ} (hh : 0 < h) (hx : x ≤ p - h ∨ p + h ≤ x) :
    ∃ k : ℤ, stepAt p h x = k :=
  hx.elim (fun h1 => ⟨0, by simp [stepAt_of_le hh h1]⟩) fun h1 => ⟨1, by simp [stepAt_of_ge hh h1]⟩

/-- Read along either direction the step is a positive twist. -/
theorem sin_cos_stepAt {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h) (p t : ℝ) :
    sin (2 * π * stepAt p h (p + σ * h * t)) = σ * sin (2 * π * smoothTransition ((t + 1) / 2)) ∧
      cos (2 * π * stepAt p h (p + σ * h * t)) = cos (2 * π * smoothTransition ((t + 1) / 2)) := by
  have e : stepAt p h (p + σ * h * t) = smoothTransition ((σ * t + 1) / 2) := by
    rw [stepAt, show (p + σ * h * t - p) / h = σ * t by field_simp; ring]
  rcases hσ with rfl | rfl
  · simp only [one_mul] at e ⊢
    rw [e]
    exact ⟨rfl, rfl⟩
  · rw [e, show (-1 * t + 1) / 2 = 1 - (t + 1) / 2 by ring, Real.smoothTransition_one_sub,
      mul_sub, mul_one, sin_two_pi_sub, cos_two_pi_sub]
    exact ⟨(neg_one_mul _).symm, rfl⟩

/-- A profile of turns: a full turn at `p` and back at `6 u`, each on an interval of radius
`u / 3`. -/
def turnBack (p u x : ℝ) : ℝ :=
  stepAt p (u / 3) x - stepAt (6 * u) (u / 3) x

/-- A profile of turns is continuous. -/
theorem continuous_turnBack (p u : ℝ) : Continuous (turnBack p u) :=
  (continuous_stepAt _ _).sub (continuous_stepAt _ _)

/-- Before the turn and after the turn back the profile is `0`. -/
theorem turnBack_eq_zero {p u x : ℝ} (hu : 0 < u) (hp : p - u / 3 ≤ 6 * u - u / 3)
    (hx : x ≤ p - u / 3 ∨ 6 * u + u / 3 ≤ x) : turnBack p u x = 0 := by
  rw [turnBack]
  rcases hx with h | h
  · rw [stepAt_of_le (by positivity) h, stepAt_of_le (by positivity) (h.trans hp), sub_zero]
  · rw [stepAt_of_ge (by positivity) h, stepAt_of_ge (by positivity) (by linarith), sub_self]

/-- Between the two intervals the profile is `1`. -/
theorem turnBack_eq_one {p u x : ℝ} (hu : 0 < u) (hx : p + u / 3 ≤ x)
    (hx' : x ≤ 6 * u - u / 3) : turnBack p u x = 1 := by
  rw [turnBack, stepAt_of_ge (by positivity) hx, stepAt_of_le (by positivity) hx', sub_zero]

/-- Before the turn back the profile is the step at `p`. -/
theorem turnBack_eq_stepAt {p u x : ℝ} (hu : 0 < u) (hx : x ≤ 6 * u - u / 3) :
    turnBack p u x = stepAt p (u / 3) x := by
  rw [turnBack, stepAt_of_le (p := 6 * u) (by positivity) hx, sub_zero]

/-- The profile that is zero up to `4 u` and then turns back. -/
def turnBackOnly (u x : ℝ) : ℝ :=
  if x ≤ 4 * u then 0 else turnBack (2 * u) u x

/-- Up to `4 u` the profile that only turns back is `0`. -/
theorem turnBackOnly_eq_zero {u x : ℝ} (hx : x ≤ 4 * u) : turnBackOnly u x = 0 :=
  if_pos hx

/-- Off the interval about `p` a turn and back differs from the turn back only by full turns. -/
theorem exists_int_turnBack_sub {p u x : ℝ} (hu : 0 < u) (hp : p = -2 * u ∨ p = 2 * u)
    (hx : x ∉ Icc (p - u) (p + u)) : ∃ k : ℤ, turnBack p u x - turnBackOnly u x = k := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  by_cases h4 : x ≤ 4 * u
  · rw [turnBackOnly_eq_zero h4, sub_zero,
      turnBack_eq_stepAt hu (by linarith)]
    exact exists_int_stepAt (by positivity)
      (hx.imp (fun h => by linarith) fun h => by linarith)
  · refine ⟨0, ?_⟩
    rw [turnBackOnly, if_neg h4, turnBack, turnBack, Int.cast_zero,
      stepAt_of_ge (p := p) (by positivity) (by rcases hp with rfl | rfl <;> linarith),
      stepAt_of_ge (p := 2 * u) (by positivity) (by linarith)]
    ring

section Surface

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S₀] [T2Space S] {n : ℕ}
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o : Manifold.Orientation (𝓡∂ 2) S}
  {pr : S₀ → S} {A : Set S} {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : Coords → S × ℝ}

/-- **Full turns do not change sums over lifts** of a function constant on deformations which
takes a full twist to a scalar multiple. -/
theorem isTwistInvariant_of_twist (hj : IsCutMap pr A) (hjo : o₀.Preserves o pr) (hn : 2 ≤ n)
    (hψ : IsWallChart o A ch ψ) {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {f : FramedWeb (𝓡∂ 2) S₀ n → M}
    (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V') {C : R}
    (hrel : ∀ V : Fin 2 → FramedWeb (𝓡∂ 2) S₀ n,
      FramedWeb.IsBallMove o₀ V ![twist, straight] (fun _ => ∅) → f (V 0) = C • f (V 1)) :
    IsTwistInvariant pr A ψ f := by
  classical
  intro nC nE c e W hp hf hv hT K β θ h q₀ hq₀
  have hF := hψ.isFibreChart
  have hn0 : 0 < n := by omega
  obtain ⟨s, hs⟩ := exists_states hp hf
  have hfinV : W.vertices.Finite := by
    rw [hv]
    exact (finite_range fun x => (endFrame e x).proj).subset fun p hp => hp.2
  have hwall : ∀ q, (ψ q).1 ∈ A → q 0 = 0 := fun q hA => by
    have := (hψ.mem_wall_iff _ (hF.proj_mem_source q)).1 hA
    rw [hF.chart_proj] at this
    simpa using this
  have hone : ∀ {K' β' θ'}, IsTurning A ψ K' β' θ' W.frames W.vertices →
      ∀ q, ψ q ∈ W.carrier → (ψ q).1 ∈ A → ∀ᶠ q' in 𝓝 q, β' q' = 1 := by
    intro K' β' θ' h q hq hA
    obtain ⟨q', hq', h1⟩ := h.one _ hq hA
    obtain rfl := hF.injective hq'
    exact h1
  have hq₀N : q₀ ∈ interior (β ⁻¹' {1}) ∩ ψ ⁻¹' W.verticesᶜ := by
    refine ⟨mem_interior_iff_mem_nhds.2 (hone h q₀ hq₀.1 hq₀.2), ?_⟩
    rw [mem_preimage, mem_compl_iff, hv]
    rintro ⟨-, x, hx⟩
    exact hT.end_notMem x (by rw [hx]; exact hq₀.2)
  obtain ⟨N, Γ, z, σ, l, hNN, hS⟩ := exists_isStrand hψ hp hf hv hT hq₀.1 hq₀.2
    (isOpen_interior.inter (hfinV.isClosed.isOpen_compl.preimage hF.contMDiff.continuous)) hq₀N
    fun q hq => hq.2
  have hβN : ∀ q ∈ N, β q = 1 := fun q hq => interior_subset (s := β ⁻¹' {1}) (hNN hq).1
  have hl := hS.pos
  obtain ⟨φ, hφc, hφ0, hφup⟩ := hS.exists_uprightAngle h hβN
  -- the cut-off
  obtain ⟨L, hL, hΓL, hLN⟩ := exists_compact_between
    (isCompact_Icc.image hS.contDiff.continuous) hS.isOpen
    (image_subset_iff.2 fun x (hx : x ∈ Icc (-l) l) => (hS.mem x hx).1)
  obtain ⟨ρ, hρ1, hρ0, -, hρI⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc.image hS.contDiff.continuous) isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hΓL)
  have hρN : ∀ q, ρ q ≠ 0 → q ∈ N := fun q hq =>
    hLN (interior_subset (not_not.1 fun hn' => hq (hρ0 hn')))
  have hρΓ : ∀ x ∈ Icc (-l) l, ρ (Γ x) = 1 := fun x hx => hρ1 ⟨x, hx, rfl⟩
  -- the zones
  set u : ℝ := l / 8 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  set γ : ℝ → ℝ := fun x => max 0 (min 1 ((|x| - u / 4) / (u / 2))) with hγ
  have hγc : Continuous γ := continuous_const.max (continuous_const.min
    ((continuous_abs.sub continuous_const).div_const _))
  have hγI : ∀ x, γ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hγ0 : ∀ᶠ x in 𝓝 (0 : ℝ), γ x = 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| < u / 4 by rw [abs_zero]; linarith)] with x hx
    refine max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg ?_ ?_)) <;> linarith
  have hγ0' : ∀ x, γ x = 0 → |x| ≤ u / 4 := fun x hx => by
    by_contra hlt
    have : 0 < min 1 ((|x| - u / 4) / (u / 2)) :=
      lt_min one_pos (div_pos (by linarith [not_le.1 hlt]) (by linarith))
    have h2 : min 1 ((|x| - u / 4) / (u / 2)) ≤ γ x := le_max_right _ _
    linarith
  have hγ1 : ∀ x, u ≤ |x| → γ x = 1 := fun x hx => by
    show max (0 : ℝ) _ = 1
    rw [min_eq_left (by rw [le_div_iff₀ (by linarith)]; linarith), max_eq_right zero_le_one]
  -- the turnings
  have hturn : ∀ g : ℝ → ℝ, Continuous g → (∀ x, |x| ≤ u / 4 → ∃ k : ℤ, g x = k) →
      IsTurning A ψ K (bendContr β ρ γ) (bendAngle θ ρ φ g) W.frames W.vertices :=
    fun g hg hint => hS.isTurning_bend h hβN hρN hρΓ hψ ρ.continuous hρI hγc hγI hγ0 hφc hφup hg
      fun x hx => by
        have h1 := abs_le.1 (hγ0' x hx)
        exact ⟨⟨by linarith [hu], by linarith [hu]⟩, hint x (hγ0' x hx)⟩
  have hg₂ : ∀ x, |x| ≤ u / 4 → turnBack (-2 * u) u x = 1 := fun x hx => by
    rw [abs_le] at hx
    exact turnBack_eq_one hu0 (by linarith) (by linarith)
  have hgZ : ∀ x, |x| ≤ u / 4 → turnBack (2 * u) u x = 0 := fun x hx => by
    rw [abs_le] at hx
    exact turnBack_eq_zero hu0 (by linarith) (Or.inl (by linarith))
  have hgout : ∀ p, (p = -2 * u ∨ p = 2 * u) → ∀ x ∉ Icc (-l) l,
      turnBack p u x = 0 ∧ turnBackOnly u x = 0 := by
    intro p hp0 x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    refine ⟨turnBack_eq_zero hu0 ?_ (hx.imp ?_ ?_), ?_⟩
    · rcases hp0 with rfl | rfl <;> linarith
    · intro h; rcases hp0 with rfl | rfl <;> linarith [hu]
    · intro h; linarith [hu]
    · rw [turnBackOnly]
      split_ifs
      · rfl
      · exact turnBack_eq_zero hu0 (by linarith)
          (hx.imp (fun h => by linarith [hu]) fun h => by linarith [hu])
  have h₂ := hturn _ (continuous_turnBack (-2 * u) u)
    fun x hx => ⟨1, by rw [hg₂ x hx, Int.cast_one]⟩
  have hZ := hturn _ (continuous_turnBack (2 * u) u)
    fun x hx => ⟨0, by rw [hgZ x hx, Int.cast_zero]⟩
  have h₀ := hturn (fun _ => 0) continuous_const fun x _ => ⟨0, by simp⟩
  obtain ⟨W₂', hW₂', hW₂'n⟩ := exists_turned_of_cases hj hn0 hψ hp hT hf hv h₂ h₂
    (fun _ => Or.inl rfl) fun _ _ => Or.inl ⟨rfl, rfl⟩
  obtain ⟨WZ, hWZ, hWZn⟩ := exists_turned_of_cases hj hn0 hψ hp hT hf hv hZ hZ
    (fun _ => Or.inl rfl) fun _ _ => Or.inl ⟨rfl, rfl⟩
  have hc0 : Continuous fun q : Coords => q 0 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  obtain ⟨WU, hWU, hWUn⟩ := exists_turned_of_cases hj hn0 hψ hp hT hf hv h₀ hZ
    (θ := bendAngle θ ρ φ (turnBackOnly u))
    (fun q => by by_cases hx : q 0 ≤ 4 * u <;> simp [bendAngle, turnBackOnly, hx]) fun q hq => by
      rcases lt_trichotomy (q 0) (4 * u) with hx | hx | hx
      · refine Or.inr (Or.inl ?_)
        filter_upwards [hc0.continuousAt.eventually_lt continuousAt_const hx] with q' hq'
        simp [bendAngle, turnBackOnly, hq'.le]
      · refine Or.inl (hS.bendAngle_congr hρN hρΓ hq
          (fun hout => (hgout _ (Or.inr rfl) _ hout).1.symm) fun _ => ⟨-1, ?_⟩)
        rw [turnBack_eq_one hu0 (by linarith) (by linarith)]
        simp
      · refine Or.inr (Or.inr ?_)
        filter_upwards [continuousAt_const.eventually_lt hc0.continuousAt hx] with q' hq'
        simp [bendAngle, turnBackOnly, not_le.2 hq']
  -- the twist relation beside the crossing
  have hball : ∀ (p : ℝ) (W' : FramedWeb (𝓡∂ 2) S n), (p = -2 * u ∨ p = 2 * u) →
      IsTurned ψ (bendContr β ρ γ) (bendAngle θ ρ φ (turnBack p u)) W W' →
      (W'.lifts pr).Nonempty →
      ∑ᶠ V ∈ W'.lifts pr, f V = C • ∑ᶠ V ∈ WU.lifts pr, f V := by
    intro p W' hp0 hW' hW'n
    have hzone : ∀ x ∈ Icc (p - 3 * (u / 3)) (p + 3 * (u / 3)),
        x ∈ Icc (-l) l ∧ u ≤ |x| ∧ x ≤ 4 * u := fun x hx => by
      rcases hp0 with rfl | rfl
      · exact ⟨⟨by linarith [hx.1, hu], by linarith [hx.2, hu]⟩,
          le_trans (by linarith [hx.2]) (neg_le_abs x), by linarith [hx.2]⟩
      · exact ⟨⟨by linarith [hx.1, hu], by linarith [hx.2, hu]⟩,
          le_trans (by linarith [hx.1]) (le_abs_self x), by linarith [hx.2]⟩
    refine hS.finsum_lifts_eq_smul hj hjo hψ hrel (fun q hq => (hNN hq).2) hW' hWU hW'n hWUn
      (by positivity : 0 < u / 3) (p := p) (fun x hx => ⟨(hzone x hx).1, fun h0 => ?_⟩)
      (fun t ht => ?_) fun q hq => ?_
    · have := (hzone x hx).2.1
      rw [h0, abs_zero] at this
      linarith
    · set x := p + σ * (u / 3) * t with hx
      have hxm : x ∈ Icc (p - 3 * (u / 3)) (p + 3 * (u / 3)) := by
        rcases hS.sign with h | h <;> rw [hx, h] <;> constructor <;> nlinarith [ht.1, ht.2]
      obtain ⟨hxl, hxu, hx4⟩ := hzone x hxm
      have hr := hρΓ x hxl
      obtain ⟨m, hm, hrot⟩ := hφup x hxl
      obtain ⟨e1, e2⟩ := sin_cos_stepAt hS.sign (by positivity : 0 < u / 3) p t
      have e : ∀ g, bendAngle θ ρ φ g (Γ x) = φ x + 2 * π * g x := fun g => by
        simp [bendAngle, hS.apply_zero, hr]
      refine ⟨by simp [bendContr, hS.apply_zero, hr, hγ1 x hxu], m, hm, ?_, ?_⟩
      · rw [e, hrot, turnBack_eq_stepAt hu0 (by linarith), e1, e2, mul_neg]
      · rw [e, hrot, turnBackOnly_eq_zero hx4]
        simp
    · by_cases hc : q = Γ (q 0) ∧ q 0 ∈ Icc (p - 3 * (u / 3)) (p + 3 * (u / 3))
      · exact Or.inl hc
      refine Or.inr (hS.bendAngle_congr hρN hρΓ hq (fun hx => ?_) fun hr => ?_)
      · rw [(hgout p hp0 _ hx).1, (hgout p hp0 _ hx).2]
      · by_cases hx : q 0 ∈ Icc (-l) l
        · refine exists_int_turnBack_sub hu0 hp0 fun hxz => hc ?_
          refine ⟨(hS.eq_and_eq_one hρN hρΓ hq hr hx).1, ?_⟩
          rw [mul_div_cancel₀ _ (three_ne_zero : (3 : ℝ) ≠ 0)]
          exact hxz
        · exact ⟨0, by simp [hgout p hp0 _ hx]⟩
  -- a turning with the asked angles
  have hfin : (crossingCoords A ψ W).Finite := by
    refine ((finite_webPoints_over hj.isClosed_wall hp hT.circle fun j t ht htA => ?_).preimage
      hF.injective.injOn).subset fun q hq => ⟨hf ▸ hq.1, hq.2⟩
    have h0 : t ≠ 0 := fun h => hT.end_notMem (j, false) (by subst h; exact htA)
    have h1 : t ≠ 1 := fun h => hT.end_notMem (j, true) (by subst h; exact htA)
    have hio : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩
    exact ⟨hio, hT.edge j t hio htA⟩
  obtain ⟨ι, hι, hιq⟩ :=
    exists_continuous_eq_on_finset hfin.toFinset fun q => if q = q₀ then (1 : ℝ) else 0
  obtain ⟨K', β', θ', h', -, hθ'⟩ := exists_isTurning hψ hj.isClosed_wall hp hT
    (fun p hp' hA => by
      obtain ⟨q, hq, -⟩ := h.one p (hf ▸ hp') hA
      exact ⟨q, hq⟩)
    (α := fun q => θ q + ι q * (2 * π)) (h.continuous_θ.add (hι.mul continuous_const))
    (fun x hx hA q hq => by
      have hqW : ψ q ∈ W.carrier := hq ▸ ⟨x, hf ▸ hx, rfl⟩
      have h1 := (hone h q hqW (hq ▸ hA)).self_of_nhds
      have hqK : q ∈ K := by_contra fun hn' => by
        rw [(h.eq_zero q hn').1] at h1
        exact zero_ne_one h1
      obtain ⟨h2, h3⟩ := h.frames x (hf ▸ hx) q hqK hq
      refine ⟨h2, ?_⟩
      rw [hιq q (hfin.mem_toFinset.2 ⟨hqW, hq ▸ hA⟩)]
      split_ifs
      · rw [show (1 : ℝ) * (2 * π) = ((1 : ℤ) : ℝ) * (2 * π) by simp, upPart_add_int_mul_two_pi]
        exact h3 h1
      · simpa using h3 h1)
    isOpen_univ fun q _ _ => mem_univ q
  rw [← hf, ← hv] at h'
  have hθ'q : ∀ q ∈ crossingCoords A ψ W,
      θ' q = θ q + (if q = q₀ then (1 : ℝ) else 0) * (2 * π) := fun q hq => by
    rw [hθ' q (by rw [(hone h' q hq.1 hq.2).self_of_nhds]; exact one_ne_zero),
      hιq q (hfin.mem_toFinset.2 hq)]
  refine ⟨K', β', θ', h', by simp [hθ'q q₀ hq₀], fun q hq hne => by simp [hθ'q q hq, hne],
    fun W₁ W₂ hW₁ hW₂ => ?_⟩
  have hnear : ∀ q ∈ crossingCoords A ψ W,
      |θ q - bendAngle θ ρ φ (turnBack (2 * u) u) q| < π ∧
        |θ' q - bendAngle θ ρ φ (turnBack (-2 * u) u) q| < π := by
    intro q hq
    have hq0 := hwall q hq.2
    have hu4 : |q 0| ≤ u / 4 := by rw [hq0, abs_zero]; linarith
    have hx : q 0 ∈ Icc (-l) l := by rw [hq0]; exact ⟨by linarith, hl.le⟩
    rw [hθ'q q hq]
    by_cases hqq : q = q₀
    · subst hqq
      have hr : ρ q = 1 := by
        have := hρΓ 0 ⟨by linarith, hl.le⟩
        rwa [hS.eq_center] at this
      obtain ⟨e1, e2⟩ := abs_lt.1 hφ0
      simp only [bendAngle, hr, hg₂ _ hu4, hgZ _ hu4, if_pos]
      rw [hq0]
      constructor <;> rw [abs_lt] <;> constructor <;> nlinarith [pi_pos]
    · have hr : ρ q = 0 := by_contra fun hne => hqq (by
        rw [(hS.eq_and_eq_one hρN hρΓ hq.1 hne hx).1, hq0, hS.eq_center])
      simp [bendAngle, hr, hqq, pi_pos]
  calc ∑ᶠ V ∈ W₁.lifts pr, f V = ∑ᶠ V ∈ WZ.lifts pr, f V :=
        finsum_lifts_turn_eq_of_near hj hn hψ hfun hp hf hv hs hT h hZ
          (fun q hq => (hnear q hq).1) hW₁ hWZ
    _ = ∑ᶠ V ∈ W₂'.lifts pr, f V :=
        (hball _ WZ (Or.inr rfl) hWZ hWZn).trans (hball _ W₂' (Or.inl rfl) hW₂' hW₂'n).symm
    _ = ∑ᶠ V ∈ W₂.lifts pr, f V :=
        (finsum_lifts_turn_eq_of_near hj hn hψ hfun hp hf hv hs hT h' h₂
          (fun q hq => (hnear q hq).2) hW₂ hW₂').symm

/-- **Full turns do not change the sum of the classes of the lifts.** -/
theorem isTwistInvariant_mk (hj : IsCutMap pr A) (hjo : o₀.Preserves o pr) (hn : 2 ≤ n)
    (hψ : IsWallChart o A ch ψ) {R : Type*} [CommRing R] (v : Rˣ) :
    IsTwistInvariant pr A ψ fun V : FramedWeb (𝓡∂ 2) S₀ n => StatedSLnSkein.mk o₀ R v V :=
  isTwistInvariant_of_twist (R := R) (C := (-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R))
    hj hjo hn hψ
    (fun _ _ h => StatedSLnSkein.mk_eq_of_isotopic (Relation.EqvGen.rel _ _ h))
    fun _ h => StatedSLnSkein.mk_twist h

end Surface

end Skein.SLnCut
