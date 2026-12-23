import Canon.Lemmas.Skein.SLnCut.LiftsTransverse
import Canon.Lemmas.Skein.SLnCut.TurnData

/-!
# The sum over the lifts of a turned web

The sum over the lifts of a turned web does not change along families of drawings in transverse
position with families of turnings.  Two turnings whose angles differ by less than `π` at the
crossings have equal sums; so all turnings have, once a change of the angle at one crossing by a
full turn does not matter.

## Main definitions

* `Skein.SLnCut.IsTurned ψ β θ W W'`: `W'` is the web `W` turned by `β`, `θ`.
* `Skein.SLnCut.IsTwistInvariant pr A ψ f`: full turns at a crossing do not change sums.

## Main results

* `Skein.SLnCut.finsum_lifts_turn_family`: families.
* `Skein.SLnCut.finsum_lifts_turn_eq`: all turnings of a web have one sum.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

/-- Upward parts of two angles less than `π` apart are upward between them. -/
theorem upPart_combination_pos {v f : Coords} {a b t : ℝ} (ha : 0 < upPart a v f)
    (hb : 0 < upPart b v f) (hab : |a - b| < Real.pi) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < upPart ((1 - t) * a + t * b) v f := by
  wlog h : a ≤ b generalizing a b t
  · have := this hb ha (by rwa [abs_sub_comm]) (t := 1 - t)
      ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ (le_of_not_ge h)
    rwa [sub_sub_cancel, add_comm] at this
  rcases h.eq_or_lt with rfl | hlt
  · rwa [show (1 - t) * a + t * a = a by ring]
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ b = a + d := ⟨b - a, sub_pos.2 hlt, by ring⟩
  have hdπ : d < Real.pi := by
    rw [sub_add_cancel_left, abs_neg, abs_of_pos hd] at hab
    exact hab
  have key : Real.sin d * upPart ((1 - t) * a + t * (a + d)) v f =
      Real.sin ((1 - t) * d) * upPart a v f + Real.sin (t * d) * upPart (a + d) v f := by
    rw [show (1 - t) * a + t * (a + d) = a + t * d by ring, show (1 - t) * d = d - t * d by ring]
    simp only [upPart, turnLin, Real.sin_add, Real.cos_add, Real.sin_sub]
    ring
  have hs : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd hdπ
  refine pos_of_mul_pos_right ?_ hs.le
  rw [key]
  have h1 : 0 ≤ Real.sin (t * d) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1]) (by nlinarith [ht.2])
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp only [sub_self, zero_mul, Real.sin_zero, zero_add, one_mul]
    positivity
  · have h2 : 0 < Real.sin ((1 - t) * d) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith [ht.1])
    positivity

/-- The upward part is odd under half turns. -/
theorem upPart_add_pi (a : ℝ) (v f : Coords) : upPart (a + Real.pi) v f = -upPart a v f := by
  simp [upPart, turnLin, Real.sin_add_pi, Real.cos_add_pi]
  ring

/-- The upward part has the period `2π`. -/
theorem upPart_add_int_mul_two_pi (a : ℝ) (m : ℤ) (v f : Coords) :
    upPart (a + m * (2 * Real.pi)) v f = upPart a v f := by
  simp [upPart, turnLin, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- Two upward angles differ by a full number of turns and less than half a turn. -/
theorem exists_int_abs_sub_lt_pi {v f : Coords} {a b : ℝ} (ha : 0 < upPart a v f)
    (hb : 0 < upPart b v f) : ∃ m : ℤ, |b - (a + m * (2 * Real.pi))| < Real.pi := by
  set m := round ((b - a) / (2 * Real.pi))
  refine ⟨m, ?_⟩
  have hπ := Real.pi_pos
  have h1 := abs_sub_round ((b - a) / (2 * Real.pi))
  have h2 : |b - (a + m * (2 * Real.pi))| ≤ Real.pi := by
    rw [show b - (a + m * (2 * Real.pi)) = ((b - a) / (2 * Real.pi) - m) * (2 * Real.pi) by
      field_simp; ring, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc |(b - a) / (2 * Real.pi) - m| * (2 * Real.pi) ≤ 1 / 2 * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.pi := by ring
  refine h2.lt_of_ne fun he => ?_
  have ha' : 0 < upPart (a + m * (2 * Real.pi)) v f := by rwa [upPart_add_int_mul_two_pi]
  rcases (abs_eq hπ.le).1 he with h3 | h3
  · rw [show b = a + m * (2 * Real.pi) + Real.pi by linarith, upPart_add_pi] at hb
    linarith
  · rw [show a + m * (2 * Real.pi) = b + Real.pi by linarith, upPart_add_pi] at ha'
    linarith

/-- Finitely many points take any values under some continuous function. -/
theorem exists_continuous_eq_on_finset {X : Type*} [TopologicalSpace X] [T1Space X]
    [NormalSpace X] (s : Finset X) (w : X → ℝ) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ x ∈ s, g x = w x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, continuous_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, hg, hgs⟩ := ih
    obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_continuous_zero_one_of_isClosed s.finite_toSet.isClosed
      isClosed_singleton (disjoint_singleton_right.2 ha : Disjoint (↑s : Set X) {a})
    refine ⟨fun x => g x + (w a - g a) * ρ x, hg.add (continuous_const.mul ρ.continuous), ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp [hρ1 (mem_singleton x)]
    · simp [hρ0 (Finset.mem_coe.2 hx), hgs x hx]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}

/-- The web `W'` is the web `W` turned in the chart `ψ` by `β` and `θ`. -/
def IsTurned (ψ : Coords → S × ℝ) (β θ : Coords → ℝ) (W W' : FramedWeb I S n) : Prop :=
  W'.frames = turnPair ψ β θ '' W.frames ∧ W'.vertices = W.vertices ∧ W'.states = W.states

end General

section Surface

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {M : Type*} [AddCommMonoid M]

/-- The crossings of the web `W` with `A`, in the coordinates of the chart `ψ`. -/
def crossingCoords (A : Set S) (ψ : Coords → S × ℝ) (W : FramedWeb (𝓡∂ 2) S n) : Set Coords :=
  {q | ψ q ∈ W.carrier ∧ (ψ q).1 ∈ A}

/-- For webs in transverse position the angle of a turning can be changed by a full turn at one
crossing, keeping it at the other crossings, without changing the sum over lifts. -/
def IsTwistInvariant (pr : S₀ → S) (A : Set S) (ψ : Coords → S × ℝ)
    (f : FramedWeb (𝓡∂ 2) S₀ n → M) : Prop :=
  ∀ ⦃nC nE : ℕ⦄ ⦃c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
    ⦃e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
    ⦃W : FramedWeb (𝓡∂ 2) S n⦄, IsWebParam n c e → W.frames = webFrames c e →
    W.vertices = webVertices e → IsTransversePosition A c e →
    ∀ ⦃K : Set Coords⦄ ⦃β θ : Coords → ℝ⦄, IsTurning A ψ K β θ W.frames W.vertices →
    ∀ q₀ ∈ crossingCoords A ψ W, ∃ K' β' θ', IsTurning A ψ K' β' θ' W.frames W.vertices ∧
      θ' q₀ = θ q₀ + 2 * Real.pi ∧
      (∀ q ∈ crossingCoords A ψ W, q ≠ q₀ → θ' q = θ q) ∧
      ∀ W₁ W₂, IsTurned ψ β θ W W₁ → IsTurned ψ β' θ' W W₂ →
        ∑ᶠ V ∈ W₁.lifts pr, f V = ∑ᶠ V ∈ W₂.lifts pr, f V

variable {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {f : FramedWeb (𝓡∂ 2) S₀ n → M}

variable [T2Space S₀] [T2Space S] (hj : IsCutMap pr A) (hn : 2 ≤ n) (hψ : IsWallChart o A ch ψ)
  (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
include hj hn hψ hfun

/-- **Turned families keep the sum.**  A family of drawings in transverse position with a family
of turnings has turned webs with equal sums over lifts at the two ends. -/
theorem finsum_lifts_turn_family
    {C : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {D : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Fin nE → Bool → Fin n}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (C p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => C p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (D p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => D p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (C u) (D u))
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTransversePosition A (C u) (D u))
    {B Θ : ℝ → Coords → ℝ} (hB : Continuous fun w : ℝ × Coords => B w.1 w.2)
    (hΘ : Continuous fun w : ℝ × Coords => Θ w.1 w.2) {K : Set Coords} (hK : IsCompact K)
    (hK0 : ∀ u q, q ∉ K → B u q = 0 ∧ Θ u q = 0)
    (h : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTurning A ψ K (B u) (Θ u) (webFrames (C u) (D u)) (webVertices (D u)))
    {W W' : FramedWeb (𝓡∂ 2) S n}
    (hf : W.frames = turnPair ψ (B 0) (Θ 0) '' webFrames (C 0) (D 0))
    (hv : W.vertices = webVertices (D 0)) (hs : W.states = webStates (D 0) s)
    (hf' : W'.frames = turnPair ψ (B 1) (Θ 1) '' webFrames (C 1) (D 1))
    (hv' : W'.vertices = webVertices (D 1)) (hs' : W'.states = webStates (D 1) s) :
    ∑ᶠ V ∈ W.lifts pr, f V = ∑ᶠ V ∈ W'.lifts pr, f V := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hturn := fun u (hu : u ∈ Icc (0 : ℝ) 1) => (h u hu).isTurnableDrawing hψ
  obtain ⟨hC, hD⟩ := continuous_turnFamily hψ hc he hB hΘ hK hK0
    (fun u hu => (h u hu).velocity_circle) fun u hu => (h u hu).velocity_edge
  refine hj.finsum_lifts_eq_of_isTransverseDrawing hn (s := s)
    (c := fun u i => turnCurve ψ (B (σ u)) (Θ (σ u)) (C (σ u) i) univ)
    (e := fun u j => turnCurve ψ (B (σ u)) (Θ (σ u)) (D (σ u) j) (Icc 0 1)) hC hD
    (fun u _ => (h _ (hσ u)).isWebParam hψ (hp _ (hσ u)))
    (fun u _ => (h _ (hσ u)).isTransverseDrawing hψ (hT _ (hσ u))) ?_ ?_ ?_ ?_ ?_ ?_ f hfun
  all_goals
    simp only [σ, Real.smoothTransition.zero, Real.smoothTransition.one]
  · rw [hf, (hturn 0 (by norm_num)).webFrames_turn hψ]
  · exact hv
  · exact hs
  · rw [hf', (hturn 1 (by norm_num)).webFrames_turn hψ]
  · exact hv'
  · exact hs'

variable {W : FramedWeb (𝓡∂ 2) S n}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Fin nE → Bool → Fin n}
  (hp : IsWebParam n c e) (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e)
  (hs : W.states = webStates e s) (hT : IsTransversePosition A c e)
include hp hf hv hs hT

/-- Turnings whose angles are less than `π` apart where both contract fully give equal sums. -/
theorem finsum_lifts_turn_congr {K₀ K₁ : Set Coords} {β₀ θ₀ β₁ θ₁ : Coords → ℝ}
    (h₀ : IsTurning A ψ K₀ β₀ θ₀ W.frames W.vertices)
    (h₁ : IsTurning A ψ K₁ β₁ θ₁ W.frames W.vertices)
    (hclose : ∀ q, β₀ q = 1 → β₁ q = 1 → |θ₀ q - θ₁ q| < Real.pi)
    {W₀ W₁ : FramedWeb (𝓡∂ 2) S n} (hW₀ : IsTurned ψ β₀ θ₀ W W₀) (hW₁ : IsTurned ψ β₁ θ₁ W W₁) :
    ∑ᶠ V ∈ W₀.lifts pr, f V = ∑ᶠ V ∈ W₁.lifts pr, f V := by
  rw [hf, hv] at h₀ h₁
  refine finsum_lifts_turn_family hj hn hψ hfun (C := fun _ => c) (D := fun _ => e) (s := s)
    (B := fun u q => (1 - u) * β₀ q + u * β₁ q) (Θ := fun u q => (1 - u) * θ₀ q + u * θ₁ q)
    (fun i => ⟨(contMDiffOn_univ.1 (hp.1 i).1.1).comp contDiff_snd.contMDiff,
      (continuousOn_univ.1 (hp.1 i).1.2.1).comp continuous_snd⟩)
    (fun j => ⟨(hp.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
      (hp.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩)
    (fun _ _ => hp) (fun _ _ => hT)
    (((continuous_const.sub continuous_fst).mul (h₀.continuous_β.comp continuous_snd)).add
      (continuous_fst.mul (h₁.continuous_β.comp continuous_snd)))
    (((continuous_const.sub continuous_fst).mul (h₀.continuous_θ.comp continuous_snd)).add
      (continuous_fst.mul (h₁.continuous_θ.comp continuous_snd)))
    (h₀.isCompact.union h₁.isCompact) (fun u q hq => ?_) (fun u hu => ?_) ?_
    (hW₀.2.1.trans hv) (hW₀.2.2.trans hs) ?_ (hW₁.2.1.trans hv) (hW₁.2.2.trans hs)
  · obtain ⟨h1, h2⟩ := h₀.eq_zero q fun h => hq (.inl h)
    obtain ⟨h3, h4⟩ := h₁.eq_zero q fun h => hq (.inr h)
    simp [h1, h2, h3, h4]
  · refine ⟨h₀.isCompact.union h₁.isCompact, (continuous_const.mul h₀.continuous_β).add
      (continuous_const.mul h₁.continuous_β), (continuous_const.mul h₀.continuous_θ).add
      (continuous_const.mul h₁.continuous_θ), fun q => ?_, fun q hq => ?_, ?_, ?_, ?_⟩
    · exact convex_Icc (0 : ℝ) 1 (h₀.mem_Icc q) (h₁.mem_Icc q) (sub_nonneg.2 hu.2) hu.1 (by ring)
    · obtain ⟨h1, h2⟩ := h₀.eq_zero q fun h => hq (.inl h)
      obtain ⟨h3, h4⟩ := h₁.eq_zero q fun h => hq (.inr h)
      simp [h1, h2, h3, h4]
    · rintro q (hq | hq)
      exacts [h₀.notMem_vertices q hq, h₁.notMem_vertices q hq]
    · intro x hx q hq hqx
      refine ⟨hq.elim (fun h => (h₀.frames x hx q h hqx).1) fun h => (h₁.frames x hx q h hqx).1,
        fun h1 => ?_⟩
      have hu0 : u ≠ 1 → β₀ q = 1 := fun hne => by
        have h2 : (1 - u) * (1 - β₀ q) = 0 := by
          nlinarith [h₀.mem_Icc q, h₁.mem_Icc q, (h₁.mem_Icc q).2, (h₀.mem_Icc q).2, hu.1, hu.2,
            mul_nonneg hu.1 (sub_nonneg.2 (h₁.mem_Icc q).2),
            mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 (h₀.mem_Icc q).2)]
        exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne.symm))).symm
      have hu1 : u ≠ 0 → β₁ q = 1 := fun hne => by
        have h2 : u * (1 - β₁ q) = 0 := by
          nlinarith [mul_nonneg hu.1 (sub_nonneg.2 (h₁.mem_Icc q).2),
            mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 (h₀.mem_Icc q).2)]
        exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hne)).symm
      have up₀ : β₀ q = 1 → 0 < upPart (θ₀ q) (fibreCoord ψ x.1 x.2.1) (fibreCoord ψ x.1 x.2.2) :=
        fun hb => (h₀.frames x hx q (by_contra fun hn' => by
          rw [(h₀.eq_zero q hn').1] at hb; exact zero_ne_one hb) hqx).2 hb
      have up₁ : β₁ q = 1 → 0 < upPart (θ₁ q) (fibreCoord ψ x.1 x.2.1) (fibreCoord ψ x.1 x.2.2) :=
        fun hb => (h₁.frames x hx q (by_contra fun hn' => by
          rw [(h₁.eq_zero q hn').1] at hb; exact zero_ne_one hb) hqx).2 hb
      show 0 < upPart ((1 - u) * θ₀ q + u * θ₁ q) _ _
      by_cases h0 : u = 0
      · subst h0; simpa using up₀ (hu0 zero_ne_one)
      by_cases h1' : u = 1
      · subst h1'; simpa using up₁ (hu1 one_ne_zero)
      exact upPart_combination_pos (up₀ (hu0 h1')) (up₁ (hu1 h0))
        (hclose q (hu0 h1') (hu1 h0)) hu
    · intro p hp' hpA
      obtain ⟨q, hq, h1⟩ := h₀.one p hp' hpA
      obtain ⟨q', hq', h2⟩ := h₁.one p hp' hpA
      obtain rfl : q' = q := hψ.isFibreChart.injective (hq'.trans hq.symm)
      exact ⟨q', hq, h1.mp (h2.mono fun a h3 h4 => by rw [h4, h3]; ring)⟩
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [hW₀.1, hf]
  · simp only [sub_self, one_mul, zero_mul, zero_add]
    rw [hW₁.1, hf]

/-- Turnings whose angles are less than `π` apart at the crossings give equal sums. -/
theorem finsum_lifts_turn_eq_of_near {K₀ K₁ : Set Coords} {β₀ θ₀ β₁ θ₁ : Coords → ℝ}
    (h₀ : IsTurning A ψ K₀ β₀ θ₀ W.frames W.vertices)
    (h₁ : IsTurning A ψ K₁ β₁ θ₁ W.frames W.vertices)
    (hclose : ∀ q ∈ crossingCoords A ψ W, |θ₀ q - θ₁ q| < Real.pi)
    {W₀ W₁ : FramedWeb (𝓡∂ 2) S n} (hW₀ : IsTurned ψ β₀ θ₀ W W₀) (hW₁ : IsTurned ψ β₁ θ₁ W W₁) :
    ∑ᶠ V ∈ W₀.lifts pr, f V = ∑ᶠ V ∈ W₁.lifts pr, f V := by
  have hran : ∀ p ∈ Sigma.fst '' W.frames, p.1 ∈ A → p ∈ range ψ := fun p hp' hA => by
    obtain ⟨q, hq, -⟩ := h₀.one p hp' hA
    exact ⟨q, hq⟩
  obtain ⟨K, β, θ, h, hKN, hθ⟩ := exists_isTurning hψ hj.isClosed_wall hp hT (hf ▸ hran)
    h₀.continuous_θ (fun x hx hA q hq => by
      obtain ⟨q', hq', h1⟩ := h₀.one _ ⟨x, hf ▸ hx, rfl⟩ hA
      obtain rfl : q' = q := hψ.isFibreChart.injective (hq'.trans hq.symm)
      have hqK : q' ∈ K₀ := by_contra fun hn' => by
        have := h1.self_of_nhds
        rw [(h₀.eq_zero q' hn').1] at this
        exact zero_ne_one this
      obtain ⟨h2, h3⟩ := h₀.frames x (hf ▸ hx) q' hqK hq
      exact ⟨h2, h3 h1.self_of_nhds⟩)
    (N := {q | |θ₀ q - θ₁ q| < Real.pi})
    (isOpen_lt (h₀.continuous_θ.sub h₁.continuous_θ).abs continuous_const)
    (fun q hq hA => hclose q ⟨show ψ q ∈ Sigma.fst '' W.frames by rw [hf]; exact hq, hA⟩)
  rw [← hf, ← hv] at h
  have hb : ∀ q, β q = 1 → q ∈ K ∧ θ q = θ₀ q := fun q hq =>
    ⟨by_contra fun hn' => by rw [(h.eq_zero q hn').1] at hq; exact zero_ne_one hq,
      hθ q (by rw [hq]; exact one_ne_zero)⟩
  obtain ⟨W₂, -, hW₂⟩ := h.exists_turned hψ
  refine (finsum_lifts_turn_congr hj hn hψ hfun hp hf hv hs hT h₀ h (fun q _ hq => ?_)
    hW₀ hW₂).trans (finsum_lifts_turn_congr hj hn hψ hfun hp hf hv hs hT h h₁ (fun q hq _ => ?_)
    hW₂ hW₁)
  · rw [(hb q hq).2, sub_self, abs_zero]
    exact Real.pi_pos
  · obtain ⟨hK, he⟩ := hb q hq
    rw [he]
    exact hKN hK

/-- **All turnings of a web give one sum**, if full turns at crossings do not matter. -/
theorem finsum_lifts_turn_eq (htwist : IsTwistInvariant pr A ψ f)
    {K₀ K₁ : Set Coords} {β₀ θ₀ β₁ θ₁ : Coords → ℝ}
    (h₀ : IsTurning A ψ K₀ β₀ θ₀ W.frames W.vertices)
    (h₁ : IsTurning A ψ K₁ β₁ θ₁ W.frames W.vertices)
    {W₀ W₁ : FramedWeb (𝓡∂ 2) S n} (hW₀ : IsTurned ψ β₀ θ₀ W W₀) (hW₁ : IsTurned ψ β₁ θ₁ W W₁) :
    ∑ᶠ V ∈ W₀.lifts pr, f V = ∑ᶠ V ∈ W₁.lifts pr, f V := by
  classical
  have hfin : (crossingCoords A ψ W).Finite := by
    refine ((finite_webPoints_over hj.isClosed_wall hp hT.circle fun j t ht htA => ?_).preimage
      hψ.isFibreChart.injective.injOn).subset fun q hq => ⟨hf ▸ hq.1, hq.2⟩
    have h0 : t ≠ 0 := fun h => hT.end_notMem (j, false) (by subst h; exact htA)
    have h1 : t ≠ 1 := fun h => hT.end_notMem (j, true) (by subst h; exact htA)
    have hio : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩
    exact ⟨hio, hT.edge j t hio htA⟩
  set Q := hfin.toFinset with hQdef
  have hQ : ∀ {q}, q ∈ Q ↔ q ∈ crossingCoords A ψ W := fun {q} => hfin.mem_toFinset
  -- the angle at a crossing is upward
  have hup : ∀ {K β θ}, IsTurning A ψ K β θ W.frames W.vertices → ∀ x ∈ W.frames, x.1.1 ∈ A →
      ∀ q, ψ q = x.1 → fibreCoord ψ x.1 x.2.1 0 ≠ 0 ∧
        0 < upPart (θ q) (fibreCoord ψ x.1 x.2.1) (fibreCoord ψ x.1 x.2.2) := by
    intro K β θ h x hx hA q hq
    obtain ⟨q', hq', h1⟩ := h.one _ ⟨x, hx, rfl⟩ hA
    obtain rfl : q' = q := hψ.isFibreChart.injective (hq'.trans hq.symm)
    have hqK : q' ∈ K := by_contra fun hn' => by
      have := h1.self_of_nhds
      rw [(h.eq_zero q' hn').1] at this
      exact zero_ne_one this
    obtain ⟨h2, h3⟩ := h.frames x hx q' hqK hq
    exact ⟨h2, h3 h1.self_of_nhds⟩
  -- turnings whose angles are shifted by given numbers of turns exist
  have hex : ∀ m : Coords → ℤ, ∃ K β θ, IsTurning A ψ K β θ W.frames W.vertices ∧
      ∀ q ∈ Q, θ q = θ₀ q + m q * (2 * Real.pi) := by
    intro m
    obtain ⟨g, hg, hgQ⟩ := exists_continuous_eq_on_finset Q fun q => (m q : ℝ)
    obtain ⟨K, β, θ, h, -, hθ⟩ := exists_isTurning hψ hj.isClosed_wall hp hT
      (fun p hp' hA => by
        obtain ⟨q, hq, -⟩ := h₀.one p (hf ▸ hp') hA
        exact ⟨q, hq⟩)
      (α := fun q => θ₀ q + g q * (2 * Real.pi))
      (h₀.continuous_θ.add (hg.mul continuous_const)) (fun x hx hA q hq => by
        have hqQ : q ∈ Q := hQ.2 ⟨show ψ q ∈ Sigma.fst '' W.frames from hq ▸ ⟨x, hf ▸ hx, rfl⟩,
          hq ▸ hA⟩
        obtain ⟨h2, h3⟩ := hup h₀ x (hf ▸ hx) hA q hq
        exact ⟨h2, by rw [hgQ q hqQ, upPart_add_int_mul_two_pi]; exact h3⟩)
      isOpen_univ fun q _ _ => mem_univ q
    rw [← hf, ← hv] at h
    refine ⟨K, β, θ, h, fun q hq => ?_⟩
    obtain ⟨⟨x, hx, hxq⟩, hA⟩ := hQ.1 hq
    obtain ⟨q', hq', h1⟩ := h.one _ ⟨x, hx, rfl⟩ (by rw [hxq]; exact hA)
    obtain rfl : q' = q := hψ.isFibreChart.injective (hq'.trans hxq)
    rw [hθ q' (by rw [h1.self_of_nhds]; exact one_ne_zero), hgQ q' hq]
  -- all of them give the sum of the given turning
  let P : (Coords → ℤ) → Prop := fun m => ∀ K β θ W', IsTurning A ψ K β θ W.frames W.vertices →
    (∀ q ∈ Q, θ q = θ₀ q + m q * (2 * Real.pi)) → IsTurned ψ β θ W W' →
    ∑ᶠ V ∈ W₀.lifts pr, f V = ∑ᶠ V ∈ W'.lifts pr, f V
  have step : ∀ m : Coords → ℤ, ∀ q₀ ∈ Q, P m ↔ P (Function.update m q₀ (m q₀ + 1)) := by
    intro m q₀ hq₀
    obtain ⟨K, β, θ, h, hθ⟩ := hex m
    obtain ⟨K', β', θ', h', h0, hne, hsum⟩ := htwist hp hf hv hT h q₀ (hQ.1 hq₀)
    obtain ⟨Wm, -, hWm⟩ := h.exists_turned hψ
    obtain ⟨Wm', -, hWm'⟩ := h'.exists_turned hψ
    have hθ' : ∀ q ∈ Q, θ' q = θ₀ q + (Function.update m q₀ (m q₀ + 1) q : ℤ) * (2 * Real.pi) := by
      intro q hq
      by_cases hqq : q = q₀
      · subst hqq
        rw [h0, hθ q hq, Function.update_self]
        push_cast
        ring
      · rw [hne q (hQ.1 hq) hqq, hθ q hq, Function.update_of_ne hqq]
    have heq := hsum Wm Wm' hWm hWm'
    constructor <;> intro hP K₂ β₂ θ₂ W' h₂ hθ₂ hW'
    · refine (hP K β θ Wm h hθ hWm).trans (heq.trans ?_)
      refine finsum_lifts_turn_eq_of_near hj hn hψ hfun hp hf hv hs hT h' h₂ (fun q hq => ?_)
        hWm' hW'
      rw [hθ' q (hQ.2 hq), hθ₂ q (hQ.2 hq), sub_self, abs_zero]
      exact Real.pi_pos
    · refine (hP K' β' θ' Wm' h' hθ' hWm').trans (heq.symm.trans ?_)
      refine finsum_lifts_turn_eq_of_near hj hn hψ hfun hp hf hv hs hT h h₂ (fun q hq => ?_)
        hWm hW'
      rw [hθ q (hQ.2 hq), hθ₂ q (hQ.2 hq), sub_self, abs_zero]
      exact Real.pi_pos
  have hzero : P fun _ => 0 := by
    intro K β θ W' h hθ hW'
    refine finsum_lifts_turn_eq_of_near hj hn hψ hfun hp hf hv hs hT h₀ h (fun q hq => ?_) hW₀ hW'
    rw [hθ q (hQ.2 hq)]
    simp [Real.pi_pos]
  have hall : ∀ T : Finset Coords, T ⊆ Q → ∀ m : Coords → ℤ, (∀ q ∉ T, m q = 0) → P m := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ m hm
      rw [show m = fun _ => 0 from funext fun q => hm q (Finset.notMem_empty q)]
      exact hzero
    | insert a T ha ih =>
      intro hsub m hm
      have haQ : a ∈ Q := hsub (Finset.mem_insert_self a T)
      suffices ∀ z : ℤ, P (Function.update m a z) by
        simpa using this (m a)
      intro z
      induction z using Int.induction_on with
      | zero =>
        refine ih (fun q hq => hsub (Finset.mem_insert_of_mem hq)) _ fun q hq => ?_
        by_cases hqa : q = a
        · subst hqa; simp
        · rw [Function.update_of_ne hqa]
          exact hm q (by simp [hqa, hq])
      | succ k ihk =>
        have := (step (Function.update m a k) a haQ).1 ihk
        simpa [Function.update_idem] using this
      | pred k ihk =>
        refine (step (Function.update m a (-(k : ℤ) - 1)) a haQ).2 ?_
        simpa [Function.update_idem] using ihk
  -- the second turning is near to one of them
  have hm : ∀ q ∈ Q, ∃ m : ℤ, |θ₁ q - (θ₀ q + m * (2 * Real.pi))| < Real.pi := by
    intro q hq
    obtain ⟨⟨x, hx, hxq⟩, hA⟩ := hQ.1 hq
    exact exists_int_abs_sub_lt_pi (hup h₀ x hx (by rw [hxq]; exact hA) q hxq.symm).2
      (hup h₁ x hx (by rw [hxq]; exact hA) q hxq.symm).2
  choose! m hm using hm
  set m' : Coords → ℤ := fun q => if q ∈ Q then m q else 0
  obtain ⟨K, β, θ, h, hθ⟩ := hex m'
  obtain ⟨W₂, -, hW₂⟩ := h.exists_turned hψ
  refine (hall Q subset_rfl m' (fun q hq => if_neg hq) K β θ W₂ h hθ hW₂).trans
    (finsum_lifts_turn_eq_of_near hj hn hψ hfun hp hf hv hs hT h h₁ (fun q hq => ?_) hW₂ hW₁)
  rw [hθ q (hQ.2 hq), abs_sub_comm]
  simpa [m', hQ.2 hq] using hm q (hQ.2 hq)

end Surface

end Skein.SLnCut
