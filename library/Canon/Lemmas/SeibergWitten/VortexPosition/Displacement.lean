/-
The limit of the displacement of the zeros of solutions from holomorphic curves.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Diagonal
import Canon.Lemmas.SeibergWitten.VortexPosition.DisplacementField
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetExists

/-!
# The limit of the displacement

The zeros of solutions of the Seiberg-Witten equations near simple holomorphic curves are displaced
from the curves. For a subsequence the displacements, divided by the distances, tend to a bounded
normal field of the limit curve that solves the linearised equation.

## Main results

* `SeibergWitten.VortexPosition.exists_subseq_displacement`
-/

open EmbeddedContact Filter MeasureTheory Metric SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (IsReebFrame leftMul)

section Sheet

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

variable {v : ℕ → ℝ → Y → Fin 3 → ℝ} {v' : ℝ → Y → Fin 3 → ℝ} {Z S : ℕ → Set (ℝ × Y)}
  {Z' Ω : Set (ℝ × Y)} {δ : ℕ → ℝ}

omit [CompactSpace Y] [T2Space Y] in
/-- Sheets near the centre of coordinates. -/
private theorem IsSheetChart.eventually {K : ℝ} {Ψ : ℕ → ℂ × ℂ → ℝ × Y}
    {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {Ψ' : ℂ × ℂ → ℝ × Y} {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {g : ℂ → ℂ} (h : IsSheetChart he v v' Z S Z' δ K Ψ J Ψ' J' g)
    (hδ : Tendsto δ atTop (𝓝[>] 0)) (hΩ : MapsTo Ψ' (ball 0 2) Ω) : ∀ᶠ q in 𝓝 (Ψ' 0), q ∈ Z' →
      ∃ K Ψ J Ψ' J' g, Ψ' 0 = q ∧ MapsTo Ψ' (ball 0 2) Ω ∧
        IsSheetChart he v v' Z S Z' δ K Ψ J Ψ' J' g := by
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  have h1 := (h.isAxisChart.isBox.contMDiffAt_invFunOn isOpen_ball
    (mem_image_of_mem Ψ' h0)).continuousAt.tendsto
  rw [h.isAxisChart.isBox.injOn.leftInvOn_invFunOn h0] at h1
  filter_upwards [h1.eventually_mem (ball_mem_nhds 0 one_half_pos),
    (h.isAxisChart.isBox.isOpen_image isOpen_ball isOpen_ball subset_rfl).mem_nhds
      (mem_image_of_mem Ψ' h0)] with q a1 a2 a3
  set x := Function.invFunOn Ψ' (ball 0 2) q
  have a4 : Ψ' x = q := Function.invFunOn_eq a2
  have a5 : x = (x.1, 0) :=
    Prod.ext rfl ((h.isAxisChart.mem_iff x (Function.invFunOn_mem a2)).1 (by rwa [a4]))
  have a6 : ‖x.1‖ + 1 / 2 ≤ 1 := by
    linarith [norm_fst_le x, mem_ball_zero_iff.1 a1]
  refine ⟨_, _, _, _, _, _, ?_, fun p hp => hΩ (add_smul_mem_ball one_half_pos (by linarith) hp),
    h.comp_smul hδ one_half_pos a6⟩
  rw [smul_zero, add_zero, ← a5, a4]

/-- **The limit of the displacement** of the sets `S n` from the surfaces `Z n`, if each subsequence
has a subsequence that is nearly a graph near each point of the limit. -/
theorem exists_subseq_isNormalFunction {N : ℕ} {ι : Y → EuclideanSpace ℝ (Fin N)}
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι ∧ Function.Injective ι ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι y))
    (hδ : Tendsto δ atTop (𝓝[>] 0)) (hΩ : IsOpen Ω)
    (h1 : ∀ Q, IsCompact Q → Q ⊆ Ω → ∀ᶠ n in atTop, ∀ p ∈ Q, p ∈ S n →
      ∃ q ∈ Z n, dist (p.1, ι p.2) (q.1, ι q.2) ≤ δ n)
    (h2 : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p ∈ Z' ∩ Ω, ∃ χ : ℕ → ℕ, StrictMono χ ∧
      ∃ K Ψ J Ψ' J' g, Ψ' 0 = p ∧ MapsTo Ψ' (ball 0 2) Ω ∧ IsSheetChart he (v ∘ φ ∘ χ) v'
        (Z ∘ φ ∘ χ) (S ∘ φ ∘ χ) Z' (δ ∘ φ ∘ χ) K Ψ J Ψ' J' g) :
    ∃ (φ : ℕ → ℕ) (V : ℝ × Y → ℍ[ℝ]), StrictMono φ ∧ (∃ M, ∀ p, ‖V p‖ ≤ M) ∧
      ∀ p ∈ Z' ∩ Ω, ∃ K Ψ J Ψ' J' g, Ψ' 0 = p ∧ IsNormalFunction he Ψ' J' V g ∧
        IsSheetChart he (v ∘ φ) v' (Z ∘ φ) (S ∘ φ) Z' (δ ∘ φ) K Ψ J Ψ' J' g := by
  let P (φ : ℕ → ℕ) (p : ↥(Z' ∩ Ω)) : Prop := ∃ K Ψ J Ψ' J' g, Ψ' 0 = (p : ℝ × Y) ∧
    MapsTo Ψ' (ball 0 2) Ω ∧ IsSheetChart he (v ∘ φ) v' (Z ∘ φ) (S ∘ φ) Z' (δ ∘ φ) K Ψ J Ψ' J' g
  have hY : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨φ, hφ, h2⟩ := exists_strictMono_forall (Ω := univ) (P := P)
    (fun φ ψ χ p ⟨K, Ψ, J, Ψ', J', g, h3, h4, h5⟩ hχ hψ =>
      ⟨K, _, _, Ψ', J', g, h3, h4, h5.comp_of_eventuallyEq hχ hψ⟩) fun φ hφ p _ => by
    obtain ⟨χ, hχ, K, Ψ, J, Ψ', J', g, h3, h4, h5⟩ := h2 φ hφ p p.2
    have h6 := h5.eventually (hδ.comp (hφ.comp hχ).tendsto_atTop) h4
    rw [h3] at h6
    exact ⟨χ, hχ, ((continuous_subtype_val.tendsto p).eventually h6).mono fun q hq => hq q.2.1⟩
  obtain ⟨V, hV, h3⟩ := exists_displacementField hι (hδ.comp hφ.tendsto_atTop) hΩ
    (fun Q hQ hQΩ => hφ.tendsto_atTop.eventually (h1 Q hQ hQΩ)) fun p hp => by
      obtain ⟨K, Ψ, J, Ψ', J', g, h3, -, h4⟩ := h2 ⟨p, hp⟩ trivial
      exact ⟨K, Ψ, J, Ψ', J', g, h3, h4⟩
  refine ⟨φ, V, hφ, hV, fun p hp => ?_⟩
  obtain ⟨K, Ψ, J, Ψ', J', g, h4, h5, h6⟩ := h2 ⟨p, hp⟩ trivial
  refine ⟨K, Ψ, J, Ψ', J', g, h4, ⟨h6.contDiffOn, h6.wirtingerBar_eq, fun ζ hζ =>
    h3 K Ψ J Ψ' J' g h6 ζ hζ (h5 ?_)⟩, h6⟩
  simpa using (mem_ball_zero_iff.1 hζ).trans one_lt_two

end Sheet

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

variable [MeasurableSpace Y] [BorelSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

/-- **The limit of the displacement.** Here `Y` is restricted to the universe `Type`, as it is in
`exists_subseq_isSheetChart`; the statement does not cover `Y` in higher universes. -/
theorem exists_subseq_displacement {o : Manifold.Orientation (𝓡 3) Y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsReebFrame o he α v) {N : ℕ}
    {ι : Y → EuclideanSpace ℝ (Fin N)}
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι ∧ Function.Injective ι ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι y))
    {E : ℝ} {r δ a : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {Z : ℕ → Set (ℝ × Y)}
    {Z' Ω : Set (ℝ × Y)} {c : ℕ → (ℂ → ℝ × Y) → ℤ} {m : ℝ × Y → ℕ} (hr : Tendsto r atTop atTop)
    (hz : ∀ n, IsThickPath he u v b E (r n) (z n))
    (hc : ∀ n, IsDiscCount (smallSet he u v (z n)) (c n) ∧
      ∃ τ, IsWindingForm he u v (z n) τ ∧ IsCountingForm (smallSet he u v (z n)) (c n) τ)
    (hΩ : IsOpen Ω) (hm : ∀ p ∈ Ω, (p ∈ Z' → m p = 1) ∧ (p ∉ Z' → m p = 0))
    (hlim : TendstoCurve α (leftMul he v) Ω (fun n => smallSet he u v (z n)) c a m)
    (hZ : ∀ p ∈ Z' ∩ Ω, ∃ Ψ Ψ', Ψ' 0 = p ∧ TendstoAxisChart he v Z Z' Ψ Ψ')
    (hδ : Tendsto δ atTop (𝓝 0)) (hδr : ∀ n, 1 ≤ E * δ n * √(r n))
    (h1 : ∀ Q, IsCompact Q → Q ⊆ Ω → ∀ᶠ n in atTop, ∀ p ∈ Q,
      alphaPath he u v (z n) (p.1 + a n) p.2 = 0 →
        ∃ q ∈ Z n, dist (p.1, ι p.2) (q.1, ι q.2) ≤ δ n) :
    ∃ (φ : ℕ → ℕ) (V : ℝ × Y → ℍ[ℝ]), StrictMono φ ∧ (∃ M, ∀ p, ‖V p‖ ≤ M) ∧
      ∀ p ∈ Z' ∩ Ω, ∃ K Ψ Ψ' J' g, Ψ' 0 = p ∧ IsAxisChart he v K Z' Ψ' J' ∧
        IsNormalFunction he Ψ' J' V g ∧ TendstoAxisChart he v (Z ∘ φ) Z' Ψ Ψ' ∧
        ∀ η > 0, ∀ᶠ n in atTop, ∀ x ∈ ball (0 : ℂ × ℂ) (1 / 2),
          alphaPath he u v (z (φ n)) ((Ψ n x).1 + a (φ n)) (Ψ n x).2 = 0 →
            ‖x.2 - δ (φ n) * g x.1‖ ≤ η * δ (φ n) := by
  have hδ' : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hδ, ?_⟩
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    have h2 : 0 ≤ E * r n := le_trans (intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
      integral_nonneg fun y => by positivity) ((hz n).energy_le 0)
    have h3 := pos_of_mul_pos_left (one_pos.trans_le (hδr n)) (Real.sqrt_nonneg (r n))
    exact pos_of_mul_pos_right h3 (nonneg_of_mul_nonneg_left h2 hn)
  obtain ⟨φ, V, hφ, hV, h2⟩ := exists_subseq_isNormalFunction hι hδ' hΩ
    (v := fun _ _ => v) (S := fun n => {p | alphaPath he u v (z n) (p.1 + a n) p.2 = 0}) h1
    fun φ hφ p hp => by
      have hφ' := hφ.tendsto_atTop
      obtain ⟨Ψ, Ψ', h3, K, J, J', h4, h5, h6⟩ := hZ p hp
      obtain ⟨χ, hχ, K₁, Ψ₁, J₁, Ψ₁', J₁', g, h7, h8, h9⟩ := exists_subseq_isSheetChart hdir hn hv
        hv1 hb hα hι (hr.comp hφ') (fun n => hz (φ n)) (fun n => hc (φ n)) hΩ hm (hlim.comp hφ)
        (hδ'.comp hφ') (fun n => hδr (φ n)) (fun Q hQ hQΩ => hφ'.eventually (h1 Q hQ hQΩ))
        (Z := Z ∘ φ) (Z' := Z') ⟨K, J ∘ φ, J', h4, hφ'.eventually h5, fun q hq =>
          (h6 q hq).comp hφ'⟩ (h3 ▸ hp.2)
      exact ⟨χ, hχ, K₁, Ψ₁, J₁, Ψ₁', J₁', g, h7.trans h3, h8, h9⟩
  refine ⟨φ, V, hφ, hV, fun p hp => ?_⟩
  obtain ⟨K, Ψ, J, Ψ', J', g, h4, h5, h6⟩ := h2 p hp
  refine ⟨K, Ψ, Ψ', J', g, h4, h6.isAxisChart, h5, ⟨K, J, J', h6.isAxisChart,
    h6.eventually_isAxisChart, h6.tendsto⟩, fun η hη => ?_⟩
  filter_upwards [h6.eventually_norm_sub_le (1 / 2) η (by norm_num) hη] with n hn x hx hx0
  rw [mem_ball_zero_iff] at hx
  exact (hn x.1 (mem_closedBall_zero_iff.2 ((norm_fst_le x).trans hx.le))).2 x.2
    (mem_ball_zero_iff.2 (((norm_snd_le x).trans_lt hx).trans (by norm_num))) hx0

end SeibergWitten.VortexPosition
