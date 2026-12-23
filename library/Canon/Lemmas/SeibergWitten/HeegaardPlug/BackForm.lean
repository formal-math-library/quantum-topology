/-
A one-form behind the pages that is small where a barrier grows slowly.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatAngle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFormBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandlePrimitive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PositiveSum
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallForms

/-!
# One-forms behind the pages

The one-form of an aligned field can be changed by the differential of a function, such that it is
small on the lines of the curves and in the planes of the handles. Then it is small where a barrier
grows slowly.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatBarrier.exists_form`: the one-form.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_isPositiveAt_back`: it can be added to a multiple
  of the gradient of a barrier.
-/

open Complex Filter Manifold Metric Set Topology
open SeibergWitten.MovingPath
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {ρ r r₀ s B' k : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {t : Fin g ⊕ Fin g → ℂ × ℝ → ℝ}
  {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}
  {u : Fin g ⊕ Fin g → ℂ × ℝ → ℝ} {F₀ : ExactField o} {K C : ℝ}

/-- **A one-form that is small** on the lines of the curves and in the planes of the handles. It has
the same differential as that of the field. In the flat balls it is `- y dx`. -/
theorem HasFlatBarrier.exists_form [T2Space M]
    (h : N.HasFlatBarrier F₀ ρ r r₀ s B' k K C φ t e m G u) (hw : 0 < w) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hB : B' ≤ B) {b δ' : ℝ} (hbB : b < B') (hHb : H.radius 1 < b) (hδ : δ' ≤ δ)
    {N' : AlignedField F A H P ν ε δ' μ b} (hN'l : N'.line = N.line)
    (hN'h : ∀ j p, N'.handle j p = N.handle j p) :
    ∃ (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (e₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (C₀ : ℝ), IsSmoothForm (𝓡 3) α ∧ extDeriv (𝓡 3) α = extDeriv (𝓡 3) N'.form ∧
      (∀ j, ∀ p ∈ lineDomain δ' μ (-δ') (N.delay j - μ), ∀ v : ℂ × ℝ, α (N'.line j p)
        (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N'.line j) p v) = -p.1.im * v.1.re) ∧
      (∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 → t j q ≤ μ / 64 → ∀ v : ℂ × ℝ,
        α (φ j q) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (φ j) q v) =
          -(zeroSign j * ρ ^ 2 / 2 * (q.2 * (conj q.1 * v.1).im))) ∧
      (∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) b, ∀ v : EuclideanSpace ℝ (Fin 3),
        α (N'.handle j p) (fun _ => mfderiv (𝓡 3) (𝓡 3) (N'.handle j) p v) =
          zeroSign j * μ ^ 2 * (H.form p (fun _ => v) - fderiv ℝ e₀ p v)) ∧
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) b,
        |H.form p (fun _ => H.vector (H.field p) p) - fderiv ℝ e₀ p (H.vector (H.field p) p)| ≤
          C₀ * p 2 ^ 2 ∧
        ∀ v : EuclideanSpace ℝ (Fin 3),
          |H.form p (fun _ => v) - fderiv ℝ e₀ p v| ≤ C₀ * |p 2| * ‖v‖ ∧
          |H.form p (fun _ => v) - fderiv ℝ e₀ p v| ≤ C₀ * (H.field p ⬝ᵥ H.field p) * ‖v‖ := by
  have hR := H.strictMono_radius
  have hHC : H.core < H.radius (1 / 2) := (H.le_radius 0 le_rfl).trans_lt (hR (by norm_num))
  have hHb' : H.radius (1 / 2) < b := (hR (by norm_num)).trans hHb
  have hN'F : N'.IsFlat ρ φ := fun j => by
    obtain ⟨l, α, hl, h1, h2⟩ := h.isFlat j
    exact ⟨l, α, hl, h1, fun p hp => by
      rw [hN'h]
      exact h2 p (ball_subset_ball (by linarith) hp)⟩
  obtain ⟨e₀, he₀, he₀0, he₀C⟩ := H.exists_primitive hHC
  obtain ⟨C₀, hC₀⟩ := he₀C b
  have hr₂ : √((1 + r₀ ^ 2) / 2) ^ 2 = (1 + r₀ ^ 2) / 2 := Real.sq_sqrt (by positivity)
  obtain ⟨α, hα, hαd, hαφ, hαH⟩ := N'.exists_flatForm hHC.le hHb' h.form_eq h.isFlatZero h.disjoint
    hN'F he₀ he₀0 (r := √((1 + r₀ ^ 2) / 2)) (by linarith [h.sq_lt_one]) fun j p hp => by
      obtain ⟨q, hq, h1, -⟩ := h.exists_eq_handle j p (ball_subset_ball hbB.le hp)
      exact ⟨q, by linarith [h.sq_lt_one], h1.trans (hN'h j p).symm⟩
  refine ⟨α, e₀, C₀, hα, hαd, fun j p hp v => ?_, fun j q hq hqt v => ?_, hαH, hC₀⟩
  · have hp' : p ∈ lineDomain δ μ (-δ) (N.delay j) := lineDomain_mono hδ (neg_le_neg hδ)
      (sub_le_self _ hμ.le) hp
    obtain ⟨q, hq, h1⟩ := h.hasFlatLines.exists_norm_sq_le hρ hw h.sq_add_sq_le hp'
    obtain ⟨v', h2, h3⟩ := h.hasFlatLines.exists_form_eq h.isFlatZero hρ hw
      (h.sq_add_sq_le.trans_lt h.sq_lt_one) j hp' v
    rw [← h1, (φ j).left_inv (h.mem_source hq)] at h2 h3
    have h4 := hαφ j q (by linarith [h.sq_lt_one]) (fun i => by
      rw [h1, show (N'.handle i : EuclideanSpace ℝ (Fin 3) → M) = N.handle i from
        funext (hN'h i)]
      exact h.line_notMem_closedBall hw hρ zero_le_one (hR (by norm_num)) (by linarith) hp'
        (by linarith [hp.1.2])) v'
    rw [h3, h2] at h4
    rw [hN'l, neg_mul, ← h4, h1]
  · refine hαφ j q (by linarith [h.sq_lt_one]) (fun i => ?_) v
    rintro ⟨p, hp, h6⟩
    obtain ⟨q', hq', h7, h8⟩ := h.exists_eq_handle i p (closedBall_subset_ball
      (hHb'.trans hbB) hp)
    rw [← hN'h, h6] at h7
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (h.disjoint hij) ((φ i).map_source (h.mem_source hq'))
        (h7 ▸ (φ j).map_source (h.mem_source hq))
    rw [(φ i).injOn (h.mem_source hq') (h.mem_source hq) h7] at h8
    exact h8.not_ge hqt

/-- **A one-form can be added to a multiple of the gradient of a barrier**, if it is small on the
lines of the curves and in the planes of the handles, where the barrier vanishes. -/
theorem exists_isPositiveAt_back [CompactSpace M] (N : AlignedField F A H P ν ε δ μ B)
    (hμ : 0 < μ) (hδ : 0 < δ) (hneck : ∀ t ∈ Ioc 0 (d + 1), ∀ z : ℂ, |z.im| < H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ ball 0 B) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 3) α)
    {E : Set M} (hE : IsClosed E) (hK : K ∈ Ioc 0 (1 / 4))
    (h1 : ∀ x ∈ E, IsPositiveAt (N.field x) (N.gradient f x) (K • N.field x))
    (h2 : ∀ x ∈ E, f x ≠ 0 → 0 < N.gradient f x ⬝ᵥ N.field x)
    (h3 : ∀ x ∈ E, f x = 0 → ∃ j,
      (∃ p ∈ lineDomain δ μ (-δ) (N.delay j - μ), p.1.im = 0 ∧ N.line j p = x) ∨
        ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, p 2 = 0 ∧ N.handle j p = x)
    (hm : ∀ j, ContDiff ℝ ∞ (m j)) (hm0 : ∀ j, ∀ t < N.delay j, 0 < deriv (m j) t)
    (hfm : ∀ j, ∀ p ∈ lineDomain δ μ (-δ) (N.delay j - μ),
      f (N.line j p) = -zeroSign j * (m j p.2 * p.1.im ^ 2))
    (hαm : ∀ j, ∀ p ∈ lineDomain δ μ (-δ) (N.delay j - μ), ∀ v : ℂ × ℝ, α (N.line j p)
      (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p v) = -p.1.im * v.1.re)
    (hk : 0 < k) (hG : ContDiff ℝ ∞ G) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hGc : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) B,
      c₀ * p 2 ^ 2 ≤ -fderiv ℝ G p (H.vector (H.field p) p))
    {e₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (heC : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) B,
      |H.form p (fun _ => H.vector (H.field p) p) - fderiv ℝ e₀ p (H.vector (H.field p) p)| ≤
          C₀ * p 2 ^ 2 ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
        |H.form p (fun _ => v) - fderiv ℝ e₀ p v| ≤ C₀ * |p 2| * ‖v‖)
    (hfG : ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B,
      f (N.handle j p) = -zeroSign j * (k * G p))
    (hαG : ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ v : EuclideanSpace ℝ (Fin 3),
      α (N.handle j p) (fun _ => mfderiv (𝓡 3) (𝓡 3) (N.handle j) p v) =
        zeroSign j * μ ^ 2 * (H.form p (fun _ => v) - fderiv ℝ e₀ p v)) :
    ∃ C' : ℝ, ∀ x ∈ E, ∀ s ∈ ({-1, 1} : Set ℝ), IsPositiveAt (N.field x)
      (C' • N.gradient f x + s • fun k => α x fun _ => N.frame k x) (C' • N.field x) := by
  refine N.exists_isPositiveAt_add hf hα hE hK h1 fun x hx hx0 => ?_
  obtain ⟨j, ⟨p, hp, -, rfl⟩ | ⟨p, hp, -, rfl⟩⟩ := h3 x hx (by
    by_contra h4
    exact (h2 x hx h4).ne' hx0)
  · have hO := (isOpen_lineDomain δ μ (-δ) (N.delay j - μ)).mem_nhds hp
    have hsub : lineDomain δ μ (-δ) (N.delay j - μ) ⊆ lineDomain δ μ (-δ) (N.delay j) :=
      lineDomain_mono le_rfl le_rfl (sub_le_self _ hμ.le)
    obtain ⟨C', h4⟩ := N.exists_form_le_line hf (hsub hp)
      (eventually_of_mem hO fun q hq => N.isLineMap_turn hμ hδ hneck (hsub hq)) (hm j)
      (hm0 j _ (hsub hp).1.2) (eventually_of_mem hO (hfm j)) (eventually_of_mem hO (hαm j))
    exact ⟨C', h4.filter_mono nhdsWithin_le_nhds⟩
  · obtain ⟨b, hpb, hbB⟩ := exists_between (mem_ball_zero_iff.1 hp)
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 3)) b ⊆ closedBall 0 B :=
      closedBall_subset_closedBall hbB.le
    obtain ⟨C', h4⟩ := N.exists_form_le_handle hμ hf hk hG hc₀ hbB (fun p hp => hGc p (hsub hp))
      (fun p hp => heC p (hsub hp)) (hfG j) (hαG j)
    refine ⟨C', Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_⟩
    have h5 : ball (0 : EuclideanSpace ℝ (Fin 3)) b ⊆ (N.handle j).source :=
      (ball_subset_ball hbB.le).trans (N.isScaled j).source_eq.ge
    filter_upwards [((N.handle j).isOpen_image_of_subset_source isOpen_ball h5).mem_nhds
      ⟨p, mem_ball_zero_iff.2 hpb, rfl⟩]
    rintro _ ⟨q, hq, rfl⟩
    exact h4 q (ball_subset_closedBall hq)

end SeibergWitten.HeegaardPlug.AlignedField
