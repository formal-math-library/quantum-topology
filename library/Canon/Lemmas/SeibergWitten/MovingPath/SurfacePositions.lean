/-
The positions of the zeros of solutions near surfaces that come to rest.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.DisplacementLimit
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisClose
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisTangent
import Canon.Lemmas.Topology.MetricSpace.NearlyFarthest

/-!
# The positions of the zeros near a surface

Let the zeros of solutions of the Seiberg-Witten equations for the parameters `r n` tend to a
surface that comes to rest at both ends. After division by their size the displacements of the zeros
from the surface have a limit, which solves the linearised equation of holomorphic curves. If all
such limits are tangent to the surface, then the zeros are within `o(1 / √(r n))` of it, at all
times.

## Main results

* `SeibergWitten.MovingPath.HasDisplacement.isNormalSolutionOver`: limits of displacements.
* `SeibergWitten.MovingPath.HasDisplacement.eventually_exists_dist_le`: tangent displacements.
* `SeibergWitten.MovingPath.IsSteadySurface.eventually_isNearOver`: **the positions of the zeros**.
-/

open EmbeddedContact Filter Metric SeibergWitten.LargeField Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}

omit [CompactSpace Y] [T2Space Y] in
/-- **The limit of displacements** is a normal solution of the linearised equation. -/
theorem HasDisplacement.isNormalSolutionOver {v : ℕ → ℝ → Y → Fin 3 → ℝ} {v' : ℝ → Y → Fin 3 → ℝ}
    {Z S : ℕ → Set (ℝ × Y)} {Z' : Set (ℝ × Y)} {O : Set Y} {δ : ℕ → ℝ} {V : ℝ × Y → ℍ[ℝ]}
    (h : HasDisplacement he v v' Z S Z' O δ V) : IsNormalSolutionOver he v' Z' O V := by
  intro p hp hpO
  obtain ⟨K, _, _, Ψ, J, g, h0, h1, h2⟩ := h p hp hpO
  exact ⟨K, Ψ, J, g, h0, h2.isAxisChart, h1⟩

/-- **Tangent displacements**: if the displacement of the sets `S n` from the surfaces `Z n` is
tangent to their limit, then near it they are within `o(δ n)` of the surfaces. -/
theorem HasDisplacement.eventually_exists_dist_le {v : ℕ → ℝ → Y → Fin 3 → ℝ}
    {v' : ℝ → Y → Fin 3 → ℝ} {Z S : ℕ → Set (ℝ × Y)} {Z' : Set (ℝ × Y)} {O : Set Y} {δ : ℕ → ℝ}
    {V : ℝ × Y → ℍ[ℝ]} (h : HasDisplacement he v v' Z S Z' O δ V) (ht : IsTangentOver he v' Z' O V)
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ) {p : ℝ × Y} (hp : p ∈ Z')
    (hpO : p.2 ∈ O) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℕ × (ℝ × Y) in atTop ×ˢ 𝓝 p, x.2 ∈ S x.1 →
      ∃ q ∈ Z x.1, dist (x.2.1, κ x.2.2) (q.1, κ q.2) ≤ ε * δ x.1 := by
  obtain ⟨K, Ψ, J, Ψ', J', g, rfl, hV, hg⟩ := h p hp hpO
  obtain ⟨K₁, Ψ₁, J₁, a, h0, h1, ha⟩ := ht _ hp hpO
  have hb : ((0 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  have hg0 : g 0 = 0 := by
    obtain ⟨b, hb'⟩ := hV.exists_eq 0 (mem_ball_self one_pos)
    obtain ⟨c, hc⟩ := hg.isAxisChart.exists_eq_of_graph h1.isBox isOpen_ball (f := fun _ => 0)
      (x := 0) hb h0.symm (differentiableAt_const _) (((isOpen_ball.preimage (by fun_prop :
        Continuous fun y : ℂ => (y, (0 : ℂ)))).eventually_mem hb).mono fun y hy =>
          (h1.mem_iff _ hy).2 rfl) a
    have h2 := hg.isAxisChart.norm_le 0 hb ((b, g 0) - (c, 0))
    have h3 : boxQuaternion he Ψ' 0 (b, g 0) = boxQuaternion he Ψ' 0 (c, 0) := by
      rw [hc, fderiv_fun_const]
      exact hb'.trans ha.symm
    rw [map_sub, h3, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h2
    exact congrArg Prod.snd h2
  have h2 : TendstoAxisChart he v v' Z Z' Ψ Ψ' :=
    ⟨K, J, J', hg.isAxisChart, hg.eventually_isAxisChart, hg.tendsto⟩
  refine h2.eventually_exists_norm_sub_le (D := S) (δ := δ) (g := g)
    (hg.contDiffOn.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)) hg0 (fun η hη => by
      filter_upwards [hg.eventually_norm_sub_le (1 / 2) η (by norm_num) hη] with n hn x hx hxS
      rw [mem_ball_zero_iff] at hx
      exact (hn x.1 (mem_closedBall_zero_iff.2 ((norm_fst_le x).trans hx.le))).2 x.2
        (mem_ball_zero_iff.2 ((norm_snd_le x).trans_lt (hx.trans one_half_lt_one))) hxS)
    (F := fun p => (p.1, κ p.2)) ?_ hε
  exact contMDiff_fst.contMDiffAt.prodMk_space ((hκ.comp contMDiff_snd).contMDiffAt.of_le (by simp))

omit [CompactSpace Y] [T2Space Y] in
/-- **Coordinates near the ends** of the surface, about any point of the cylinder there. -/
private theorem IsSteadySurface.exists_tendstoAxisChart_cylinder {d : ℝ → Y → Fin 3 → ℝ}
    {S : Set (ℝ × Y)} {O : Set Y} {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y}
    (hS : IsSteadySurface he d S O d' L) {ς : ℤˣ} {w : ℝ × Y} (hO : w.2 ∈ O) (hw : w.2 ∈ L ς)
    {a : ℕ → ℝ} (ha : Tendsto (fun n => (ς : ℤ) * a n) atTop atTop) : ∃ Ψ Ψ', Ψ' 0 = w ∧
      TendstoAxisChart he (fun n t => d (t + a n)) (fun _ => d' ς) (fun n => raise (a n) ⁻¹' S)
        (univ ×ˢ L ς) Ψ Ψ' := by
  obtain ⟨Ψ, Ψ', h0, K, J, J', h', h, hlim⟩ := hS.exists_tendstoAxisChart ς w.2 hO hw
    (fun n => a n + w.1) (by simpa [mul_add] using ha.atTop_add tendsto_const_nhds)
  refine ⟨fun n x => raise w.1 (Ψ n x), fun x => raise w.1 (Ψ' x), by simp [h0, raise], K, J, J',
    ?_, h.mono fun n hn => ?_, fun x hx => ?_⟩
  · have h1 : raise w.1 '' univ ×ˢ L ς = univ ×ˢ L ς := by
      ext x
      rw [mem_image_raise_iff]
      simp [raise]
    simpa [h1] using h'.raise w.1
  · have h1 : raise w.1 '' (raise (a n + w.1) ⁻¹' S) = raise (a n) ⁻¹' S := by
      ext x
      rw [mem_image_raise_iff]
      simp [raise, add_assoc]
    have h2 (t : ℝ) : t - w.1 + (a n + w.1) = t + a n := by ring
    simpa only [h1, h2] using hn.raise w.1
  · exact ((hlim x hx).fst_nhds.add_const w.1).prodMk_nhds (hlim x hx).snd_nhds

variable [MeasurableSpace Y] [BorelSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {ι : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {d : ℝ → Y → Fin 3 → ℝ} {S : Set (ℝ × Y)}
  {O : Set Y} {z : ι → ℕ → ℝ → MonopoleFloer.Field Y} (hr : Tendsto r atTop atTop)
  (hz : HaveBoundsOver he u r W d O z)

include hdir hn hκ hr hz

/-- **Zeros near a point of the limit** of the moved surfaces, if their displacements are tangent
there: some of them are within `o(δ n)` of the surface. -/
private theorem exists_dist_le_of_tendsto (hO : IsOpen O) (j : ι)
    (hc : CountsOneOver he u r W d S O (z j)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝[>] 0)) {E : ℝ} (hδr : ∀ n, 1 ≤ E * δ n * √(r (φ n)))
    (h1 : ∀ A, IsCompact A → A ⊆ O →
      ∀ᶠ n in atTop, IsNearOver κ A (δ n) (zeroSet he u (W (φ n)) (z j (φ n))) S)
    {p : ℕ → ℝ × Y} (hp : ∀ n, p n ∈ zeroSet he u (W (φ n)) (z j (φ n))) {ε : ℝ} (hε : 0 < ε)
    ⦃a : ℕ → ℝ⦄ ⦃d' : ℝ → Y → Fin 3 → ℝ⦄ ⦃Z' : Set (ℝ × Y)⦄ (hd : ∀ p : ℝ × Y, p.2 ∈ O →
      Tendsto (fun x : ℕ × ℝ × Y => d (x.2.1 + a x.1) x.2.2) (atTop ×ˢ 𝓝 p) (𝓝 (d' p.1 p.2)))
    (hZ : ∀ p ∈ Z', p.2 ∈ O → ∃ Ψ Ψ', Ψ' 0 = p ∧
      TendstoAxisChart he (fun n t => d (t + a n)) d' (fun n => raise (a n) ⁻¹' S) Z' Ψ Ψ')
    (hV : ∀ (ψ : ℕ → ℕ) (V : ℝ × Y → ℍ[ℝ]), StrictMono ψ → (∃ M, ∀ p, ‖V p‖ ≤ M) →
      HasDisplacement he (fun n t => d (t + a (ψ n))) d' (fun n => raise (a (ψ n)) ⁻¹' S)
        (fun n => raise (a (ψ n)) ⁻¹' zeroSet he u (W (φ (ψ n))) (z j (φ (ψ n)))) Z' O (δ ∘ ψ) V →
          IsTangentOver he d' Z' O V) ⦃p' : ℝ × Y⦄ (hp' : p' ∈ Z') (hO' : p'.2 ∈ O)
    (hpp' : Tendsto (fun n => raise (-a n) (p n)) atTop (𝓝 p')) :
    ∃ n, ∃ q ∈ S, dist ((p n).1, κ (p n).2) (q.1, κ q.2) ≤ ε * δ n := by
  have hdist (b : ℝ) (p q : ℝ × Y) : dist (p.1 + b, κ p.2) (q.1 + b, κ q.2) =
      dist (p.1, κ p.2) (q.1, κ q.2) := by
    simp only [Prod.dist_eq, dist_add_right]
  obtain ⟨ψ, V, hψ, hVM, hVδ⟩ := exists_subseq_hasDisplacement hdir hn hκ
    (hr.comp hφ.tendsto_atTop) (W := W ∘ φ) (z := fun j => z j ∘ φ)
      (fun A hA hAO => (hz A hA hAO).imp fun κ h => hφ.tendsto_atTop.eventually h) hO j
        (fun A K hA hAO => hφ.tendsto_atTop.eventually (hc A K hA hAO)) hd hZ hδ (.of_forall hδr)
    fun Q hQ hQO => by
      filter_upwards [h1 (Prod.snd '' Q) (hQ.image continuous_snd)
        (image_subset_iff.2 fun p hp => (hQO hp).2)] with n h2 p hp h3
      obtain ⟨q, hq, h4⟩ := h2 _ h3 ⟨p, hp, rfl⟩
      refine ⟨raise (-a n) q, by simpa [raise] using hq, (hdist (a n) _ _).symm.trans_le ?_⟩
      simpa [raise] using h4
  have h2 := (tendsto_id.prodMk (hpp'.comp hψ.tendsto_atTop)).eventually
    (hVδ.eventually_exists_dist_le (hV ψ V hψ hVM hVδ) hκ.1 hp' hO' hε)
  obtain ⟨n, hn⟩ := h2.exists
  obtain ⟨q, hq, h3⟩ := hn (by simpa [raise] using hp (ψ n))
  refine ⟨ψ n, _, hq, le_trans (le_of_eq ?_) h3⟩
  refine Eq.trans ?_ (hdist (a (ψ n)) (raise (-a (ψ n)) (p (ψ n))) q)
  simp [raise]

/-- **The positions of the zeros**: they are within `o(1 / √r)` of the surface `S`, at all times, if
bounded solutions of the linearised equation along it are tangent. -/
theorem IsSteadySurface.eventually_isNearOver {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y}
    (hS : IsSteadySurface he d S O d' L) (j : ι) (hc : CountsOneOver he u r W d S O (z j))
    {A₀ : Set Y} (hA₀ : IsCompact A₀) (hA₀O : A₀ ⊆ O)
    (h0 : ∀ η > 0, ∀ᶠ n in atTop, IsNearOver κ A₀ η (zeroSet he u (W n) (z j n)) S) {C : ℝ}
    (h1 : ∀ A, IsCompact A → A ⊆ O → ∀ η > 0, ∃ H₀ > 0, ∀ᶠ n in atTop, ∀ H, 0 ≤ H → H ≤ H₀ →
      IsNearOver κ A₀ H (zeroSet he u (W n) (z j n)) S →
        IsNearOver κ A (C * H + η / √(r n)) (zeroSet he u (W n) (z j n)) S)
    (h2 : ∀ ς V, (∃ M, ∀ p, ‖V p‖ ≤ M) →
      IsNormalSolutionOver he (fun _ => d' ς) (univ ×ˢ L ς) O V →
        IsTangentOver he (fun _ => d' ς) (univ ×ˢ L ς) O V)
    (h3 : ∀ (φ : ℕ → ℕ) (δ : ℕ → ℝ) (V : ℝ × Y → ℍ[ℝ]) (E : ℝ), StrictMono φ →
      Tendsto δ atTop (𝓝[>] 0) → (∀ᶠ n in atTop, 1 ≤ E * δ n * √(r (φ n))) →
      (∃ M, ∀ p, ‖V p‖ ≤ M) → HasDisplacement he (fun _ => d) d (fun _ => S)
        (fun n => zeroSet he u (W (φ n)) (z j (φ n))) S O δ V → IsTangentOver he d S O V)
    {A : Set Y} (hA : IsCompact A) (hAO : A ⊆ O) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop,
      IsNearOver κ A (η / √(r n)) (zeroSet he u (W n) (z j n)) S := by
  have hr' : Tendsto (fun n => √(r n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hr
  have hmono {A : Set Y} {H H' : ℝ} {Z : Set (ℝ × Y)} (hH : H ≤ H') (h : IsNearOver κ A H Z S) :
      IsNearOver κ A H' Z S := fun p hp hpA => (h p hp hpA).imp fun q hq => ⟨hq.1, hq.2.trans hH⟩
  have hM : 1 ≤ |C| + 1 := le_add_of_nonneg_left (abs_nonneg C)
  -- the set `A₀` is enough
  suffices key : ∀ η > 0, ∀ᶠ n in atTop,
      IsNearOver κ A₀ (η / √(r n)) (zeroSet he u (W n) (z j n)) S by
    obtain ⟨H₀, hH₀, h4⟩ := h1 A hA hAO (η / 2) (half_pos hη)
    have h5 : 0 < η / 2 / (|C| + 1) := by positivity
    filter_upwards [h4, key _ h5, (tendsto_const_nhds.div_atTop hr').eventually_lt_const hH₀,
      hr'.eventually_gt_atTop 0] with n a1 a2 a3 a4
    refine hmono ?_ (a1 _ (div_pos h5 a4).le a3.le a2)
    calc _ ≤ (|C| + 1) * (η / 2 / (|C| + 1) / √(r n)) + η / 2 / √(r n) := by
          gcongr
          linarith [le_abs_self C]
      _ = η / √(r n) := by
          field_simp
          ring
  intro η hη
  by_contra hcon
  -- the farthest zeros
  obtain ⟨φ, hφ, h4⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually
    ((h0 1 one_pos).and (hr'.eventually_gt_atTop 0)))
  have h5 (n : ℕ) := exists_half_le_dist (F := fun p : ℝ × Y => (p.1, κ p.2)) (A := S)
    (B := {p ∈ zeroSet he u (W (φ n)) (z j (φ n)) | p.2 ∈ A₀}) (div_pos hη (h4 n).2.2)
    (fun p hp => (h4 n).2.1 p hp.1 hp.2) (by
      obtain ⟨h5, -⟩ := h4 n
      simp only [IsNearOver, not_forall, not_exists, not_and, not_le] at h5
      obtain ⟨p, hp, hpA, h5⟩ := h5
      exact ⟨p, ⟨hp, hpA⟩, h5⟩)
  choose δ h5 h6 h7 using h5
  choose p hp hpS using h6
  have hδ0 (n : ℕ) : 0 < δ n := (div_pos hη (h4 n).2.2).trans_le (h5 n)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans (hδ0 n), fun a ha => ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually (h0 (a / 4) (by positivity))] with n hn
    obtain ⟨q, hq, h8⟩ := hn (p n) (hp n).1 (hp n).2
    linarith [hpS n q hq]
  -- the zeros over larger compact sets
  have h8 (A : Set Y) (hA : IsCompact A) (hAO : A ⊆ O) : ∀ᶠ n in atTop,
      IsNearOver κ A ((|C| + 1) * δ n) (zeroSet he u (W (φ n)) (z j (φ n))) S := by
    obtain ⟨H₀, hH₀, h9⟩ := h1 A hA hAO η hη
    filter_upwards [hφ.tendsto_atTop.eventually h9, hδ.eventually_lt_const hH₀] with n a1 a2
    refine hmono ?_ (a1 _ (hδ0 n).le a2.le fun q hq hqA => h7 n q ⟨hq, hqA⟩)
    nlinarith [le_abs_self C, h5 n, hδ0 n]
  -- a subsequence
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨⟨t, y⟩, ψ, hψ, hψp⟩ :=
    SeqCompactSpace.tendsto_subseq fun n => (((p n).1 : EReal), (p n).2)
  have hy : Tendsto (fun n => (p (ψ n)).2) atTop (𝓝 y) := hψp.snd_nhds
  have hyO : y ∈ O := hA₀O (hA₀.isClosed.mem_of_tendsto hy (.of_forall fun n => (hp _).2))
  choose q hq hpq using fun n => h7 n (p n) (hp n)
  have hδψ := hδ.comp hψ.tendsto_atTop
  have hq2 : Tendsto (fun n => (q (ψ n)).2) atTop (𝓝 y) :=
    (hκ.1.continuous.isClosedEmbedding hκ.2.1).isInducing.tendsto_nhds_iff.2
      (tendsto_of_tendsto_of_dist ((hκ.1.continuous.tendsto y).comp hy) (squeeze_zero
        (fun _ => dist_nonneg) (fun n => (le_max_right _ _).trans (hpq (ψ n))) hδψ))
  have hq1 : Tendsto (fun n => (q (ψ n)).1 - (p (ψ n)).1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (dist_eq_norm' _ _).symm.trans_le
      ((le_max_left _ _).trans (hpq (ψ n)))) hδψ
  have hδ' : Tendsto (fun n => (|C| + 1) * δ (ψ n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => mul_pos (by linarith) (hδ0 _)⟩
    simpa using hδψ.const_mul (|C| + 1)
  have hδr (n : ℕ) : 1 ≤ η⁻¹ * ((|C| + 1) * δ (ψ n)) * √(r (φ (ψ n))) := by
    have h9 := (div_le_iff₀ (h4 (ψ n)).2.2).1 (h5 (ψ n))
    calc 1 = η⁻¹ * (1 * η) := by rw [one_mul, inv_mul_cancel₀ hη.ne']
      _ ≤ η⁻¹ * ((|C| + 1) * (δ (ψ n) * √(r (φ (ψ n))))) := by gcongr
      _ = _ := by ring
  have key := exists_dist_le_of_tendsto hdir hn hκ hr hz hS.isOpen j hc (hφ.comp hψ) hδ' hδr
    (fun A hA hAO => hψ.tendsto_atTop.eventually (h8 A hA hAO)) (fun n => (hp (ψ n)).1)
      (ε := 1 / 4 / (|C| + 1)) (by positivity)
  have h0r : raise (M := Y) 0 = id := funext fun w => by simp [raise]
  have hfalse : ¬ ∃ n, ∃ q ∈ S, dist ((p (ψ n)).1, κ (p (ψ n)).2) (q.1, κ q.2) ≤
      1 / 4 / (|C| + 1) * ((|C| + 1) * δ (ψ n)) := by
    rintro ⟨n, q, hq, h9⟩
    have h10 := hpS (ψ n) q hq
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)] at h9
    linarith [hδ0 (ψ n)]
  have hend {ς : ℤˣ} (hς : Tendsto (fun n => (ς : ℤ) * (p (ψ n)).1) atTop atTop) : False := by
    have hςς : ((ς : ℤ) : ℝ) * ((ς : ℤ) : ℝ) = 1 := by
      exact_mod_cast Int.units_coe_mul_self ς
    refine hfalse (key (a := fun n => (p (ψ n)).1) (d' := fun _ => d' ς) (Z' := univ ×ˢ L ς)
      (fun w hw => ?_) (fun w hw hwO => hS.exists_tendstoAxisChart_cylinder hwO hw.2 hς)
        (fun χ V hχ hVM hV => ?_) (p' := (0, y)) ⟨trivial, ?_⟩ hyO ?_)
    · have h9 : Tendsto (fun x : ℕ × ℝ × Y => ((ς : ℤ) * (x.2.1 + (p (ψ x.1)).1), x.2.2))
          (atTop ×ˢ 𝓝 w) (atTop ×ˢ 𝓝 w.2) := by
        refine Tendsto.prodMk ?_ ((continuous_snd.tendsto w).comp tendsto_snd)
        simp only [mul_add]
        exact (((continuous_fst.tendsto w).const_mul ((ς : ℤ) : ℝ)).comp tendsto_snd).add_atTop
          (hς.comp tendsto_fst)
      refine ((hS.tendsto ς w.2 hw).comp h9).congr fun x => ?_
      simp [← mul_assoc, hςς]
    · exact h2 ς V hVM hV.isNormalSolutionOver
    · by_contra hyL
      have h9 := hς.atTop_add (hq1.const_mul ((ς : ℤ) : ℝ))
      simp only [← mul_add, add_sub_cancel] at h9
      obtain ⟨n, hn⟩ := ((h9.prodMk hq2).eventually (hS.eventually_notMem ς y hyO hyL)).exists
      exact hn (by simpa [← mul_assoc, hςς] using hq (ψ n))
    · simpa [raise] using tendsto_const_nhds.prodMk_nhds hy
  induction t with
  | bot => exact hend (ς := -1) (by simpa using EReal.tendsto_coe_nhds_bot_iff.1 hψp.fst_nhds)
  | top => exact hend (ς := 1) (by simpa using EReal.tendsto_coe_nhds_top_iff.1 hψp.fst_nhds)
  | coe t =>
    have ht := EReal.tendsto_coe.1 hψp.fst_nhds
    have ht' : Tendsto (fun n => q (ψ n)) atTop (𝓝 (t, y)) := by
      simpa using (ht.add hq1).prodMk_nhds hq2
    refine hfalse (key (a := fun _ => 0) (d' := d) (Z' := S) (fun w hw => ?_) (fun w hw hwO => ?_)
      (fun χ V hχ hVM hV => ?_) (p' := (t, y)) ?_ hyO ?_)
    · simpa [Function.comp_def] using (hS.continuousAt w hw).tendsto.comp tendsto_snd
    · obtain ⟨K, A', -, -, h9⟩ :=
        hS.exists_isAxisChart {w.2} isCompact_singleton (singleton_subset_iff.2 hwO)
      obtain ⟨Ψ, J, h10, h11, -⟩ := h9 w hw rfl
      exact ⟨fun _ => Ψ, Ψ, h10, K, fun _ => J, J, h11,
        .of_forall fun n => by simpa [h0r] using h11, fun _ _ => tendsto_const_nhds⟩
    · exact h3 (φ ∘ ψ ∘ χ) _ V η⁻¹ (hφ.comp (hψ.comp hχ)) (hδ'.comp hχ.tendsto_atTop)
        (.of_forall fun n => hδr (χ n)) hVM (by simpa [h0r] using hV)
    · exact hS.mem_of_mem_closure _ (mem_closure_of_tendsto ht' (.of_forall fun n => hq _)) hyO
    · simpa [h0r] using ht.prodMk_nhds hy

end SeibergWitten.MovingPath
