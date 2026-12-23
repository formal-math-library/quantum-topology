/-
The limit of the displacement of the zeros of solutions from moving surfaces.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SurfaceSection
import Canon.Lemmas.SeibergWitten.VortexPosition.Displacement

/-!
# The limit of the displacement for moving fields

The zeros of solutions of the Seiberg-Witten equations with a large moving perturbation are
displaced from a surface that is holomorphic for the direction of the perturbation. For a
subsequence the displacements, divided by the distances, tend to a bounded normal field of the limit
surface that solves the linearised equation. The times of observation may tend to infinity.

## Main results

* `SeibergWitten.MovingPath.exists_subseq_hasDisplacement`
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {ι : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {d : ℝ → Y → Fin 3 → ℝ} {S : Set (ℝ × Y)}
  {O : Set Y} {z : ι → ℕ → ℝ → MonopoleFloer.Field Y} (hr : Tendsto r atTop atTop)
  (hz : HaveBoundsOver he u r W d O z)

include hdir hn hκ hr hz

/-- The zeros are nearly a sheet near each point of the limit. -/
private theorem exists_subseq_isSheetChart (hO : IsOpen O) (j : ι)
    (hc : CountsOneOver he u r W d S O (z j)) {a : ℕ → ℝ} {d' : ℝ → Y → Fin 3 → ℝ}
    {Z' : Set (ℝ × Y)} (hd : ∀ p : ℝ × Y, p.2 ∈ O →
      Tendsto (fun x : ℕ × ℝ × Y => d (x.2.1 + a x.1) x.2.2) (atTop ×ˢ 𝓝 p) (𝓝 (d' p.1 p.2)))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[>] 0)) {E : ℝ} (hδr : ∀ n, 1 ≤ E * δ n * √(r n))
    (h1 : ∀ Q : Set (ℝ × Y), IsCompact Q → Q ⊆ univ ×ˢ O → ∀ᶠ n in atTop, ∀ p ∈ Q,
      raise (a n) p ∈ zeroSet he u (W n) (z j n) →
        ∃ q, raise (a n) q ∈ S ∧ dist (p.1, κ p.2) (q.1, κ q.2) ≤ δ n)
    {Ψ : ℕ → ℂ × ℂ → ℝ × Y} {Ψ' : ℂ × ℂ → ℝ × Y} (hp : (Ψ' 0).2 ∈ O)
    (hΨ : TendstoAxisChart he (fun n t => d (t + a n)) d' (fun n => raise (a n) ⁻¹' S) Z' Ψ Ψ') :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ K Ψ₁ J Ψ₁' J' g, Ψ₁' 0 = Ψ' 0 ∧
      MapsTo Ψ₁' (ball 0 2) (univ ×ˢ O) ∧ IsSheetChart he ((fun n t => d (t + a n)) ∘ χ) d'
        ((fun n => raise (a n) ⁻¹' S) ∘ χ)
        ((fun n => raise (a n) ⁻¹' zeroSet he u (W n) (z j n)) ∘ χ) Z' (δ ∘ χ) K Ψ₁ J Ψ₁' J' g := by
  obtain ⟨K₀, J, J', hA', hA, hlim⟩ := hΨ
  obtain ⟨A, hAc, hpA, hAO⟩ := exists_compact_subset hO hp
  obtain ⟨c, hc0, hsec⟩ := hz.exists_isSheetSection hdir hn hr hAc hAO
  let z' (n : ℕ) (t : ℝ) : MonopoleFloer.Field Y := ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)
  let f (n : ℕ) (p : ℝ × Y) : ℝ :=
    ‖alphaField he u (fieldDirection (W n)) (z' n) (raise (a n) p).1 (raise (a n) p).2‖ /
      √(fieldLength (r n) (W n) (raise (a n) p).1 (raise (a n) p).2)
  have hf : ∀ᶠ n in atTop, ∀ p : ℝ × Y, p.2 ∈ A →
      (f n p = 0 ↔ raise (a n) p ∈ zeroSet he u (W n) (z j n)) := by
    filter_upwards [hz.eventually_fieldLength_pos hr hAc hAO, hr.eventually_gt_atTop 0]
      with n b1 b2 p hpA
    have b3 : √(fieldLength (r n) (W n) (raise (a n) p).1 (raise (a n) p).2) ≠ 0 :=
      (Real.sqrt_pos.2 (b1 _ _ hpA)).ne'
    have b4 : alphaField he u (fieldDirection (W n)) (z' n) (raise (a n) p).1 (raise (a n) p).2 =
        (√(r n))⁻¹ • alphaField he u (fieldDirection (W n)) (z j n) (raise (a n) p).1
          (raise (a n) p).2 := by
      simp only [alphaField, alphaPart, z', Pi.smul_apply, smul_comm (√(r n))⁻¹ (1 / 2 : ℝ),
        smul_sub, mul_smul_comm, smul_mul_assoc]
    rw [div_eq_zero_iff, or_iff_left b3, norm_eq_zero, b4, smul_eq_zero,
      or_iff_right (inv_ne_zero (Real.sqrt_pos.2 b2).ne')]
    rfl
  -- small coordinates
  have hK : 0 ≤ K₀ := (norm_nonneg _).trans
    (hA'.isAlongAxis.norm_iteratedFDeriv_le 0 (mem_ball_self two_pos))
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  have hU : IsOpen (Ioo ((Ψ' 0).1 - 1 / 2) ((Ψ' 0).1 + 1 / 2) ×ˢ interior A) :=
    isOpen_Ioo.prod isOpen_interior
  have hU0 : Ψ' 0 ∈ Ioo ((Ψ' 0).1 - 1 / 2) ((Ψ' 0).1 + 1 / 2) ×ˢ interior A :=
    ⟨⟨by linarith, by linarith⟩, hpA⟩
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
    ((tendsto_axisChart hA hlim h0).eventually_mem (hU.mem_nhds hU0))
  have hQ' := (hA'.contMDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)).eventually_mem
    (hU.mem_nhds hU0)
  obtain ⟨ε, hε, hεQ⟩ := Metric.eventually_nhds_iff_ball.1 (hQ.and hQ')
  obtain ⟨s, hs, hs1, hsε, hsc, hsJ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ 2 * s ≤ ε ∧ s * K₀ ≤ c ∧
      s * K₀ ≤ 1 / 32 := by
    refine ⟨min (min 1 (ε / 2)) (min c (1 / 32) / (K₀ + 1)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    · linarith [(min_le_left (min 1 (ε / 2)) (min c (1 / 32) / (K₀ + 1))).trans (min_le_right _ _)]
    · have b1 : min (min 1 (ε / 2)) (min c (1 / 32) / (K₀ + 1)) * K₀ ≤ min c (1 / 32) := by
        calc _ ≤ min c (1 / 32) / (K₀ + 1) * (K₀ + 1) := by
              gcongr
              · exact min_le_right _ _
              · linarith
          _ = min c (1 / 32) := div_mul_cancel₀ _ (by positivity)
      exact ⟨b1.trans (min_le_left _ _), b1.trans (min_le_right _ _)⟩
  have hball {t : ℝ} (ht : 0 < t) (hts : t ≤ s) {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
      t • p ∈ ball (0 : ℂ × ℂ) ε := by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    nlinarith
  have hball' {t : ℝ} (ht : 0 < t) (hts : t ≤ s) {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
      t • p ∈ ball (0 : ℂ × ℂ) 2 := by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    nlinarith
  -- sections in these coordinates
  have hw {t : ℝ} (ht : 0 < t) (hts : t ≤ s) : ∃ K', 1 ≤ K' ∧ ∀ᶠ n in atTop,
      IsAlongAxis (fun p => J n (t • p)) K' ∧ ∃ w B L,
        IsSheetSection (f n) (fun p => Ψ n (t • p)) (fun p => J n (t • p)) K' (r n) w B L ∧
          ∫ x in ball 0 1, windingForm w B (0, x) ![(0, 1), (0, I)] = 1 := by
    obtain ⟨K', hK', b1⟩ := hsec (K₀ / t)
    refine ⟨K', hK', ?_⟩
    filter_upwards [b1, hc A (K₀ / t) hAc hAO, hA, hP] with n b1 b2 b3 b4
    obtain ⟨b5, b6, b7⟩ := b3.comp_smul_zero ht (hts.trans hs1)
    have b8 : IsAxisChart he d (K₀ / t) S (fun p => raise (a n) (Ψ n (t • p)))
        fun p => J n (t • p) := by
      have c1 := b5.raise (a n)
      rwa [image_preimage_eq S fun p => ⟨raise (-a n) p, by simp [raise]⟩,
        show (fun t => d (t - a n + a n)) = d from funext fun t => by rw [sub_add_cancel]] at c1
    have b9 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :=
      hPQ b4 ((hεQ _ (hball ht hts hp)).1)
    have b10 : t * K₀ ≤ s * K₀ := by gcongr
    obtain ⟨q, L, b11, b12⟩ := b1 S ((Ψ' 0).1 - 1 / 2 + a n) _ _ b8 fun p hp => by
      refine ⟨⟨⟨?_, ?_⟩, interior_subset (b9 p hp).2⟩, fun x => ?_, fun x => ?_⟩
      · change _ ≤ (Ψ n (t • p)).1 + a n
        linarith [(b9 p hp).1.1]
      · change (Ψ n (t • p)).1 + a n ≤ _
        linarith [(b9 p hp).1.2]
      · rw [boxQuaternion_raise]
        exact (b7 p hp x).trans (by gcongr; exact b10.trans hsc)
      · have c1 := b6.isNearlyStandard.norm_sub_le p 0 hp h0
        have c2 := b6.apply_eq 0 (by simp) x
        have c3 : J n (t • p) x - I • x = (J n (t • p) - J n (t • 0)) x := by
          rw [sub_apply]
          exact congrArg (J n (t • p) x - ·) c2.symm
        rw [c3]
        refine ((J n (t • p) - J n (t • 0)).le_opNorm x).trans ?_
        have c4 := mem_ball_zero_iff.1 hp
        rw [sub_zero] at c1
        have c5 : t * K₀ * ‖p‖ ≤ 1 / 32 * 2 := by
          gcongr
          exact b10.trans hsJ
        have c6 := mul_le_mul_of_nonneg_right (c1.trans c5) (norm_nonneg x)
        linarith
    obtain ⟨w, b13, b14⟩ := b12 j
    refine ⟨b6.mono ((b10.trans hsJ).trans (by linarith)), w, _, L, ⟨b14.norm_eq, b14.apply_smul,
      b14.isVortexSection, b14.hasSmallTorsion, b14.hasVortexTrace, b14.integral_le⟩, ?_⟩
    refine (setIntegral_congr_fun measurableSet_ball fun x hx => ?_).trans (b2 _ _ q b8
      (fun p hp => ⟨mem_univ _, interior_subset (b9 p hp).2⟩) b11)
    have c1 : ((0 : ℂ), x) ∈ ball (0 : ℂ × ℂ) 2 := by
      simpa using (mem_ball_zero_iff.1 hx).trans one_lt_two
    exact congrArg (fun τ => τ ![(0, 1), (0, I)])
      (windingForm_congr (b13.eventuallyEq_of_mem (isOpen_ball.mem_nhds c1)) .rfl)
  -- the zeros are near the axis
  obtain ⟨hδ0, hδ1⟩ := tendsto_nhdsWithin_iff.1 hδ
  have hΩ : IsOpen (univ ×ˢ interior A : Set (ℝ × Y)) := isOpen_univ.prod isOpen_interior
  have hchart {t : ℝ} (ht : 0 < t) (hts : t ≤ s) :=
    (hA'.comp_smul_zero ht (hts.trans hs1)).1
  have hcharts {t : ℝ} (ht : 0 < t) (hts : t ≤ s) :=
    hA.mono fun n hn => (hn.comp_smul_zero ht (hts.trans hs1)).1
  have hlims {t : ℝ} (ht : 0 < t) (hts : t ≤ s) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :=
    hlim _ (hball' ht hts hp)
  obtain ⟨K₁, hK₁, hw₁⟩ := hw hs le_rfl
  obtain ⟨C, hC, hsnd⟩ := exists_eventually_norm_snd_le_of_lt (hchart hs le_rfl)
    (hcharts hs le_rfl) (hlims hs le_rfl) hκ hr hΩ hδ0 hδr (f := f) (fun Q hQ hQΩ => by
      filter_upwards [hf, h1 Q hQ (hQΩ.trans (prod_mono_right (interior_subset.trans hAO)))]
        with n b1 b2 p hp hp0
      exact b2 p hp ((b1 p (interior_subset (hQΩ hp).2)).1 hp0))
    (fun p hp => ⟨mem_univ _, ((hεQ _ (hball hs le_rfl hp)).2).2⟩)
    (hw₁.mono fun n ⟨_, w, B, L, b1, _⟩ => ⟨w, B, L, b1⟩)
  -- smaller coordinates
  have hs4 : 0 < s / 4 := by positivity
  have hs4' : s / 4 ≤ s := by linarith
  obtain ⟨K₂, hK₂, hw₂⟩ := hw hs4 hs4'
  obtain ⟨φ, hφ, g, hg⟩ := exists_subseq_of_near (hchart hs4 hs4') (hcharts hs4 hs4')
    (hlims hs4 hs4') (f := f) (by
      rintro _ ⟨p, hp, rfl⟩
      exact hd _ (hAO (interior_subset (hεQ _ (hball hs4 hs4' hp)).2.2))) hr hδ hδr
    (hw₂.mono fun n hn => hn.1) hK₂ (C := 4 * C) (by positivity) (by
      filter_upwards [hsnd] with n b1 p hp hwp
      have b2 : (s / 4) • p = s • (1 / 4 : ℝ) • p := by rw [smul_smul]; ring_nf
      rw [b2] at hwp
      have b3 := b1 ((1 / 4 : ℝ) • p) (by
        rw [mem_ball_zero_iff] at hp ⊢
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith) hwp
      rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg (by norm_num)] at b3
      linarith) (hw₂.mono fun n hn => hn.2)
  refine ⟨φ, hφ, _, _, _, _, _, g, by simp, fun p hp => ⟨mem_univ _,
    hAO (interior_subset (hεQ _ (hball hs4 hs4' hp)).2.2)⟩, { hg with
      eventually_norm_sub_le := fun t η ht hη => ?_ }⟩
  filter_upwards [hg.eventually_norm_sub_le t η ht hη, hφ.tendsto_atTop.eventually hf,
    hφ.tendsto_atTop.eventually hP] with n b1 b2 b3 ζ hζ
  have b4 {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
      f (φ n) (Ψ (φ n) ((s / 4) • (ζ, x))) = 0 ↔
        raise (a (φ n)) (Ψ (φ n) ((s / 4) • (ζ, x))) ∈ zeroSet he u (W (φ n)) (z j (φ n)) := by
    refine b2 _ (interior_subset (hPQ b3 (hεQ _ (hball hs4 hs4' ?_)).1).2)
    rw [mem_ball_zero_iff] at hx ⊢
    exact max_lt (((mem_closedBall_zero_iff.1 hζ).trans_lt ht).trans one_lt_two)
      (hx.trans one_lt_two)
  obtain ⟨⟨x, hx, hx0⟩, b5⟩ := b1 ζ hζ
  exact ⟨⟨x, hx, (b4 hx).1 hx0⟩, fun y hy hyS => b5 y hy ((b4 hy).2 hyS)⟩

/-- **The limit of the displacement** of the zeros from moving surfaces. -/
theorem exists_subseq_hasDisplacement (hO : IsOpen O) (j : ι)
    (hc : CountsOneOver he u r W d S O (z j)) {a : ℕ → ℝ} {d' : ℝ → Y → Fin 3 → ℝ}
    {Z' : Set (ℝ × Y)} (hd : ∀ p : ℝ × Y, p.2 ∈ O →
      Tendsto (fun x : ℕ × ℝ × Y => d (x.2.1 + a x.1) x.2.2) (atTop ×ˢ 𝓝 p) (𝓝 (d' p.1 p.2)))
    (hZ : ∀ p ∈ Z', p.2 ∈ O → ∃ Ψ Ψ', Ψ' 0 = p ∧
      TendstoAxisChart he (fun n t => d (t + a n)) d' (fun n => raise (a n) ⁻¹' S) Z' Ψ Ψ')
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[>] 0)) {E : ℝ}
    (hδr : ∀ᶠ n in atTop, 1 ≤ E * δ n * √(r n))
    (h1 : ∀ Q : Set (ℝ × Y), IsCompact Q → Q ⊆ univ ×ˢ O → ∀ᶠ n in atTop, ∀ p ∈ Q,
      raise (a n) p ∈ zeroSet he u (W n) (z j n) →
        ∃ q, raise (a n) q ∈ S ∧ dist (p.1, κ p.2) (q.1, κ q.2) ≤ δ n) :
    ∃ (φ : ℕ → ℕ) (V : ℝ × Y → ℍ[ℝ]), StrictMono φ ∧ (∃ M, ∀ p, ‖V p‖ ≤ M) ∧
      HasDisplacement he (fun n t => d (t + a (φ n))) d' (fun n => raise (a (φ n)) ⁻¹' S)
        (fun n => raise (a (φ n)) ⁻¹' zeroSet he u (W (φ n)) (z j (φ n))) Z' O (δ ∘ φ) V := by
  obtain ⟨φ, V, hφ, hV, h2⟩ := exists_subseq_isNormalFunction (he := he)
    (v := fun n t => d (t + a n)) (v' := d') (Z := fun n => raise (a n) ⁻¹' S)
    (S := fun n => raise (a n) ⁻¹' zeroSet he u (W n) (z j n)) (Z' := Z') hκ hδ
    (isOpen_univ.prod hO) h1 fun φ hφ p hp => by
      obtain ⟨k, hk⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hδr)
      let ψ (n : ℕ) : ℕ := φ (n + k)
      have hψ : Tendsto ψ atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat k)
      obtain ⟨Ψ, Ψ', h3, K, J, J', h4, h5, h6⟩ := hZ p hp.1 hp.2.2
      obtain ⟨χ, hχ, K₁, Ψ₁, J₁, Ψ₁', J₁', g, h7, h8, h9⟩ := exists_subseq_isSheetChart hdir hn hκ
        (hr.comp hψ) (z := fun i n => z i (ψ n)) (W := W ∘ ψ)
        (fun A hA hAO => (hz A hA hAO).imp fun _ h => hψ.eventually h) hO j
        (fun A K hA hAO => hψ.eventually (hc A K hA hAO)) (a := a ∘ ψ)
        (fun p hp => (hd p hp).comp ((hψ.comp tendsto_fst).prodMk tendsto_snd)) (hδ.comp hψ)
        (fun n => hk (n + k) le_add_self) (fun Q hQ hQO => hψ.eventually (h1 Q hQ hQO))
        (Ψ := Ψ ∘ ψ) (Ψ' := Ψ') (h3 ▸ hp.2.2)
        ⟨K, J ∘ ψ, J', h4, hψ.eventually h5, fun q hq => (h6 q hq).comp hψ⟩
      exact ⟨fun n => χ n + k, fun m n hmn => Nat.add_lt_add_right (hχ hmn) k, K₁, Ψ₁, J₁, Ψ₁', J₁',
        g, h7.trans h3, h8, h9⟩
  exact ⟨φ, V, hφ, hV, fun p hp hpO => h2 p ⟨hp, mem_univ _, hpO⟩⟩

end SeibergWitten.MovingPath
