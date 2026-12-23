/-
Planes along a surface that ends in a set where nothing moves.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.EndZeros
import Canon.Lemmas.SeibergWitten.VortexEnd.RestSection
import Canon.Lemmas.SeibergWitten.VortexEnd.StartPlanes
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceRings
import Canon.Lemmas.SeibergWitten.VortexSurface.StoppedPath

/-!
# Planes along a surface

A surface in the product of the line with a three-manifold has many sheets at its ends and may
contain multiple cylinders. It ends in a set where nothing moves, near lines of zeros of the field.
We glue the planes of these parts.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_planes`: **planes along a surface**.
-/

open Complex Filter SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Unit vectors with a common positive multiple. -/
private theorem eq_of_smul_eq {a b : ℝ} {x y : Fin 3 → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (h : a • x = b • y) : x = y := by
  have h1 := congrArg (fun x => x ⬝ᵥ x) h
  simp only [smul_dotProduct, dotProduct_smul, hx, hy, smul_eq_mul, mul_one] at h1
  obtain rfl := (mul_self_inj_of_nonneg ha.le hb.le).1 h1
  exact smul_right_injective _ ha.ne' h

/-- Vectors of length at most one are a convex set. -/
private theorem dotProduct_smul_sub_smul_le {c : ℝ} {x y : Fin 3 → ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hx : x ⬝ᵥ x ≤ 1) (hy : y ⬝ᵥ y ≤ 1) :
    ((1 - c) • x - c • y) ⬝ᵥ ((1 - c) • x - c • y) ≤ 1 := by
  have h1 : 0 ≤ (x + y) ⬝ᵥ (x + y) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm y x] at h1
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y x]
  nlinarith [mul_nonneg hc.1 (sub_nonneg.2 hc.2), sq_nonneg c, sq_nonneg (1 - c), hc.1, hc.2,
    mul_nonneg (mul_nonneg hc.1 (sub_nonneg.2 hc.2)) h1]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} [Finite ι] {T : ι → LinearTube e}
  {ν : ι → ℝ}

/-- At a multiple core one of the sheets is zero. -/
private theorem HasCoreSheets.exists_eq_zero {k m : ℕ} {S S' : ℝ} {a : Fin m → ℂ → ℂ} (hk : 1 < k)
    (h : HasCoreSheets k S a) (hS : S ≤ S') : ∃ j, ∀ b : ℂ, S' < b.re → a j b = 0 := by
  obtain ⟨J, hJ, h0, -⟩ := h
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (hJ ▸ zero_lt_one.trans hk)
  exact ⟨j, fun b hb => h0 j hj b (hS.trans_lt hb)⟩

variable [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {k m m' : ι → ℕ} {V : Set Y} {Z : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

omit [T2Space Y] [CompactSpace Y] in
/-- Near the lines of zeros the field and the section do not move. -/
private theorem StillSet.IsContinued.forall_eq {W : Set Y} {σ : ℝ → Y → ℍ[ℝ]} {c : ℝ} (hc : 0 < c)
    (hμ : ∀ t y, c ≤ μ t y) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (h : N.IsContinued W v μ σ) {j : J}
    {p : ℝ × ℂ} (hp : p ∈ (N.chart j).region) (hW : (N.chart j).toFun p ∉ W) (t : ℝ) :
    v t ((N.chart j).toFun p) = v 0 ((N.chart j).toFun p) ∧
      σ t ((N.chart j).toFun p) = σ 0 ((N.chart j).toFun p) := by
  have h1 := (h.eventually_eq j p (subset_closure hp) hW).self_of_nhds
  have h2 := eq_of_smul_eq (hc.trans_le (hμ t _)) (hc.trans_le (hμ 0 _)) (hv1 t _) (hv1 0 _)
    ((h1 t).1.symm.trans (h1 0).1)
  exact ⟨h2, by rw [(h1 t).2, (h1 0).2, h2]⟩

/-- **Planes along a surface**: they are near the planes `m₁` where the zeros are simple, orthogonal
to the direction of the time near the lines of zeros of the field, and near those of the solutions
in the tubes. -/
theorem StillSet.HasSurface.exists_planes
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) {l : ℝ} (hl : 4 ≤ l) :
    ∃ S₁ : ℝ, ∀ S, S₁ ≤ S → ∃ r₁ > 0, ∀ {r ε d M : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
      {m₁ : ℝ → Y → Fin 3 → ℝ} {D : J → Set (ℝ × ℂ)} {E : Set Y}, 0 < r → r ≤ r₁ →
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      IsNormalSection he u v Ω σ P B → IsPositiveMultiple Ω ε σ₀ σ →
      N.IsContinued (interior N.carrier) v μ σ → IsSteady e m₁ → (∀ t y, m₁ t y ⬝ᵥ m₁ t y ≤ 1) →
      0 < d → (∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d →
        (pathDeriv e σ t y (unit 0) = 0 → ‖m₁ t y + v t y‖ ≤ C * ‖σ t y‖) ∧
        ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) →
          ‖normalVector e σ t y w * imQ (m₁ t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
            C * ‖σ t y‖ * ‖w‖) →
      (∀ j, IsOpen (D j) ∧ D j ⊆ (N.chart j).region ∧
        ∀ t, ∀ p ∈ D j, ‖v t ((N.chart j).toFun p) - (N.chart j).line‖ ≤ M * ‖p.2‖) →
      IsClosed E → E ⊆ ⋃ j, (N.chart j).toFun '' D j →
      ∃ K : ℝ, ∀ τ : ℝ, 0 < τ → ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ n : ℝ → Y → Fin 3 → ℝ,
        Continuous (fun p : ℝ × Y => n p.1 p.2) ∧ (∀ t y, n t y ⬝ᵥ n t y ≤ 1) ∧
        (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → n (s * t) = n (s * ρ ^ τ)) ∧
        (∀ t y, (t, y) ∈ simpleRegion T k m m' (S + 7 / 2) r (1 / 2) → y ∉ N.carrier →
          ‖n t y - m₁ t y‖ ≤ K * (‖σ t y‖ + ρ⁻¹)) ∧
        (∀ j t, ∀ p ∈ D j, (N.chart j).toFun p ∈ E →
          ‖n t ((N.chart j).toFun p) + (N.chart j).line‖ ≤ K * ‖p.2‖) ∧
        ∀ i s p, (1 < k i → |s| < S + 2 → ‖p.2‖ < 9 / 5 * r →
            ‖n s (T i p) - ![-1, 0, 0]‖ ≤ K * (‖p.2‖ + ρ⁻¹)) ∧
          (1 < m i → S + 1 < -s → ‖p.2‖ < 3 / 5 * (T i).radius →
            ‖n s (T i p) - tubePlane ρ (fun j b => a i j ((-1 : ℝ) * b)) (ν i) s p‖ ≤ K * ρ⁻¹) ∧
          (1 < m' i → S + 1 < s → ‖p.2‖ < 3 / 5 * (T i).radius →
            ‖n s (T i p) - tubePlane ρ (fun j b => a' i j ((1 : ℝ) * b)) (ν i) s p‖ ≤ K * ρ⁻¹) := by
  have hrest (t : ℝ) (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) : v t (T i p) = v 0 (T i p) :=
    ((h.isAdapted i t).field_eq p hp).trans ((h.isAdapted i 0).field_eq p hp).symm
  have hv0 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (v 0) :=
    h.isSteady_field.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  -- a tube does not meet the set where nothing moves
  have hTN (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) : T i p ∉ N.domain := fun h1 =>
    disjoint_left.1 (h.disjoint_domain i) (.inr h1) ⟨p, hp, rfl⟩
  obtain ⟨S₀, hS₀⟩ := h.exists_isSheets fun i => (h.disjoint_domain i).mono_left subset_union_left
  have hk (i : ι) (hi : 1 < k i) : 1 < m i ∧ 1 < m' i := ⟨((hS₀ i).2.2 hi).1, ((hS₀ i).2.2 hi).2.1⟩
  have hL (i : ι) (hi : 1 < m i) := IsSheets.exists_endPlane (ς := -1) (.inr rfl) ((hS₀ i).1 hi) hu
    hu0 hv0 (h.dotProduct_self 0) (h.isAdapted i 0) (h.rotation_eq i (.inl hi)) (1 < k i)
  have hR (i : ι) (hi : 1 < m' i) := IsSheets.exists_endPlane (ς := 1) (.inl rfl) ((hS₀ i).2.1 hi)
    hu hu0 hv0 (h.dotProduct_self 0) (h.isAdapted i 0) (h.rotation_eq i (.inr hi)) (1 < k i)
  choose SL hSL hL using hL
  choose SR hSR hR using hR
  obtain ⟨A, hA⟩ := Finite.exists_le fun i : {i // 1 < m i} => SL i.1 i.2
  obtain ⟨A', hA'⟩ := Finite.exists_le fun i : {i // 1 < m' i} => SR i.1 i.2
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop S₀, eventually_ge_atTop A,
    eventually_ge_atTop A', h.isSheetedEnd_left.eventually_eq_zero_iff (.inr rfl),
    h.isSheetedEnd_right.eventually_eq_zero_iff (.inl rfl),
    eventually_atTop.2 (h.exists_le_norm_of_ring l)]
    with S hS hSS₀ hSA hSA' hzL hzR ⟨r₂, hr₂, hring⟩
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, 4 * r < (T i).radius := eventually_all.2 fun i =>
    eventually_of_mem (Ioo_mem_nhdsGT (by linarith [(T i).radius_pos] : 0 < (T i).radius / 4))
      fun r hr => by linarith [hr.2]
  obtain ⟨r₁, hr₁T, hr₁, hr₁₂⟩ := (h1.and (Ioc_mem_nhdsGT hr₂)).exists
  refine ⟨r₁, hr₁, ?_⟩
  intro r ε d M σ P B m₁ D E hr hrr₁ Ω hσ hσ₀ hσN hm hm1 hd hm2 hD hE hED
  have hrT (i : ι) : 4 * r < (T i).radius := by linarith [hr₁T i]
  obtain ⟨c, hc, hcσ⟩ := hring r ε σ hr (hrr₁.trans hr₁₂) hσ₀
  obtain ⟨σ', P', B', hσ', -, hnear⟩ := hσ.exists_rest (T := T) (w := v 0) (a := 3 / 4)
    (by norm_num) fun i t p hp => hrest t i p hp
  have hσσ' {i : ι} (s : ℝ) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 3 / 4 * (T i).radius) :
      σ' s (T i p) = σ s (T i p) := (hnear i s p hp).self_of_nhds.1
  obtain ⟨C, hC⟩ := hm2
  obtain ⟨C₀, hC₀, hσC⟩ := hσ₀.exists_norm_le
  set Ω' := {p ∈ Ω | ∃ i q, ‖q.2‖ ≤ 3 / 4 * (T i).radius ∧ T i q = p.2}
  have hm2' : ∃ C, ∀ t y, (t, y) ∈ Ω' → ‖σ' t y‖ < d → ∀ w : ℍ[ℝ],
      imQ (v 0 y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ' t y w * imQ (m₁ t y) - imQ (v 0 y) * normalVector e σ' t y w‖ ≤
          C * ‖σ' t y‖ * ‖w‖ := by
    refine ⟨C, fun t y ⟨hy, i, q, hq, hqy⟩ hd w => ?_⟩
    obtain rfl : T i q = y := hqy
    have h2 : normalVector e σ' t (T i q) w = normalVector e σ t (T i q) w := by
      rw [normalVector, normalVector, pathDeriv_congr ((hnear i t q hq).mono fun _ h => h.1)]
    rw [hσσ' t hq] at hd ⊢
    rw [h2, ← hrest t i q (by linarith [(T i).radius_pos])]
    exact (hC t _ hy hd).2 w
  have hΩ {i : ι} {s : ℝ} {p : ℝ × ℂ} (hs : |s| < S + 4) (hp : 1 < k i → r < ‖p.2‖)
      (hp' : 2 * ‖p.2‖ < (T i).radius) : (s, T i p) ∈ Ω' := by
    have h2 := norm_nonneg p.2
    refine ⟨⟨mem_simpleRegion_of_norm_lt h.disjoint_tube (by linarith) (fun i => by
      linarith [hrT i]) (fun h => (hp h).le) (by linarith), fun h3 => hTN i p (by linarith)
        (N.carrier_subset_domain (interior_subset h3))⟩, i, p, by linarith, rfl⟩
  have hσ0 {i : ι} {s : ℝ} {p : ℝ × ℂ} (hs : |s| < S + 4)
      (hs' : 1 < m i ∧ s ≤ -S ∨ 1 < m' i ∧ S ≤ s)
      (h : 1 < k i ∧ ‖p.2‖ = r ∨ (T i).radius ≤ 2 * ‖p.2‖ ∧ 4 * ‖p.2‖ ≤ 3 * (T i).radius) :
      σ' s (T i p) ≠ 0 := fun h0 => by
    have h2 : ‖p.2‖ ≤ 3 / 4 * (T i).radius := by rcases h with h | h <;> linarith [hrT i]
    have h3 := hcσ i s p (h.imp (fun h => ⟨h.1, by linarith, h.2.ge, by linarith⟩)
      fun h => ⟨hs', h⟩)
    rw [← hσσ' s h2, h0, norm_zero] at h3
    exact not_le.2 hc h3
  have hσ00 {i : ι} {s : ℝ} {p : ℝ × ℂ} (hp : 2 * ‖p.2‖ < (T i).radius) (hΩ : (s, T i p) ∈ Ω') :
      σ' s (T i p) = 0 ↔ σ₀ s (T i p) = 0 := by
    rw [hσσ' s (by linarith [norm_nonneg p.2])]
    constructor <;> intro h
    · simpa [h] using (hσC _ hΩ.1).1
    · simpa [h] using (hσC _ hΩ.1).2
  obtain ⟨K, hK⟩ := exists_planes_of_hasEndPlanes (K := 2) h.disjoint_tube hk he hS hr hrT
    hm.contMDiff.continuous hm1 (fun i hi => (hL i hi ((hA ⟨i, hi⟩).trans hSA) hσ' hm.contMDiff hm1
      hd hm2' (fun h => ((hS₀ i).2.2 h).2.2.1.exists_eq_zero h hSS₀)
      (fun s p hs hs' hp hp' => hΩ (abs_lt.2 ⟨by linarith, by linarith⟩) hp hp')
      (fun s p hs hp h => (hσ00 hp h).trans (hzL i hi s p hs hp))
      fun s p hs hs' h => hσ0 (abs_lt.2 ⟨by linarith, by linarith⟩) (.inl ⟨hi, by linarith⟩)
        h).congr fun s p hp => hσσ' s (by linarith))
    (fun i hi => (hR i hi ((hA' ⟨i, hi⟩).trans hSA') hσ' hm.contMDiff hm1
      hd hm2' (fun h => ((hS₀ i).2.2 h).2.2.2.exists_eq_zero h hSS₀)
      (fun s p hs hs' hp hp' => hΩ (abs_lt.2 ⟨by linarith, by linarith⟩) hp hp')
      (fun s p hs hp h => (hσ00 hp h).trans (hzR i hi s p hs hp))
      fun s p hs hs' h => hσ0 (abs_lt.2 ⟨by linarith, by linarith⟩) (.inr ⟨hi, by linarith⟩)
        h).congr fun s p hp => hσσ' s (by linarith))
    hc (fun i s p h => hcσ i s p (h.imp_left fun h => ⟨h.1, by linarith, h.2.2⟩)) fun τ hτ => by
      filter_upwards [hm.exists_stop hτ, eventually_gt_atTop 0]
        with ρ ⟨ψ, _, hψ, hψ1⟩ hρ s hs t y ht _ _
      have h2 := hψ1 (s * t) y
      rw [hψ s hs t ht] at h2
      rw [← sub_sub_sub_cancel_left _ _ (m₁ (ψ (s * ρ ^ τ)) y)]
      exact (norm_sub_le_of_le h2 (hψ1 _ y)).trans (by linarith [norm_nonneg (σ (s * t) y)])
  -- near the lines of zeros
  obtain ⟨ζ, hζ0, hζ1, hζ⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_iUnion fun j => (N.chart j).isFlatLine.isFlatRegion.isOpen_image he (hD j).1
      ((hD j).2.1.trans (subset_closure.trans (N.chart j).closure_subset))).isClosed_compl hE
    (disjoint_compl_left_iff_subset.2 hED)
  have hdom {j : J} {p : ℝ × ℂ} (hp : p ∈ D j) : (N.chart j).toFun p ∈ N.domain :=
    .inr (mem_iUnion.2 ⟨j, p, subset_closure ((hD j).2.1 hp), rfl⟩)
  obtain ⟨c', hc', hcμ⟩ := h.exists_pos
  refine ⟨|K| + |C| + 2 / d + |M|, fun τ hτ => eventually_atTop.1 ?_⟩
  filter_upwards [eventually_atTop.2 (hK τ hτ), hm.exists_stop hτ, eventually_gt_atTop 0]
    with ρ ⟨n, hn, hn1, hn2, hn3, hn4⟩ ⟨ψ, hψ, hψ1, _⟩ hρ
  have hρ' := inv_pos.2 hρ
  refine ⟨fun t y => (1 - ζ y) • n t y - ζ y • v (ψ t) y, ?_, fun t y => dotProduct_smul_sub_smul_le
    (hζ y) (hn1 t y) (h.dotProduct_self _ y).le, fun s hs t ht => ?_, fun t y hy hyN => ?_,
    fun j t p hp hpE => ?_, fun i s p => ?_⟩
  · exact ((continuous_const.sub (ζ.continuous.comp continuous_snd)).smul hn).sub
      ((ζ.continuous.comp continuous_snd).smul (h.isSteady_field.contMDiff.continuous.comp
        ((hψ.continuous.comp continuous_fst).prodMk continuous_snd)))
  · funext y
    simp only [hn2 s hs t ht y, hψ1 s hs t ht]
  · have h2 : ζ y * ‖m₁ t y + v (ψ t) y‖ ≤ ζ y * ((|C| + 2 / d) * ‖σ t y‖) := by
      by_cases h0 : ζ y = 0
      · simp [h0]
      refine mul_le_mul_of_nonneg_left ?_ (hζ y).1
      obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 fun h2 => h0 (hζ0 h2))
      obtain ⟨p, hp, rfl⟩ := hj
      have h2 := hσN.forall_eq hc' hcμ h.dotProduct_self ((hD j).2.1 hp)
        fun h => hyN (interior_subset h)
      have h3 : pathDeriv e σ t ((N.chart j).toFun p) (unit 0) = 0 := by
        simp only [pathDeriv_unit_zero, fun s => (h2 s).2, deriv_const]
      have h4 : (t, (N.chart j).toFun p) ∈ Ω := ⟨fun i => ⟨(hy i).1, fun hi h => (hy i).2.1 hi
        (by linarith), fun hi h => (hy i).2.2 hi (by linarith)⟩, fun h => hyN (interior_subset h)⟩
      rw [(h2 (ψ t)).1, ← (h2 t).1, add_mul]
      have h5 := norm_nonneg (σ t ((N.chart j).toFun p))
      rcases lt_or_ge ‖σ t ((N.chart j).toFun p)‖ d with h6 | h6
      · refine ((hC t _ h4 h6).1 h3).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) h5).trans
          (le_add_of_nonneg_right (by positivity)))
      · have h7 : 2 ≤ 2 / d * ‖σ t ((N.chart j).toFun p)‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hd]
          linarith
        refine (norm_add_le_of_le (norm_le_one_of_dotProduct_self_le (hm1 _ _))
          (norm_le_one_of_dotProduct_self_le (h.dotProduct_self _ _).le)).trans ?_
        linarith [mul_nonneg (abs_nonneg C) h5]
    have h3 : (1 - ζ y) • n t y - ζ y • v (ψ t) y - m₁ t y =
        (1 - ζ y) • (n t y - m₁ t y) - ζ y • (m₁ t y + v (ψ t) y) := by module
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hζ y).1,
      Real.norm_of_nonneg (sub_nonneg.2 (hζ y).2)]
    have h4 : 0 ≤ ‖σ t y‖ := norm_nonneg _
    have h5 : (1 - ζ y) * ‖n t y - m₁ t y‖ ≤ |K| * (‖σ t y‖ + ρ⁻¹) :=
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hζ y).1])).trans
        ((hn3 t y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))
    have h6 : ζ y * ((|C| + 2 / d) * ‖σ t y‖) ≤ (|C| + 2 / d) * (‖σ t y‖ + ρ⁻¹) :=
      (mul_le_of_le_one_left (by positivity) (hζ y).2).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h7 : 0 ≤ |M| * (‖σ t y‖ + ρ⁻¹) := by positivity
    linarith
  · have h2 : ζ ((N.chart j).toFun p) = 1 := hζ1 hpE
    have h3 : 0 ≤ 2 / d := by positivity
    simp only [h2, sub_self, zero_smul, one_smul, zero_sub]
    rw [← norm_neg, neg_add, neg_neg, ← sub_eq_add_neg]
    exact ((hD j).2.2 _ p hp).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self M, abs_nonneg C, abs_nonneg K]) (norm_nonneg _))
  · have h2 (hp : ‖p.2‖ < (T i).radius) : ζ (T i p) = 0 := hζ0 fun h2 => by
      obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 h2
      exact hTN i p hp (hqp ▸ hdom hq)
    have h3 : K ≤ |K| + |C| + 2 / d + |M| := by
      have h3 : 0 ≤ 2 / d := by positivity
      linarith [le_abs_self K, abs_nonneg C, abs_nonneg M]
    refine ⟨fun hi hs hp => ?_, fun hi hs hp => ?_, fun hi hs hp => ?_⟩
    · simp only [h2 (by linarith [hrT i]), sub_zero, one_smul, zero_smul]
      exact ((hn4 i s p).1 hi hs hp).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    · simp only [h2 (by linarith [(T i).radius_pos]), sub_zero, one_smul, zero_smul]
      exact ((hn4 i s p).2.1 hi hs hp).trans (mul_le_mul_of_nonneg_right h3 hρ'.le)
    · simp only [h2 (by linarith [(T i).radius_pos]), sub_zero, one_smul, zero_smul]
      exact ((hn4 i s p).2.2 hi hs hp).trans (mul_le_mul_of_nonneg_right h3 hρ'.le)

end SeibergWitten.VortexEnd
