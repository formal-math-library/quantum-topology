/-
Sections with zeros along surfaces that move far from the zeros of the field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSection
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceLength
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart

/-!
# Surfaces that move far from the zeros

A surface that does not move has a section, which continues the vacuum near the zeros of the field.
If another surface and its field are equal to this one near the zeros, and at early times the
surface has a section, then it has one at all times.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_moved`
-/

open Complex Filter Manifold SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The sheets that do not leave a closed orbit. -/
theorem hasSheets_zero (T : LinearTube e) (ν ς S : ℝ) {m : ℕ} :
    HasSheets T ν ς S (m := m) (fun _ _ => 0) fun _ _ => 0 := by
  refine ⟨⟨fun _ => differentiableOn_const 0, ⟨1, by simp⟩, fun _ => tendsto_const_nhds, 1,
    one_pos, by simp⟩, fun s t z _ => ?_⟩
  simp only [sheetPolynomial, mul_zero, map_zero, sub_zero, zero_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.sum_const_zero, add_zero, Polynomial.eval_pow,
    Polynomial.eval_X, mul_pow, ← exp_nat_mul]
  congr 2
  ring

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The ends of a surface that does not meet the tubes. -/
theorem isPolynomialEnd_empty {ι : Type*} {T : ι → LinearTube e} (k : ι → ℕ)
    (hT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < (T i).radius → direction he u (T i p) = ![-1, 0, 0])
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (ε : ℝ) : IsPolynomialEnd he u (fun _ => ![1, 0, 0]) T k ∅ ε (m := k) fun _ _ _ => 0 := by
  refine ⟨fun i j => ⟨1, one_pos, ⟨0, contDiffOn_const⟩, fun n => ?_⟩, fun _ _ _ _ => rfl,
    .of_forall fun _ _ _ => notMem_empty _, fun i => .of_forall fun s p hp => ?_⟩
  · rw [iteratedFDeriv_fun_zero]
    exact Asymptotics.isBigO_zero _ _
  have h1 (q : ℝ × ℝ × ℂ) (hq : ‖q.2.2‖ < (T i).radius) : ∀ᶠ x in 𝓝 q, (T i).extend (fun p =>
      orbitSpinor (endPolynomial (T i) (fun (_ : Fin (k i)) _ => 0) (ε * x.1) p)) (T i x.2) =
        orbitSpinor (x.2.2 ^ k i) := by
    filter_upwards [continuousAt_snd.eventually (LinearTube.eventually_lt hq)] with x hx
    rw [(T i).extend_apply (fun _ _ => by simp [endPolynomial]) hx]
    simp [endPolynomial]
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => x.2.2 ^ k i :=
    (contDiff_snd.comp contDiff_snd).pow _
  refine isSectionAt_of_tube (q := (ε * s, p)) hd hp (fun x hx => ⟨rfl, hT i x hx⟩)
    (.of_forall fun _ h => h.elim) ((h1 (ε * s, p) hp).mono fun x hx => ⟨h2.contDiffAt, hx⟩)
    (.of_forall fun x => by simp [and_comm]) (.of_forall fun _ h => h.elim) fun t' _ _ =>
      ⟨fun _ => 1, one_ne_zero, (h1 (ε * s, t', 0) (by simpa using (T i).radius_pos)).mono
        fun x hx => ⟨contDiffAt_const, hx.trans (by rw [one_mul])⟩⟩

variable [T2Space Y] [CompactSpace Y] {J : Type*} [Finite J] {N : StillSet he u J} {ι : Type*}
  [Finite ι] {T : ι → LinearTube e} {k : ι → ℕ} {ν : ι → ℝ} {V Z₀ Z₁ : Set Y} {S : Set (ℝ × Y)}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {v₀ v₁ : Y → Fin 3 → ℝ} {μ₁ : Y → ℝ} {x s₁ : Y → ℍ[ℝ]}

/-- **Surfaces that move far from the zeros** of the field have sections, if they have one at early
times. On a closed set `K` where nothing moves the sections do not move. -/
theorem StillSet.HasSurface.exists_moved
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h : N.HasSurface (fun _ => v₁) (fun _ => μ₁) T k k k ν V (univ ×ˢ Z₁) (fun _ _ _ => 0)
      (fun _ _ _ => 0) fun _ => s₁)
    {O K : Set Y} (hO : IsOpen O) (hNO : N.carrier ∪ N.domain ⊆ O) (hK : IsClosed K) (hKO : K ⊆ O)
    (hOT : ∀ i, Disjoint O ((T i).image (T i).radius)) (hv : IsSteady e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hμ : IsSteady e μ) (hμ0 : ∃ c > 0, ∀ t y, c ≤ μ t y)
    (hvO : ∀ t, ∀ y ∈ O, v t y = v₁ y ∧ μ t y = μ₁ y)
    (hvT : ∀ t i (p : ℝ × ℂ), ‖p.2‖ < (T i).radius → v t (T i p) = ![1, 0, 0] ∧ μ t (T i p) = 1)
    (hS : ∀ p : ℝ × Y, p.2 ∉ V → ∃ τ, IsMovingSectionAt he u T k S v τ p)
    (hSO : ∀ t, ∀ y ∈ O \ V, (t, y) ∈ S ↔ y ∈ Z₁)
    (hST : ∀ p ∈ S, ∀ i, p.2 ∉ (T i).image (T i).radius)
    (hSμ : ∀ p ∈ S, p.2 ∉ V → μ p.1 p.2 = 1 ∧
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × Y => μ q.1 q.2) p = 0) {b : ℝ}
    (hSb : ∀ t ≥ b, ∀ y ∉ V, (t, y) ∈ S ↔ (b, y) ∈ S)
    (hSZ : ∀ t ≤ -b, ∀ y ∉ V, (t, y) ∈ S ↔ y ∈ Z₀)
    (hZ₀ : ∀ i, ∀ y ∈ (T i).image (T i).radius, y ∉ Z₀)
    (hv₀ : ∀ y, Tendsto (fun t => v t y) atBot (𝓝 (v₀ y))) (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x)
    (hxv : ∀ y, imQ (v₀ y) * x y = x y * imQ (direction he u y))
    (hxZ : ∀ y ∉ V, IsSectionAt he u v₀ T k (univ ×ˢ Z₀) (fun _ => x) (0, y)) {d : ι → ℤ}
    (hxT : ∀ i p, ‖p.2‖ < (T i).radius →
      x (T i p) = orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ k i))
    (hxO : ∀ y ∈ O, x y = s₁ y) :
    ∃ σ : ℝ → Y → ℍ[ℝ], N.HasSurface v μ T k k k ν V S (fun _ _ _ => 0) (fun _ _ _ => 0) σ ∧
      ∀ᶠ y in 𝓝ˢ (N.carrier ∪ N.domain ∪ K), ∀ t, σ t y = s₁ y := by
  have hN : IsClosed (N.carrier ∪ N.domain) := N.isClosed_carrier.union <|
    N.isCompact_core.isClosed.union <| isClosed_iUnion_of_finite fun j =>
      ((N.chart j).isCompact_closure.image_of_continuousOn
        ((N.chart j).isFlatLine.isFlatRegion.contMDiffOn.continuousOn.mono
          (N.chart j).closure_subset)).isClosed
  obtain ⟨C, hC, hNKC, hCO⟩ := normal_exists_closure_subset (hN.union hK) hO (union_subset hNO hKO)
  have hNC : N.carrier ∪ N.domain ⊆ C := subset_union_left.trans hNKC
  have hVN : V ⊆ N.carrier := h.subset_interior.trans interior_subset
  have hVC : V ⊆ C := fun y hy => hNC (.inl (hVN hy))
  have hv₀O (y : Y) (hy : y ∈ O) : v₀ y = v₁ y :=
    tendsto_nhds_unique (hv₀ y) (tendsto_const_nhds.congr fun t => (hvO t y hy).1.symm)
  have hxO' {y : Y} (hy : y ∈ O) : ∀ᶠ q : ℝ × Y in 𝓝 (0, y), x q.2 = s₁ q.2 :=
    (continuousAt_snd.eventually (hO.mem_nhds hy)).mono fun q hq => hxO q.2 hq
  have hOV {y : Y} (hy : y ∈ O) (hyV : y ∉ V) : y ∈ Z₀ ↔ y ∈ Z₁ :=
    (hSZ (-b) le_rfl y hyV).symm.trans (hSO (-b) y ⟨hy, hyV⟩)
  have hTn (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) := (h.isAdapted i 0).direction_eq p hp
  have hdiag {U : Set (Y × Y)} (hU : U ∈ 𝓝ˢ (diagonal Y)) (y : Y) : (y, id y) ∈ U :=
    subset_of_mem_nhdsSet hU rfl
  obtain ⟨σ, hσ, hσx⟩ := exists_isSurfaceSection hn hn1 hv hv1 h.disjoint_tube
    (fun i t p hp => ⟨(hvT t i p hp).1, hTn i p hp⟩) isClosed_closure hO hCO hOT
    (fun t y hy => (hvO t y hy).1.trans (hvO 0 y hy).1.symm)
    (fun p hp => hS p fun h => hp (subset_closure (hVC h)))
    (c := fun _ _ _ => 0) (m := k) (by
      convert isPolynomialEnd_empty (he := he) k hTn h.disjoint_tube 1
      exact eq_empty_of_forall_notMem fun p hp => hp.2.elim fun i hi => hST p hp.1 i hi)
    (fun U hU δ hδ => by
      filter_upwards [eventually_ge_atTop b] with b' hb'
      exact ⟨fun _ => id, isSmallMotion_id he hδ.le, fun _ => Function.bijective_id,
        fun _ => hdiag hU, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun t ht y hy _ =>
          (hSb t (hb'.trans ht) y fun h => hy (subset_closure (hVC h))).trans
            (hSb b' hb' y fun h => hy (subset_closure (hVC h))).symm⟩)
    (fun p hp i t _ hpt => hST p hp i ⟨(t, 0), by simpa using (T i).radius_pos, hpt.symm⟩)
    (ν := ν) h.rotation_eq (S₁ := 0) (a := fun _ _ _ => 0) (fun i _ => hasSheets_zero _ _ _ _)
    (.of_forall fun t i y hy hyS => hST _ hyS i hy) hZ₀
    (fun U hU δ hδ => by
      filter_upwards [eventually_le_atBot (-b)] with b' hb'
      exact ⟨fun _ => id, isSmallMotion_id he hδ.le, fun _ => Function.bijective_id,
        fun _ => hdiag hU, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun t ht y hy _ =>
          hSZ t (ht.trans hb') y fun h => hy (subset_closure (hVC h))⟩)
    (fun t y hy => (hSO t y ⟨hy.1, fun h => hy.2 (subset_closure (hVC h))⟩).trans
      (hOV hy.1 fun h => hy.2 (subset_closure (hVC h))).symm)
    hv₀ hx hxv (fun y hy => hxZ y fun h => hy (subset_closure (hVC h))) hxT
    fun y hy h0 w hw hw0 => by
      obtain ⟨c, hc, h1⟩ := h.exists_le
      have hyO := hCO hy
      have h2 := h1 0 y (fun i ⟨p, hp, hpy⟩ => disjoint_left.1 (hOT i) hyO
        ⟨p, lt_trans (b := (T i).radius / 3) hp (by linarith [(T i).radius_pos]), hpy⟩)
        (by rwa [← hxO y hyO, h0, norm_zero]) w (by rwa [← hv₀O y hyO])
      rw [normalVector, ← pathDeriv_congr (f := fun _ => x) (hxO' hyO), ← normalVector, hw0,
        norm_zero] at h2
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h2 hc)
  have hσs {y : Y} (hy : y ∈ C) : ∀ᶠ z in 𝓝 y, ∀ t, σ t z = s₁ z ∧ v t z = v₁ z ∧ μ t z = μ₁ z := by
    filter_upwards [hσx y (subset_closure hy), hO.mem_nhds (hCO (subset_closure hy))] with z h1 h2 t
      using ⟨(h1 t).trans (hxO z h2), hvO t z h2⟩
  have hσ' : IsSurfaceSection he u v T k k k ν V S (fun _ _ _ => 0) (fun _ _ _ => 0) σ := by
    refine { hσ with isMovingSectionAt := fun p hp => ?_ }
    by_cases hpC : p.2 ∈ closure C
    · refine ((h.isMovingSectionAt p hp).congr ?_).congr_field ?_
      · filter_upwards [continuousAt_snd.eventually (hσx p.2 hpC),
          continuousAt_snd.eventually (hO.mem_nhds (hCO hpC))] with q h1 h2
          using (h1 q.1).trans (hxO q.2 h2)
      · filter_upwards [continuousAt_snd.eventually ((hO.sdiff h.isClosed).mem_nhds ⟨hCO hpC, hp⟩)]
          with q hq using ⟨(hvO q.1 q.2 hq.1).1, (hSO q.1 q.2 hq).trans (by simp)⟩
    · exact hσ.isMovingSectionAt p hpC
  refine ⟨σ, { hσ' with
    exists_vacuum_eq := ?_
    eventually_eq := fun j p hp hpV => ?_
    isClosed := h.isClosed
    subset_interior := h.subset_interior
    isSteady_length := hμ
    exists_pos := hμ0
    exists_abs_sub_le := ?_
    isAdapted := fun i t => ⟨hTn i, fun p hp => (hvT t i p hp).1, fun _ _ => rfl⟩
    length_eq_one := fun i t p hp => (hvT t i p hp).2
    disjoint_tube := h.disjoint_tube
    disjoint_domain := h.disjoint_domain
    exists_norm_sub_line_le := ?_ }, mem_of_superset (hC.mem_nhdsSet.2 hNKC) fun y hy t =>
      ((hσs hy).self_of_nhds t).1⟩
  · obtain ⟨c, hc, h1⟩ := h.exists_vacuum_eq
    refine ⟨c, hc, ?_⟩
    filter_upwards [h1, Filter.eventually_iff_exists_mem.2 ⟨C, hC.mem_nhdsSet.2 fun y hy =>
      hNC (.inr (.inl hy.1)), fun y hy => (hσs hy).self_of_nhds⟩] with y h2 h3 t
    rw [(h3 t).1, (h3 t).2.2]
    exact h2 t
  · have hpC : (N.chart j).toFun p ∈ C := hNC (.inr (.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)))
    filter_upwards [h.eventually_eq j p hp hpV, hσs hpC] with y h2 h3 t
    rw [(h3 t).1, (h3 t).2.1, (h3 t).2.2]
    exact h2 t
  · obtain ⟨M, hM⟩ := exists_abs_sub_one_le hn hn1 hσ' hμ.toHasBoundedDerivs h.isClosed
      (V₁ := C) (by rwa [hC.interior_eq]) hSμ (b₀ := 0) (fun i t => ⟨⟨hTn i, fun p hp =>
        (hvT t i p hp).1, fun _ _ => rfl⟩, fun p hp => (hvT t i p hp).2⟩) h.disjoint_tube
      fun i => (hOT i).mono_left fun y hy => hNO (.inl (hVN hy))
    obtain ⟨M₁, hM₁⟩ := h.exists_abs_sub_le
    refine ⟨max M M₁, fun t y hyV => ?_⟩
    by_cases hy : y ∈ C
    · rw [((hσs hy).self_of_nhds t).1, ((hσs hy).self_of_nhds t).2.2]
      exact (hM₁ t y hyV).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    · exact (hM t y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · obtain ⟨M, hM⟩ := h.exists_norm_sub_line_le
    refine ⟨M, fun j p hp hpN => ?_⟩
    have h1 := (N.chart j).isFlatLine.isFlatRegion.contMDiffOn.continuousOn.continuousAt
      ((N.chart j).isFlatLine.isFlatRegion.isOpen.mem_nhds ((N.chart j).closure_subset hp))
    filter_upwards [hM j p hp hpN, h1.eventually
      (hσs (hNC (.inr (.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)))))] with q h2 h3 t
    rw [(h3 t).2.1]
    exact h2 t

end SeibergWitten.VortexEnd
