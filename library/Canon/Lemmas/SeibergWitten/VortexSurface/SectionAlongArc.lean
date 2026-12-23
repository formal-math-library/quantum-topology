/-
Sections of the spinor line bundle with given zeros along an arc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitField
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionEnd
import Canon.Lemmas.Topology.GluedNear

/-!
# Sections along an arc

Sections of the spinor line bundle that do not change in time and have given simple zeros near the
points of an arc can be joined: near a common point two of them differ by a function that is nearly
constant and not zero.

## Main results

* `SeibergWitten.VortexSurface.exists_isSectionAt_of_injOn`: the section along the arc.
* `SeibergWitten.VortexSurface.exists_isSectionAt_of_arcs`: the section along finitely many arcs.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}

/-- The conditions on sections are open away from the cores of the tubes. -/
theorem IsMovingSectionAt.eventually_of_ne {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k : ι → ℕ}
    {C : Set (ℝ × Y)} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
    (h : IsMovingSectionAt he u T k C v σ p) (hp : ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) :
    ∀ᶠ q in 𝓝 p, IsMovingSectionAt he u T k C v σ q := by
  filter_upwards [h.eventually_simple hp, eventually_eventually_nhds.2 h.eventually_contMDiffAt,
    eventually_eventually_nhds.2 h.eventually_imQ_mul, eventually_eventually_nhds.2
      h.eventually_eq_zero_iff, eventually_eventually_nhds.2 h.eventually_defect,
    eventually_notMem_core hp] with q h1 h2 h3 h4 h5 h6
  exact ⟨h2, h3, h4, h5, fun hq => (h1.2.2 (h4.self_of_nhds.2 (.inl hq))).2,
    fun i t hk ht => absurd ht (h6 i t hk)⟩

variable {Γ : Set Y}

omit [T2Space Y] [CompactSpace Y] in
/-- Sections with zeros that do not move are sections at each time. -/
theorem isSectionAt_slice {ι : Type*} {T : ι → LinearTube e} {τ : ℝ → Y → ℍ[ℝ]} {y : Y}
    (h : IsSectionAt he u v T 0 (univ ×ˢ Γ) τ (0, y)) :
    IsSectionAt he u v T 0 (univ ×ˢ Γ) (fun _ => τ 0) (0, y) := by
  have h0 : Tendsto (fun q : ℝ × Y => ((0 : ℝ), q.2)) (𝓝 (0, y)) (𝓝 (0, y)) :=
    (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
  have h1 : ∀ᶠ q : ℝ × Y in 𝓝 (0, y), τ 0 q.2 = 0 ↔ q ∈ univ ×ˢ Γ := by
    filter_upwards [h0.eventually h.eventually_eq_zero_iff] with q hq
    simpa using hq
  have h2 : ∀ᶠ q : ℝ × Y in 𝓝 (0, y), q ∈ univ ×ˢ Γ → ∀ a,
      pathDeriv e (fun _ => τ 0) q.1 q.2 a = pathDeriv e τ 0 q.2 a := by
    filter_upwards [h0.eventually (eventually_eventually_nhds.2 h.eventually_eq_zero_iff)]
      with q hq hqΓ a
    have h3 : (fun s => τ s q.2) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hq] with s hs
      exact hs.2 (.inl ⟨trivial, hqΓ.2⟩)
    simp [pathDeriv, h3.deriv_eq]
  refine ⟨?_, ?_, h1.mono fun q hq => by simpa using hq, ?_, fun hy => ?_,
    fun _ _ hk => absurd rfl hk⟩
  · filter_upwards [h0.eventually h.eventually_contMDiffAt] with q hq
    exact hq.comp (f := fun q : ℝ × Y => ((0 : ℝ), q.2)) q
      (contMDiffAt_const.prodMk contMDiffAt_snd)
  · exact h0.eventually h.eventually_imQ_mul
  · filter_upwards [h2, h0.eventually h.eventually_defect] with q h2 h3 hq a
    rw [defect, h2 hq, h2 hq]
    exact h3 ⟨trivial, hq.2⟩ a
  · obtain ⟨a, ha⟩ := h.exists_ne_zero hy
    exact ⟨a, by rwa [h2.self_of_nhds hy]⟩

variable {T : Empty → LinearTube e} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hn hn1

/-- Sections along two closed sets with one common point are joined. -/
private theorem exists_isSectionAt_union {K K' : Set Y} (hK : IsClosed K) (hK' : IsClosed K')
    {x : Y} (hx : K ∩ K' = {x})
    (hv : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v y ∧ v y ⬝ᵥ v y = 1) {s s' : Y → ℍ[ℝ]}
    (hs : ∀ y ∈ K, IsSectionAt he u v T 0 (univ ×ˢ Γ) (fun _ => s) (0, y))
    (hs' : ∀ y ∈ K', IsSectionAt he u v T 0 (univ ×ˢ Γ) (fun _ => s') (0, y)) {O : Set Y}
    (hO : O ∈ 𝓝 x) : ∃ (l : ℂ) (r : Y → ℍ[ℝ]), l ≠ 0 ∧
      (∀ y ∈ K ∪ K', IsSectionAt he u v T 0 (univ ×ˢ Γ) (fun _ => r) (0, y)) ∧
      (∀ y ∈ K, r =ᶠ[𝓝 y] s) ∧
      ∀ y ∈ K' \ O, r =ᶠ[𝓝 y] fun z => spinorSMul (direction he u z) l (s' z) := by
  have hx' : x ∈ K ∩ K' := hx ▸ rfl
  obtain ⟨v₁, hv₁, h1⟩ := exists_contMDiff_eventuallyEq (hv.mono fun _ h => h.1)
  obtain ⟨v₂, hv₂, hv₂1, h2⟩ := HeegaardPlug.exists_unit_field_eventuallyEq hv₁ (x := x)
    (by filter_upwards [h1, hv] with y h h' using h ▸ h'.2)
  have h3 : ∀ᶠ q : ℝ × Y in 𝓝 (0, x), v₂ q.2 = v q.2 ∧ (q ∈ univ ×ˢ Γ ↔ q ∈ univ ×ˢ Γ) :=
    ((continuous_snd.tendsto ((0 : ℝ), x)).eventually (h2.trans h1)).mono fun _ h => ⟨h, .rfl⟩
  obtain ⟨g, hg⟩ := ((hs x hx'.1).congr_field (v' := fun _ => v₂) h3).isComparableAt hn hn1
    (hv₂.comp contMDiff_snd) (fun _ => hv₂1) (fun i => i.elim) ((hs' x hx'.2).congr_field h3)
  set l := g (0, x)
  have hl : l ≠ 0 := hg.self_of_nhds.2.1
  have h4 : ∀ᶠ q in 𝓝 (0, x), l⁻¹ * g q ∈ Metric.closedBall 1 (1 / 2) := by
    refine (hg.self_of_nhds.1.const_mul l⁻¹).eventually_mem ?_
    rw [inv_mul_cancel₀ hl]
    exact Metric.closedBall_mem_nhds _ (by norm_num)
  have h5 : ContinuousAt (fun y : Y => ((0 : ℝ), y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨B, hB, hBo, hxB⟩ := eventually_nhds_iff.1 ((h5.eventually
    ((eventually_eventually_nhds.2 (hg.and h4)).and
      ((hs x hx'.1).eventually_of_ne fun i => i.elim))).and hO)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    (hK'.sdiff hBo) hK (disjoint_left.2 fun y hy hyK =>
      hy.2 ((hx.subset ⟨hyK, hy.1⟩ : y = x) ▸ hxB))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  have hr (y : Y) (a b : ℂ) (w : ℍ[ℝ]) : spinorSMul (direction he u y) a w +
      spinorSMul (direction he u y) b w = spinorSMul (direction he u y) (a + b) w := by
    simpa using sum_spinorSMul Finset.univ ![a, b] (direction he u y) w
  set r : Y → ℍ[ℝ] := fun y => spinorSMul (direction he u y) (χ y) (s y) +
    spinorSMul (direction he u y) ((1 - χ y) * l) (s' y)
  have h6 (y) (hy : y ∈ K) : r =ᶠ[𝓝 y] s := by
    filter_upwards [hχ1 y hy] with z hz
    simp [r, hz, spinorSMul]
  have h7 (y) (hy : y ∈ K' \ B) : r =ᶠ[𝓝 y] fun z => spinorSMul (direction he u z) l (s' z) := by
    filter_upwards [hχ0 y hy] with z hz
    simp [r, hz, spinorSMul]
  refine ⟨l, r, hl, fun y hy => ?_, h6, fun y hy => h7 y ⟨hy.1, fun h => hy.2 (hB y h).2⟩⟩
  have hsnd (y : Y) : Tendsto (fun q : ℝ × Y => q.2) (𝓝 (0, y)) (𝓝 y) := continuous_snd.tendsto _
  by_cases hyK : y ∈ K
  · exact (hs y hyK).congr ((hsnd y).eventually (h6 y hyK))
  have hyK' : y ∈ K' := hy.resolve_left hyK
  by_cases hyB : y ∈ B
  · obtain ⟨h8, h9⟩ := (hB y hyB).1
    have h10 : Tendsto (fun q : ℝ × Y => ((0 : ℝ), q.2)) (𝓝 (0, y)) (𝓝 (0, y)) :=
      (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
    have hχs (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (q : ℝ × Y) :
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × Y => F (χ q.2)) q :=
      (hF.contMDiff.comp (χ.contMDiff.comp contMDiff_snd)) q
    have h12 := hχs (fun t => t) ofRealCLM.contDiff
    have h13 := hχs (fun t => (1 - t) * l)
      ((contDiff_const.sub ofRealCLM.contDiff).mul contDiff_const)
    refine (hs' y hyK').of_sum hn hn1 (fun i => i.elim) (s := Finset.univ)
      (c := ![fun q => χ q.2, fun q => (1 - χ q.2) * l]) (ρ := ![fun _ => s, fun _ => s'])
      ⟨fun q => χ q.2 * g (0, q.2) + (1 - χ q.2) * l, ?_⟩ ?_ ?_ (by simp [r])
    · filter_upwards [h10.eventually h8] with q ⟨⟨hq1, _, hq2⟩, hq3⟩
      have h11 : ContinuousAt (fun q : ℝ × Y => g (0, q.2)) q :=
        ContinuousAt.comp (f := fun q : ℝ × Y => ((0 : ℝ), q.2)) hq1
          (continuous_const.prodMk continuous_snd).continuousAt
      refine ⟨((h12 q).continuousAt.mul h11).add (h13 q).continuousAt, fun h => ?_, ?_⟩
      · have h14 := convex_closedBall (1 : ℂ) (1 / 2) hq3
          (Metric.mem_closedBall_self (by norm_num)) (hχ q.2).1 (sub_nonneg.2 (hχ q.2).2)
          (add_sub_cancel _ _)
        have h15 : χ q.2 • (l⁻¹ * g (0, q.2)) + (1 - χ q.2) • (1 : ℂ) = 0 := by
          refine mul_left_cancel₀ hl ?_
          rw [mul_zero, ← h, real_smul, real_smul]
          push_cast
          field_simp
        rw [h15] at h14
        norm_num at h14
      · rw [← hr, mul_comm, ← spinorSMul_spinorSMul (sum_sq_direction hn1 q.2), ← hq2]
    · simpa [Fin.forall_fin_two] using ⟨h9, hs' y hyK'⟩
    · simpa [Fin.forall_fin_two] using ⟨.of_forall h12, .of_forall h13⟩
  · exact ((hs' y hyK').spinorSMul hn hn1 (fun i => i.elim) (a := fun _ _ => l)
      (.of_forall fun _ => contMDiffAt_const) hl).congr ((hsnd y).eventually (h7 y ⟨hyK', hyB⟩))

/-- **Sections along an arc**: if there are local sections, then there is one along the whole arc,
with given values near its ends. -/
theorem exists_isSectionAt_of_injOn {γ : ℝ → Y} (hγ : ContinuousOn γ (Icc 0 1))
    (hγi : InjOn γ (Icc 0 1)) (hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ y in 𝓝 (γ t),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v y ∧ v y ⬝ᵥ v y = 1) {ι : Type*} {T : ι → LinearTube e}
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ τ, IsSectionAt he u v T 0 (univ ×ˢ Γ) τ (0, γ t))
    {s₀ s₁ : Y → ℍ[ℝ]} (h₀ : IsSectionAt he u v T 0 (univ ×ˢ Γ) (fun _ => s₀) (0, γ 0))
    (h₁ : IsSectionAt he u v T 0 (univ ×ˢ Γ) (fun _ => s₁) (0, γ 1)) : ∃ s : Y → ℍ[ℝ],
      (∀ t ∈ Icc (0 : ℝ) 1, IsSectionAt he u v T 0 (univ ×ˢ Γ) (fun _ => s) (0, γ t)) ∧
        s =ᶠ[𝓝 (γ 0)] s₀ ∧ s =ᶠ[𝓝 (γ 1)] s₁ := by
  let T' (i : Empty) : LinearTube e := i.elim
  have hT {σ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y} : IsSectionAt he u v T 0 (univ ×ˢ Γ) σ p ↔
      IsSectionAt he u v T' 0 (univ ×ˢ Γ) σ p :=
    ⟨fun h => ⟨h.1, h.2, by simpa using h.3, h.4, h.5, fun i => i.elim⟩,
      fun h => ⟨h.1, h.2, by simpa using h.3, h.4, h.5, fun _ _ hk => absurd rfl hk⟩⟩
  simp only [hT] at hΓ h₀ h₁ ⊢
  let G (s : Y → ℍ[ℝ]) : Set Y := {y | IsSectionAt he u v T' 0 (univ ×ˢ Γ) (fun _ => s) (0, y)}
  have hG (s) : IsOpen (G s) := isOpen_iff_mem_nhds.2 fun y hy =>
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (IsMovingSectionAt.eventually_of_ne hy fun i => i.elim)
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc zero_le_one
    (c := fun s => (Icc (0 : ℝ) 1).domRestrict γ ⁻¹' G s)
    (fun s => (hG s).preimage hγ.domRestrict) fun r _ => mem_iUnion.2
      ((hΓ r r.2).imp' (fun τ => τ 0) fun _ => isSectionAt_slice)
  have hK {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : IsClosed (γ '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc ha hb))).isClosed
  have h2 (n : ℕ) : ∃ s, γ '' Icc 0 (t n) ⊆ G s ∧ s =ᶠ[𝓝 (γ 0)] s₀ := by
    induction n with
    | zero =>
      refine ⟨s₀, ?_, .rfl⟩
      rw [ht0, Icc_self, image_singleton, singleton_subset_iff]
      exact h₀
    | succ n ih =>
      obtain ⟨s, hs, hs0⟩ := ih
      obtain ⟨s', hs'⟩ := ht n
      have h3 := htm n.le_succ
      have h4 : γ '' Icc (t n) (t (n + 1)) ⊆ G s' := image_subset_iff.2 fun r hr =>
        hs' (show ⟨r, (t n).2.1.trans hr.1, hr.2.trans (t (n + 1)).2.2⟩ ∈ _ from hr)
      obtain ⟨-, r, -, hr, hrs, -⟩ := exists_isSectionAt_union hn hn1 (hK le_rfl (t n).2.2)
        (hK (t n).2.1 (t (n + 1)).2.2) (by
          rw [← hγi.image_inter (Icc_subset_Icc le_rfl (t n).2.2)
            (Icc_subset_Icc (t n).2.1 (t (n + 1)).2.2), Icc_inter_Icc_eq_singleton (t n).2.1 h3,
            image_singleton]) (hv _ (t n).2) hs h4 univ_mem
      refine ⟨r, ?_, (hrs _ ⟨0, ⟨le_rfl, (t n).2.1⟩, rfl⟩).trans hs0⟩
      rwa [← Icc_union_Icc_eq_Icc (t n).2.1 h3, image_union]
  obtain ⟨s, hs, hs0⟩ := h2 m
  rw [hm m le_rfl] at hs
  have h3 : γ 0 ≠ γ 1 := fun h => zero_ne_one (hγi ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)
  obtain ⟨l, r, hl, hr, hr1, hr0⟩ := exists_isSectionAt_union hn hn1 (isClosed_singleton (x := γ 1))
    (hK le_rfl le_rfl) (inter_eq_left.2 (by simpa using ⟨1, by simp, rfl⟩)) (hv 1 (by simp))
    (by simpa using h₁) hs (isOpen_ne.mem_nhds h3.symm)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    (isClosed_singleton (x := γ 1)) (isClosed_singleton (x := γ 0))
    (disjoint_singleton.2 h3.symm)
  rw [nhdsSet_singleton] at hχ0 hχ1
  refine ⟨fun y => spinorSMul (direction he u y) (exp (χ y * log l⁻¹)) (r y), fun t ht => ?_,
    ?_, ?_⟩
  · have h4 : ContDiff ℝ ∞ fun t : ℝ => exp (t * log l⁻¹) :=
      (ofRealCLM.contDiff.mul contDiff_const).cexp
    exact IsMovingSectionAt.spinorSMul (a := fun _ y => exp (χ y * log l⁻¹)) hn hn1
      (fun i => i.elim) (hr _ (.inr ⟨t, ht, rfl⟩))
      (.of_forall fun q => (h4.contMDiff.comp (χ.contMDiff.comp contMDiff_snd)) q) (exp_ne_zero _)
  · filter_upwards [hχ1, hr0 (γ 0) ⟨⟨0, by simp, rfl⟩, by simp⟩, hs0] with y h4 h5 h6
    rw [h5, h4, ofReal_one, one_mul, exp_log (inv_ne_zero hl),
      spinorSMul_spinorSMul (sum_sq_direction hn1 y), mul_inv_cancel₀ hl, h6]
    simp [spinorSMul]
  · filter_upwards [hχ0, hr1 (γ 1) rfl] with y h4 h5
    simp [h4, h5, spinorSMul]

/-- **Sections along finitely many arcs** that meet at their ends only, with given values near
disjoint compact sets that contain no other points of the arcs than ends. -/
theorem exists_isSectionAt_of_arcs {I J : Type*} [Finite I] [Finite J] {γ : I → ℝ → Y}
    (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (hγi : ∀ i, InjOn (γ i) (Icc 0 1))
    (hγγ : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ i t = γ i' t' →
      (i = i' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)))
    (hv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ y in 𝓝 (γ i t),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v y ∧ v y ⬝ᵥ v y = 1) {ι : Type*} {T : ι → LinearTube e}
    (hΓ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ τ, IsSectionAt he u v T 0 (univ ×ˢ Γ) τ (0, γ i t))
    {K : J → Set Y} (hK : ∀ j, IsCompact (K j)) (hKK : Pairwise fun i j => Disjoint (K i) (K j))
    {σ : J → Y → ℍ[ℝ]} (hγK : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, γ i t ∈ K j → (t = 0 ∨ t = 1) ∧
      IsSectionAt he u v T 0 (univ ×ˢ Γ) (fun _ => σ j) (0, γ i t)) :
    ∃ s : Y → ℍ[ℝ],
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, IsSectionAt he u v T 0 (univ ×ˢ Γ) (fun _ => s) (0, γ i t)) ∧
        ∀ j, ∀ y ∈ K j, s =ᶠ[𝓝 y] σ j := by
  classical
  -- the values near the ends
  have h1 (y : Y) : ∃ τ : Y → ℍ[ℝ], (∀ j, y ∈ K j → τ = σ j) ∧ ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      γ i t = y → IsSectionAt he u v T 0 (univ ×ˢ Γ) (fun _ => τ) (0, γ i t) := by
    by_cases hy : ∃ j, y ∈ K j
    · obtain ⟨j, hj⟩ := hy
      refine ⟨σ j, fun j' hj' => ?_, fun i t ht h => (hγK i t ht j (h ▸ hj)).2⟩
      have h : j' = j := by_contra fun h => disjoint_left.1 (hKK h) hj' hj
      rw [h]
    · by_cases hy' : ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, γ i t = y
      · obtain ⟨i, t, ht, rfl⟩ := hy'
        obtain ⟨τ, hτ⟩ := hΓ i t ht
        exact ⟨τ 0, fun j hj => absurd ⟨j, hj⟩ hy, fun i' t' _ h => h ▸ isSectionAt_slice hτ⟩
      · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ hy, fun i t ht h => absurd ⟨i, t, ht, h⟩ hy'⟩
  choose τ hτK hτ using h1
  choose s hs hs0 hs1 using fun i => exists_isSectionAt_of_injOn hn hn1 (hγ i) (hγi i) (hv i) (hΓ i)
    (hτ _ i 0 (by simp) rfl) (hτ _ i 1 (by simp) rfl)
  have hs' (i : I) {t : ℝ} (ht : t = 0 ∨ t = 1) : s i =ᶠ[𝓝 (γ i t)] τ (γ i t) := by
    rcases ht with rfl | rfl
    exacts [hs0 i, hs1 i]
  obtain ⟨f, hf⟩ := exists_eventuallyEq_of_isCompact (J := I ⊕ J)
    (K := Sum.elim (fun i => γ i '' Icc 0 1) K) (f := Sum.elim s σ)
    (by
      rintro (i | j)
      exacts [isCompact_Icc.image_of_continuousOn (hγ i), hK j])
    (by
      rintro (i | j) (i' | j') y ⟨hy, hy'⟩
      · obtain ⟨t, ht, rfl⟩ := hy
        obtain ⟨t', ht', h⟩ := hy'
        rcases hγγ i i' t ht t' ht' h.symm with ⟨rfl, -⟩ | ⟨h1, h2⟩
        · exact .rfl
        · exact (hs' i h1).trans (h ▸ (hs' i' h2).symm)
      · obtain ⟨t, ht, rfl⟩ := hy
        exact (hs' i (hγK i t ht j' hy').1).trans (.of_eq (hτK _ j' hy'))
      · obtain ⟨t, ht, rfl⟩ := hy'
        exact ((hs' i' (hγK i' t ht j hy).1).trans (.of_eq (hτK _ j hy))).symm
      · by_cases h : j = j'
        · rw [h]
        · exact absurd hy' (disjoint_left.1 (hKK h) hy))
  exact ⟨f, fun i t ht => (hs i t ht).congr ((continuous_snd.tendsto ((0 : ℝ), γ i t)).eventually
    (hf (.inl i) _ ⟨t, ht, rfl⟩)), fun j y hy => hf (.inr j) y hy⟩

end SeibergWitten.VortexSurface
