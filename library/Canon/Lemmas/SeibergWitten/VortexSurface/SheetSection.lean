/-
Sections of the spinor line bundle in a tube whose zeros are graphs.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOfSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeSection

/-!
# Sections whose zeros are graphs

In a tube about a closed orbit a surface is the graph of a function of the time and the angle. If
its tangent planes are complex lines, then a section with this graph as simple zeros has a complex
linear derivative there as soon as this is so on the discs across the orbit.

## Main results

* `SeibergWitten.VortexSurface.pathDeriv_tube`: derivatives in the coordinates of the tube.
* `SeibergWitten.VortexSurface.isSectionAt_of_tube`: the sections.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexEnd VortexLine

/-- A real-linear map that vanishes on a graph which is a complex line is complex linear if it is so
on the second factor. -/
private theorem map_imQ_mul_eq {D D' : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (hD : ∀ h, D (imQ ![1, 0, 0] * h) + imQ ![1, 0, 0] * D h = 0) (hD0 : D ≠ 0)
    (hz : ∀ a b : ℝ, ∃ h : ℍ[ℝ], h.re = a ∧ h.imI = b ∧ D h = 0 ∧ D' h = 0)
    (hD' : ∀ h : ℍ[ℝ], h.re = 0 → h.imI = 0 →
      D' (imQ ![1, 0, 0] * h) + imQ ![1, 0, 0] * D' h = 0) (h : ℍ[ℝ]) :
    D' (imQ ![1, 0, 0] * h) + imQ ![1, 0, 0] * D' h = 0 := by
  have h1 {δ : ℍ[ℝ]} (h2 : δ.re = 0) (h3 : δ.imI = 0) (h4 : D δ = 0) : δ = 0 := by
    by_contra h5
    refine hD0 (LinearMap.ext fun x => ?_)
    obtain ⟨y, hy, hy', h6, -⟩ := hz x.re x.imI
    have h7 : δ.imJ ^ 2 + δ.imK ^ 2 ≠ 0 := fun h7 => h5 <| by
      obtain ⟨h8, h9⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h7
      ext <;> simp_all
    have h8 : (δ.imJ ^ 2 + δ.imK ^ 2) • (x - y) =
        ((x - y).imJ * δ.imJ + (x - y).imK * δ.imK) • δ +
          ((x - y).imK * δ.imJ - (x - y).imJ * δ.imK) • (imQ ![1, 0, 0] * δ) := by
      ext <;> simp [h2, h3, hy, hy', imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
    have h9 := congrArg D h8
    have h10 := hD δ
    rw [h4, mul_zero, add_zero] at h10
    rw [map_smul, map_add, map_smul, map_smul, h4, h10, smul_zero, smul_zero, add_zero,
      smul_eq_zero_iff_right h7, map_sub, h6, sub_zero] at h9
    exact h9
  obtain ⟨y, hy, hy', h2, h3⟩ := hz h.re h.imI
  obtain ⟨z, hz, hz', h4, h5⟩ := hz (-h.imI) h.re
  have h6 : imQ ![1, 0, 0] * y = z := by
    have h7 := hD y
    rw [h2, mul_zero, add_zero] at h7
    refine sub_eq_zero.1 (h1 ?_ ?_ (by rw [map_sub, h7, h4, sub_zero])) <;>
    · simp [hy, hy', hz, hz', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h7 := hD' (h - y) (by simp [hy]) (by simp [hy'])
  rwa [mul_sub, map_sub, map_sub, h6, h5, h3, sub_zero, sub_zero] at h7

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {σ τ : ℝ → Y → ℍ[ℝ]}

section Tube

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W} (T : LinearTube e)
  {q : ℝ × ℝ × ℂ} (hq : ‖q.2.2‖ < T.radius)

include he hq

/-- **Derivatives in the coordinates of a tube.** -/
theorem pathDeriv_tube (hf : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℂ => f x.1 (T x.2)) q) (h : ℍ[ℝ]) :
    pathDeriv e f q.1 (T q.2) h = fderiv ℝ (fun x : ℝ × ℝ × ℂ => f x.1 (T x.2)) q
      (h.re, h.imI • T.field 0 q.2 + (0, ⟨h.imJ, h.imK⟩)) := by
  rw [pathDeriv, deriv_eq_fderiv hf, frameDeriv_eq_fderiv he hq hf, frameDeriv_eq_fderiv he hq hf,
    frameDeriv_eq_fderiv he hq hf, ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add,
    ← map_add, ← map_add]
  congr 1
  refine Prod.ext (by simp) (Prod.ext (by simp [LinearTube.field]) ?_)
  apply Complex.ext <;> simp [LinearTube.field]

/-- Functions that are smooth in the coordinates of a tube. -/
theorem contMDiffAt_path_of_tube (h : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℂ => f x.1 (T x.2)) q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun x : ℝ × Y => f x.1 x.2) (q.1, T q.2) := by
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_localInverse (he := he) T hq
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞ (fun x : ℝ × Y => (x.1, Ψ x.2))
      (q.1, T q.2) :=
    contMDiffAt_fst.prodMk_space (hΨ'.self_of_nhds.1.comp (q.1, T q.2) contMDiffAt_snd)
  refine (h.contMDiffAt.comp_of_eq h1 (by rw [hΨ])).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually hΨ'] with x hx
  simp [hx.2]

end Tube

/-- The derivatives at a point as a linear map. -/
private def derivMap (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (f : ℝ → Y → ℍ[ℝ]) (t : ℝ)
    (y : Y) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun := pathDeriv e f t y
  map_add' a b := by
    simp only [pathDeriv, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, add_smul]
    abel
  map_smul' c a := by simp [pathDeriv, mul_smul, smul_add]

variable {T : LinearTube e} {q : ℝ × ℝ × ℂ}

include he in
/-- **Zeros on a graph**: if its tangent plane is a complex line, then the derivative is complex
linear when it is so on the disc. -/
theorem defect_eq_zero_of_graph (hq : ‖q.2.2‖ < T.radius) (hv : v (T q.2) = ![1, 0, 0])
    (hσ : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) q)
    (hτ : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℂ => τ x.1 (T x.2)) q)
    (hd : ∀ h, defect e v τ q.1 (T q.2) h = 0) (h0 : ∃ h, pathDeriv e τ q.1 (T q.2) h ≠ 0)
    {a : ℝ × ℝ → ℂ} (ha : DifferentiableAt ℝ a (q.1, q.2.1)) (haq : a (q.1, q.2.1) = q.2.2)
    (h : ∀ᶠ x in 𝓝 (q.1, q.2.1), σ x.1 (T (x.2, a x)) = 0 ∧ τ x.1 (T (x.2, a x)) = 0)
    {g : ℂ → ℂ} {g' : ℂ} (hg : HasDerivAt g g' q.2.2)
    (hσg : ∀ᶠ z in 𝓝 q.2.2, σ q.1 (T (q.2.1, z)) = orbitSpinor (g z)) (hg0 : g' ≠ 0) :
    (∀ b, defect e v σ q.1 (T q.2) b = 0) ∧ ∃ b, pathDeriv e σ q.1 (T q.2) b ≠ 0 := by
  have h1 {f : ℝ → Y → ℍ[ℝ]} (hf : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℂ => f x.1 (T x.2)) q)
      (h0 : ∀ᶠ x in 𝓝 (q.1, q.2.1), f x.1 (T (x.2, a x)) = 0) (c d : ℝ) :
      fderiv ℝ (fun x : ℝ × ℝ × ℂ => f x.1 (T x.2)) q
        (c, d, fderiv ℝ a (q.1, q.2.1) (c, d)) = 0 := by
    have h2 := HasFDerivAt.comp (g := fun x : ℝ × ℝ × ℂ => f x.1 (T x.2))
      (f := fun x : ℝ × ℝ => (x.1, x.2, a x)) (q.1, q.2.1) (by rw [haq]; exact hf.hasFDerivAt)
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk ha.hasFDerivAt))
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℍ[ℝ] => L (c, d))
      (h2.unique ((hasFDerivAt_const (0 : ℍ[ℝ]) _).congr_of_eventuallyEq h0))
  have h2 (w : ℂ) : fderiv ℝ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) q (0, 0, w) =
      orbitSpinor (g' * w) := by
    have h3 := HasFDerivAt.comp (g := fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2))
      (f := fun z : ℂ => (q.1, q.2.1, z)) q.2.2 hσ.hasFDerivAt
      ((hasFDerivAt_const q.1 _).prodMk ((hasFDerivAt_const q.2.1 _).prodMk (hasFDerivAt_id _)))
    have h4 : HasFDerivAt g _ q.2.2 := hg.hasFDerivAt.restrictScalars ℝ
    have h5 := (fderiv_orbitSpinor h4.differentiableAt).2 w
    rw [h4.fderiv, ← Filter.EventuallyEq.fderiv_eq (show (fun z => σ q.1 (T (q.2.1, z))) =ᶠ[𝓝 q.2.2]
      fun z => orbitSpinor (g z) from hσg)] at h5
    refine Eq.trans ?_ (h5.trans (congrArg orbitSpinor (mul_comm _ _)))
    exact (congrArg (fun L : ℂ →L[ℝ] ℍ[ℝ] => L w) h3.fderiv).symm
  have h3 (x : ℍ[ℝ]) (hx : x.re = 0) (hx' : x.imI = 0) :
      derivMap e σ q.1 (T q.2) x = orbitSpinor (g' * ⟨x.imJ, x.imK⟩) := by
    refine (pathDeriv_tube (he := he) T hq hσ x).trans ?_
    rw [hx, hx', zero_smul, zero_add, h2]
  refine ⟨fun b => ?_, ⟨0, 0, 1, 0⟩, fun h4 => hg0 ?_⟩
  swap
  · have h5 := congrArg norm ((h3 ⟨0, 0, 1, 0⟩ rfl rfl).symm.trans h4)
    rw [norm_orbitSpinor, norm_zero, norm_eq_zero] at h5
    exact (mul_one g').symm.trans h5
  rw [defect, hv]
  refine map_imQ_mul_eq (D := derivMap e τ q.1 (T q.2)) (D' := derivMap e σ q.1 (T q.2))
    (fun h => ?_) (fun h1 => ?_) (fun c d => ?_) (fun x hx hx' => ?_) b
  · have h1 := hd h
    rwa [defect, hv] at h1
  · obtain ⟨h, h2⟩ := h0
    exact h2 (congrArg (fun D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] => D h) h1)
  · set A := fderiv ℝ a (q.1, q.2.1) (c, d) with hA
    have h3 {f : ℝ → Y → ℍ[ℝ]} (hf : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℂ => f x.1 (T x.2)) q)
        (h0 : ∀ᶠ x in 𝓝 (q.1, q.2.1), f x.1 (T (x.2, a x)) = 0) : pathDeriv e f q.1 (T q.2)
          ⟨c, d, (A - d * (T.field 0 q.2).2).re, (A - d * (T.field 0 q.2).2).im⟩ = 0 := by
      refine (pathDeriv_tube (he := he) T hq hf _).trans (.trans (congrArg _ ?_) (h1 hf h0 c d))
      refine Prod.ext rfl (Prod.ext (by simp [LinearTube.field]) ?_)
      apply Complex.ext <;> simp [← hA]
    exact ⟨_, rfl, rfl, h3 hτ (h.mono fun x hx => hx.2), h3 hσ (h.mono fun x hx => hx.1)⟩
  · rw [h3 x hx hx', h3 _ (by simp [hx', imQ_re, imQ_imI, imQ_imJ, imQ_imK])
      (by simp [hx, imQ_re, imQ_imI, imQ_imJ, imQ_imK])]
    ext <;> simp [hx, hx', orbitSpinor_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring

variable {ι : Type*} {T : ι → LinearTube e} {k : ι → ℕ} {C : Set (ℝ × Y)}

/-- **Sections in a tube** whose zeros are graphs and the core. -/
theorem isSectionAt_of_tube
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {i : ι} {q : ℝ × ℝ × ℂ} (hq : ‖q.2.2‖ < (T i).radius) (hT : ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius →
      v (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0])
    (hC : ∀ᶠ p in 𝓝 (q.1, T i q.2), p ∈ C → ∃ τ, IsSectionAt he u v T k C τ p) {g : ℝ × ℝ × ℂ → ℂ}
    (hg : ∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ g x ∧ σ x.1 (T i x.2) = orbitSpinor (g x))
    (h0 : ∀ᶠ x in 𝓝 q, g x = 0 ↔ (x.1, T i x.2) ∈ C ∨ k i ≠ 0 ∧ x.2.2 = 0)
    (h1 : ∀ᶠ x in 𝓝 q, (x.1, T i x.2) ∈ C →
      (∃ g' ≠ 0, HasDerivAt (fun z => g (x.1, x.2.1, z)) g' x.2.2) ∧
      ∃ a : ℝ × ℝ → ℂ, DifferentiableAt ℝ a (x.1, x.2.1) ∧ a (x.1, x.2.1) = x.2.2 ∧
        ∀ᶠ y in 𝓝 (x.1, x.2.1), (y.1, T i (y.2, a y)) ∈ C)
    (hf : ∀ t, k i ≠ 0 → T i q.2 = T i (t, 0) → ∃ f : ℝ × ℝ × ℂ → ℂ, f (q.1, t, 0) ≠ 0 ∧
      ∀ᶠ x in 𝓝 (q.1, t, (0 : ℂ)), ContDiffAt ℝ ∞ f x ∧
        σ x.1 (T i x.2) = orbitSpinor (f x * x.2.2 ^ k i)) :
    IsSectionAt he u v T k C σ (q.1, T i q.2) := by
  have hd' {i' : ι} {p p' : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) (hp' : ‖p'.2‖ < (T i').radius)
      (h : T i p = T i' p') : i' = i := by
    by_contra h2
    exact disjoint_left.1 (hd h2) ⟨p', hp', rfl⟩ (h ▸ ⟨p, hp, rfl⟩)
  have key : ∀ᶠ p in 𝓝 (q.1, T i q.2),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => σ q.1 q.2) p ∧
      imQ (v p.2) * σ p.1 p.2 = σ p.1 p.2 * imQ (direction he u p.2) ∧
      (σ p.1 p.2 = 0 ↔ p ∈ C ∨ ∃ i t, k i ≠ 0 ∧ p.2 = T i (t, 0)) ∧
      (p ∈ C → (∀ b, defect e v σ p.1 p.2 b = 0) ∧ ∃ b, pathDeriv e σ p.1 p.2 b ≠ 0) := by
    filter_upwards [eventually_exists_tube (he := he) (T i) hq (r := q.1)
      ((eventually_eventually_nhds.2 (hg.and h0)).and h1), hC] with ⟨r, y⟩ ⟨q', ⟨h3, h5⟩, h6, h7⟩ hC
    obtain rfl : T i q' = y := h7
    obtain ⟨h8, h4⟩ := h3.self_of_nhds
    have h9 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℂ => σ x.1 (T i x.2)) (r, q') :=
      (contDiff_orbitSpinor.contDiffAt.comp _ h8.1).congr_of_eventuallyEq
        (h3.mono fun y hy => hy.1.2)
    have h10 (z : ℂ) : orbitSpinor z = 0 ↔ z = 0 := by
      rw [← norm_eq_zero, norm_orbitSpinor, norm_eq_zero]
    refine ⟨contMDiffAt_path_of_tube (he := he) (T i) (q := (r, q')) h6 h9, ?_, ?_, fun hp => ?_⟩
    · show imQ (v (T i q')) * σ r (T i q') = σ r (T i q') * imQ (direction he u (T i q'))
      rw [h8.2, (hT q' h6).1, (hT q' h6).2, imQ_mul_orbitSpinor]
    · show σ r (T i q') = 0 ↔ _
      rw [h8.2, h10, h4]
      refine or_congr_right ⟨fun h => ⟨i, q'.1, h.1, ?_⟩, fun ⟨i', t, hk, ht⟩ => ?_⟩
      · rw [← h.2]
      · have h11 : ‖((t, 0) : ℝ × ℂ).2‖ < (T i').radius := by simpa using (T i').radius_pos
        obtain rfl := hd' h6 h11 ht
        exact ⟨hk, (((T i').eq_iff _ _ h6 h11).1 ht).1⟩
    · obtain ⟨τ, hτ⟩ := hC hp
      obtain ⟨⟨g', hg', hg''⟩, a, ha, ha', ha''⟩ := h5 hp
      have h11 : Tendsto (fun x : ℝ × ℝ => (x.1, x.2, a x)) (𝓝 (r, q'.1)) (𝓝 (r, q')) := by
        have h12 := continuousAt_fst.prodMk (continuousAt_snd.prodMk ha.continuousAt)
        rwa [ContinuousAt, ha'] at h12
      have h12 := contMDiffAt_tube (T i) (q := (r, q')) h6
      refine defect_eq_zero_of_graph (he := he) (q := (r, q')) h6 (hT q' h6).1
        (h9.differentiableAt (by simp)) ?_ (hτ.eventually_defect.self_of_nhds hp)
        (hτ.exists_ne_zero hp) ha ha' ?_ hg'' ?_ hg'
      · exact (ContMDiffAt.comp (g := fun q : ℝ × Y => τ q.1 q.2) (r, q')
          hτ.eventually_contMDiffAt.self_of_nhds h12).contDiffAt.differentiableAt (by simp)
      · filter_upwards [ha'', h11.eventually h3,
          h11.eventually (h12.continuousAt.eventually hτ.eventually_eq_zero_iff)] with x h13 h14 h15
        exact ⟨h14.1.2.trans ((h10 _).2 (h14.2.2 (.inl h13))), h15.2 (.inl h13)⟩
      · have h13 : Tendsto (fun z : ℂ => (r, q'.1, z)) (𝓝 q'.2) (𝓝 (r, q')) :=
          tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
        exact (h13.eventually h3).mono fun z hz => hz.1.2
  refine ⟨key.mono fun p hp => hp.1, key.mono fun p hp => hp.2.1, key.mono fun p hp => hp.2.2.1,
    key.mono fun p hp h => (hp.2.2.2 h).1, fun h => (key.self_of_nhds.2.2.2 h).2,
    fun i' t hk ht => ?_⟩
  have h2 : ‖((t, 0) : ℝ × ℂ).2‖ < (T i').radius := by simpa using (T i').radius_pos
  obtain rfl := hd' hq h2 ht
  exact hf t hk ht

end SeibergWitten.VortexSurface
