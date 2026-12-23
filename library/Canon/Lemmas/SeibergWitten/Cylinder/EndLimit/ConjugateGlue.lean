/-
Conjugations between glued configurations of conjugate monopoles of a manifold with an end.
-/
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.CutPhase
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration

/-!
# Glued configurations of conjugate configurations

Let growing parts of a manifold with a cylindrical end be identified with parts of closed
manifolds with two fields, which have one direction outside them.  Let two configurations on the
manifold with the end be conjugate by a map which tends to one along the end.  Then configurations
near the glueings of the first are carried, by conjugations of the two fields, to configurations
near the glueings of the second: the conjugation is taken back far along the end, continued by
one, and the depth grows slowly with the index.

## Main results

* `SeibergWitten.Cylinder.exists_conjugate_glue`: the conjugations.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Quaternion Manifold MeasureTheory Manifold.FrameHodge

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Properties which hold from some index on for every parameter hold along parameters which
grow slowly. -/
private theorem exists_tendsto_parameter {P : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ k in atTop, P n k) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ᶠ k in atTop, P (φ k) k := by
  classical
  choose κ hκ using fun n => eventually_atTop.1 (h n)
  refine ⟨fun k => Nat.findGreatest (fun n => κ n ≤ k) k, tendsto_atTop.2 fun m => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max m (κ m))] with k hk
    exact Nat.le_findGreatest ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)
  · filter_upwards [eventually_ge_atTop (κ 0)] with k hk
    exact hκ _ k (Nat.findGreatest_spec (m := 0) (Nat.zero_le k) (P := fun n => κ n ≤ k) hk)

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- A conjugation which is one near a point does not change jets there. -/
theorem conjugationJet_eq_self {g : M → ℍ[ℝ]} {x : M} (hg : g =ᶠ[𝓝 x] fun _ => (1 : ℍ[ℝ]))
    (J : C₇ × (Fin 3 → C₇)) : conjugationJet he u g x J = J := by
  obtain ⟨U, hU1, hU, hxU⟩ := eventually_nhds_iff.1 hg
  have hdg : ∀ i, frameDeriv e i g x = 0 := fun i => frameDeriv_eq_zero_of_eqOn hU hU1 hxU i
  have hθ : ∀ y ∈ U, conjugationForm he u g y = 0 := fun y hy => by
    rw [conjugationForm_congr (eventually_of_mem (hU.mem_nhds hy) hU1 : g =ᶠ[𝓝 y] fun _ => 1),
      conjugationForm_one]
  have hdθ : ∀ i, frameDeriv e i (conjugationForm he u g) x = 0 := fun i =>
    frameDeriv_eq_zero_of_eqOn hU hθ hxU i
  simp [conjugationJet, hU1 x hxU, hdg, hθ x hxU, hdθ]

/-- Conjugations of jets differ linearly. -/
theorem norm_conjugationJet_sub_le {g : M → ℍ[ℝ]} {x : M} (hg : ‖g x‖ = 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i, ‖frameDeriv e i g x‖ ≤ B) (J J' : C₇ × (Fin 3 → C₇)) :
    ‖conjugationJet he u g x J - conjugationJet he u g x J'‖ ≤ (1 + B) * ‖J - J'‖ := by
  have h1 : ‖(J - J').1‖ ≤ ‖J - J'‖ := norm_fst_le _
  have h2 : ∀ i, ‖(J - J').2 i‖ ≤ ‖J - J'‖ := fun i =>
    (norm_le_pi_norm _ i).trans (norm_snd_le _)
  have h0 : ‖J - J'‖ ≤ (1 + B) * ‖J - J'‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩,
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h0)).2 fun i => norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · simp only [conjugationJet, Prod.fst_sub, ← sub_mul, norm_mul, hg, mul_one]
    exact ((norm_fst_le (J - J').1).trans h1).trans h0
  · simp only [conjugationJet, Prod.snd_sub, Prod.fst_sub, add_sub_add_right_eq_sub]
    exact ((norm_snd_le (J - J').1).trans h1).trans h0
  · simp only [conjugationJet, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hg, mul_one, add_mul, one_mul, mul_comm B]
    exact add_le_add ((norm_fst_le ((J - J').2 i)).trans (h2 i))
      (mul_le_mul ((norm_fst_le (J - J').1).trans h1) (hB i) (norm_nonneg _) (norm_nonneg _))
  · simp only [conjugationJet, Prod.snd_sub, Pi.sub_apply, add_sub_add_right_eq_sub]
    exact ((norm_snd_le ((J - J').2 i)).trans (h2 i)).trans h0

end Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {e' : Fin 3 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {u' v' : (x : N) → TangentSpace I x} {τ : N → ℝ}

section Single

variable {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u v : (x : M) → TangentSpace I x} {j : OpenPartialHomeomorph N M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [BoundarylessManifold I M] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N] in
/-- A conjugation of the fields of the manifold with the end which is one off a compact part of
the source, continued by one, conjugates the fields of the closed manifold and acts on jets
there as on the manifold with the end. -/
theorem exists_conjugation_extend (hj : IsFrameIdentification e' e j)
    (hu' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u'))
    (hdu : ∀ x ∈ j.source, direction he u (j x) = direction he' u' x)
    (hdv : ∀ x ∈ j.source, direction he v (j x) = direction he' v' x)
    (hout : ∀ y ∉ j.target, direction he u y = direction he v y)
    {Γ : N → ℍ[ℝ]} (hΓ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ Γ) (hΓ1 : ∀ x, normSq (Γ x) = 1)
    (hgc : ∀ x, imQ (direction he' v' x) = star (Γ x) * imQ (direction he' u' x) * Γ x)
    {K : Set N} (hK : IsCompact K) (hKs : K ⊆ j.source) (h1 : ∀ x ∉ K, Γ x = 1) :
    ∃ G : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧ (∀ y, normSq (G y) = 1) ∧
      (∀ y, imQ (direction he v y) = star (G y) * imQ (direction he u y) * G y) ∧
      (∀ y ∉ j.target, ∀ J, conjugationJet he u G y J = J ∧ ∀ i, frameDeriv e i G y = 0) ∧
      ∀ x ∈ j.source, (∀ J, conjugationJet he u G (j x) J = conjugationJet he' u' Γ x J) ∧
        ∀ i, frameDeriv e i G (j x) = frameDeriv e' i Γ x := by
  classical
  set G := j.target.piecewise (Γ ∘ j.symm) fun _ => (1 : ℍ[ℝ]) with hG
  have hin : ∀ y ∈ j.target, G =ᶠ[𝓝 y] Γ ∘ j.symm := fun y hy =>
    eventually_of_mem (j.open_target.mem_nhds hy) fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hclosed : IsClosed (j '' K) :=
    (hK.image_of_continuousOn (j.continuousOn.mono hKs)).isClosed
  have hoff : ∀ y, y ∉ j.target → G =ᶠ[𝓝 y] fun _ => 1 := fun y hy => by
    have hy' : y ∉ j '' K := fun ⟨x, hx, hxy⟩ => hy (hxy ▸ j.map_source (hKs hx))
    refine eventually_of_mem (hclosed.isOpen_compl.mem_nhds hy') fun z hz => ?_
    by_cases hzt : z ∈ j.target
    · rw [hG, piecewise_eq_of_mem _ _ _ hzt]
      exact h1 _ fun hk => hz ⟨_, hk, j.right_inv hzt⟩
    · rw [hG, piecewise_eq_of_notMem _ _ _ hzt]
  have htr : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : M → W} {F' : N → W},
      ContMDiff I 𝓘(ℝ, W) ∞ F' → ∀ x ∈ j.source, F =ᶠ[𝓝 (j x)] F' ∘ j.symm → ∀ i,
        frameDeriv e i F (j x) = frameDeriv e' i F' x := by
    intro W _ _ F F' hF' x hx hev i
    rw [frameDeriv_congr_germ i hev, hj.symm.frameDeriv_comp (j.map_source hx) i
      (hF'.mdifferentiableAt (by simp)), j.left_inv hx]
  have hdG : ∀ x ∈ j.source, ∀ i, frameDeriv e i G (j x) = frameDeriv e' i Γ x :=
    fun x hx => htr hΓ x hx (hin _ (j.map_source hx))
  have hval : ∀ x ∈ j.source, G (j x) = Γ x := fun x hx => by
    rw [hG, piecewise_eq_of_mem _ _ _ (j.map_source hx), Function.comp_apply, j.left_inv hx]
  have hform : ∀ x ∈ j.source, conjugationForm he u G (j x) = conjugationForm he' u' Γ x :=
    fun x hx => funext fun i => by
      simp only [conjugationForm, mulFrameVec, hdG x hx, hval x hx, hdu x hx]
  refine ⟨G, fun y => ?_, fun y => ?_, fun y => ?_, fun y hy J =>
    ⟨conjugationJet_eq_self (hoff y hy) J, fun i => ?_⟩, fun x hx => ⟨fun J => ?_, hdG x hx⟩⟩
  · by_cases hy : y ∈ j.target
    · exact (hΓ.contMDiffAt.comp y (hj.contMDiffOn_symm.contMDiffAt
        (j.open_target.mem_nhds hy))).congr_of_eventuallyEq (hin y hy)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hoff y hy)
  · by_cases hy : y ∈ j.target
    · rw [(hin y hy).eq_of_nhds]
      exact hΓ1 _
    · rw [(hoff y hy).eq_of_nhds, map_one]
  · by_cases hy : y ∈ j.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y :=
        ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
      rw [hdv x hx, hdu x hx, hval x hx]
      exact hgc x
    · rw [(hoff y hy).eq_of_nhds, star_one, one_mul, mul_one, hout y hy]
  · rw [frameDeriv_congr_germ i (hoff y hy), frameDeriv_fun_const]
  · have hθ : ∀ i, frameDeriv e i (conjugationForm he u G) (j x) =
        frameDeriv e' i (conjugationForm he' u' Γ) x :=
      htr (contMDiff_conjugationForm hu' hΓ) x hx (eventually_of_mem
        (j.open_target.mem_nhds (j.map_source hx)) fun z hz => by
          have h := hform (j.symm z) (j.map_target hz)
          rwa [j.right_inv hz] at h)
    simp only [conjugationJet, hval x hx, hdG x hx, hθ, hform x hx]

end Single

variable {e : ℕ → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ k, IsLocalFrameOn I E ∞ (e k) univ}
  {u v : ℕ → (x : M) → TangentSpace I x} {j : ℕ → OpenPartialHomeomorph N M} {δ : ℕ → ℝ}
  {χ : ℕ → N → ℝ} {χ' : ℕ → M → ℝ} {c R : ℕ → M → C₇} {c' R' : N → C₇}

/-- **Conjugations of glued configurations.**  Configurations near the glueings of one
configuration are conjugate to configurations near the glueings of a conjugate one. -/
theorem exists_conjugate_glue (hj : ∀ k, IsFrameIdentification e' (e k) (j k))
    (hcut : ∀ k, IsSharedCutoff (e k) (j k) (δ k) (χ k) (χ' k)) (hδ : Tendsto δ atTop (𝓝 0))
    (hend : IsCylindricalEnd he' u' τ)
    (hexh : ∀ m : ℝ, ∀ᶠ k in atTop, ∀ x, τ x ≤ m →
      x ∈ (j k).source ∧ χ k x = 1 ∧ ∀ i, frameDeriv e' i (χ k) x = 0)
    (hu : ∀ k, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he k) (u k)))
    (hu' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u'))
    (hv' : ContMDiff I I.tangent ∞ (fun x => (⟨x, v' x⟩ : TangentBundle I N)) ∧ ∀ x, v' x ≠ 0)
    (hdu : ∀ k, ∀ x ∈ (j k).source, direction (he k) (u k) (j k x) = direction he' u' x)
    (hdv : ∀ k, ∀ x ∈ (j k).source, direction (he k) (v k) (j k x) = direction he' v' x)
    (hc : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (c k)) (hR : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (R k))
    (hcc : ∀ k, ∀ x ∈ (j k).source, c k (j k x) = c' x)
    (hRR : ∀ k, ∀ x ∈ (j k).source, R k (j k x) = R' x) {R₁ b s : ℝ} (hs : s ≠ 0)
    (hneck : ∀ k, ∀ y ∈ tailSet (j k) τ R₁,
      direction (he k) (u k) y = direction (he k) (v k) y ∧
        c k y = ((s : ℍ[ℝ]), 0) ∧ R k y = ((s : ℍ[ℝ]), 0))
    (hb : ∀ x, R₁ < τ x → ∀ i, ‖frameDeriv e' i (direction he' u') x‖ ≤ b)
    {f h : N → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (hh : ContMDiff I 𝓘(ℝ, C₇) ∞ h)
    {d D : Configuration he'}
    (hd : ∀ᵐ x ∂frameVolume e',
      d.1 x = (f x - c' x, fun i => frameDeriv e' i f x - frameDeriv e' i c' x))
    (hD : ∀ᵐ x ∂frameVolume e',
      D.1 x = (h x - R' x, fun i => frameDeriv e' i h x - frameDeriv e' i R' x))
    {Γ : N → ℍ[ℝ]} (hΓ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ Γ) (hΓ1 : ∀ x, normSq (Γ x) = 1)
    (hgc : ∀ x, imQ (direction he' v' x) = star (Γ x) * imQ (direction he' u' x) * Γ x)
    (hgf : ∀ x, h x = ((f x).1 * Γ x, (f x).2 + conjugationForm he' u' Γ x))
    (hlim : Tendsto Γ (comap τ atTop) (𝓝 1))
    {g cw cv : ∀ k, Configuration (he k)}
    (hcw : ∀ k, IsGlued (j k) (χ' k) (smoothJet (he k) (hc k)) d (cw k))
    (hcv : ∀ k, IsGlued (j k) (χ' k) (smoothJet (he k) (hR k)) D (cv k))
    (hg : Tendsto (fun k => ‖g k - cw k‖) atTop (𝓝 0)) :
    ∃ (G : ℕ → M → ℍ[ℝ]) (g' : ∀ k, Configuration (he k)),
      (∀ᶠ k in atTop, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (G k) ∧ (∀ y, normSq (G k y) = 1) ∧
        (∀ y, imQ (direction (he k) (v k) y) =
          star (G k y) * imQ (direction (he k) (u k) y) * G k y) ∧
        ∀ᵐ y ∂frameVolume (e k), ((g' k).1 y).1 =
          (((g k).1 y).1.1 * G k y,
            ((g k).1 y).1.2 + conjugationForm (he k) (u k) (G k) y)) ∧
      Tendsto (fun k => ‖g' k - cv k‖) atTop (𝓝 0) := by
  classical
  have hτc := hend.contMDiff.continuous
  have hopen : IsOpen {x | R₁ < τ x} := isOpen_lt continuous_const hτc
  have htail : ∀ x, R₁ < τ x → c' x = ((s : ℍ[ℝ]), 0) ∧ R' x = ((s : ℍ[ℝ]), 0) ∧
      direction he' u' x = direction he' v' x := fun x hx => by
    obtain ⟨k, hk⟩ := (hexh (τ x)).exists
    have hxs := (hk x le_rfl).1
    obtain ⟨h1, h2, h3⟩ := hneck k (j k x)
      (Or.inr ⟨(j k).map_source hxs, by simpa [(j k).left_inv hxs] using hx⟩)
    rw [hdu k x hxs, hdv k x hxs] at h1
    exact ⟨(hcc k x hxs).symm.trans h2, (hRR k x hxs).symm.trans h3, h1⟩
  obtain ⟨Γn, J, hΓn, hJ⟩ :=
    exists_cut_conjugations hend hu' hv' hs htail hb hf hh hd hD hΓ hΓ1 hgc hgf hlim
  -- one depth
  have key : ∀ n : ℕ, ∀ᶠ k in atTop, ∃ (G : M → ℍ[ℝ]) (g' : Configuration (he k)),
      (ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧ (∀ y, normSq (G y) = 1) ∧
        (∀ y, imQ (direction (he k) (v k) y) =
          star (G y) * imQ (direction (he k) (u k) y) * G y) ∧
        ∀ᵐ y ∂frameVolume (e k), (g'.1 y).1 =
          (((g k).1 y).1.1 * G y, ((g k).1 y).1.2 + conjugationForm (he k) (u k) G y)) ∧
      ‖g' - cv k‖ ≤ 2 * ‖J n‖ + 1 / (n + 1) := fun n => by
    obtain ⟨hΓs, hΓu, hΓc, ⟨m, hm⟩, hJn⟩ := hΓn n
    set m' := max m R₁
    have hcpt : IsCompact {x | τ x ≤ m'} := hend.isCompact_le _
    have hone : ∀ x ∉ {x | τ x ≤ m'}, Γn n x = 1 := fun x hx =>
      hm x ((le_max_left _ _).trans_lt (not_le.1 hx))
    have hdc : ∀ i, Continuous (frameDeriv e' i (Γn n)) := fun i => continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he' i).continuous hΓs (by simp)
    obtain ⟨B₀, hB₀⟩ := (hcpt.image (continuous_finsetSum Finset.univ
      fun i _ => (hdc i).norm)).bddAbove
    set B := max B₀ 0
    have hB : ∀ x i, ‖frameDeriv e' i (Γn n) x‖ ≤ B := fun x i => by
      by_cases hx : τ x ≤ m'
      · exact ((Finset.single_le_sum (f := fun i => ‖frameDeriv e' i (Γn n) x‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (hB₀ (mem_image_of_mem _ hx))).trans
          (le_max_left _ _)
      · rw [frameDeriv_eq_zero_of_eqOn hcpt.isClosed.isOpen_compl hone hx i, norm_zero]
        exact le_max_right _ _
    filter_upwards [hexh m', hδ.eventually (ge_mem_nhds zero_lt_one),
      (hg.const_mul (1 + B)).eventually (ge_mem_nhds
        (show (1 + B) * 0 < 1 / (n + 1 : ℝ) by rw [mul_zero]; positivity))] with k hk hδk hgk
    have hKs : {x | τ x ≤ m'} ⊆ (j k).source := fun x hx => (hk x hx).1
    have hKs₁ : {x | τ x ≤ R₁} ⊆ (j k).source := fun x hx =>
      hKs (hx.trans (le_max_right m R₁))
    have houtside : ∀ y ∉ (j k).target, y ∈ tailSet (j k) τ R₁ := fun y hy => Or.inl hy
    obtain ⟨G, hG, hG1, hGc, hGout, hGin⟩ := exists_conjugation_extend (hj k) hu' (hdu k) (hdv k)
      (fun y hy => (hneck k y (houtside y hy)).1) hΓs hΓu hΓc hcpt hKs hone
    obtain ⟨g', hg'⟩ := exists_configuration_conjugationJet (hu k) hG (g k)
    obtain ⟨cw', hcw'⟩ := exists_configuration_conjugationJet (hu k) hG (cw k)
    refine ⟨G, g', ⟨hG, hG1, hGc, hg'.mono fun y hy => by rw [hy]; rfl⟩, ?_⟩
    obtain ⟨C, hCn, hC⟩ := (hj k).symm.exists_cutJets (he := he') (he' := he k) (V := C₇)
      (hcut k).contMDiff' (hcut k).tsupport_subset' (hcut k).nonneg (hcut k).abs_le
      (hcut k).abs_frameDeriv_le
    have hnorm : ∀ y, ‖G y‖ = 1 := fun y => by
      have h := hG1 y
      rw [normSq_eq_norm_mul_self] at h
      exact (mul_self_eq_one_iff.1 h).resolve_right (by linarith [norm_nonneg (G y)])
    have hBG : ∀ y i, ‖frameDeriv (e k) i G y‖ ≤ B := fun y i => by
      by_cases hy : y ∈ (j k).target
      · rw [← (j k).right_inv hy, (hGin _ ((j k).map_target hy)).2 i]
        exact hB _ i
      · rw [(hGout y hy 0).2 i, norm_zero]
        exact le_max_right _ _
    have h1 : ‖g' - cw'‖ ≤ (1 + B) * ‖g k - cw k‖ := by
      show ‖g'.1 - cw'.1‖ ≤ (1 + B) * ‖(g k).1 - (cw k).1‖
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub g'.1 cw'.1, Lp.coeFn_sub (g k).1 (cw k).1, hg', hcw']
        with y e1 e2 e3 e4
      rw [e1, e2, Pi.sub_apply, Pi.sub_apply, e3, e4]
      exact norm_conjugationJet_sub_le (hnorm y) (le_max_right _ _) (hBG y) _ _
    have h2 : cw' - cv k = C (J n) := by
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [Lp.coeFn_sub cw'.1 (cv k).1, hcw', hcw k, hcv k, hC (J n),
        coeFn_smoothJet (he k) (hc k), coeFn_smoothJet (he k) (hR k),
        (hj k).symm.ae_eq_comp (F := fun x => d.1 x) hd,
        (hj k).symm.ae_eq_comp (F := fun x => D.1 x) hD,
        (hj k).symm.ae_eq_comp (F := fun x => (J n).1 x) hJn]
        with y e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
      rw [Submodule.coe_sub, e1, Pi.sub_apply, e2, e5, e3, e4, e6, e7]
      by_cases hy : y ∈ (j k).target
      swap
      · rw [(hGout y hy _).1]
        have hz : χ' k y = 0 := (hcut k).eq_zero' hy
        have hdz : ∀ i, frameDeriv (e k) i (χ' k) y = 0 := fun i =>
          frameDeriv_eq_zero_of_notMem_tsupport _ i fun h' => hy ((hcut k).tsupport_subset' h')
        have hcl : IsClosed (j k '' {x | τ x ≤ R₁}) :=
          ((hend.isCompact_le R₁).image_of_continuousOn
            ((j k).continuousOn.mono hKs₁)).isClosed
        have heq : c k =ᶠ[𝓝 y] R k := eventually_of_mem (hcl.isOpen_compl.mem_nhds
            fun ⟨x, hx, hxy⟩ => hy (hxy ▸ (j k).map_source (hKs₁ hx))) fun z hz => by
          have hzt : z ∈ tailSet (j k) τ R₁ := by
            by_cases hz' : z ∈ (j k).target
            · exact Or.inr ⟨hz', show R₁ < τ ((j k).symm z) from
                not_le.1 fun hle => hz ⟨_, hle, (j k).right_inv hz'⟩⟩
            · exact Or.inl hz'
          exact (hneck k z hzt).2.1.trans (hneck k z hzt).2.2.symm
        rw [show (fun i => frameDeriv (e k) i (c k) y) = fun i => frameDeriv (e k) i (R k) y from
          funext fun i => frameDeriv_congr_germ i heq, heq.eq_of_nhds]
        simp [hz, hdz, ← Pi.zero_def, Prod.mk_zero_zero]
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (j k).source, j k x = y :=
        ⟨(j k).symm y, (j k).map_target hy, (j k).right_inv hy⟩
      have hjx : (j k).symm (j k x) = x := (j k).left_inv hx
      have hjet : ∀ {F : M → C₇} {F' : N → C₇}, ContMDiff I 𝓘(ℝ, C₇) ∞ F →
          (∀ z ∈ (j k).source, F (j k z) = F' z) →
          ((F (j k x), fun i => frameDeriv (e k) i F (j k x)) : C₇ × (Fin 3 → C₇)) =
            (F' x, fun i => frameDeriv e' i F' x) := fun hF hFF' => by
        refine Prod.ext (hFF' x hx) (funext fun i => ?_)
        dsimp only
        rw [← (hj k).frameDeriv_comp hx i (hF.mdifferentiableAt (by simp))]
        exact frameDeriv_congr_germ i
          (eventually_of_mem ((j k).open_source.mem_nhds hx) hFF')
      rw [hjet (hc k) (hcc k), hjet (hR k) (hRR k), e8 hy, e9 hy, e10 hy, hjx,
        (hGin x hx).1, (hcut k).apply_eq x hx]
      simp only [← (hcut k).frameDeriv_eq (hj k) hx]
      by_cases hxm : τ x ≤ m'
      · obtain ⟨-, h1, h0⟩ := hk x hxm
        have e : ∀ (F' F : N → C₇),
            ((F' x, fun i => frameDeriv e' i F' x) : C₇ × (Fin 3 → C₇)) +
              (χ k x • (F x - F' x), fun i => χ k x • (frameDeriv e' i F x - frameDeriv e' i F' x)
                + frameDeriv e' i (χ k) x • (F x - F' x)) = (F x, fun i => frameDeriv e' i F x) :=
          fun F' F => by
            refine Prod.ext ?_ (funext fun i => ?_) <;> simp [h1, h0]
        rw [e c' f, e R' h]
        simp [h1, h0]
        rfl
      · have hΓev : Γn n =ᶠ[𝓝 x] fun _ => 1 :=
          eventually_of_mem (hcpt.isClosed.isOpen_compl.mem_nhds hxm) hone
        have hxR : R₁ < τ x := (le_max_right m R₁).trans_lt (not_le.1 hxm)
        rw [conjugationJet_eq_self hΓev, conjugationJet_eq_self hΓev, (htail x hxR).1,
          (htail x hxR).2.1]
        have hdc' : ∀ i, frameDeriv e' i c' x = 0 ∧ frameDeriv e' i R' x = 0 := fun i =>
          ⟨frameDeriv_eq_zero_of_eqOn hopen (fun z hz => (htail z hz).1) hxR i,
            frameDeriv_eq_zero_of_eqOn hopen (fun z hz => (htail z hz).2.1) hxR i⟩
        refine Prod.ext ?_ (funext fun i => ?_)
        · simp only [Prod.fst_sub, Prod.fst_add, hdc', sub_zero]
          module
        · simp only [Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Pi.sub_apply, Pi.add_apply, hdc',
            sub_zero, zero_add]
          module
    rw [show g' - cv k = (g' - cw') + C (J n) by rw [← h2, sub_add_sub_cancel]]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖C (J n)‖ ≤ 2 * ‖J n‖ := (C.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hCn.trans (by linarith)) (norm_nonneg _))
    linarith [h1.trans hgk]
  -- the depths grow
  obtain ⟨φ, hφ, hev⟩ := exists_tendsto_parameter key
  have hsel : ∀ k, ∃ (G : M → ℍ[ℝ]) (g' : Configuration (he k)),
      (∃ (G : M → ℍ[ℝ]) (g' : Configuration (he k)),
        (ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧ (∀ y, normSq (G y) = 1) ∧
          (∀ y, imQ (direction (he k) (v k) y) =
            star (G y) * imQ (direction (he k) (u k) y) * G y) ∧
          ∀ᵐ y ∂frameVolume (e k), (g'.1 y).1 =
            (((g k).1 y).1.1 * G y, ((g k).1 y).1.2 + conjugationForm (he k) (u k) G y)) ∧
        ‖g' - cv k‖ ≤ 2 * ‖J (φ k)‖ + 1 / (φ k + 1)) →
      (ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧ (∀ y, normSq (G y) = 1) ∧
        (∀ y, imQ (direction (he k) (v k) y) =
          star (G y) * imQ (direction (he k) (u k) y) * G y) ∧
        ∀ᵐ y ∂frameVolume (e k), (g'.1 y).1 =
          (((g k).1 y).1.1 * G y, ((g k).1 y).1.2 + conjugationForm (he k) (u k) G y)) ∧
      ‖g' - cv k‖ ≤ 2 * ‖J (φ k)‖ + 1 / (φ k + 1) := fun k => by
    by_cases hk : ∃ (G : M → ℍ[ℝ]) (g' : Configuration (he k)),
        (ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧ (∀ y, normSq (G y) = 1) ∧
          (∀ y, imQ (direction (he k) (v k) y) =
            star (G y) * imQ (direction (he k) (u k) y) * G y) ∧
          ∀ᵐ y ∂frameVolume (e k), (g'.1 y).1 =
            (((g k).1 y).1.1 * G y, ((g k).1 y).1.2 + conjugationForm (he k) (u k) G y)) ∧
        ‖g' - cv k‖ ≤ 2 * ‖J (φ k)‖ + 1 / (φ k + 1)
    · obtain ⟨G, g', h⟩ := hk
      exact ⟨G, g', fun _ => h⟩
    · exact ⟨1, cv k, fun h => absurd h hk⟩
  choose G g' hsel using hsel
  refine ⟨G, g', hev.mono fun k hk => (hsel k hk).1,
    squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _)
      (hev.mono fun k hk => (hsel k hk).2) ?_⟩
  simpa [Function.comp_def] using
    ((hJ.const_mul 2).add tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ

end SeibergWitten.Cylinder

end
