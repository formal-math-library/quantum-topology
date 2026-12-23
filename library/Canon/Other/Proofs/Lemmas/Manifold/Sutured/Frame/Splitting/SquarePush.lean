import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.SquareChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.SquareFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.SquareShift
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# The piece pushed off the squares

In half disc coordinates about each square a flow raises `im w`. In time two it takes the piece
into itself off the squares, keeps the open piece and the open cores in it all the way, fixes a
neighbourhood of the free discs, brings the edge transversally to the edges of the cores, and what
it takes away of the edge of a core reaches the edge of the piece along semicircles.

## Main results

* `Canon.Sutured.Frame.exists_squarePush`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A function that vanishes on a curve from a point on vanishes on its velocity there. -/
private theorem fderiv_eq_zero_of_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {γ : ℝ → E} {v : E} (hγ : HasDerivAt γ v 0) (hf : DifferentiableAt ℝ f (γ 0))
    (h : ∀ᶠ s in 𝓝[≥] (0 : ℝ), f (γ s) = 0) : fderiv ℝ f (γ 0) v = 0 := by
  have h0 : f (γ 0) = 0 := h.self_of_nhdsWithin self_mem_Ici
  have h1 := (hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).hasDerivWithinAt (s := Ici 0)
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h1
    ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq h h0)

/-- Two functions with the sign sets of half disc coordinates, the second after the bottom is
raised to the semicircle, are independent. -/
private theorem surjective_fderiv_raised {H C : ℂ × ℝ → ℝ} {S : Set (ℂ × ℝ)} (hS : IsOpen S)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, 0 ≤ ρ t)
    (hρd : ∀ t, ρ t = 1 / 2 → deriv ρ t ≠ 0)
    (hH : ∀ z ∈ S, z.1.im = 0 → H z = 0)
    (hC : ∀ z ∈ S, 0 ≤ z.1.im → ‖z.1‖ = 1 → C z = 0) {p q : ℂ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hHd : DifferentiableAt ℝ H p) (hCd : DifferentiableAt ℝ C q) (hHr : fderiv ℝ H p ≠ 0)
    (hCr : fderiv ℝ C q ≠ 0) (hp0 : p.1.im = 0)
    (hpq : q = (p.1 + (2 * ρ p.2 : ℝ) • Complex.I, p.2)) (hq1 : ‖q.1‖ = 1) :
    Surjective (fderiv ℝ
      (fun z => (H z, C (z.1 + (2 * ρ z.2 : ℝ) • Complex.I, z.2))) p) := by
  set u := q.1.re with hu
  set v := q.1.im with hv
  have hv2 : v = 2 * ρ p.2 := by simp [hv, hpq, hp0]
  have hv0 : 0 ≤ v := hv2 ▸ mul_nonneg zero_le_two (hρ0 _)
  have huv : u * u + v * v = 1 := by
    rw [hu, hv, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hq1, one_pow]
  set A := fderiv ℝ H p
  set B := fderiv ℝ C q
  have hdec : ∀ (L : ℂ × ℝ →L[ℝ] ℝ) (z : ℂ × ℝ),
      L z = z.1.re * L (1, 0) + z.1.im * L (Complex.I, 0) + z.2 * L (0, 1) := fun L z => by
    have hz : z = z.1.re • ((1, 0) : ℂ × ℝ) + z.1.im • ((Complex.I, 0) : ℂ × ℝ) +
        z.2 • ((0, 1) : ℂ × ℝ) := by
      refine Prod.ext ?_ (by simp)
      simp [Complex.real_smul]
    rw [congrArg L hz, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
  have hlim : ∀ {γ : ℝ → ℂ × ℝ}, ContinuousAt γ 0 → γ 0 ∈ S →
      ∀ᶠ s in 𝓝[≥] (0 : ℝ), γ s ∈ S := fun hγ h0 =>
    (hγ.tendsto.eventually_mem (hS.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hkill : ∀ w : ℂ × ℝ, w.1.im = 0 → A w = 0 := fun w hw => by
    have hγ : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have h := fderiv_eq_zero_of_curve hγ (f := H) (by simpa using hHd) (by
      filter_upwards [hlim hγ.continuousAt (by simpa using hp)] with s hs
      exact hH _ hs (by simp [hw, hp0]))
    simpa using h
  have hA : ∀ w : ℂ × ℝ, A w = w.1.im * A (Complex.I, 0) := fun w => by
    rw [hdec A w, hkill (1, 0) (by simp), hkill (0, 1) (by simp)]
    ring
  have ha : A (Complex.I, 0) ≠ 0 := fun h =>
    hHr (ContinuousLinearMap.ext fun w => by rw [hA w, h]; simp)
  have hB3 : B (0, 1) = 0 := by
    have hγ : HasDerivAt (fun s : ℝ => ((q.1, q.2 + s) : ℂ × ℝ)) ((0, 1) : ℂ × ℝ) 0 :=
      (hasDerivAt_const (0 : ℝ) q.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add q.2)
    have h := fderiv_eq_zero_of_curve hγ (f := C) (by simpa using hCd) (by
      filter_upwards [hlim hγ.continuousAt (by simpa using hq)] with s hs
      exact hC _ hs hv0 hq1)
    simpa using h
  have hBtan : B (Complex.I * q.1, 0) = 0 := by
    set σ : ℝ := if 0 ≤ u then 1 else -1 with hσ
    have hσ' : σ = 1 ∨ σ = -1 := by by_cases h : 0 ≤ u <;> simp [hσ, h]
    have hγ : HasDerivAt
        (fun s : ℝ => ((q.1 * Complex.exp ((σ * s : ℝ) * Complex.I), q.2) : ℂ × ℝ))
        ((σ • (Complex.I * q.1), 0) : ℂ × ℝ) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => ((σ * s : ℝ) : ℂ) * Complex.I)
          ((σ : ℂ) * Complex.I) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul σ).ofReal_comp).mul_const Complex.I
      refine (((h1.cexp).const_mul q.1).congr_deriv ?_).prodMk (hasDerivAt_const (0 : ℝ) q.2)
      simp [Complex.real_smul]
      ring
    have h := fderiv_eq_zero_of_curve hγ (f := C) (by simpa using hCd) (by
      have hup : ∀ᶠ s in 𝓝[≥] (0 : ℝ),
          0 ≤ (q.1 * Complex.exp ((σ * s : ℝ) * Complex.I)).im := by
        rcases hv0.eq_or_lt with hv' | hv'
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)]
            with s hs0 hs1
          have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (le_of_lt hs1)
          rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← hu, ← hv,
            ← hv', zero_mul, add_zero]
          by_cases hu0 : 0 ≤ u
          · simp only [hσ, if_pos hu0, one_mul]
            exact mul_nonneg hu0 hsin
          · simp only [hσ, if_neg hu0, neg_one_mul, Real.sin_neg, mul_neg]
            nlinarith
        · have ht : Tendsto (fun s : ℝ => (q.1 * Complex.exp ((σ * s : ℝ) * Complex.I)).im)
              (𝓝 0) (𝓝 v) :=
            (by fun_prop : Continuous fun s : ℝ =>
              (q.1 * Complex.exp ((σ * s : ℝ) * Complex.I)).im).tendsto' _ _ (by simp [hv])
          exact (ht.eventually_const_lt hv').filter_mono nhdsWithin_le_nhds |>.mono fun s hs =>
            hs.le
      filter_upwards [hlim hγ.continuousAt (by simpa using hq), hup] with s hs hs'
      exact hC _ hs hs' (by rw [norm_mul, hq1, Complex.norm_exp_ofReal_mul_I, one_mul]))
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
    have h' : B (σ • ((Complex.I * q.1, 0) : ℂ × ℝ)) = 0 := by simpa using h
    rw [map_smul, smul_eq_mul] at h'
    exact (mul_eq_zero.1 h').resolve_left (by rcases hσ' with e | e <;> simp [e])
  set b := u * B (1, 0) + v * B (Complex.I, 0)
  have hrel : -v * B (1, 0) + u * B (Complex.I, 0) = 0 := by
    have h := (hdec B (Complex.I * q.1, 0)).symm.trans hBtan
    simpa [← hu, ← hv] using h
  have h1 : B (1, 0) = b * u := by linear_combination (-B (1, 0)) * huv + (-v) * hrel
  have h2 : B (Complex.I, 0) = b * v := by linear_combination (-B (Complex.I, 0)) * huv + u * hrel
  have hb : b ≠ 0 := fun h => hCr (ContinuousLinearMap.ext fun w => by
    rw [hdec B w, h1, h2, hB3, h]; simp)
  set ρ' := deriv ρ p.2
  let J : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ + ((2 * ρ') • ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight
      Complex.I).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)
  have hJ : HasFDerivAt (fun z : ℂ × ℝ => (z.1 + (2 * ρ z.2 : ℝ) • Complex.I, z.2)) J p := by
    have hρ' : HasDerivAt ρ ρ' p.2 := (hρ.differentiable (by simp) _).hasDerivAt
    have h1 := (hρ'.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).const_mul 2
    refine ((hasFDerivAt_fst.add (h1.smul_const Complex.I)).prodMk
      hasFDerivAt_snd).congr_fderiv ?_
    ext z <;> simp [J, mul_assoc]
  have hQ : HasFDerivAt (fun z => (H z, C (z.1 + (2 * ρ z.2 : ℝ) • Complex.I, z.2)))
      (A.prod (B.comp J)) p :=
    hHd.hasFDerivAt.prodMk ((hpq ▸ hCd.hasFDerivAt :
      HasFDerivAt C B (p.1 + (2 * ρ p.2 : ℝ) • Complex.I, p.2)).comp p hJ)
  rw [hQ.fderiv]
  rintro ⟨α, β⟩
  set dv := α / A (Complex.I, 0) with hdv
  obtain ⟨du, dt, hsol⟩ : ∃ du dt : ℝ, u * du + v * (dv + 2 * ρ' * dt) = β / b := by
    by_cases hu0 : u = 0
    · have hv1 : v = 1 := by nlinarith
      have hne : ρ' ≠ 0 := hρd p.2 (by linarith)
      exact ⟨0, (β / b - dv) / (2 * ρ'), by rw [hu0, hv1]; field_simp; ring⟩
    · exact ⟨(β / b - v * dv) / u, 0, by field_simp; ring⟩
  refine ⟨((du : ℂ) + dv * Complex.I, dt), Prod.ext ?_ ?_⟩
  · show A ((du : ℂ) + dv * Complex.I, dt) = α
    rw [hA]
    simp [hdv, div_mul_cancel₀ _ ha]
  · show B (J ((du : ℂ) + dv * Complex.I, dt)) = β
    rw [hdec B, h1, h2, hB3]
    have hJre : (J ((du : ℂ) + dv * Complex.I, dt)).1.re = du ∧
        (J ((du : ℂ) + dv * Complex.I, dt)).1.im = dv + 2 * ρ' * dt := by
      constructor <;> simp [J]
    rw [hJre.1, hJre.2]
    field_simp at hsol
    linear_combination hsol

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {O : Set N} {P : Piece N}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A function that is regular at a point is regular there in a chart. -/
private theorem fderiv_comp_chart_ne_zero {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target) {p : ℂ × ℝ} (hp : p ∈ e.source)
    (hr : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (e p) ≠ 0) : fderiv ℝ (fun z => f (e z)) p ≠ 0 := fun h => by
  have ht := e.open_target.mem_nhds (e.map_source hp)
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (fun z => f (e z)) (e.symm (e p)) := by
    rw [e.left_inv hp]
    exact (hf.contMDiffAt.comp p (he.contMDiffAt (e.open_source.mem_nhds hp))).mdifferentiableAt
      (by simp)
  have h1 := hd.hasMFDerivAt.comp (e p)
    ((he'.contMDiffAt ht).mdifferentiableAt (by simp)).hasMFDerivAt
  refine hr ?_
  rw [(h1.congr_of_eventuallyEq (f₁ := f) (eventually_of_mem ht fun z hz =>
    congrArg f (e.right_inv hz).symm)).mfderiv, e.left_inv hp, mfderiv_eq_fderiv, h]
  exact ContinuousLinearMap.zero_comp _

/-- The height `√(1 - u²)` bounds the outside of the disc from below over the real axis, and
it is met exactly on the circle and, off the disc, on the axis. -/
private theorem one_le_norm_iff {w : ℂ} (hv : 0 ≤ w.im) :
    (1 ≤ ‖w‖ ↔ Real.sqrt (1 - w.re ^ 2) ≤ w.im) ∧
      (1 ≤ ‖w‖ → (w.im = 0 ∨ ‖w‖ = 1 ↔ w.im = Real.sqrt (1 - w.re ^ 2))) := by
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hiff : 1 ≤ ‖w‖ ↔ Real.sqrt (1 - w.re ^ 2) ≤ w.im := by
    rw [Real.sqrt_le_iff, and_iff_right hv, ← one_le_sq_iff₀ (norm_nonneg w), hsq,
      sub_le_iff_le_add']
  refine ⟨hiff, fun h => ⟨?_, fun he => ?_⟩⟩
  · rintro (h0 | h1)
    · exact le_antisymm (h0.le.trans (Real.sqrt_nonneg _)) (hiff.1 h)
    · rw [show 1 - w.re ^ 2 = w.im ^ 2 by rw [h1] at hsq; linarith, Real.sqrt_sq hv]
  · rcases le_or_gt (1 - w.re ^ 2) 0 with h1 | h1
    · exact .inl (he.trans (Real.sqrt_eq_zero'.2 h1))
    · refine .inr ((sq_eq_sq₀ (norm_nonneg w) zero_le_one).1 ?_)
      rw [hsq, he, Real.sq_sqrt h1.le]
      ring

/-- The piece pushed off the squares along half disc coordinates: the push and its homotopy keep
the open piece and the open cores in it, free discs stay, the moved edge meets the edges of the
cores transversally, and what is taken away from the edge of a core reaches the edge of the
piece. -/
theorem Frame.exists_squarePush (F : Frame O P)
    (hE : ∀ D ∈ F.squares, (D ∩ P.edge).Nonempty) :
    ∃ (Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (H : ℝ × N → N),
      ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ P.side) ∧
      MapsTo H (Icc (0 : ℝ) 1 ×ˢ P.side) P.side ∧
      (∀ x ∈ P.side, H (0, x) = x ∧ H (1, x) = Ψ x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < P.height x → 0 < P.height (H (t, x))) ∧
      (∀ i x, 0 ≤ P.height x → 0 < F.core i x → 0 < F.core i (Ψ x)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < P.height x → 0 < F.core i (Ψ x) →
        0 < F.core i (Ψ (H (t, x)))) ∧
      (∀ D ∈ F.squares, ∀ x ∈ P.side, Ψ x ∉ D) ∧
      (∀ D ∈ F.freeDiscs, ∀ x ∈ D, ∀ᶠ y in 𝓝 x, Ψ y = y) ∧
      (∀ i x, P.height x = 0 → F.core i (Ψ x) = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i (Ψ y))) x)) ∧
      (∀ i y, F.core i y = 0 → 0 ≤ P.height y → P.height (Ψ.symm y) < 0 →
        ∃ C : Set N, IsPreconnected C ∧ y ∈ C ∧
          C ⊆ {z | F.core i z = 0 ∧ P.height (Ψ.symm z) < 0} ∧ ∃ z ∈ C, P.height z = 0) ∧
      ∀ i, ∃ (Q : {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} ≃ₜ
          {x | 0 ≤ P.height x ∧ 0 ≤ F.core i (Ψ x)}) (R : ℝ × N → N),
        ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}) ∧
        MapsTo R (Icc (0 : ℝ) 1 ×ˢ {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}) P.side ∧
        (∀ x : {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}, R (0, x) = x ∧ R (1, x) = Q x) ∧
        ∀ x : {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x},
          min (P.height x) (F.core i x) = 0 ↔
            min (P.height (Q x : N)) (F.core i (Ψ (Q x))) = 0 := by
  classical
  have hdisjoint : ∀ D ∈ F.discs, ∀ D' ∈ F.discs, D ≠ D' → Disjoint D D' :=
    fun D hD D' hD' hne => disjoint_left.2 fun x hx hx' =>
      hne ((F.eq_of_mem_discs hD hx).symm.trans (F.eq_of_mem_discs hD' hx'))
  have hfinsq : F.squares.Finite := F.finite_discs.subset fun D hD => hD.1
  have : Finite F.squares := hfinsq
  obtain ⟨W, hW, hWd⟩ := exists_pairwise_disjoint_open (K := fun D : F.squares => (D : Set N))
    (fun D => F.isCompact_of_mem_discs D.2.1)
    fun D D' hne => hdisjoint _ D.2.1 _ D'.2.1 fun h => hne (Subtype.ext h)
  set free : Set N := ⋃ D ∈ F.freeDiscs, D
  have hfree : IsClosed free := (F.finite_discs.subset fun D hD => hD.1).isClosed_biUnion
    fun D hD => (F.isCompact_of_mem_discs hD.1).isClosed
  choose iD hiD using fun D : F.squares => D.2.2
  choose e he he' hbox htgt hh hc hneg hDe using fun D : F.squares =>
    F.exists_squareChart D.2.1 (hiD D) (hE _ D.2) (U := W D \ free) ((hW D).1.sdiff hfree)
      fun x hx => ⟨(hW D).2 hx, fun hf => by
        obtain ⟨D', hD', hxD'⟩ := mem_iUnion₂.1 hf
        exact hD'.2 (((F.eq_of_mem_discs hD'.1 hxD').symm.trans
          (F.eq_of_mem_discs D.2.1 hx)) ▸ D.2)⟩
  choose ρ g K hρs hρ0 hρI hρout hρd hK hKe hgs hg0 hgadd hgfix hgkeep hgmono hgback hgnear using
    fun D : F.squares => exists_squareFlow (e D).open_source (hbox D)
  have huniq : ∀ {D D' : F.squares} {x : N}, x ∈ (e D).target → x ∈ (e D').target → D = D' :=
    fun {D D' x} h h' => by_contra fun hne =>
      disjoint_left.1 (hWd hne) (htgt D h).1 (htgt D' h').1
  set Φ : ℝ → N → N := fun s x =>
    if h : ∃ D : F.squares, x ∈ (e D).target then e h.choose (g h.choose s ((e h.choose).symm x))
    else x with hΦdef
  have hsrc : ∀ D s p, p ∈ (e D).source → g D s p ∈ (e D).source := fun D s p hp => by
    by_cases h : g D s p ∈ K D
    · exact hKe D h
    · have h1 := hgfix D (-s) _ h
      rw [← hgadd, neg_add_cancel, hg0] at h1
      rwa [← h1]
  have hΦin : ∀ D s, ∀ p ∈ (e D).source, Φ s (e D p) = e D (g D s p) := fun D s p hp => by
    have hex : ∃ D' : F.squares, e D p ∈ (e D').target := ⟨D, (e D).map_source hp⟩
    simp only [hΦdef, dif_pos hex]
    rw [huniq hex.choose_spec ((e D).map_source hp), (e D).left_inv hp]
  have hΦout : ∀ s x, (∀ D, x ∉ e D '' K D) → Φ s x = x := fun s x hx => by
    by_cases hex : ∃ D : F.squares, x ∈ (e D).target
    · obtain ⟨D, hD⟩ := hex
      conv_lhs => rw [← (e D).right_inv hD]
      rw [hΦin D s _ ((e D).map_target hD), hgfix D s _ fun h => hx D ⟨_, h, (e D).right_inv hD⟩,
        (e D).right_inv hD]
    · exact dif_neg hex
  have hKim : ∀ D, IsClosed (e D '' K D) := fun D =>
    ((hK D).image_of_continuousOn ((e D).continuousOn.mono (hKe D))).isClosed
  have houtnhds : ∀ x, (∀ D, x ∉ e D '' K D) → ∀ᶠ y in 𝓝 x, ∀ D, y ∉ e D '' K D := fun x hx =>
    eventually_all.2 fun D => (hKim D).isOpen_compl.mem_nhds (hx D)
  have hcases : ∀ x, (∃ D, ∃ p ∈ (e D).source, e D p = x) ∨ ∀ D, x ∉ e D '' K D := fun x => by
    by_cases h : ∀ D, x ∉ e D '' K D
    · exact .inr h
    · push Not at h
      obtain ⟨D, p, hp, rfl⟩ := h
      exact .inl ⟨D, p, hKe D hp, rfl⟩
  have hΦsmooth : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × N => Φ q.1 q.2 := by
    rintro ⟨s, x⟩
    rcases hcases x with ⟨D, p, hp, rfl⟩ | hx
    · have hopen : ∀ᶠ q : ℝ × N in 𝓝 (s, e D p), q.2 ∈ (e D).target :=
        (continuous_snd.tendsto _).eventually_mem
          ((e D).open_target.mem_nhds ((e D).map_source hp))
      have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (ℂ × ℝ)) ∞
          (fun q : ℝ × N => (q.1, (e D).symm q.2)) (s, e D p) :=
        contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (g := (e D).symm) (s, e D p)
          ((he' D).contMDiffAt ((e D).open_target.mem_nhds ((e D).map_source hp))) contMDiffAt_snd)
      have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℝ) ∞
          (fun q : ℝ × N => g D q.1 ((e D).symm q.2)) (s, e D p) :=
        (hgs D).contMDiff.contMDiffAt.comp _ h1
      refine (ContMDiffAt.comp (g := e D) (s, e D p) ((he D).contMDiffAt
        ((e D).open_source.mem_nhds (hsrc D s _ ((e D).map_target ((e D).map_source hp))))) h2
        ).congr_of_eventuallyEq ?_
      filter_upwards [hopen] with q hq
      conv_lhs => rw [← (e D).right_inv hq]
      exact hΦin D _ _ ((e D).map_target hq)
    · exact contMDiffAt_snd.congr_of_eventuallyEq
        (((continuous_snd.tendsto (s, x)).eventually (houtnhds x hx)).mono
          fun q hq => hΦout q.1 q.2 hq)
  have hΦadd : ∀ s r x, Φ (s + r) x = Φ s (Φ r x) := fun s r x => by
    rcases hcases x with ⟨D, p, hp, rfl⟩ | hx
    · rw [hΦin D r p hp, hΦin D s _ (hsrc D r p hp), hΦin D _ p hp, hgadd]
    · rw [hΦout r x hx, hΦout s x hx, hΦout _ x hx]
  have hΦ0 : ∀ x, Φ 0 x = x := fun x => by
    rcases hcases x with ⟨D, p, hp, rfl⟩ | hx
    · rw [hΦin D 0 p hp, hg0]
    · exact hΦout 0 x hx
  let Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := Φ 2
      invFun := Φ (-2)
      left_inv := fun x => by rw [← hΦadd, neg_add_cancel, hΦ0]
      right_inv := fun x => by rw [← hΦadd, add_neg_cancel, hΦ0]
      contMDiff_toFun := hΦsmooth.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΦsmooth.comp (contMDiff_const.prodMk contMDiff_id) }
  have hΨ : ∀ x, Ψ x = Φ 2 x := fun x => rfl
  have hΨs : ∀ x, Ψ.symm x = Φ (-2) x := fun x => rfl
  -- the signs
  have hge : ∀ D, ∀ p ∈ (e D).source, 0 ≤ P.height (e D p) ↔ 0 ≤ p.1.im := fun D p hp => by
    simp only [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), (hh D p hp).1, (hh D p hp).2]
  have hminz : ∀ a b : ℝ, min a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ (a = 0 ∨ b = 0) := fun a b => by
    refine ⟨fun h => ⟨h ▸ min_le_left _ _, h ▸ min_le_right _ _,
      (min_choice a b).imp (·.symm.trans h) (·.symm.trans h)⟩, ?_⟩
    rintro ⟨ha, hb, rfl | rfl⟩ <;> simp [*]
  have hρ0' : ∀ D t, 0 ≤ ρ D t := fun D t => (hρI D t).1
  have hcge : ∀ D, ∀ p ∈ (e D).source, 0 ≤ p.1.im →
      (0 ≤ F.core (iD D) (e D p) ↔ 1 ≤ ‖p.1‖) := fun D p hp hv => by
    simp only [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), eq_comm (a := (1 : ℝ)),
      (hc D p hp hv).1, (hc D p hp hv).2]
  have hup : ∀ D s p, 0 ≤ s → p.1.im ≤ (g D s p).1.im := fun D s p hs => by
    simpa [hg0 D] using hgmono D p hs
  have hside : ∀ s, 0 ≤ s → ∀ x,
      (0 ≤ P.height x → 0 ≤ P.height (Φ s x)) ∧ (0 < P.height x → 0 < P.height (Φ s x)) := by
    intro s hs x
    rcases hcases x with ⟨D, p, hp, rfl⟩ | hx
    · rw [hΦin D s p hp, hge D p hp, hge D _ (hsrc D s p hp), (hh D p hp).1,
        (hh D _ (hsrc D s p hp)).1]
      exact ⟨fun h => h.trans (hup D s p hs), fun h => h.trans_le (hup D s p hs)⟩
    · rw [hΦout s x hx]
      exact ⟨id, id⟩
  have hcore : ∀ s, 0 ≤ s → ∀ i x, 0 ≤ P.height x → 0 < F.core i x → 0 < F.core i (Φ s x) := by
    intro s hs i x hx0 hxi
    rcases hcases x with ⟨D, p, hp, rfl⟩ | hx
    · have hi : i = iD D := by_contra fun h => hxi.not_gt (hneg D i h p hp)
      subst hi
      rw [hge D p hp] at hx0
      rw [(hc D p hp hx0).1] at hxi
      rw [hΦin D s p hp, (hc D _ (hsrc D s p hp) (hx0.trans (hup D s p hs))).1]
      refine hxi.trans_le ?_
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      rw [Complex.normSq_apply, Complex.normSq_apply, (hgkeep D s p).1]
      nlinarith [hup D s p hs]
    · rwa [hΦout s x hx]
  -- the part of a core in the piece stretched onto what is pushed into it
  have hshift : ∀ i, ∃ (Q : {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} ≃ₜ
      {x | 0 ≤ P.height x ∧ 0 ≤ F.core i (Ψ x)}) (R : ℝ × N → N),
      ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}) ∧
      MapsTo R (Icc (0 : ℝ) 1 ×ˢ {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}) P.side ∧
      (∀ x : {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}, R (0, x) = x ∧ R (1, x) = Q x) ∧
      ∀ x : {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}, min (P.height x) (F.core i x) = 0 ↔
        min (P.height (Q x : N)) (F.core i (Ψ (Q x))) = 0 := fun i => by
    have hraised : ∀ D, ∀ p : ℂ × ℝ, 0 ≤ p.1.im →
        (Real.sqrt (1 - p.1.re ^ 2) ≤ (g D 2 p).1.im ↔
          max 0 (Real.sqrt (1 - p.1.re ^ 2) - 2 * ρ D p.2) ≤ p.1.im) ∧
        (max 0 (Real.sqrt (1 - p.1.re ^ 2) - 2 * ρ D p.2) ≤ p.1.im →
          (p.1.im = 0 ∨ ‖(g D 2 p).1‖ = 1 ↔
            p.1.im = max 0 (Real.sqrt (1 - p.1.re ^ 2) - 2 * ρ D p.2))) := by
      intro D p hp
      set α := Real.sqrt (1 - p.1.re ^ 2)
      have hα : 0 ≤ α := Real.sqrt_nonneg _
      have hα1 : α ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg p.1.re])
      have hge' := hup D 2 p zero_le_two
      have hw := one_le_norm_iff (w := (g D 2 p).1) (hp.trans hge')
      rw [(hgkeep D 2 p).1] at hw
      rcases le_or_gt (1 - p.1.re ^ 2) 0 with h1 | h1
      · have hα0 : α = 0 := Real.sqrt_eq_zero'.2 h1
        simp only [hα0, zero_sub] at hw ⊢
        rw [max_eq_left (by linarith [hρ0' D p.2])]
        refine ⟨iff_of_true (hp.trans hge') hp, fun _ => ⟨?_, Or.inl⟩⟩
        rintro (h | h)
        · exact h
        · exact le_antisymm (hge'.trans (((hw.2 h.ge).1 (.inr h)).le.trans hα0.le)) hp
      have hre : |p.1.re| ≤ 1 := abs_le_of_sq_le_sq' (by nlinarith) zero_le_one |> abs_le.2
      set f : ℝ → ℝ := fun v => (g D 2 (⟨p.1.re, v⟩, p.2)).1.im
      have hfp : f p.1.im = (g D 2 p).1.im := rfl
      have hfc : Continuous f := by
        have hl : Continuous fun v : ℝ => ((⟨p.1.re, v⟩, p.2) : ℂ × ℝ) := by
          simpa [Complex.mk_eq_add_mul_I] using
            (show Continuous fun v : ℝ => (((p.1.re : ℂ) + v * Complex.I, p.2) : ℂ × ℝ) by fun_prop)
        exact Complex.continuous_im.comp (continuous_fst.comp
          ((hgs D).continuous.comp (continuous_const.prodMk hl)))
      have hfi : Injective f := fun v w h => by
        have h' : g D 2 (⟨p.1.re, v⟩, p.2) = g D 2 (⟨p.1.re, w⟩, p.2) :=
          Prod.ext (Complex.ext ((hgkeep D 2 (⟨p.1.re, v⟩, p.2)).1.trans
            (hgkeep D 2 (⟨p.1.re, w⟩, p.2)).1.symm) h)
            ((hgkeep D 2 (⟨p.1.re, v⟩, p.2)).2.trans (hgkeep D 2 (⟨p.1.re, w⟩, p.2)).2.symm)
        have := congrArg (g D (-2)) h'
        rw [← hgadd, ← hgadd, neg_add_cancel, hg0, hg0] at this
        exact congrArg (fun q : ℂ × ℝ => q.1.im) this
      obtain ⟨M, hM⟩ := (hK D).isBounded.exists_norm_le
      have hfix : ∀ v : ℝ, M < |v| → f v = v := fun v hv => by
        simp only [f]
        rw [hgfix D 2 _ fun h => ?_]
        exact hv.not_ge ((Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans (hM _ h)))
      have hmono : StrictMono f := (hfc.strictMono_of_inj hfi).resolve_right fun h => by
        have := h (show |M| + 1 < |M| + 2 by linarith)
        rw [hfix _ (lt_of_lt_of_le (by linarith [le_abs_self M]) (le_abs_self _)),
          hfix _ (lt_of_lt_of_le (by linarith [le_abs_self M]) (le_abs_self _))] at this
        linarith
      have hback := hgback D (⟨p.1.re, α⟩, p.2) hre ⟨hα, by linarith⟩
      rcases le_or_gt (2 * ρ D p.2) α with h | h
      · have hb := congrArg (g D 2) (hback.1 h)
        rw [← hgadd, add_neg_cancel, hg0] at hb
        have hfb : f (α - 2 * ρ D p.2) = α := by
          have e : ((⟨p.1.re, α⟩ : ℂ) - (2 * ρ D p.2 : ℝ) • Complex.I) =
              ⟨p.1.re, α - 2 * ρ D p.2⟩ := Complex.ext (by simp) (by simp)
          rw [e] at hb
          exact (congrArg (fun q : ℂ × ℝ => q.1.im) hb).symm
        rw [max_eq_right (sub_nonneg.2 h)]
        have hiff : α ≤ (g D 2 p).1.im ↔ α - 2 * ρ D p.2 ≤ p.1.im := by
          rw [← hmono.le_iff_le (a := α - 2 * ρ D p.2), hfb, hfp]
        refine ⟨hiff, fun hle => ⟨?_, fun he => ?_⟩⟩
        · rintro (h0 | h1')
          · exact le_antisymm (h0.le.trans (sub_nonneg.2 h)) hle
          · exact hfi (by rw [hfb, hfp]; exact (hw.2 h1'.ge).1 (.inr h1'))
        · by_cases h0 : p.1.im = 0
          · exact .inl h0
          · have hfα : (g D 2 p).1.im = α := by rw [← hfp, he, hfb]
            refine .inr (((hw.2 (hw.1.2 hfα.ge)).2 hfα).resolve_left fun h' => h0 ?_)
            exact le_antisymm (hge'.trans h'.le) hp
      · have hneg' := hback.2 h
        obtain ⟨w, hw0, hfw⟩ : ∃ w < 0, f w = α := by
          refine ⟨(g D (-2) (⟨p.1.re, α⟩, p.2)).1.im, hneg', ?_⟩
          have e : ((⟨p.1.re, (g D (-2) (⟨p.1.re, α⟩, p.2)).1.im⟩, p.2) : ℂ × ℝ) =
              g D (-2) (⟨p.1.re, α⟩, p.2) :=
            Prod.ext (Complex.ext (hgkeep D (-2) (⟨p.1.re, α⟩, p.2)).1.symm rfl)
              (hgkeep D (-2) (⟨p.1.re, α⟩, p.2)).2.symm
          simp only [f]
          rw [e, ← hgadd, add_neg_cancel, hg0]
        rw [max_eq_left (by linarith)]
        have hlt : α < (g D 2 p).1.im := hfw ▸ hmono (hw0.trans_le hp)
        refine ⟨iff_of_true hlt.le hp, fun _ => ⟨?_, Or.inl⟩⟩
        rintro (h0 | h1')
        · exact h0
        · exact absurd ((hw.2 h1'.ge).1 (.inr h1')) hlt.ne'
    let ι := {D : F.squares // iD D = i}
    refine exists_homeomorph_lineShift (ι := ι) (e := fun D => e D.1)
      (a := fun _ z => Real.sqrt (1 - z.1 ^ 2))
      (b := fun D z => max 0 (Real.sqrt (1 - z.1 ^ 2) - 2 * ρ D.1 z.2))
      (E := {x | min (P.height x) (F.core i x) = 0})
      (E' := {x | min (P.height x) (F.core i (Ψ x)) = 0}) (S := P.side)
      (fun h h' => Subtype.ext (huniq h h')) (fun D => hbox D.1) (fun _ => by fun_prop)
      (fun D => ?_)
      (fun _ z => ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by nlinarith [sq_nonneg z.1])⟩)
      (fun D z => ⟨le_max_left _ _, max_le zero_le_one (le_trans (sub_le_self _
        (mul_nonneg zero_le_two (hρ0' _ _)))
          (Real.sqrt_le_one.2 (by nlinarith [sq_nonneg z.1])))⟩)
      (fun D z hz => ?_) (fun D p hp => ?_) (fun D p hp => ?_) (fun D p hp => ?_)
      (fun D p hp => ?_) (fun x hx => ?_) (fun x hx => hx.1)
      fun D p hp h => (hge D.1 p hp).2 h
    · exact continuous_const.max ((by fun_prop : Continuous fun z : ℝ × ℝ =>
        Real.sqrt (1 - z.1 ^ 2)).sub (continuous_const.mul ((hρs D.1).continuous.comp
          continuous_snd)))
    · rcases hz with h | h
      · rw [Real.sqrt_eq_zero'.2 (sub_nonpos.2 ((one_le_sq_iff_one_le_abs _).2 h)),
          max_eq_left (sub_nonpos.2 (mul_nonneg zero_le_two (hρ0' _ _)))]
      · rw [hρout D.1 z.2 h, mul_zero, sub_zero, max_eq_right (Real.sqrt_nonneg _)]
    all_goals try obtain ⟨D, rfl⟩ := D
    · show (0 ≤ P.height (e D p) ∧ 0 ≤ F.core (iD D) (e D p)) ↔ _
      rw [hge D p hp]
      refine ⟨fun h => (one_le_norm_iff h.1).1.1 ((hcge D p hp h.1).1 h.2), fun h => ?_⟩
      have hv := (Real.sqrt_nonneg _).trans h
      exact ⟨hv, (hcge D p hp hv).2 ((one_le_norm_iff hv).1.2 h)⟩
    · show (0 ≤ P.height (e D p) ∧ 0 ≤ F.core (iD D) (Ψ (e D p))) ↔ _
      rw [hge D p hp, hΨ, hΦin D 2 p hp]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hv := h.1.trans (hup D 2 p zero_le_two)
        have h1 := (one_le_norm_iff hv).1.1 ((hcge D _ (hsrc D 2 p hp) hv).1 h.2)
        rw [(hgkeep D 2 p).1] at h1
        exact (hraised D p h.1).1.1 h1
      · have hv := (le_max_left _ _).trans h
        have hv' := hv.trans (hup D 2 p zero_le_two)
        refine ⟨hv, (hcge D _ (hsrc D 2 p hp) hv').2 ((one_le_norm_iff hv').1.2 ?_)⟩
        rw [(hgkeep D 2 p).1]
        exact (hraised D p hv).1.2 h
    · show min (P.height (e D p)) (F.core (iD D) (e D p)) = 0 ↔ _
      rw [hminz]
      refine ⟨fun ⟨h, h', h0⟩ => ?_, fun h => ?_⟩
      · have hv := (hge D p hp).1 h
        have h1 := (hcge D p hp hv).1 h'
        exact ((one_le_norm_iff hv).2 h1).1 (h0.imp (hh D p hp).2.1 (hc D p hp hv).2.1)
      · have hv : 0 ≤ p.1.im := h ▸ Real.sqrt_nonneg _
        have h1 := (one_le_norm_iff hv).1.2 h.ge
        exact ⟨(hge D p hp).2 hv, (hcge D p hp hv).2 h1,
          (((one_le_norm_iff hv).2 h1).2 h).imp (hh D p hp).2.2 (hc D p hp hv).2.2⟩
    · show min (P.height (e D p)) (F.core (iD D) (Ψ (e D p))) = 0 ↔ _
      rw [hminz, hΨ, hΦin D 2 p hp]
      refine ⟨fun ⟨h, h', h0⟩ => ?_, fun h => ?_⟩
      · have hv := (hge D p hp).1 h
        have hv' := hv.trans (hup D 2 p zero_le_two)
        have h1 := (one_le_norm_iff hv').1.1 ((hcge D _ (hsrc D 2 p hp) hv').1 h')
        rw [(hgkeep D 2 p).1] at h1
        exact ((hraised D p hv).2 ((hraised D p hv).1.1 h1)).1
          (h0.imp (hh D p hp).2.1 (hc D _ (hsrc D 2 p hp) hv').2.1)
      · have hv : 0 ≤ p.1.im := h ▸ le_max_left _ _
        have hv' := hv.trans (hup D 2 p zero_le_two)
        have h1 := (hraised D p hv).1.2 h.ge
        rw [← (hgkeep D 2 p).1] at h1
        exact ⟨(hge D p hp).2 hv, (hcge D _ (hsrc D 2 p hp) hv').2 ((one_le_norm_iff hv').1.2 h1),
          (((hraised D p hv).2 h.ge).2 h).imp (hh D p hp).2.2 (hc D _ (hsrc D 2 p hp) hv').2.2⟩
    · rcases hcases x with ⟨D, p, hp, rfl⟩ | hx'
      · have hne : i ≠ iD D := fun h => hx ⟨D, h.symm⟩ ((e D).map_source hp)
        have h1 := (hneg D i hne p hp).not_ge
        have h2 : ¬ 0 ≤ F.core i (Ψ (e D p)) := by
          rw [hΨ, hΦin D 2 p hp]
          exact (hneg D i hne _ (hsrc D 2 p hp)).not_ge
        exact ⟨iff_of_false (fun h => h1 h.2) (fun h => h2 h.2),
          iff_of_false (fun h => h1 ((hminz _ _).1 h).2.1) fun h => h2 ((hminz _ _).1 h).2.1⟩
      · simp [hΨ, hΦout 2 x hx']
  refine ⟨Ψ, fun q => Φ (2 * q.1) q.2, ?_, ?_, fun x _ => ⟨by simp [hΦ0], by simp [hΨ]⟩,
    fun t ht x hx => (hside _ (by linarith [ht.1]) x).2 hx,
    fun i x hx hxi => hcore 2 zero_le_two i x hx hxi, fun i t ht x hx hxi => ?_,
    fun D hD x hx hxD => ?_, fun D hD x hx => ?_, fun i x hx0 hxi => ?_,
    fun i y hyi hy0 hyneg => ?_, hshift⟩
  · exact (hΦsmooth.continuous.comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)).continuousOn
  · exact fun q hq => (hside _ (by linarith [hq.1.1]) q.2).1 hq.2
  · have hcomm : Φ 2 (Φ (2 * t) x) = Φ (2 * t) (Φ 2 x) := by rw [← hΦadd, ← hΦadd, add_comm]
    show 0 < F.core i (Φ 2 (Φ (2 * t) x))
    rw [hcomm]
    exact hcore _ (by linarith [ht.1]) i _ ((hside 2 zero_le_two x).2 hx).le hxi
  · obtain ⟨q, ⟨hqt, hqv, hqn⟩, hqx⟩ := (hDe ⟨D, hD⟩).subset hxD
    have hre : |q.1.re| ≤ 1 := (Complex.abs_re_le_norm _).trans hqn
    have him : q.1.im ≤ 1 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hqn)
    have hqs : q ∈ (e ⟨D, hD⟩).source :=
      hbox _ ⟨hre, ⟨hqv, by linarith⟩, by simp [hqt]⟩
    have hback := (hgback ⟨D, hD⟩ q hre ⟨hqv, by linarith⟩).2 (by rw [hqt, hρ0]; linarith)
    have hx' : x = e ⟨D, hD⟩ (g ⟨D, hD⟩ (-2) q) := by
      rw [← hΦin _ _ _ hqs, hqx, hΨ, ← hΦadd, neg_add_cancel, hΦ0]
    refine hback.not_ge ((hge _ _ (hsrc _ _ _ hqs)).1 ?_)
    rw [← hx']
    exact hx
  · have hx' : ∀ D', x ∉ e D' '' K D' := fun D' ⟨p, hp, hpx⟩ =>
      (htgt D' ((e D').map_source (hKe D' hp))).2 (hpx ▸ mem_biUnion hD hx)
    exact (houtnhds x hx').mono fun y hy => hΦout 2 y hy
  · rcases hcases x with ⟨D, p, hp, rfl⟩ | hx
    swap
    · have hev : (fun y => (P.height y, F.core i (Ψ y))) =ᶠ[𝓝 x]
          fun y => (P.height y, F.core i y) :=
        (houtnhds x hx).mono fun y hy => by simp only [hΨ, hΦout 2 y hy]
      rw [hΨ, hΦout 2 x hx] at hxi
      rw [hev.mfderiv_eq]
      exact F.core_transverse i x hx0 hxi
    have hq := hsrc D 2 p hp
    rw [hΨ, hΦin D 2 p hp] at hxi
    have hp0 : p.1.im = 0 := (hh D p hp).2.1 hx0
    have hqv : 0 ≤ (g D 2 p).1.im := hp0 ▸ hup D 2 p zero_le_two
    have hi : i = iD D := by_contra fun h => (hneg D i h _ hq).ne hxi
    subst hi
    have hq1 : ‖(g D 2 p).1‖ = 1 := (hc D _ hq hqv).2.1 hxi
    have hre : |(g D 2 p).1.re| ≤ 1 := hq1 ▸ Complex.abs_re_le_norm _
    have him : (g D 2 p).1.im ≤ 1 :=
      (le_abs_self _).trans (hq1 ▸ Complex.abs_im_le_norm _)
    have hpq : g D (-2) (g D 2 p) = p := by rw [← hgadd, neg_add_cancel, hg0]
    have hback := hgback D (g D 2 p) hre ⟨hqv, by linarith⟩
    rw [hpq] at hback
    have hle : 2 * ρ D (g D 2 p).2 ≤ (g D 2 p).1.im := not_lt.1 fun h => (hback.2 h).ne hp0
    have hpe := hback.1 hle
    have hT : g D 2 p = (p.1 + (2 * ρ D p.2 : ℝ) • Complex.I, p.2) := by
      rw [← (hgkeep D 2 p).2, congrArg Prod.fst hpe, sub_add_cancel]
    have hpre : |p.1.re| ≤ 1 := (hgkeep D 2 p).1 ▸ hre
    have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core (iD D)) :=
      (F.isStage _).isCompactSide.contMDiff
    have hdiff : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ z ∈ (e D).source,
        DifferentiableAt ℝ (fun z => f (e D z)) z := fun {f} hf z hz =>
      (contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp z
        ((he D).contMDiffAt ((e D).open_source.mem_nhds hz)))).differentiableAt (by simp)
    have hsurj := surjective_fderiv_raised (H := fun z => P.height (e D z))
      (C := fun z => F.core (iD D) (e D z)) (e D).open_source (hρs D) (fun t => (hρI D t).1)
      (hρd D) (fun z hz h0 => (hh D z hz).2.2 h0) (fun z hz hz0 hz1 => (hc D z hz hz0).2.2 hz1)
      hp hq (hdiff P.isCompactSide.contMDiff p hp) (hdiff hk _ hq)
      (fderiv_comp_chart_ne_zero P.isCompactSide.contMDiff (he D) (he' D) hp
        (P.isCompactSide.regular _ hx0))
      (fderiv_comp_chart_ne_zero hk (he D) (he' D) hq
        ((F.isStage _).isCompactSide.regular _ hxi)) hp0 hT hq1
    have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, F.core (iD D) (Ψ y))) (e D p) :=
      (P.isCompactSide.contMDiff.prodMk_space (hk.comp Ψ.contMDiff)).mdifferentiableAt (by simp)
    have hcomp := (hf.hasMFDerivAt.comp p (((he D).contMDiffAt ((e D).open_source.mem_nhds hp)
      ).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
      (f₁ := fun z => (P.height (e D z),
        F.core (iD D) (e D (z.1 + (2 * ρ D z.2 : ℝ) • Complex.I, z.2))))
      (by
        filter_upwards [hgnear D p hpre hp0, (e D).open_source.mem_nhds hp] with z hz hzs
        simp only [Function.comp_apply, hΨ, hΦin D 2 z hzs, hz])
    rw [← mfderiv_eq_fderiv, hcomp.mfderiv] at hsurj
    exact fun z => let ⟨w, hw⟩ := hsurj z; ⟨_, hw⟩
  · rcases hcases y with ⟨D, q, hq, rfl⟩ | hy
    swap
    · rw [hΨs, hΦout _ y hy] at hyneg
      exact absurd hy0 hyneg.not_ge
    rw [hΨs, hΦin D _ q hq] at hyneg
    have hv0 : 0 ≤ q.1.im := (hge D q hq).1 hy0
    have hi : i = iD D := by_contra fun h => (hneg D i h q hq).ne hyi
    subst hi
    have hq1 : ‖q.1‖ = 1 := (hc D q hq hv0).2.1 hyi
    have hre : |q.1.re| ≤ 1 := hq1 ▸ Complex.abs_re_le_norm _
    have him : q.1.im ≤ 1 := (le_abs_self _).trans (hq1 ▸ Complex.abs_im_le_norm _)
    have hlt : q.1.im < 2 * ρ D q.2 := by
      by_contra! h
      have h1 := (hgback D q hre ⟨hv0, by linarith⟩).1 h
      rw [h1] at hyneg
      refine hyneg.not_ge ((hge D _ (h1 ▸ hsrc D _ q hq)).2 ?_)
      simpa using h
    have ht : |q.2| ≤ 1 := not_lt.1 fun h => by rw [hρout D q.2 h.le] at hlt; linarith
    set σ : ℝ := if 0 ≤ q.1.re then 1 else -1 with hσ
    have hσ2 : σ * σ = 1 := by by_cases h : 0 ≤ q.1.re <;> simp [hσ, h]
    set f : ℝ → ℂ × ℝ := fun r =>
      (((σ * Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) + (r : ℂ) * Complex.I, q.2)
    have hf1 : ∀ r, (f r).1.re = σ * Real.sqrt (1 - r ^ 2) ∧ (f r).1.im = r := fun r => by
      constructor <;> simp [f]
    have hfn : ∀ r ∈ Icc 0 q.1.im, ‖(f r).1‖ = 1 := fun r hr => by
      have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      rw [Complex.norm_def, Complex.normSq_apply, (hf1 r).1, (hf1 r).2, mul_mul_mul_comm, hσ2,
        one_mul, Real.mul_self_sqrt h0]
      simp [sq]
    have hfsrc : ∀ r ∈ Icc 0 q.1.im, f r ∈ (e D).source := fun r hr =>
      hbox D ⟨hfn r hr ▸ Complex.abs_re_le_norm _,
        ⟨(hf1 r).2.symm ▸ hr.1, (hf1 r).2.symm ▸ (by linarith [hr.2] : r ≤ 2)⟩, ht⟩
    have hend : f q.1.im = q := by
      refine Prod.ext (Complex.ext ?_ (hf1 _).2) rfl
      rw [(hf1 _).1, show 1 - q.1.im ^ 2 = q.1.re ^ 2 by
        have := Complex.normSq_apply q.1
        rw [Complex.normSq_eq_norm_sq, hq1] at this
        linarith [sq q.1.re, sq q.1.im], Real.sqrt_sq_eq_abs, hσ]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h), neg_neg]
    refine ⟨(fun r => e D (f r)) '' Icc 0 q.1.im, isPreconnected_Icc.image _
      ((e D).continuousOn.comp (by fun_prop) hfsrc), ⟨q.1.im, right_mem_Icc.2 hv0, by
      simp only [hend]⟩, ?_, _, mem_image_of_mem _ (left_mem_Icc.2 hv0),
      (hh D _ (hfsrc 0 (left_mem_Icc.2 hv0))).2.2 (hf1 0).2⟩
    rintro _ ⟨r, hr, rfl⟩
    have hs := hfsrc r hr
    refine ⟨(hc D _ hs ((hf1 r).2.symm ▸ hr.1)).2.2 (hfn r hr), ?_⟩
    have hb := (hgback D (f r) (hfn r hr ▸ Complex.abs_re_le_norm _)
      ⟨(hf1 r).2.symm ▸ hr.1, (hf1 r).2.symm ▸ (by linarith [hr.2] : r ≤ 2)⟩).2
      (by rw [(hf1 r).2]; show r < 2 * ρ D q.2; linarith [hr.2])
    rw [hΨs, hΦin D _ _ hs, ← not_le, hge D _ (hsrc D _ _ hs)]
    exact hb.not_ge

end Canon.Sutured

end
