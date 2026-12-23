import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Shift

/-!
# Straightening fibrewise diffeomorphisms in a bicollar

A diffeomorphism which is the identity off a compact part of a bicollar `σ : Z × ℝ → M` and keeps
each fibre `{z} × ℝ` is joined to the identity by the convex interpolation along the fibres.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Z] in
/-- The differential of a map `(z, r) ↦ (z, h (z, r))` sends the vertical unit vector to the slope
of `h` in the fibre. -/
theorem mfderiv_fibreMap {h : Z × ℝ → ℝ} (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ h) (p : Z × ℝ)
    (v : E × ℝ) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (fun q => (q.1, h q)) p v =
      ((v.1, mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) h p v) : E × ℝ) ∧
    mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) h p ((0, v.2) : E × ℝ) = v.2 * deriv (fun r => h (p.1, r)) p.2 := by
  have h₁ := (hasMFDerivAt_fst p).prodMk (hh.mdifferentiable (by simp) p).hasMFDerivAt
  refine ⟨by rw [h₁.mfderiv]; rfl, ?_⟩
  set L : E × ℝ →L[ℝ] ℝ := mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) h p
  have h₂ : HasFDerivAt (fun r => h (p.1, r))
      (L.comp ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ))) p.2 :=
    hasMFDerivAt_iff_hasFDerivAt.1 ((hh.mdifferentiable (by simp) p).hasMFDerivAt.comp p.2
      ((hasMFDerivAt_const p.1 p.2).prodMk (hasMFDerivAt_id p.2)))
  rw [h₂.hasDerivAt.deriv]
  show L ((0, v.2) : E × ℝ) = v.2 * L ((0, 1) : E × ℝ)
  rw [show ((0, v.2) : E × ℝ) = v.2 • ((0, 1) : E × ℝ) by simp, map_smul, smul_eq_mul]

variable [I.Boundaryless] [CompactSpace Z]

omit [CompactSpace Z] in
/-- A fibre map with positive slopes which is the identity outside a strip is a diffeomorphism. -/
theorem exists_diffeomorph_fibreMap {h : Z × ℝ → ℝ} (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ h)
    (hd : ∀ z r, 0 < deriv (fun s => h (z, s)) r) {a : ℝ}
    (hfix : ∀ z r, r ∉ Icc (-a) a → h (z, r) = r) :
    ∃ F : (Z × ℝ) ≃ₘ^∞⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (Z × ℝ), ∀ q, F q = (q.1, h q) := by
  set g : Z × ℝ → Z × ℝ := fun q => (q.1, h q)
  have hg : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ g := contMDiff_fst.prodMk hh
  have hmono : ∀ z, StrictMono fun r => h (z, r) := fun z => strictMono_of_deriv_pos (hd z)
  have hb : Bijective g := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · obtain ⟨z, r⟩ := p
      obtain ⟨z', r'⟩ := q
      obtain ⟨rfl, h₂⟩ := Prod.ext_iff.1 hpq
      exact Prod.ext rfl ((hmono z).injective h₂)
    · obtain ⟨z, v⟩ := q
      set c := |a| + |v| + 1 with hc
      have hc₀ : -c ∉ Icc (-a) a ∧ c ∉ Icc (-a) a :=
        ⟨fun h' => by linarith [h'.1, le_abs_self a, abs_nonneg v],
          fun h' => by linarith [h'.2, le_abs_self a, abs_nonneg v]⟩
      obtain ⟨r, -, hr⟩ := intermediate_value_Icc (a := -c) (b := c)
        (by linarith [abs_nonneg a, abs_nonneg v])
        ((hh.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn :
          ContinuousOn (fun r => h (z, r)) (Icc (-c) c))
        (show v ∈ Icc (h (z, -c)) (h (z, c)) by
          rw [hfix z _ hc₀.1, hfix z _ hc₀.2]
          constructor <;> linarith [le_abs_self v, neg_abs_le v, abs_nonneg a])
      exact ⟨(z, r), Prod.ext rfl hr⟩
  have hi : ∀ p, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g p) := fun p =>
    (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [(mfderiv_fibreMap hh p v).1] at hv
      obtain ⟨hv₁, hv₂⟩ := Prod.ext_iff.1 hv
      obtain ⟨u, s⟩ := v
      obtain rfl : u = 0 := hv₁
      have := (mfderiv_fibreMap hh p (0, s)).2
      rw [show mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) h p ((0, s) : E × ℝ) = 0 from hv₂] at this
      exact Prod.ext rfl ((mul_eq_zero.1 this.symm).resolve_right (hd p.1 p.2).ne')
  have hbij : ∀ p, Bijective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g p) := fun p => by
    let D : E × ℝ →L[ℝ] E × ℝ := mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g p
    exact ⟨hi p, LinearMap.surjective_of_injective (f := D.toLinearMap) (hi p)⟩
  exact ⟨(isLocalDiffeomorph_of_bijective_mfderiv hg hbij).diffeomorphOfBijective hb, fun _ => rfl⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [T2Space M]
  {σ : Z × ℝ → M}

/-- A diffeomorphism supported in a bicollar which keeps its fibres is the end of a jointly
smooth family of diffeomorphisms supported there which starts at the identity. -/
theorem exists_family_of_fibrewise (hinj : Injective σ)
    (hσ : IsLocalDiffeomorph (I.prod 𝓘(ℝ)) J ∞ σ) (θ : M ≃ₘ^∞⟮J, J⟯ M) {a : ℝ}
    (hfix : ∀ w ∉ σ '' (univ ×ˢ Icc (-a) a), θ w = w)
    (hfib : ∀ z r, ∃ r', θ (σ (z, r)) = σ (z, r')) :
    ∃ G : ℝ → M ≃ₘ^∞⟮J, J⟯ M,
      ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × M => G p.1 p.2) ∧
      (∀ t, ∀ w ∉ σ '' (univ ×ˢ Icc (-a) a), G t w = w) ∧
      (∀ w, G 0 w = w) ∧ ∀ w, G 1 w = θ w := by
  choose f hf using hfib
  set k : Z × ℝ → ℝ := fun q => f q.1 q.2
  set g : Z × ℝ → Z × ℝ := fun q => (q.1, k q)
  have hσg : ∀ q, σ (g q) = θ (σ q) := fun q => (hf q.1 q.2).symm
  have hk_fix : ∀ z r, r ∉ Icc (-a) a → k (z, r) = r := fun z r hr =>
    (Prod.ext_iff.1 (hinj ((hσg (z, r)).trans (hfix _ fun ⟨q, hq, he⟩ =>
      hr (by simpa [hinj he] using hq.2))))).2
  have hg : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ g := fun q => by
    have hgc : Continuous g := by
      rw [(hσ.isOpenEmbedding hinj).isInducing.continuous_iff,
        show σ ∘ g = θ ∘ σ from funext hσg]
      exact θ.continuous.comp hσ.contMDiff.continuous
    have hq := hσ (g q)
    have hθ : ContMDiffAt (I.prod 𝓘(ℝ)) J ∞ (θ ∘ σ) q := (θ.contMDiff.comp hσ.contMDiff) q
    have hli : ContMDiffAt J (I.prod 𝓘(ℝ)) ∞ hq.localInverse (θ (σ q)) := by
      rw [← hσg q]
      exact hq.contmdiffOn_localInverse.contMDiffAt
        (hq.localInverse_open_source.mem_nhds hq.localInverse_mem_source)
    refine (hli.comp q hθ).congr_of_eventuallyEq ?_
    filter_upwards [hgc.continuousAt.eventually hq.localInverse_eventuallyEq_left] with p hp
    show g p = hq.localInverse (θ (σ p))
    rw [← hσg p]
    exact hp.symm
  have hk : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ k := contMDiff_snd.comp hg
  have hne : ∀ z r, deriv (fun s => k (z, s)) r ≠ 0 := fun z r h0 => by
    have hlocal : IsLocalDiffeomorph (I.prod 𝓘(ℝ)) J ∞ (σ ∘ g) :=
      (show σ ∘ g = θ ∘ σ from funext hσg) ▸ θ.isLocalDiffeomorph.comp hσ
    have hi : Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g (z, r)) := by
      have hbij := ((hlocal (z, r)).mfderivToContinuousLinearEquiv (by simp)).injective
      rw [← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe,
        mfderiv_comp _ (hσ.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)] at hbij
      exact Injective.of_comp hbij
    have h1 : mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g (z, r) ((0, 1) : E × ℝ) =
        mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g (z, r) ((0, 0) : E × ℝ) := by
      rw [(mfderiv_fibreMap hk (z, r) (0, 1)).1, (mfderiv_fibreMap hk (z, r) (0, 0)).1,
        (mfderiv_fibreMap hk (z, r) (0, 1)).2, (mfderiv_fibreMap hk (z, r) (0, 0)).2, h0]
      simp only [mul_zero]
      rfl
    exact one_ne_zero (Prod.ext_iff.1 (hi h1)).2
  have hkz : ∀ z, ContDiff ℝ ∞ fun s => k (z, s) := fun z =>
    (hk.comp (contMDiff_const.prodMk contMDiff_id)).contDiff
  have hpos : ∀ z r, 0 < deriv (fun s => k (z, s)) r := fun z r => by
    by_contra hle
    set R := max r a + 1
    have hR : deriv (fun s => k (z, s)) R = 1 := by
      have he : (fun s => k (z, s)) =ᶠ[𝓝 R] id := by
        filter_upwards [Ioi_mem_nhds (show a < R by linarith [le_max_right r a])] with s hs
        exact hk_fix z s fun h => (not_le.2 hs) h.2
      rw [he.deriv_eq, deriv_id]
    obtain ⟨c, -, hc⟩ := intermediate_value_Icc (show r ≤ R by linarith [le_max_left r a])
      ((hkz z).continuous_deriv (by simp)).continuousOn
      (show (0 : ℝ) ∈ Icc (deriv (fun s => k (z, s)) r) (deriv (fun s => k (z, s)) R) from
        ⟨not_lt.1 hle, hR ▸ zero_le_one⟩)
    exact hne z c hc
  -- the interpolation
  set b : ℝ → ℝ := Real.smoothTransition
  have hb : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ b := Real.smoothTransition.contDiff.contMDiff
  let h : ℝ → Z × ℝ → ℝ := fun t q => q.2 + b t * (k q - q.2)
  have hh : ∀ t, ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (h t) := fun t =>
    contMDiff_snd.add (contMDiff_const.mul (hk.sub contMDiff_snd))
  have hhd : ∀ t z r, 0 < deriv (fun s => h t (z, s)) r := fun t z r => by
    have hd' : HasDerivAt (fun s => h t (z, s))
        (1 + b t * (deriv (fun s => k (z, s)) r - 1)) r :=
      (hasDerivAt_id r).add
        ((((hkz z).differentiable (by simp) r).hasDerivAt.sub (hasDerivAt_id r)).const_mul (b t))
    rw [hd'.deriv]
    rcases (Real.smoothTransition.le_one t).eq_or_lt with h' | h'
    · simp [b, h', hpos z r]
    · nlinarith [mul_nonneg (Real.smoothTransition.nonneg t) (hpos z r).le]
  have hhfix : ∀ t z r, r ∉ Icc (-a) a → h t (z, r) = r := fun t z r hr => by
    simp [h, hk_fix z r hr]
  choose F hF using fun t => exists_diffeomorph_fibreMap (hh t) (hhd t) (hhfix t)
  have hK : IsCompact (univ ×ˢ Icc (-a) a : Set (Z × ℝ)) := isCompact_univ.prod isCompact_Icc
  have hFfix : ∀ t, ∀ q ∉ (univ ×ˢ Icc (-a) a : Set (Z × ℝ)), F t q = q := fun t q hq => by
    rw [hF t q]
    exact Prod.ext rfl (hhfix t q.1 q.2 fun h' => hq ⟨mem_univ _, h'⟩)
  refine ⟨fun t => extendDiffeomorph hinj hσ (F t) hK (hFfix t), ?_,
    fun t w hw => extend_comp_id_of_notMem hinj (hFfix t) hw, fun w => ?_, fun w => ?_⟩
  · rintro ⟨t, w⟩
    by_cases hw : w ∈ range σ
    · obtain ⟨q, rfl⟩ := hw
      refine (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap (hσ q)
        ).contMDiffAt_comp_iff_o.1 ?_
      have hc : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) J ∞
          fun p : ℝ × (Z × ℝ) => σ (p.2.1, h p.1 p.2) :=
        hσ.contMDiff.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
          ((contMDiff_snd.comp contMDiff_snd).add ((hb.comp contMDiff_fst).mul
            ((hk.comp contMDiff_snd).sub (contMDiff_snd.comp contMDiff_snd)))))
      refine (hc (t, q)).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      show extendDiffeomorph hinj hσ (F p.1) hK (hFfix p.1) (σ p.2) = _
      rw [extendDiffeomorph_apply, hF]
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        ((hK.image hσ.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
          (show w ∈ (σ '' _)ᶜ from fun h' => hw (image_subset_range σ _ h')))] with p hp
      exact extend_comp_id_of_notMem hinj (hFfix p.1) hp
  all_goals by_cases hw : w ∈ range σ
  · obtain ⟨q, rfl⟩ := hw
    simp [extendDiffeomorph_apply, hF, h, b]
  · exact extend_comp_id_of_notMem hinj (hFfix 0) fun h' => hw (image_subset_range σ _ h')
  · obtain ⟨q, rfl⟩ := hw
    rw [extendDiffeomorph_apply, hF, ← hσg q]
    simp [h, b, g]
  · have h' : w ∉ σ '' (univ ×ˢ Icc (-a) a) := fun h' => hw (image_subset_range σ _ h')
    exact (extend_comp_id_of_notMem hinj (hFfix 1) h').trans (hfix w h').symm

end Canon.Manifold
