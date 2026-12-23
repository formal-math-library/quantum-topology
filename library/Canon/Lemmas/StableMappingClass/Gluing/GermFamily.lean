/-
Extension of germs of diffeomorphisms of a collar which preserve a projection.
-/
import Canon.Lemmas.Manifold.CollarGermRel

/-!
# Extension of families of germs

A germ of diffeomorphism along the end of a collar `[0, ∞) × N` which preserves a map `π` on `N`
extends to a diffeomorphism of the collar preserving `π`: with `N = C × T` and `π` the projection
on `T` this extends a family of germs over `T` to a family of diffeomorphisms.

The proof is that of `Manifold.exists_diffeomorph_eq_germ_rel`, whose statement does not record
that the extension moves a point inside the image of its fibre.

## Main results

* `StableMappingClass.exists_diffeomorph_eq_germ_preserving`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace StableMappingClass

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [CompactSpace N]

/-- **Extension of germs preserving a projection.**  A germ of diffeomorphism at the end of the
collar `[0, ∞) × N` which fixes the end, fixes short segments over `B` and preserves `π` extends
to a diffeomorphism of the collar which is the identity far out, fixes the points over `B` and
preserves `π`. -/
theorem exists_diffeomorph_eq_germ_preserving [T2Space N]
    {g h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {U V : Set (EuclideanHalfSpace 1 × N)} (hU : IsOpen U) (hV : IsOpen V)
    (hU0 : ∀ x, (halfLineMk 0, x) ∈ U) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hhg : ∀ p ∈ U, h (g p) = p) (hgh : ∀ q ∈ V, g (h q) = q)
    (hg : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x))
    {B : Set N} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hB : ∀ p : EuclideanHalfSpace 1 × N, p.2 ∈ B → halfLineCoord p.1 < ε₀ → g p = p)
    {P : Type*} (π : N → P) (hπ : ∀ p ∈ U, π (g p).2 = π p.2) :
    ∃ (Γ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
        (EuclideanHalfSpace 1 × N)) (ε R : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Γ p = g p) ∧
      (∀ p : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord p.1 → Γ p = p) ∧
      (∀ p : EuclideanHalfSpace 1 × N, p.2 ∈ B → Γ p = p) ∧
      ∀ p : EuclideanHalfSpace 1 × N, π (Γ p).2 = π p.2 := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y) := fun y => by
    have := hhg _ (hU0 y)
    rwa [hg0 y] at this
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨δV, hδV, hVmem, hVbij, -⟩ := exists_strip_deriv_pos hV hV0 hh hfix
  obtain ⟨δ, hδ, hmemU, hslice⟩ :=
    exists_strip_slice_bijective hU hV hU0 hV0 hhg hgh hg hh hg0
  set ε₁ : ℝ := min ε₀ δ with hε₁def
  have hε₁ : 0 < ε₁ := lt_min hε₀ hδ
  -- the vertical map
  obtain ⟨A, εA, RA, hεA, hAsm, hAnn, hAnear, hAfar, hAd, hAfix⟩ :=
    exists_height_interpolation_rel hV hV0 hh hfix hε₁
  have hA0 : ∀ y : N, A (halfLineMk 0, y) = 0 := fun y => by
    rw [hAnear _ (by rw [hzero]; exact hεA), hfix y, hzero]
  set S : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (halfLineMk (A q), q.2) with hS
  have hSsm : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ S :=
    (contMDiff_halfLineMk_comp hAsm hAnn).prodMk contMDiff_snd
  have hSfar : ∀ q : EuclideanHalfSpace 1 × N, RA ≤ halfLineCoord q.1 → S q = q := fun q hq => by
    simp only [hS, hAfar q hq, halfLineMk_coord]
  have hSd : ∀ q, Bijective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) S q) := by
    intro q
    by_cases hq : halfLineCoord q.1 < min εA δV
    · have hopen : IsOpen {p : EuclideanHalfSpace 1 × N | halfLineCoord p.1 < εA} :=
        isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
      have hev : S =ᶠ[𝓝 q] fun p => ((h p).1, p.2) := by
        filter_upwards [hopen.mem_nhds (lt_of_lt_of_le hq (min_le_left _ _))] with p hp
        simp only [hS, hAnear p hp, halfLineMk_coord]
      rw [hev.mfderiv_eq]
      exact hVbij q (lt_of_lt_of_le hq (min_le_right _ _))
    · have hpos : 0 < halfLineCoord q.1 := lt_of_lt_of_le (lt_min hεA hδV) (not_lt.1 hq)
      refine bijective_mfderiv_of_injective ?_
      have key := (injective_mfderiv_iff_deriv_ne_zero (J := J) (Ψ := S) hpos q.2
        ((hSsm _).mdifferentiableAt (by simp)) (fun _ => rfl)).2 (by
          have hfun : (fun s' => halfLineCoord (S (halfLineMk s', q.2)).1) =
              fun s' => A (halfLineMk s', q.2) :=
            funext fun s' => halfLineCoord_mk_of_nonneg (hAnn _)
          rw [hfun]
          exact (hAd q.2 _ hpos).ne')
      have hqeq : ((halfLineMk (halfLineCoord q.1), q.2) : EuclideanHalfSpace 1 × N) = q :=
        Prod.ext (halfLineMk_coord q.1) rfl
      rwa [hqeq] at key
  obtain ⟨eS, heS⟩ := exists_diffeomorph_eq_of_isClosedMap hSsm
    (bijective_prodMk_halfLineMk hAsm.continuous hAnn hA0 hAfar hAd)
    (isClosedMap_of_eq_self_of_le hSsm.continuous hSfar) hSd
  -- the level map
  set c : ℝ := ε₁ / 4 with hcdef
  have hc : 0 < c := div_pos hε₁ (by norm_num)
  have hη : c < 2 * c := by linarith
  set τ : ℝ → ℝ := fun t => t * (1 - SmoothReparam.step c (2 * c) t) with hτ
  have hτsm : ContDiff ℝ ∞ τ :=
    contDiff_id.mul (contDiff_const.sub (SmoothReparam.contDiff_step _ _))
  have hτnear : ∀ t, t ≤ c → τ t = t := fun t ht => by
    simp only [hτ, SmoothReparam.step_of_le hη ht, sub_zero, mul_one]
  have hτfar : ∀ t, 2 * c ≤ t → τ t = 0 := fun t ht => by
    simp only [hτ, SmoothReparam.step_of_ge hη ht, sub_self, mul_zero]
  have hτnn : ∀ t, 0 ≤ t → 0 ≤ τ t := fun t ht =>
    mul_nonneg ht (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _))
  have hτlt : ∀ t, 0 ≤ t → τ t < ε₁ := by
    intro t ht
    rcases le_or_gt (2 * c) t with h1 | h1
    · rw [hτfar t h1]
      exact hε₁
    · have h2 : τ t ≤ t * 1 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (SmoothReparam.step_nonneg _ _ _)) ht
      linarith
  set κ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (halfLineMk (τ (halfLineCoord q.1)), q.2) with hκdef
  have hκ : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ κ :=
    (contMDiff_halfLineMk_comp
      (hτsm.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst))
      (fun q => hτnn _ (halfLineCoord_nonneg _))).prodMk contMDiff_snd
  have hκlt : ∀ q, halfLineCoord (κ q).1 < ε₁ := fun q => by
    simp only [hκdef]
    rw [halfLineCoord_mk_of_nonneg (hτnn _ (halfLineCoord_nonneg _))]
    exact hτlt _ (halfLineCoord_nonneg _)
  set Φ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (q.1, (g (κ q)).2) with hΦ
  have hΦsm : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Φ := fun q =>
    contMDiffAt_fst.prodMk (contMDiffAt_snd.comp q (ContMDiffAt.comp (g := g) q
      (hg _ (hmemU _ (lt_of_lt_of_le (hκlt q) (min_le_right _ _)))).contMDiffAt (hκ q)))
  have hsl : ∀ t : EuclideanHalfSpace 1,
      Bijective (fun x : N => (g (halfLineMk (τ (halfLineCoord t)), x)).2) ∧
        ∀ x : N, Injective (mfderiv J J
          (fun x' : N => (g (halfLineMk (τ (halfLineCoord t)), x')).2) x) := fun t =>
    hslice _ (hτnn _ (halfLineCoord_nonneg _))
      ((hτlt _ (halfLineCoord_nonneg _)).trans_le (min_le_right _ _))
  have hΦfar : ∀ q : EuclideanHalfSpace 1 × N, 2 * c ≤ halfLineCoord q.1 → Φ q = q := fun q hq => by
    simp only [hΦ, hκdef, hτfar _ hq, hg0]
  obtain ⟨eΦ, heΦ⟩ := exists_diffeomorph_eq_of_isClosedMap hΦsm
    (by
      constructor
      · intro q q' hqq'
        obtain ⟨h1, h2⟩ := Prod.mk.inj hqq'
        have h1' : q.1 = q'.1 := h1
        simp only [hκdef, ← h1'] at h2
        exact Prod.ext h1' ((hsl q.1).1.1 h2)
      · rintro ⟨t, y⟩
        obtain ⟨x, hx⟩ := (hsl t).1.2 y
        exact ⟨(t, x), Prod.ext rfl hx⟩)
    (isClosedMap_of_eq_self_of_le hΦsm.continuous hΦfar)
    (fun q => bijective_mfderiv_of_injective
      ((injective_mfderiv_iff_of_fst_eq ((hΦsm q).mdifferentiableAt (by simp))
        (fun _ => rfl)).2 ((hsl q.1).2 q.2)))
  -- near the end the quotient of the two maps is `g`
  have hgcont : ContinuousOn g U := fun p hp =>
    (hg p hp).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨ε₂, hε₂, hO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := U ∩ g ⁻¹' {q | halfLineCoord q.1 < εA})
    (hgcont.isOpen_inter_preimage hU
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
    (fun x => ⟨hU0 x, by
      rw [mem_preimage, hg0 x]
      change halfLineCoord (halfLineMk 0) < εA
      rw [hzero]
      exact hεA⟩)
  have hsymm : ∀ p q, eS q = eΦ p → (eΦ.trans eS.symm) p = q := by
    intro p q hpq
    change eS.symm (eΦ p) = q
    rw [← hpq]
    exact eS.symm_apply_apply q
  refine ⟨eΦ.trans eS.symm, min ε₂ c, max RA (2 * c), lt_min hε₂ hc, fun p hp => hsymm _ _ ?_,
    fun p hp => hsymm _ _ ?_, fun p hp => hsymm _ _ ?_, fun p => ?_⟩
  · obtain ⟨hpU, hgp⟩ := hO p (lt_of_lt_of_le hp (min_le_left _ _))
    rw [heS, heΦ]
    simp only [hS, hΦ, hκdef]
    rw [hτnear _ (lt_of_lt_of_le hp (min_le_right _ _)).le, halfLineMk_coord, hAnear _ hgp,
      hhg p hpU, halfLineMk_coord]
  · rw [heS, heΦ, hSfar p ((le_max_left _ _).trans hp), hΦfar p ((le_max_right _ _).trans hp)]
  · rw [heS, heΦ]
    have hBh : ∀ s, 0 ≤ s → s < ε₁ → halfLineCoord (h (halfLineMk s, p.2)).1 = s := by
      intro s hs0 hs
      have hs' : halfLineCoord (halfLineMk s) = s := halfLineCoord_mk_of_nonneg hs0
      have hgq : g (halfLineMk s, p.2) = (halfLineMk s, p.2) :=
        hB (halfLineMk s, p.2) hp (by rw [hs']; exact lt_of_lt_of_le hs (min_le_left _ _))
      have := hhg _ (hmemU (halfLineMk s, p.2) (by
        rw [hs']
        exact lt_of_lt_of_le hs (min_le_right _ _)))
      rw [hgq] at this
      rw [this, hs']
    have hgκ : g (κ p) = κ p :=
      hB (κ p) hp (lt_of_lt_of_le (hκlt p) (min_le_left _ _))
    simp only [hS, hΦ, hgκ]
    rw [hAfix p.2 hBh p rfl, halfLineMk_coord]
  · have h1 : (eS ((eΦ.trans eS.symm) p)) = eΦ p := eS.apply_symm_apply (eΦ p)
    rw [heS, heΦ] at h1
    have h2 : ((eΦ.trans eS.symm) p).2 = (g (κ p)).2 := (Prod.ext_iff.1 h1).2
    rw [h2, hπ _ (hmemU _ (lt_of_lt_of_le (hκlt p) (min_le_right _ _)))]

end StableMappingClass
