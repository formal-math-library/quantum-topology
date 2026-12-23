/-
Extension of a germ of diffeomorphism of a collar by a diffeomorphism isotopic to the identity.
-/
import Canon.Lemmas.Bordism.CollarUnique

/-!
# Germs of collar diffeomorphisms and isotopies

A germ `g` of diffeomorphism of `[0, ∞) × N` along the end, which fixes the end, extends to a
diffeomorphism `Γ` which is the identity beyond a given height and whose component in `N` at the
height `t` is that of `g` at a height `κ t`, where `κ` is continuous and vanishes at `0` and beyond
the given height.  So `Γ` is joined to the identity by maps which fix the end and the points beyond
that height, and which keep every half line that `g` keeps, and its complement.

## Main definitions

* `SharedLemmasB.collarTrack`: the maps which join the identity to `Γ`.

## Main results

* `SharedLemmasB.exists_diffeomorph_eq_germ_track`: the extension.
* `SharedLemmasB.continuous_uncurry_collarMap`: the maps induced through a collar of a manifold.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

section Germ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [CompactSpace N]
  [BoundarylessManifold J N]

/-- A germ of diffeomorphism of a collar along its end extends to a diffeomorphism which is the
identity beyond the height `r` and whose component in the face is that of the germ at a height
which depends continuously on the height and vanishes at `0` and beyond `r`. -/
theorem exists_diffeomorph_eq_germ_track
    {g h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {U V : Set (EuclideanHalfSpace 1 × N)} (hU : IsOpen U) (hV : IsOpen V)
    (hU0 : ∀ x, (halfLineMk 0, x) ∈ U) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hhg : ∀ p ∈ U, h (g p) = p) (hgh : ∀ q ∈ V, g (h q) = q)
    (hg : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x)) :
    ∃ (Γ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
        (EuclideanHalfSpace 1 × N)) (κ : ℝ → ℝ) (ε R : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Γ p = g p) ∧
      (∀ p : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord p.1 → Γ p = p) ∧
      Continuous κ ∧ (∀ t, R ≤ t → κ t = 0) ∧ (∀ t, 0 ≤ t → 0 ≤ κ t ∧ κ t ≤ t) ∧
      (∀ t, 0 ≤ t → ∀ u ∈ Icc 0 (κ t), (∀ x, (halfLineMk u, x) ∈ U) ∧
        Injective fun x => (g (halfLineMk u, x)).2) ∧
      ∀ q : EuclideanHalfSpace 1 × N,
        (Γ q).2 = (g (halfLineMk (κ (halfLineCoord q.1)), q.2)).2 := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y) := fun y => by
    have := hhg _ (hU0 y)
    rwa [hg0 y] at this
  -- the height is interpolated
  obtain ⟨A, εA, RA, hεA, hAsm, hAnn, hAnear, hAfar, hAd⟩ :=
    exists_height_interpolation hV hV0 hh hfix
  have hA0 : ∀ y : N, A (halfLineMk 0, y) = 0 := fun y => by
    rw [hAnear _ (by rw [hzero]; exact hεA), hfix y, hzero]
  set e := Equiv.ofBijective _ (bijective_prodMk_halfLineMk hAsm.continuous hAnn hA0 hAfar hAd)
  -- the germ is read at a height which returns to `0`
  obtain ⟨δ, hδ, hmemU, hslice⟩ :=
    exists_strip_slice_bijective hU hV hU0 hV0 hhg hgh hg hh hg0
  have hη : δ / 3 < δ / 2 := by linarith
  set κ : ℝ → ℝ := fun t => t * (1 - SmoothReparam.step (δ / 3) (δ / 2) t) with hκ
  have hκsm : ContDiff ℝ ∞ κ :=
    contDiff_id.mul (contDiff_const.sub (SmoothReparam.contDiff_step _ _))
  have hκfar : ∀ t, δ / 2 ≤ t → κ t = 0 := fun t ht => by
    simp only [hκ, SmoothReparam.step_of_ge hη ht, sub_self, mul_zero]
  have hκbd : ∀ t, 0 ≤ t → 0 ≤ κ t ∧ κ t ≤ t := fun t ht =>
    ⟨mul_nonneg ht (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _)),
      mul_le_of_le_one_right ht (sub_le_self _ (SmoothReparam.step_nonneg _ _ _))⟩
  have hκlt : ∀ t, 0 ≤ t → κ t < δ := fun t ht => (le_or_gt (δ / 2) t).elim
    (fun h1 => (hκfar t h1).trans_lt hδ) fun h1 => by linarith [(hκbd t ht).2]
  have hstrip : ∀ u, 0 ≤ u → u < δ → ∀ x : N, (halfLineMk u, x) ∈ U := fun u hu hu' x =>
    hmemU _ (show halfLineCoord (halfLineMk u) < δ by rwa [halfLineCoord_mk_of_nonneg hu])
  have hlev := fun q : EuclideanHalfSpace 1 × N => hslice _
    (hκbd _ (halfLineCoord_nonneg q.1)).1 (hκlt _ (halfLineCoord_nonneg q.1))
  set Φ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (q.1, (g (halfLineMk (κ (halfLineCoord q.1)), q.2)).2) with hΦ
  have hΦsm : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Φ := fun q =>
    contMDiffAt_fst.prodMk (contMDiffAt_snd.comp q (ContMDiffAt.comp (g := g) q
      (hg _ (hstrip _ (hκbd _ (halfLineCoord_nonneg q.1)).1 (hκlt _ (halfLineCoord_nonneg q.1))
        q.2)).contMDiffAt
      (((contMDiff_halfLineMk_comp
        (hκsm.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst))
        (fun q => (hκbd _ (halfLineCoord_nonneg _)).1)).prodMk contMDiff_snd) q)))
  have hΦbij : Bijective Φ := by
    refine ⟨fun q q' hqq' => ?_, fun p => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hqq'
      rw [← h1] at h2
      exact Prod.ext h1 ((hlev q).1.1 h2)
    · obtain ⟨x, hx⟩ := (hlev p).1.2 p.2
      exact ⟨(p.1, x), Prod.ext rfl hx⟩
  -- near the end the quotient of the two extensions is the germ
  have hcoord : Continuous fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1 :=
    continuous_halfLineCoord.comp continuous_fst
  obtain ⟨ε₀, hε₀, hO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := U ∩ g ⁻¹' {q | halfLineCoord q.1 < εA})
    (ContinuousOn.isOpen_inter_preimage
      (fun p hp => (hg p hp).contMDiffAt.continuousAt.continuousWithinAt) hU
      (isOpen_lt hcoord continuous_const))
    (fun x => ⟨hU0 x, by
      show halfLineCoord (g (halfLineMk 0, x)).1 < εA
      rw [hg0 x, hzero]
      exact hεA⟩)
  set ε := min ε₀ (δ / 3) with hε
  have hnear : ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → e.symm (Φ p) = g p := by
    intro p hp
    obtain ⟨hpU, hgp⟩ := hO p (hp.trans_le (min_le_left _ _))
    rw [Equiv.symm_apply_eq]
    show (p.1, (g (halfLineMk (κ (halfLineCoord p.1)), p.2)).2) = (halfLineMk (A (g p)), (g p).2)
    rw [hAnear _ hgp, hhg p hpU, halfLineMk_coord, hκ]
    simp only [SmoothReparam.step_of_le hη (hp.le.trans (min_le_right _ _)), sub_zero, mul_one,
      halfLineMk_coord]
  have hfar : ∀ p : EuclideanHalfSpace 1 × N, max RA (δ / 2) ≤ halfLineCoord p.1 →
      e.symm (Φ p) = p := by
    intro p hp
    rw [Equiv.symm_apply_eq]
    show (p.1, (g (halfLineMk (κ (halfLineCoord p.1)), p.2)).2) = (halfLineMk (A p), p.2)
    rw [hκfar _ ((le_max_right _ _).trans hp), hg0, hAfar p ((le_max_left _ _).trans hp),
      halfLineMk_coord]
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ fun p => e.symm (Φ p) := by
    intro p
    by_cases hp : halfLineCoord p.1 < ε
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hg p (hO p (hp.trans_le (min_le_left _ _))).1) ?_
      filter_upwards [(isOpen_lt hcoord continuous_const).mem_nhds hp] with p' hp'
      exact (hnear p' hp').symm
    have hpos : 0 < halfLineCoord p.1 := (lt_min hε₀ (by linarith)).trans_le (not_lt.1 hp)
    have hΦloc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Φ p :=
      isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        (isInteriorPoint_of_halfLineCoord_pos hpos) (Eventually.of_forall fun y => hΦsm y)
        (bijective_mfderiv_of_injective ((injective_mfderiv_iff_of_fst_eq
          ((hΦsm p).mdifferentiableAt (by simp)) (fun _ => rfl)).2 ((hlev p).2 p.2)))
    have hq : 0 < halfLineCoord (e.symm (Φ p)).1 := by
      refine (halfLineCoord_nonneg _).lt_of_ne' fun h0 => hpos.ne' ?_
      have hz : e.symm (Φ p) = (halfLineMk 0, (e.symm (Φ p)).2) :=
        Prod.ext (halfLine_ext (h0.trans hzero.symm)) rfl
      have h1 : (e (e.symm (Φ p))).1 = halfLineMk (A (e.symm (Φ p))) := rfl
      rw [e.apply_symm_apply, hz, hA0] at h1
      exact (congrArg halfLineCoord h1).trans hzero
    have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ e.symm
        (e (e.symm (Φ p))) :=
      isLocalDiffeomorphAt_of_eventually_comp_eq
        (isLocalDiffeomorphAt_prodMk_halfLineMk hAsm hAnn hAd hq)
        ((Diffeomorph.refl ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N) ∞).isLocalDiffeomorph _)
        (Eventually.of_forall fun u => e.symm_apply_apply u)
    rw [e.apply_symm_apply] at h1
    exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N) hΦloc h1
  refine ⟨hloc.diffeomorphOfBijective (e.symm.bijective.comp hΦbij), κ, ε, max RA (δ / 2),
    lt_min hε₀ (by linarith), hnear, hfar, hκsm.continuous,
    fun t ht => hκfar t ((le_max_right _ _).trans ht), hκbd, fun t ht u hu => ?_, fun q => ?_⟩
  · have hu' : u < δ := hu.2.trans_lt (hκlt t ht)
    exact ⟨hstrip u hu.1 hu', (hslice u hu.1 hu').1.1⟩
  · show (e.symm (Φ q)).2 = (Φ q).2
    conv_rhs => rw [← e.apply_symm_apply (Φ q)]
    rfl

/-- The diffeomorphism of the collar which changes the heights by an increasing diffeomorphism
of the line that fixes `0`. -/
def heightDiffeomorph (s : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hs : StrictMono s) (h0 : s 0 = 0) :
    (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯ (EuclideanHalfSpace 1 × N) :=
  have h1 : ∀ t, 0 ≤ t → 0 ≤ s t := fun _ ht => h0 ▸ hs.monotone ht
  have h2 : ∀ t, 0 ≤ t → 0 ≤ s.symm t := fun t ht => hs.le_iff_le.1 (by
    rwa [h0, s.apply_symm_apply])
  { toFun := fun q => (halfLineMk (s (halfLineCoord q.1)), q.2)
    invFun := fun q => (halfLineMk (s.symm (halfLineCoord q.1)), q.2)
    left_inv := fun q => Prod.ext (halfLine_ext (by
      rw [halfLineCoord_mk_of_nonneg (h2 _ (halfLineCoord_nonneg _)),
        halfLineCoord_mk_of_nonneg (h1 _ (halfLineCoord_nonneg _)), s.symm_apply_apply])) rfl
    right_inv := fun q => Prod.ext (halfLine_ext (by
      rw [halfLineCoord_mk_of_nonneg (h1 _ (halfLineCoord_nonneg _)),
        halfLineCoord_mk_of_nonneg (h2 _ (halfLineCoord_nonneg _)), s.apply_symm_apply])) rfl
    contMDiff_toFun := (contMDiff_halfLineMk_comp (s.contMDiff.comp
      (contMDiff_halfLineCoord.comp contMDiff_fst))
      (fun q => h1 _ (halfLineCoord_nonneg _))).prodMk contMDiff_snd
    contMDiff_invFun := (contMDiff_halfLineMk_comp (s.symm.contMDiff.comp
      (contMDiff_halfLineCoord.comp contMDiff_fst))
      (fun q => h2 _ (halfLineCoord_nonneg _))).prodMk contMDiff_snd }

/-- The extension of a germ whose support lies below a given height. -/
theorem exists_diffeomorph_eq_germ_track_le
    {g h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {U V : Set (EuclideanHalfSpace 1 × N)} (hU : IsOpen U) (hV : IsOpen V)
    (hU0 : ∀ x, (halfLineMk 0, x) ∈ U) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hhg : ∀ p ∈ U, h (g p) = p) (hgh : ∀ q ∈ V, g (h q) = q)
    (hg : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x)) {r : ℝ} (hr : 0 < r) :
    ∃ (Γ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
        (EuclideanHalfSpace 1 × N)) (κ : ℝ → ℝ) (ε : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Γ p = g p) ∧
      (∀ p : EuclideanHalfSpace 1 × N, r ≤ halfLineCoord p.1 → Γ p = p) ∧
      Continuous κ ∧ κ 0 = 0 ∧ (∀ t, r ≤ t → κ t = 0) ∧ (∀ t, 0 ≤ t → 0 ≤ κ t) ∧
      (∀ t, 0 ≤ t → ∀ u ∈ Icc 0 (κ t), (∀ x, (halfLineMk u, x) ∈ U) ∧
        Injective fun x => (g (halfLineMk u, x)).2) ∧
      ∀ q : EuclideanHalfSpace 1 × N,
        (Γ q).2 = (g (halfLineMk (κ (halfLineCoord q.1)), q.2)).2 := by
  obtain ⟨Γ, κ, ε, R, hε, hnear, hfar, hκc, hκfar, hκbd, hκU, hsl⟩ :=
    exists_diffeomorph_eq_germ_track hU hV hU0 hV0 hhg hgh hg hh hg0
  obtain ⟨s, hs, -, hsnear, hsfar, hsymm, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := r / 2) (b := r) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := max R 0 + 1) (by linarith)
    one_pos one_pos (by linarith [le_max_right R 0])
  have hs0 : s 0 = 0 := by rw [hsnear 0 (by linarith), one_mul, add_zero]
  have hsnn : ∀ t, 0 ≤ t → 0 ≤ s t := fun t ht => hs0 ▸ hs.monotone ht
  have hsR : ∀ t, r ≤ t → R ≤ s t := fun t ht => by
    rw [hsfar t ht]
    linarith [le_max_left R 0]
  set σ := heightDiffeomorph (J := J) (N := N) s hs hs0 with hσ
  have hσ1 : ∀ q, halfLineCoord (σ q).1 = s (halfLineCoord q.1) := fun q =>
    halfLineCoord_mk_of_nonneg (hsnn _ (halfLineCoord_nonneg _))
  have hσnear : ∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 ≤ r / 2 → σ q = q :=
    fun q hq => Prod.ext (halfLine_ext (by rw [hσ1, hsnear _ hq, one_mul, add_zero])) rfl
  -- near the end the germ does not leave the part where the heights are kept
  have hcoord : Continuous fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1 :=
    continuous_halfLineCoord.comp continuous_fst
  obtain ⟨ε₁, hε₁, hO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := U ∩ g ⁻¹' {q | halfLineCoord q.1 < r / 2})
    (ContinuousOn.isOpen_inter_preimage
      (fun p hp => (hg p hp).contMDiffAt.continuousAt.continuousWithinAt) hU
      (isOpen_lt hcoord continuous_const))
    (fun x => ⟨hU0 x, by
      show halfLineCoord (g (halfLineMk 0, x)).1 < r / 2
      rw [hg0 x, halfLineCoord_mk_of_nonneg le_rfl]
      linarith⟩)
  refine ⟨(σ.trans Γ).trans σ.symm, κ ∘ s, min ε (min ε₁ (r / 2)),
    lt_min hε (lt_min hε₁ (by linarith)), fun q hq => ?_, fun q hq => ?_,
    hκc.comp s.continuous, ?_, fun t ht => hκfar _ (hsR t ht), fun t ht => (hκbd _ (hsnn t ht)).1,
    fun t ht => hκU _ (hsnn t ht), fun q => ?_⟩
  · obtain ⟨h1, h2⟩ := lt_min_iff.1 hq
    obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
    show σ.symm (Γ (σ q)) = g q
    rw [hσnear q h3.le, hnear q h1]
    exact σ.toEquiv.symm_apply_eq.2 (hσnear _ (le_of_lt (hO q h2).2)).symm
  · show σ.symm (Γ (σ q)) = q
    rw [hfar (σ q) (by rw [hσ1]; exact hsR _ hq), σ.symm_apply_apply]
  · show κ (s 0) = 0
    rw [hs0]
    exact le_antisymm (hκbd 0 le_rfl).2 (hκbd 0 le_rfl).1
  · show (Γ (σ q)).2 = _
    rw [hsl, hσ1]
    rfl

end Germ

section Track

variable {N : Type} [TopologicalSpace N]

/-- The maps which join the identity of the collar to an extension `Γ` of the germ `g`: the
heights are joined by segments, and the component in the face is that of `g` at a fraction of the
height `κ`. -/
def collarTrack (g Γ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) (κ : ℝ → ℝ)
    (s : unitInterval) (q : EuclideanHalfSpace 1 × N) : EuclideanHalfSpace 1 × N :=
  (halfLineMk ((1 - s) * halfLineCoord q.1 + s * halfLineCoord (Γ q).1),
    (g (halfLineMk (s * κ (halfLineCoord q.1)), q.2)).2)

variable {g Γ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N} {κ : ℝ → ℝ}

omit [TopologicalSpace N] in
/-- The track starts at the identity. -/
theorem collarTrack_zero (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x))
    (q : EuclideanHalfSpace 1 × N) : collarTrack g Γ κ 0 q = q := by
  simp [collarTrack, hg0, halfLineMk_coord]

omit [TopologicalSpace N] in
/-- The track ends at the extension. -/
theorem collarTrack_one
    (hsl : ∀ q, (Γ q).2 = (g (halfLineMk (κ (halfLineCoord q.1)), q.2)).2)
    (q : EuclideanHalfSpace 1 × N) : collarTrack g Γ κ 1 q = Γ q := by
  refine Prod.ext ?_ ?_
  · simp [collarTrack, halfLineMk_coord]
  · simp [collarTrack, hsl]

omit [TopologicalSpace N] in
/-- The track fixes the points fixed by the extension at which `κ` vanishes. -/
theorem collarTrack_eq_self (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x))
    (s : unitInterval) {q : EuclideanHalfSpace 1 × N} (hq : Γ q = q)
    (hκ : κ (halfLineCoord q.1) = 0) : collarTrack g Γ κ s q = q := by
  refine Prod.ext ?_ ?_
  · show halfLineMk _ = q.1
    rw [hq, ← add_mul, sub_add_cancel, one_mul, halfLineMk_coord]
  · simp [collarTrack, hκ, hg0]

/-- The track is continuous. -/
theorem continuous_collarTrack (hΓ : Continuous Γ) (hκ : Continuous κ)
    {U : Set (EuclideanHalfSpace 1 × N)} (hg : ContinuousOn g U)
    (hκ0 : ∀ t, 0 ≤ t → 0 ≤ κ t)
    (hκU : ∀ t, 0 ≤ t → ∀ u ∈ Icc 0 (κ t), ∀ x, (halfLineMk u, x) ∈ U) :
    Continuous fun p : unitInterval × (EuclideanHalfSpace 1 × N) =>
      collarTrack g Γ κ p.1 p.2 := by
  have hcoord : Continuous fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1 :=
    continuous_halfLineCoord.comp continuous_fst
  have hs : Continuous fun p : unitInterval × (EuclideanHalfSpace 1 × N) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine (continuous_halfLineMk.comp (((continuous_const.sub hs).mul
    (hcoord.comp continuous_snd)).add (hs.mul (hcoord.comp (hΓ.comp continuous_snd))))).prodMk
    (continuous_snd.comp ?_)
  refine hg.comp_continuous ((continuous_halfLineMk.comp (hs.mul (hκ.comp
    (hcoord.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd)) fun p => ?_
  have h0 := hκ0 _ (halfLineCoord_nonneg p.2.1)
  exact hκU _ (halfLineCoord_nonneg p.2.1) _
    ⟨mul_nonneg p.1.2.1 h0, mul_le_of_le_one_left h0 p.1.2.2⟩ _

omit [TopologicalSpace N] in
/-- The track keeps the half line over a point over which the germ does, and its complement. -/
theorem collarTrack_snd_eq_iff (hκ0 : ∀ t, 0 ≤ t → 0 ≤ κ t)
    (hinj : ∀ t, 0 ≤ t → ∀ u ∈ Icc 0 (κ t), Injective fun x => (g (halfLineMk u, x)).2) {x₀ : N}
    (hx₀ : ∀ t, 0 ≤ t → ∀ u ∈ Icc 0 (κ t), (g (halfLineMk u, x₀)).2 = x₀) (s : unitInterval)
    (q : EuclideanHalfSpace 1 × N) : (collarTrack g Γ κ s q).2 = x₀ ↔ q.2 = x₀ := by
  have h0 := hκ0 _ (halfLineCoord_nonneg q.1)
  have hmem : (s : ℝ) * κ (halfLineCoord q.1) ∈ Icc 0 (κ (halfLineCoord q.1)) :=
    ⟨mul_nonneg s.2.1 h0, mul_le_of_le_one_left h0 s.2.2⟩
  constructor
  · intro h
    exact hinj _ (halfLineCoord_nonneg _) _ hmem (h.trans
      (hx₀ _ (halfLineCoord_nonneg _) _ hmem).symm)
  · rintro rfl
    exact hx₀ _ (halfLineCoord_nonneg _) _ hmem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [ChartedSpace G N]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [CompactSpace N]

/-- A continuous family of maps of the collar which are the identity above a given height induces
a continuous family of maps of the manifold. -/
theorem continuous_uncurry_collarMap {c : EuclideanHalfSpace 1 × N → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c) {T : Type*}
    [TopologicalSpace T] {K : T → EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    (hK : Continuous fun p : T × (EuclideanHalfSpace 1 × N) => K p.1 p.2) {R : ℝ}
    (hR : ∀ t (q : EuclideanHalfSpace 1 × N), R ≤ halfLineCoord q.1 → K t q = q) :
    Continuous fun p : T × X => collarMap c (K p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, w⟩ => ?_
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    have hq := hc q
    have h1 : ContinuousAt (fun p : T × X => (p.1, hq.localInverse p.2)) (t, c q) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (t, c q))
        hq.localInverse_contMDiffAt.continuousAt continuousAt_snd)
    refine ((hc.contMDiff.continuous.comp hK).continuousAt.comp h1).congr ?_
    filter_upwards [(hq.localInverse.open_source.preimage continuous_snd).mem_nhds
      (x := (t, c q)) hq.localInverse_mem_source] with p hp
    have h4 : c (hq.localInverse p.2) = p.2 := hq.localInverse_right_inv hp
    conv_rhs => rw [← h4]
    rw [collarMap_apply hinj]
    rfl
  · have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ R}) :=
      isClosed_image_halfLineCoord_le hc.contMDiff.continuous R
    have hw' : w ∉ c '' {q | halfLineCoord q.1 ≤ R} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine continuousAt_snd.congr ?_
    filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds (x := (t, w)) hw'] with p hp
    exact (collarMap_of_notMem_image hinj (hR p.1) hp).symm

end Track

end SharedLemmasB

end
