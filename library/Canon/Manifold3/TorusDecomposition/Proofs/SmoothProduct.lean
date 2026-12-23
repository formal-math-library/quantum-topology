/-
Topological products between smooth surfaces made smooth.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Band
import Canon.Manifold3.TorusDecomposition.Proofs.SmoothCollar
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# Smooth products between smooth surfaces

A topological product region of a smooth three-manifold two of whose levels are smooth surfaces
gives a smooth product region with the same two levels: near each of the two levels the product
coordinates are traded for a smooth collar, and the rest is smoothed by Hamilton straightening.

Route: straightening of handles relative to the regular set; homeomorphisms of compact surfaces
are isotopic to diffeomorphisms; no uniqueness of collars is used.

## Main results

* `NormalSurfaces.TorusIsotopy.exists_straighten`: one level.
* `NormalSurfaces.TorusIsotopy.exists_smoothProduct`: the smooth product.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusIsotopy

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A change of height with non-zero speed is a local diffeomorphism of the product. -/
private theorem isLocalDiffeomorphAt_height {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (p : S × ℝ)
    (hd : deriv h p.2 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (Prod.map id h) p := by
  refine (((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph p.1).prodMap
    (Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hh.contMDiff.contMDiffOn
      (mem_univ p.2) ?_))
  rw [mfderiv_eq_fderiv]
  have hL : (fderiv ℝ h p.2 : ℝ → ℝ) = fun c => deriv h p.2 * c := funext fun c => by
    rw [show c = c • (1 : ℝ) by simp, map_smul, fderiv_apply_one_eq_deriv]
    simp [mul_comm]
  have hbl : Bijective (fderiv ℝ h p.2 : ℝ → ℝ) := hL ▸ (Equiv.mulLeft₀ _ hd).bijective
  exact hbl

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ S] [T2Space N] [CompactSpace S] [T2Space S]
  {ψ : S × ℝ → N}

omit [T2Space S] in
/-- A smooth collar of the level of a product band, read in the coordinates of the band. -/
private theorem exists_bandCollar {χ : S × ℝ → N} (hχ : IsOpenEmbedding χ) {f : S → N}
    (hf : IsEmbedding f) (hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f)
    (hfd : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f w))
    (h0' : range f = range fun y => χ (y, 0)) :
    ∃ (c : S × ℝ → N) (d : S × ℝ → S × ℝ), IsOpenEmbedding c ∧
      (∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c p) ∧ (∀ y, c (y, 0) = f y) ∧
      IsOpenEmbedding d ∧ (∀ p, χ (d p) = c p) ∧ (∀ p, |(d p).2| < 1) ∧
      (∀ p : S × ℝ, 0 < p.2 → 0 < (d p).2) ∧ (∀ p : S × ℝ, p.2 < 0 → (d p).2 < 0) ∧
      ∀ w, (d (w, 0)).2 = 0 := by
  set O := χ '' (univ ×ˢ Ioo (-1 : ℝ) 1) with hOdef
  set P := χ '' (univ ×ˢ Ioo (0 : ℝ) 1) with hPdef
  have hfχ : ∀ z, z ∈ range f → ∃ y, χ (y, 0) = z := fun z hz => h0'.subset hz
  have hPf : Disjoint P (range f) := disjoint_left.2 fun z ⟨p, hp, hpz⟩ hz => by
    obtain ⟨y, hy⟩ := hfχ z hz
    rw [← hχ.injective (hy.trans hpz.symm)] at hp
    exact lt_irrefl (0 : ℝ) hp.2.1
  have hrest : O \ (P ∪ range f) = χ '' (univ ×ˢ Ioo (-1 : ℝ) 0) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩, hno⟩
      refine ⟨(y, t), ⟨trivial, ht.1, ?_⟩, rfl⟩
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with rfl | hpos
      · exact hno (.inr (h0'.symm.subset ⟨y, rfl⟩))
      · exact hno (.inl ⟨(y, t), ⟨trivial, hpos, ht.2⟩, rfl⟩)
    · rintro _ ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
      refine ⟨⟨(y, t), ⟨trivial, ht.1, ht.2.trans one_pos⟩, rfl⟩, ?_⟩
      rintro (⟨p, hp, hpz⟩ | hz)
      · rw [hχ.injective hpz] at hp
        exact hp.2.1.not_gt ht.2
      · obtain ⟨y', hy'⟩ := hfχ _ hz
        exact ht.2.ne (congrArg Prod.snd (hχ.injective hy')).symm
  have hcl : ∀ a b : ℝ, a < b → 0 ∈ Icc a b → range f ⊆ closure (χ '' (univ ×ˢ Ioo a b)) := by
    intro a b hab hm z hz
    obtain ⟨y, rfl⟩ := hfχ z hz
    refine image_closure_subset_closure_image hχ.continuous ⟨(y, 0), ?_, rfl⟩
    rw [closure_prod_eq, closure_univ, closure_Ioo hab.ne]
    exact ⟨trivial, hm⟩
  obtain ⟨c, hc, -, hcd, hc0, hcO, hcP⟩ := exists_smoothCollar (O := O) (P := P) hf hfs hfd
    (hχ.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
    (fun z hz => by
      obtain ⟨y, rfl⟩ := hfχ z hz
      exact ⟨(y, 0), ⟨trivial, by norm_num⟩, rfl⟩)
    (hχ.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
    (hrest ▸ hχ.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)) hPf
    (hcl 0 1 one_pos ⟨le_rfl, zero_le_one⟩)
    (hrest ▸ hcl (-1) 0 (by norm_num) ⟨by norm_num, le_rfl⟩)
  choose d hdm hdc using fun p => hcO (mem_range_self p)
  have hd : IsOpenEmbedding d :=
    .of_comp _ hχ (by rw [show χ ∘ d = c from funext hdc]; exact hc)
  have hdpos : ∀ p : S × ℝ, 0 < (d p).2 ↔ 0 < p.2 := fun p => by
    rw [← hcP p, ← hdc p]
    refine ⟨fun h => ⟨d p, ⟨trivial, h, (hdm p).2.2⟩, rfl⟩, fun ⟨q, hq, hqe⟩ => ?_⟩
    rw [← hχ.injective hqe]
    exact hq.2.1
  have hdzero : ∀ w, (d (w, 0)).2 = 0 := fun w => by
    obtain ⟨y, hy⟩ := hfχ _ ⟨w, rfl⟩
    rw [← hχ.injective (hy.trans ((hc0 w).symm.trans (hdc _).symm))]
  have hdne : ∀ p : S × ℝ, p.2 < 0 → (d p).2 < 0 := fun p hp => by
    refine lt_of_le_of_ne (not_lt.1 fun h => ((hdpos p).1 h).not_gt hp) fun h => hp.ne ?_
    obtain ⟨w, hw⟩ := h0'.symm.subset ⟨(d p).1, rfl⟩
    have : c (w, 0) = c p := by
      rw [hc0, hw, ← hdc p]
      exact congrArg χ (Prod.ext rfl h.symm)
    exact (congrArg Prod.snd (hc.injective this)).symm
  exact ⟨c, d, hc, hcd, hc0, hd, hdc, fun p => abs_lt.2 ⟨(hdm p).2.1, (hdm p).2.2⟩,
    fun p hp => (hdpos p).2 hp, hdne, hdzero⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Motions of a surface from a given homeomorphism to a diffeomorphism after it, parametrised by
the height. -/
private theorem exists_levelMotion (b : S ≃ₜ S) :
    ∃ (Φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞) (β : ℝ → S → S),
      (Continuous fun p : ℝ × S => β p.1 p.2) ∧ (∀ s, Bijective (β s)) ∧
      (∀ s, 1 / 4 ≤ |s| → β s = id) ∧ ∀ s y, |s| ≤ 1 / 8 → β s y = b (Φ y) := by
  obtain ⟨Φ, F, hF, hF0, hF1⟩ := Canon.exists_diffeomorph_areIsotopic b.symm
  let τ : ℝ → I := fun s => projIcc 0 1 zero_le_one (8 * (1 / 4 - |s|))
  refine ⟨Φ, fun s y => b (F (τ s, y)).2,
    b.continuous.comp (continuous_snd.comp (F.continuous.comp
      (((continuous_projIcc (h := zero_le_one)).comp
        (show Continuous fun t : ℝ => 8 * (1 / 4 - |t|) by fun_prop)).prodMap continuous_id))),
    fun s => ?_, fun s hs => funext fun y => ?_, fun s y hs => ?_⟩
  · refine b.bijective.comp ⟨fun y z e => ?_, fun y => ⟨(F.symm (τ s, y)).2, ?_⟩⟩
    · exact congrArg Prod.snd (F.injective (show F (τ s, y) = F (τ s, z) from
        Prod.ext ((hF (τ s, y)).trans (hF (τ s, z)).symm) e))
    · have e : (τ s, (F.symm (τ s, y)).2) = F.symm (τ s, y) := Prod.ext (by
        conv_lhs => rw [show τ s = (F (F.symm (τ s, y))).1 by rw [F.apply_symm_apply]]
        exact hF _) rfl
      show (F (τ s, (F.symm (τ s, y)).2)).2 = y
      rw [e, F.apply_symm_apply]
  · show b (F (τ s, y)).2 = y
    rw [show τ s = 0 from projIcc_of_le_left _ (by linarith), hF0]
    exact b.apply_symm_apply y
  · show b (F (τ s, y)).2 = b (Φ y)
    rw [show τ s = 1 from projIcc_of_right_le _ (by linarith), hF1]
    rfl

/-- **One level straightened**: near a smooth level a product becomes smooth, and stays as it was
away from the level. -/
theorem exists_straighten (hψ : IsOpenEmbedding ψ) {f : S → N} (hf : IsEmbedding f)
    (hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hfd : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f w))
    (h0 : range f = range fun y => ψ (y, 0)) :
    ∃ ψ' : S × ℝ → N, IsOpenEmbedding ψ' ∧ range ψ' = range ψ ∧
      (∀ p : S × ℝ, 1 / 2 ≤ |p.2| → ψ' p = ψ p) ∧ (range fun y => ψ' (y, 0)) = range f ∧
      ∃ δ > 0, ∀ p : S × ℝ, |p.2| < δ →
        IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ ψ' p := by
  -- the band of half height and its two sides
  let half : S × ℝ ≃ₜ S × ℝ :=
    (Homeomorph.refl S).prodCongr (Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num))
  let χ : S × ℝ → N := ψ ∘ half
  have hχ : IsOpenEmbedding χ := hψ.comp half.isOpenEmbedding
  have hχ0 : ∀ y, χ (y, 0) = ψ (y, 0) := fun y => by simp [χ, half]
  have h0' : range f = range fun y => χ (y, 0) := by simp only [hχ0, h0]
  obtain ⟨c, d, hc, hcd, hc0, hd, hdc, hdm, hdpos, hdne, hdzero⟩ :=
    exists_bandCollar hχ hf hfs hfd h0'
  -- the map of the level and its motion to a diffeomorphism
  have hbc : Continuous fun w => (d (w, 0)).1 :=
    continuous_fst.comp (hd.continuous.comp (Continuous.prodMk_left 0))
  have hbb : Bijective fun w => (d (w, 0)).1 := by
    refine ⟨fun u v huv => ?_, fun y => ?_⟩
    · have e : d (u, 0) = d (v, 0) := Prod.ext huv ((hdzero u).trans (hdzero v).symm)
      exact congrArg Prod.fst (hd.injective e)
    · obtain ⟨w, hw⟩ := h0'.symm.subset ⟨y, rfl⟩
      refine ⟨w, ?_⟩
      show (d (w, 0)).1 = y
      rw [hχ.injective ((hdc (w, 0)).trans ((hc0 w).trans hw))]
  let b : S ≃ₜ S := hbc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbb)
  obtain ⟨Φ, β, hβ, hβb, hβ1, hβΦ⟩ := exists_levelMotion b
  obtain ⟨G, hGout, hGin⟩ := exists_homeomorph_straighten (β := β)
    (d := d ∘ (b.symm.prodCongr (Homeomorph.refl ℝ)))
    (hd.comp (Homeomorph.isOpenEmbedding _))
    (fun y => Prod.ext (b.apply_symm_apply y) (hdzero _))
    (fun p => hdm _) (fun p hp => hdpos _ hp) (fun p hp => hdne _ hp) hβ hβb hβ1
  refine ⟨χ ∘ G ∘ half.symm, hχ.comp (G.isOpenEmbedding.comp half.symm.isOpenEmbedding),
    by rw [range_comp, range_comp, half.symm.surjective.range_eq, image_univ,
      G.surjective.range_eq, image_univ]; exact half.surjective.range_comp ψ,
    fun p hp => ?_, ?_, 1 / 16, by norm_num, fun p hp => ?_⟩
  · have h2 : (half.symm p).2 = 2 * p.2 := by simp [half]
    have hG : G (half.symm p) = half.symm p :=
      hGout _ (by rw [h2, abs_mul, abs_two]; linarith)
    show ψ (half (G (half.symm p))) = ψ p
    rw [hG, half.apply_symm_apply]
  all_goals
    have key : ∀ (y : S) (s : ℝ), |s| ≤ 1 / 8 → χ (G (y, s)) = c (Φ y, s) := fun y s hs => by
      rw [hGin y s (hs.trans (by norm_num))]
      show χ (d (b.symm (β s y), s)) = _
      rw [hβΦ s y hs, b.symm_apply_apply, hdc]
  · have hzero : ∀ y, (χ ∘ G ∘ half.symm) (y, 0) = f (Φ y) := fun y => by
      show χ (G (half.symm (y, 0))) = _
      rw [show half.symm (y, (0 : ℝ)) = (y, 0) by simp [half], key y 0 (by norm_num), hc0]
    simp only [hzero]
    exact Φ.surjective.range_comp f
  · have hsc : ∀ q : S × ℝ, half.symm q = (q.1, 2 * q.2) := fun q => by simp [half, Prod.map]
    have hc' : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
        (c ∘ Prod.map Φ id ∘ Prod.map id (fun t => 2 * t)) p := by
      refine (IsLocalDiffeomorphAt.comp (K := (𝓡 2).prod 𝓘(ℝ)) (P := S × ℝ)
        (isLocalDiffeomorphAt_height (contDiff_const.mul contDiff_id) p (by simp))
        ((Φ.isLocalDiffeomorph p.1).prodMap
          ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph (2 * p.2)))).comp (K := 𝓡 3) (P := N)
        (hcd _)
    refine hc'.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds hp] with q hq
    show χ (G (half.symm q)) = c (Φ q.1, 2 * q.2)
    rw [hsc, key _ _ (by rw [abs_mul, abs_two]; linarith [show |q.2| < 1 / 16 from hq])]

omit [T2Space N] in
/-- A product that is regular near two of its levels is made regular with the same two levels. -/
private theorem exists_regular_product {ψ' : S × ℝ → N} (hψ' : IsOpenEmbedding ψ') {δ : ℝ}
    (hδ : 0 < δ) (hreg : ∀ p : S × ℝ, |p.2| < δ ∨ |p.2 - 1| < δ →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ ψ' p) :
    ∃ θ : S × ℝ → N, IsOpenEmbedding θ ∧
      (∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ θ p) ∧ range θ ⊆ range ψ' ∧
      (∀ y, θ (y, 0) = ψ' (y, 0)) ∧ ∀ y, θ (y, 1) = ψ' (y, 1) := by
  obtain ⟨X, _, _, _, _, κ, hκd, hκo, hκr⟩ := Canon.exists_interiorManifold_of_equiv
    ((𝓡 2).prod 𝓘(ℝ)) (S × ℝ) (E' := EuclideanSpace ℝ (Fin 3))
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]))
  have hκs : Surjective κ := range_eq_univ.1
    (hκr.trans ModelWithCorners.interior_eq_univ)
  let e : X ≃ₜ S × ℝ := (IsHomeomorph.mk hκo.continuous hκo.isOpenMap
    ⟨hκo.injective, hκs⟩).homeomorph κ
  let U : TopologicalSpace.Opens N := ⟨range ψ', hψ'.isOpen_range⟩
  let g : X ≃ₜ U := e.trans hψ'.isEmbedding.toHomeomorph
  let K : Set X := e ⁻¹' {p | |p.2| ≤ δ / 2 ∨ |p.2 - 1| ≤ δ / 2}
  have hK : IsClosed K := ((isClosed_le continuous_snd.abs continuous_const).union
    (isClosed_le (continuous_snd.sub continuous_const).abs continuous_const)).preimage e.continuous
  have hregK : K ⊆ Canon.Smoothing.regularSet g := fun x hx => by
    refine (U.isLocalDiffeomorph_val _).of_comp g.continuous.continuousAt ?_
    exact (hκd x).comp (K := 𝓡 3) (P := N)
      (hreg (κ x) (hx.imp (fun h => lt_of_le_of_lt h (half_lt_self hδ))
        fun h => lt_of_le_of_lt h (half_lt_self hδ)))
  obtain ⟨φ, hφ, -, hφr⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular g
    (C := e ⁻¹' (univ ×ˢ Icc (-2 : ℝ) 2))
    (e.isCompact_preimage.2 (isCompact_univ.prod isCompact_Icc)) hK hregK isOpen_univ
    (subset_univ _)
  have hfix : ∀ x ∈ K, φ x = x := fun x hx => by
    obtain ⟨Ψ, -, -, h1, hΨ⟩ := hφ
    exact congrArg Prod.snd ((h1 x).symm.trans (hΨ 1 x (.inr hx)))
  -- the smooth product
  let r : ℝ → ℝ := fun t => Real.arctan (t * Real.tan 1)
  have hrc : ContDiff ℝ ∞ r := Real.contDiff_arctan.comp (contDiff_id.mul contDiff_const)
  have htan : 0 < Real.tan 1 :=
    Real.tan_pos_of_pos_of_lt_pi_div_two one_pos (by linarith [Real.pi_gt_three])
  have hri : StrictMono r := fun a b hab =>
    Real.arctan_strictMono (mul_lt_mul_of_pos_right hab htan)
  have hrm : ∀ t, r t ∈ Icc (-2 : ℝ) 2 := fun t =>
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan (t * Real.tan 1), Real.pi_le_four],
      by linarith [Real.arctan_lt_pi_div_two (t * Real.tan 1), Real.pi_le_four]⟩
  have hr1 : r 1 = 1 := by
    simp only [r, one_mul]
    exact Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  let θ : S × ℝ → N := fun p => (g (φ (e.symm (p.1, r p.2))) : N)
  have hθd : ∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ θ p := fun p => by
    have hder : deriv r p.2 ≠ 0 := by
      have h : HasDerivAt r (1 / (1 + (p.2 * Real.tan 1) ^ 2) * (1 * Real.tan 1)) p.2 :=
        (Real.hasDerivAt_arctan _).comp p.2 ((hasDerivAt_id' p.2).mul_const _)
      rw [h.deriv]
      positivity
    have hx : φ.trans g (e.symm (p.1, r p.2)) = g (φ (e.symm (p.1, r p.2))) := rfl
    have hinv : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ e.symm (p.1, r p.2) := by
      have h := (hκd (e.symm (p.1, r p.2))).of_comp (K := (𝓡 2).prod 𝓘(ℝ))
        (g := (e.symm : S × ℝ → X)) e.symm.continuous.continuousAt
      refine h ?_
      exact IsLocalDiffeomorphAt.congr_of_eventuallyEq
        ((Diffeomorph.refl ((𝓡 2).prod 𝓘(ℝ)) (S × ℝ) ∞).isLocalDiffeomorph _)
        (Eventually.of_forall fun q => e.apply_symm_apply q)
    exact (((isLocalDiffeomorphAt_height hrc p hder).comp (K := 𝓡 3) (P := X) hinv).comp
      (K := 𝓡 3) (P := U) (hφr (.inl ⟨mem_univ _, by
        show (e (e.symm (p.1, r p.2))).2 ∈ _
        rw [e.apply_symm_apply]
        exact hrm p.2⟩))).comp (K := 𝓡 3) (P := N) (U.isLocalDiffeomorph_val _)
  have hθi : Injective θ := fun p q hpq => by
    have h := e.symm.injective (φ.injective (g.injective (Subtype.ext hpq)))
    exact Prod.ext (Prod.ext_iff.1 h).1 (hri.injective (Prod.ext_iff.1 h).2)
  have hθK : ∀ y s, r s = s → (|s| ≤ δ / 2 ∨ |s - 1| ≤ δ / 2) → θ (y, s) = ψ' (y, s) :=
    fun y s hs hsK => by
      show (g (φ (e.symm (y, r s))) : N) = _
      rw [hs, hfix _ (show e (e.symm (y, s)) ∈ {p : S × ℝ | |p.2| ≤ δ / 2 ∨ |p.2 - 1| ≤ δ / 2} by
        rw [e.apply_symm_apply]; exact hsK)]
      exact congrArg ψ' (e.apply_symm_apply (y, s))
  refine ⟨θ, .of_continuous_injective_isOpenMap
    (IsLocalDiffeomorph.contMDiff hθd).continuous hθi
    (IsLocalDiffeomorph.isLocalHomeomorph hθd).isOpenMap, hθd,
    range_subset_iff.2 fun p => Subtype.coe_prop (g (φ (e.symm (p.1, r p.2)))),
    fun y => hθK y 0 (by simp [r]) (.inl (by simp; linarith)),
    fun y => hθK y 1 hr1 (.inr (by simp; linarith))⟩

/-- **A smooth product between two smooth levels** of a topological product. -/
theorem exists_smoothProduct (hψ : IsOpenEmbedding ψ) {f₀ f₁ : S → N} (hf₀ : IsEmbedding f₀)
    (hfs₀ : ContMDiff (𝓡 2) (𝓡 3) ∞ f₀) (hfd₀ : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f₀ w))
    (h₀ : range f₀ = range fun y => ψ (y, 0)) (hf₁ : IsEmbedding f₁)
    (hfs₁ : ContMDiff (𝓡 2) (𝓡 3) ∞ f₁) (hfd₁ : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f₁ w))
    (h₁ : range f₁ = range fun y => ψ (y, 1)) :
    ∃ θ : S × ℝ → N, IsOpenEmbedding θ ∧
      (∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ θ p) ∧ range θ ⊆ range ψ ∧
      (range fun y => θ (y, 0)) = range f₀ ∧ (range fun y => θ (y, 1)) = range f₁ := by
  obtain ⟨ψ₀, hψ₀, hr₀, hout₀, hlev₀, δ₀, hδ₀, hreg₀⟩ := exists_straighten hψ hf₀ hfs₀ hfd₀ h₀
  let up : S × ℝ ≃ₜ S × ℝ := (Homeomorph.refl S).prodCongr (Homeomorph.addRight 1)
  have hupa : ∀ p, up p = (p.1, p.2 + 1) := fun p => rfl
  have hups : ∀ p, up.symm p = (p.1, p.2 - 1) := fun p => by
    refine up.injective ?_
    rw [up.apply_symm_apply, hupa, sub_add_cancel]
  obtain ⟨ψ₁, hψ₁, hr₁, hout₁, hlev₁, δ₁, hδ₁, hreg₁⟩ :=
    exists_straighten (hψ₀.comp up.isOpenEmbedding) hf₁ hfs₁ hfd₁ (by
      rw [h₁]
      congr 1
      funext y
      show ψ (y, 1) = ψ₀ (up (y, 0))
      rw [hupa, show (0 : ℝ) + 1 = 1 from zero_add 1]
      exact (hout₀ (y, 1) (by norm_num)).symm)
  let ψ' : S × ℝ → N := ψ₁ ∘ up.symm
  have hψ' : IsOpenEmbedding ψ' := hψ₁.comp up.symm.isOpenEmbedding
  have hsame : ∀ p : S × ℝ, 1 / 2 ≤ |p.2 - 1| → ψ' p = ψ₀ p := fun p hp => by
    show ψ₁ (up.symm p) = ψ₀ p
    rw [hout₁ _ (by rwa [hups])]
    show ψ₀ (up (up.symm p)) = ψ₀ p
    rw [up.apply_symm_apply]
  set δ := min (min δ₀ δ₁) (1 / 4)
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (by norm_num)
  have hreg : ∀ p : S × ℝ, |p.2| < δ ∨ |p.2 - 1| < δ →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ ψ' p := fun p hp => by
    rcases hp with hp | hp
    · refine (hreg₀ p (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        ).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds hp] with q hq
      have hq' := abs_lt.1 (show |q.2| < δ from hq)
      have := min_le_right (min δ₀ δ₁) (1 / 4 : ℝ)
      exact hsame q (le_trans (by linarith) (neg_le_abs _))
    · have hsub : deriv (fun t : ℝ => t - 1) p.2 ≠ 0 := by simp
      have h := (isLocalDiffeomorphAt_height (S := S) (contDiff_id.sub contDiff_const) p hsub).comp
        (K := 𝓡 3) (P := N) (hreg₁ (p.1, p.2 - 1)
          (hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun q => congrArg ψ₁ (hups q))
  obtain ⟨θ, hθ, hθd, hθr, hθ0, hθ1⟩ := exists_regular_product hψ' hδ hreg
  refine ⟨θ, hθ, hθd, hθr.trans ?_, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    rw [← hr₀]
    have := hr₁.subset (mem_range_self (up.symm q))
    rwa [range_comp, up.surjective.range_eq, image_univ] at this
  · rw [← hlev₀]
    congr 1
    funext y
    rw [hθ0, hsame (y, 0) (by norm_num)]
  · rw [← hlev₁]
    congr 1
    funext y
    rw [hθ1]
    exact congrArg ψ₁ (by rw [hups]; simp)

end NormalSurfaces.TorusIsotopy
