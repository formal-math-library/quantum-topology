import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandSide
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Skein.Curves

/-!
# Cutting a closed surface along a circle and capping by two discs

A closed oriented surface less a simple closed curve, glued to two planes along the two sides of
a band about the curve, is a closed oriented surface: the surface cut along the curve and capped.

## Main results

* `Canon.SimpleClosedCurve.CutAndCap`: the data of a cut and capped surface.
* `Canon.SimpleClosedCurve.exists_cutAndCap_band`: along a given band;
* `Canon.SimpleClosedCurve.nonempty_cutAndCap`: every curve can be cut and capped.
* `Canon.SimpleClosedCurve.exists_cutAndCap`: the same data with the two sides of the band
  running into the two centres.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Canon

variable {S : ClosedOrientedManifold 2}

/-- A closed oriented surface made from the given one by cutting along the curve and capping:
off the curve the old surface is the new one less the centres of two discs, and the sides of a
band about the curve are the punctured discs. -/
structure SimpleClosedCurve.CutAndCap (γ : SimpleClosedCurve (𝓡 2) S.carrier) where
  /-- The new surface. -/
  surface : ClosedOrientedManifold 2
  /-- The band about the curve. -/
  band : ℝ × ℝ → S.carrier
  isAnnularBand_band : IsAnnularBand (𝓡 2) band
  band_core : ∀ t, band (t, 0) = γ t
  /-- The map to the new surface. -/
  toFun : S.carrier → surface.carrier
  /-- The map back. -/
  invFun : surface.carrier → S.carrier
  /-- The cap on the positive side. -/
  disc₁ : EuclideanSpace ℝ (Fin 2) → surface.carrier
  /-- The cap on the negative side. -/
  disc₂ : EuclideanSpace ℝ (Fin 2) → surface.carrier
  isLocalDiffeomorph_disc₁ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ disc₁
  isLocalDiffeomorph_disc₂ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ disc₂
  injective_disc₁ : Injective disc₁
  injective_disc₂ : Injective disc₂
  disjoint_discs : Disjoint (Set.range disc₁) (Set.range disc₂)
  contMDiffOn_toFun : ContMDiffOn (𝓡 2) (𝓡 2) ∞ toFun γ.rangeᶜ
  contMDiffOn_invFun : ContMDiffOn (𝓡 2) (𝓡 2) ∞ invFun {disc₁ 0, disc₂ 0}ᶜ
  mapsTo_toFun : MapsTo toFun γ.rangeᶜ {disc₁ 0, disc₂ 0}ᶜ
  mapsTo_invFun : MapsTo invFun {disc₁ 0, disc₂ 0}ᶜ γ.rangeᶜ
  leftInvOn : LeftInvOn invFun toFun γ.rangeᶜ
  rightInvOn : RightInvOn invFun toFun {disc₁ 0, disc₂ 0}ᶜ
  preservesOrientationAt : ∀ x ∈ γ.rangeᶜ,
    PreservesOrientationAt S.orientation surface.orientation toFun x
  toFun_band_pos : ∀ q : ℝ × ℝ, 0 < q.2 → toFun (band q) = disc₁ (turnPolar q)
  toFun_band_neg : ∀ q : ℝ × ℝ, q.2 < 0 → toFun (band q) = disc₂ (turnPolar (q.1, -q.2))

/-- A band turned upside down is a band. -/
theorem IsAnnularBand.flip {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e) :
    IsAnnularBand (𝓡 2) fun q => e (q.1, -q.2) := by
  let r : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  refine ⟨he.contMDiff.comp r.contDiff.contMDiff, fun x s => he.periodic x _, fun p q h => ?_,
    fun q => ?_⟩
  · obtain ⟨h2, h1⟩ := he.injective_mod _ _ h
    exact ⟨neg_inj.1 h2, h1⟩
  · show Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ r) q)
    rw [mfderiv_comp q (he.contMDiff.mdifferentiableAt (by simp))
      r.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, r.fderiv]
    exact (he.bijective_mfderiv _).comp r.bijective

namespace SimpleClosedCurve

variable (γ : SimpleClosedCurve (𝓡 2) S.carrier) {e : ℝ × ℝ → S.carrier}

/-- A simple closed curve can be cut and capped along any given band about it. -/
theorem exists_cutAndCap_band (he : IsAnnularBand (𝓡 2) e) (hγ : ∀ t, e (t, 0) = γ t) :
    ∃ c : γ.CutAndCap, c.band = e := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have he' := he.flip
  let A : TopologicalSpace.Opens S.carrier := ⟨γ.rangeᶜ, γ.isCompact_range.isClosed.isOpen_compl⟩
  have hA : ∀ q : ℝ × ℝ, q.2 ≠ 0 → e q ∈ A := fun q hq =>
    he.image_prod_subset_compl hγ (S := {0}ᶜ) (fun h => h rfl) ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
  let a₀ : A := ⟨e (0, 1), hA _ one_ne_zero⟩
  have : Nonempty A := ⟨a₀⟩
  have : Nonempty S.carrier := ⟨a₀⟩
  -- the two sides
  let G : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) → S.carrier :=
    Sum.elim (bandPolar e) (bandPolar fun q => e (q.1, -q.2))
  let U : Set (EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) := {Sum.inl 0, Sum.inr 0}ᶜ
  have hU : IsOpen U := (Set.toFinite _).isClosed.isOpen_compl
  have hUl : ∀ v, Sum.inl v ∈ U ↔ v ≠ 0 := fun v => by simp [U]
  have hUr : ∀ v, Sum.inr v ∈ U ↔ v ≠ 0 := fun v => by simp [U]
  have hpol : ∀ q : ℝ × ℝ, q.2 ≠ 0 → turnPolar q ≠ 0 := fun q hq h => hq (by
    simpa [norm_turnPolar] using congrArg (‖·‖) h)
  have hGband : ∀ q : ℝ × ℝ, q.2 ≠ 0 →
      ∃ b ∈ U, G b = e q ∧ (b = .inl (turnPolar q) ∧ 0 < q.2 ∨
        b = .inr (turnPolar (q.1, -q.2)) ∧ q.2 < 0) := fun q hq => by
    rcases hq.lt_or_gt with h | h
    · refine ⟨.inr (turnPolar (q.1, -q.2)), (hUr _).2 (hpol _ (neg_ne_zero.2 hq)), ?_,
        .inr ⟨rfl, h⟩⟩
      show bandPolar (fun q => e (q.1, -q.2)) _ = _
      rw [he'.bandPolar_turnPolar (neg_pos.2 h)]
      simp
    · exact ⟨.inl (turnPolar q), (hUl _).2 (hpol q hq), he.bandPolar_turnPolar h, .inl ⟨rfl, h⟩⟩
  have hGmem : ∀ b ∈ U, G b ∈ A := by
    rintro (v | v) hv
    · exact hA _ (norm_pos_iff.2 ((hUl v).1 hv)).ne'
    · exact hA _ (neg_ne_zero.2 (norm_pos_iff.2 ((hUr v).1 hv)).ne')
  have hGinj : InjOn G U := by
    rintro (v | v) hv (w | w) hw h
    · exact congrArg Sum.inl (he.injOn_bandPolar ((hUl v).1 hv) ((hUl w).1 hw) h)
    · exfalso
      have h2 : ‖v‖ = -‖w‖ := (he.injective_mod _ _ h).1
      linarith [norm_pos_iff.2 ((hUl v).1 hv), norm_nonneg w]
    · exfalso
      have h2 : -‖v‖ = ‖w‖ := (he.injective_mod _ _ h).1
      linarith [norm_pos_iff.2 ((hUr v).1 hv), norm_nonneg w]
    · exact congrArg Sum.inr (he'.injOn_bandPolar ((hUr v).1 hv) ((hUr w).1 hw) h)
  have hGd : ∀ b ∈ U, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ G b := by
    rintro (v | v) hv
    · exact IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorph_inl v)
        (he.isLocalDiffeomorphAt_bandPolar ((hUl v).1 hv) :
          IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (G ∘ Sum.inl) v)
    · exact IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorph_inr v)
        (he'.isLocalDiffeomorphAt_bandPolar ((hUr v).1 hv) :
          IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (G ∘ Sum.inr) v)
  have hGb : ∀ b ∈ U, Bijective (mfderiv (𝓡 2) (𝓡 2) G b) := fun b hb =>
    ((hGd b hb).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hGc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ G U := fun b hb => (hGd b hb).contMDiffAt.contMDiffWithinAt
  have hinv := fun b (hb : b ∈ U) => map_nhds_and_contMDiffAt_invFunOn hU hGc hGinj hb (hGb b hb)
  -- the gluing map
  let Φ : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2))
      A ∞ :=
    { toFun := fun b => if h : G b ∈ A then ⟨G b, h⟩ else a₀
      invFun := fun a => invFunOn G U a
      source := U
      target := Subtype.val ⁻¹' (G '' U)
      map_source' := fun b hb => by
        show _ ∈ G '' U
        rw [dif_pos (hGmem b hb)]
        exact ⟨b, hb, rfl⟩
      map_target' := fun a ⟨b, hb, h⟩ => invFunOn_mem ⟨b, hb, h⟩
      left_inv' := fun b hb => by
        show invFunOn G U _ = b
        rw [dif_pos (hGmem b hb)]
        exact hGinj.leftInvOn_invFunOn hb
      right_inv' := fun a ⟨b, hb, h⟩ => by
        refine Subtype.ext ?_
        rw [dif_pos (hGmem _ (invFunOn_mem ⟨b, hb, h⟩))]
        exact invFunOn_eq ⟨b, hb, h⟩
      open_source := hU
      open_target := by
        refine IsOpen.preimage continuous_subtype_val (isOpen_iff_mem_nhds.2 ?_)
        rintro _ ⟨b, hb, rfl⟩
        rw [← (hinv b hb).1]
        exact image_mem_map (hU.mem_nhds hb)
      contMDiffOn_toFun := fun b hb => by
        refine ContMDiffAt.contMDiffWithinAt ?_
        have hc := (hGd b hb).contMDiffAt
        have hev : (Subtype.val ∘ fun b => if h : G b ∈ A then (⟨G b, h⟩ : A) else a₀) =ᶠ[𝓝 b] G :=
          eventually_of_mem (hU.mem_nhds hb) fun y hy => by simp [dif_pos (hGmem y hy)]
        exact (A.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
          (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hc.continuousAt.congr hev.symm))
          (hc.congr_of_eventuallyEq hev)
      contMDiffOn_invFun := by
        rintro a ⟨b, hb, h⟩
        have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (invFunOn G U) (a : S.carrier) := h ▸ (hinv b hb).2
        exact (h1.comp a contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt }
  have hΦval : ∀ b ∈ U, (Φ b : S.carrier) = G b := fun b hb =>
    congrArg Subtype.val (dif_pos (hGmem b hb))
  obtain ⟨q₁, hq₁⟩ := he.exists_preservesOrientationAt_bandPolar S.orientation
  obtain ⟨q₂, hq₂⟩ := he'.exists_preservesOrientationAt_bandPolar S.orientation
  have hΦo : ∀ b ∈ Φ.source,
      PreservesOrientationAt (q₁.sum q₂) (S.orientation.restrict A) Φ b := fun b hb => by
    have hev : (Subtype.val ∘ Φ) =ᶠ[𝓝 b] G :=
      eventually_of_mem (hU.mem_nhds hb) fun y hy => hΦval y hy
    refine PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := S.orientation)
      (S.orientation.isOrientationPreserving_restrict A (Φ b)) ?_
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (Φ.mdifferentiableAt (by simp) hb)
    refine PreservesOrientationAt.congr ?_ hev
    obtain v | v := b
    · exact PreservesOrientationAt.of_comp_right (f := Sum.inl)
        (ManifoldOrientation.isOrientationPreserving_inl q₁ q₂ v) (hq₁ v ((hUl v).1 hb))
        ((hGd _ hb).contMDiffAt.mdifferentiableAt (by simp))
        (ContMDiff.inl.mdifferentiableAt (n := ∞) (by simp))
    · exact PreservesOrientationAt.of_comp_right (f := Sum.inr)
        (ManifoldOrientation.isOrientationPreserving_inr q₁ q₂ v) (hq₂ v ((hUr v).1 hb))
        ((hGd _ hb).contMDiffAt.mdifferentiableAt (by simp))
        (ContMDiff.inr.mdifferentiableAt (n := ∞) (by simp))
  -- the glued surface is closed
  have hsmall : ∀ b ∈ U, Sum.elim norm norm b ≤ (1 : ℝ) →
      G b ∈ e '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    have harg : ∀ z : ℂ, z.arg / (2 * Real.pi) ∈ Icc (-1 : ℝ) 1 := fun z => by
      constructor
      · rw [le_div_iff₀ Real.two_pi_pos]; linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
      · rw [div_le_one Real.two_pi_pos]; linarith [Complex.arg_le_pi z, Real.pi_pos]
    rintro (v | v) - (h : ‖v‖ ≤ 1)
    · exact ⟨(_, ‖v‖), ⟨harg _, by linarith [norm_nonneg v], h⟩, rfl⟩
    · exact ⟨(_, -‖v‖), ⟨harg _, by linarith, by linarith [norm_nonneg v]⟩, rfl⟩
  have : T2Space (OpenGluing Φ) := OpenGluing.t2Space fun a ha b hb => by
    have hK : IsCompact (e '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      (isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous
    have haK : (a : S.carrier) ∉ e '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      rintro ⟨q, -, hq⟩
      rcases eq_or_ne q.2 0 with h0 | h0
      · exact a.2 ⟨q.1, ((hγ q.1).symm.trans (by rw [← h0])).trans hq⟩
      · obtain ⟨c, hc, hcq, -⟩ := hGband q h0
        exact ha ⟨c, hc, hcq.trans hq⟩
    refine ⟨Subtype.val ⁻¹' (e '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))ᶜ,
      (hK.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds haK,
      {c | Sum.elim norm norm c < (1 : ℝ)},
      (isOpen_lt (continuous_norm.sumElim continuous_norm) continuous_const).mem_nhds ?_,
      fun x hx hxU hxK => hxK (by rw [hΦval x hxU]; exact hsmall x hxU (le_of_lt hx))⟩
    obtain rfl | rfl := not_not.1 hb <;> simp
  have : CompactSpace (OpenGluing Φ) := by
    have hopen : IsOpen (e '' strip 1) :=
      (he.isBandOn one_pos).isOpen_image (isOpen_strip 1) Subset.rfl
    have hsub : (e '' strip 1)ᶜ ⊆ (A : Set S.carrier) := fun x hx => fun ⟨t, ht⟩ =>
      hx ⟨(t, 0), mk_zero_mem_strip one_pos t, (hγ t).trans ht⟩
    refine OpenGluing.compactSpace (K := Subtype.val ⁻¹' (e '' strip 1)ᶜ)
      (K' := Sum.inl '' closedBall 0 1 ∪ Sum.inr '' closedBall 0 1) ?_
      (((isCompact_closedBall _ _).image continuous_inl).union
        ((isCompact_closedBall _ _).image continuous_inr)) fun x => ?_
    · rw [Subtype.isCompact_iff]
      convert hopen.isClosed_compl.isCompact using 1
      exact Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hsub hx⟩, rfl⟩
    obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
    · by_cases ha : (a : S.carrier) ∈ e '' strip 1
      · obtain ⟨q, hq : |q.2| < 1, hqa⟩ := ha
        have h0 : q.2 ≠ 0 := fun h0 =>
          a.2 ⟨q.1, ((hγ q.1).symm.trans (by rw [← h0])).trans hqa⟩
        obtain ⟨c, hc, hcq, hor⟩ := hGband q h0
        refine .inr ⟨c, ?_, (OpenGluing.left_eq_right_iff.2
          ⟨hc, Subtype.ext ((hΦval c hc).trans (hcq.trans hqa))⟩).symm⟩
        rcases hor with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact .inl (mem_image_of_mem _ (mem_closedBall_zero_iff.2
            (by rw [norm_turnPolar]; exact hq.le)))
        · exact .inr (mem_image_of_mem _ (mem_closedBall_zero_iff.2
            (by rw [norm_turnPolar, abs_neg]; exact hq.le)))
      · exact .inl ⟨a, ha, rfl⟩
    · obtain rfl | rfl := not_not.1 hb
      · exact .inr ⟨_, .inl (mem_image_of_mem _ (mem_closedBall_self zero_le_one)), rfl⟩
      · exact .inr ⟨_, .inr (mem_image_of_mem _ (mem_closedBall_self zero_le_one)), rfl⟩
  let S' : ClosedOrientedManifold 2 :=
    { carrier := OpenGluing Φ, orientation := OpenGluing.orientation hΦo }
  -- the maps
  let d₁ : EuclideanSpace ℝ (Fin 2) → OpenGluing Φ := OpenGluing.right Φ ∘ Sum.inl
  let d₂ : EuclideanSpace ℝ (Fin 2) → OpenGluing Φ := OpenGluing.right Φ ∘ Sum.inr
  have hleft : ∀ a, OpenGluing.left Φ a ∈ ({d₁ 0, d₂ 0} : Set (OpenGluing Φ))ᶜ := by
    rintro a (h | h) <;>
      exact absurd (OpenGluing.left_eq_right_iff.1 h).1 (by simp [Φ, U])
  have hsurj : ∀ y, y ∈ ({d₁ 0, d₂ 0} : Set (OpenGluing Φ))ᶜ → ∃ a, OpenGluing.left Φ a = y := by
    intro y hy
    refine (OpenGluing.exists_left_or_right y).resolve_right ?_
    rintro ⟨b, hb, rfl⟩
    obtain rfl | rfl := not_not.1 hb
    exacts [hy (.inl rfl), hy (.inr rfl)]
  let f : S.carrier → OpenGluing Φ := fun x => if h : x ∈ A then OpenGluing.left Φ ⟨x, h⟩ else d₁ 0
  let g : OpenGluing Φ → S.carrier := extend (OpenGluing.left Φ) Subtype.val fun _ => a₀.1
  have hfl : ∀ a : A, f a = OpenGluing.left Φ a := fun a => dif_pos a.2
  have hgl : ∀ a : A, g (OpenGluing.left Φ a) = a :=
    fun a => OpenGluing.left_injective.extend_apply _ _ a
  have hfd : ∀ x ∈ γ.rangeᶜ, ContMDiffAt (𝓡 2) (𝓡 2) ∞ f x := fun x hx =>
    contMDiffAt_subtype_iff.1 (((OpenGluing.isLocalDiffeomorph_left (Φ := Φ)).contMDiff
      (⟨x, hx⟩ : A)).congr_of_eventuallyEq (.of_forall hfl))
  have hband : ∀ q : ℝ × ℝ, q.2 ≠ 0 → ∃ b ∈ U, f (e q) = OpenGluing.right Φ b ∧
      (b = .inl (turnPolar q) ∧ 0 < q.2 ∨ b = .inr (turnPolar (q.1, -q.2)) ∧ q.2 < 0) := by
    intro q hq
    obtain ⟨b, hb, hbq, hor⟩ := hGband q hq
    refine ⟨b, hb, ?_, hor⟩
    rw [show f (e q) = OpenGluing.left Φ ⟨e q, hA q hq⟩ from dif_pos _]
    exact OpenGluing.left_eq_right_iff.2 ⟨hb, Subtype.ext ((hΦval b hb).trans hbq)⟩
  exact ⟨{
    surface := S'
    band := e
    isAnnularBand_band := he
    band_core := hγ
    toFun := f
    invFun := g
    disc₁ := d₁
    disc₂ := d₂
    isLocalDiffeomorph_disc₁ := fun v =>
      (isLocalDiffeomorph_inl v).comp (K := 𝓡 2) (P := OpenGluing Φ)
        (OpenGluing.isLocalDiffeomorph_right _)
    isLocalDiffeomorph_disc₂ := fun v =>
      (isLocalDiffeomorph_inr v).comp (K := 𝓡 2) (P := OpenGluing Φ)
        (OpenGluing.isLocalDiffeomorph_right _)
    injective_disc₁ := OpenGluing.right_injective.comp Sum.inl_injective
    injective_disc₂ := OpenGluing.right_injective.comp Sum.inr_injective
    disjoint_discs := Set.disjoint_left.2 fun _ ⟨v, hv⟩ ⟨w, hw⟩ =>
      Sum.inl_ne_inr (OpenGluing.right_injective (hv.trans hw.symm))
    contMDiffOn_toFun := fun x hx => (hfd x hx).contMDiffWithinAt
    contMDiffOn_invFun := fun y hy => by
      obtain ⟨a, rfl⟩ := hsurj y hy
      have hl := OpenGluing.isLocalDiffeomorph_left (Φ := Φ) a
      refine ((contMDiff_subtype_val.contMDiffAt.comp _
        hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
      conv_lhs => rw [← hl.localInverse_right_inv hy]
      exact hgl _
    mapsTo_toFun := fun x hx => by rw [hfl ⟨x, hx⟩]; exact hleft _
    mapsTo_invFun := fun y hy => by
      obtain ⟨a, rfl⟩ := hsurj y hy
      rw [hgl]
      exact a.2
    leftInvOn := fun x hx => by rw [hfl ⟨x, hx⟩, hgl]
    rightInvOn := fun y hy => by
      obtain ⟨a, rfl⟩ := hsurj y hy
      rw [hgl, hfl]
    preservesOrientationAt := fun x hx => PreservesOrientationAt.of_comp_right (f := Subtype.val)
      (x := (⟨x, hx⟩ : A)) (S.orientation.isOrientationPreserving_restrict A _)
      (PreservesOrientationAt.congr (OpenGluing.isOrientationPreserving_left hΦo _)
        (.of_forall hfl))
      ((hfd x hx).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    toFun_band_pos := fun q hq => by
      obtain ⟨b, -, hb, ⟨rfl, -⟩ | ⟨-, h⟩⟩ := hband q hq.ne'
      exacts [hb, absurd h hq.not_gt]
    toFun_band_neg := fun q hq => by
      obtain ⟨b, -, hb, ⟨-, h⟩ | ⟨rfl, -⟩⟩ := hband q hq.ne
      exacts [absurd h hq.not_gt, hb] }, rfl⟩

/-- Every simple closed curve in a closed oriented surface can be cut and capped. -/
theorem nonempty_cutAndCap : Nonempty γ.CutAndCap := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he, hγ, -⟩ := γ.exists_band S.orientation (Module.finBasis ℝ (ℝ × ℝ)).orientation
  obtain ⟨c, -⟩ := γ.exists_cutAndCap_band he hγ
  exact ⟨c⟩

variable {γ}

/-- The positive side of the band runs into the centre of the first disc. -/
theorem CutAndCap.tendsto_band_pos (c : γ.CutAndCap) :
    Tendsto (fun z => c.toFun (c.band z)) (comap Prod.snd (𝓝[>] (0 : ℝ))) (𝓝 (c.disc₁ 0)) := by
  have hr : Tendsto turnPolar (comap Prod.snd (𝓝[>] (0 : ℝ))) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (by
      simp only [norm_turnPolar]
      simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp
        ((tendsto_comap (f := Prod.snd) (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds))
  refine ((c.isLocalDiffeomorph_disc₁.contMDiff.continuous.tendsto 0).comp hr).congr' ?_
  filter_upwards [preimage_mem_comap self_mem_nhdsWithin] with z hz
  exact (c.toFun_band_pos z hz).symm

/-- The negative side of the band runs into the centre of the second disc. -/
theorem CutAndCap.tendsto_band_neg (c : γ.CutAndCap) :
    Tendsto (fun z => c.toFun (c.band z)) (comap Prod.snd (𝓝[<] (0 : ℝ))) (𝓝 (c.disc₂ 0)) := by
  have hr : Tendsto (fun z : ℝ × ℝ => turnPolar (z.1, -z.2))
      (comap Prod.snd (𝓝[<] (0 : ℝ))) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (by
      simp only [norm_turnPolar, abs_neg]
      simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp
        ((tendsto_comap (f := Prod.snd) (x := 𝓝[<] (0 : ℝ))).mono_right nhdsWithin_le_nhds))
  refine ((c.isLocalDiffeomorph_disc₂.contMDiff.continuous.tendsto 0).comp hr).congr' ?_
  filter_upwards [preimage_mem_comap self_mem_nhdsWithin] with z hz
  exact (c.toFun_band_neg z hz).symm

variable (γ)

/-- A surface can be cut along a curve and capped at two points, the two sides of a band about
the curve running into them. -/
theorem exists_cutAndCap :
    ∃ (S' : ClosedOrientedManifold 2) (p q : S'.carrier) (f : S.carrier → S'.carrier)
      (g : S'.carrier → S.carrier) (e : ℝ × ℝ → S.carrier),
      p ≠ q ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ f γ.rangeᶜ ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ g {p, q}ᶜ ∧
      MapsTo f γ.rangeᶜ {p, q}ᶜ ∧ MapsTo g {p, q}ᶜ γ.rangeᶜ ∧ LeftInvOn g f γ.rangeᶜ ∧
      RightInvOn g f {p, q}ᶜ ∧
      (∀ x ∈ γ.rangeᶜ, PreservesOrientation (differential (𝓡 2) (𝓡 2) f x).toLinearMap
        (S.orientation.orient x) (S'.orientation.orient (f x))) ∧
      IsAnnularBand (𝓡 2) e ∧ (∀ t, e (t, 0) = γ t) ∧
      Tendsto (fun z => f (e z)) (comap Prod.snd (𝓝[>] (0 : ℝ))) (𝓝 p) ∧
      Tendsto (fun z => f (e z)) (comap Prod.snd (𝓝[<] (0 : ℝ))) (𝓝 q) := by
  obtain ⟨c⟩ := γ.nonempty_cutAndCap
  exact ⟨c.surface, c.disc₁ 0, c.disc₂ 0, c.toFun, c.invFun, c.band,
    Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩, c.contMDiffOn_toFun,
    c.contMDiffOn_invFun, c.mapsTo_toFun, c.mapsTo_invFun, c.leftInvOn, c.rightInvOn,
    c.preservesOrientationAt, c.isAnnularBand_band, c.band_core, c.tendsto_band_pos,
    c.tendsto_band_neg⟩

end SimpleClosedCurve

end Canon

end
