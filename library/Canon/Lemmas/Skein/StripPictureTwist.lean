/-
The two-strand twist lemma in the language of pictures.
-/
import Canon.Lemmas.Skein.StripRoundTube
import Canon.Lemmas.Skein.TwoStrand.Twist

/-!
# The twist of two strips of a picture

The two-strand twist lemma, in the form which follows the cores of the bands
(`Skein.SkeinModule.exists_mk_twistedPair_eq_opens_cores`), is stated in a chart in which the
two strips lie in the plane through the first axis, at the distances `h` and `-h` from it.
This file restates it for the pictures of framed links in a cylinder of a chart of an open
subset of `ℝ³` (`Skein.StripTube.IsPicture`): the two strips have the centres
`z₀ + ε h` and `z₀ - ε h` and the half-width vector `ε w` over the heights within `δ` of `y₀`,
where `ε` is a unit complex number, and they are alone in the closed round tube of radius `ρ`
about the line through `z₀` (`Skein.StripTube.ctube`).
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripTube

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)}
  {Z C P PT : Set (EuclideanSpace ℝ (Fin 3))} {O : Set U} {n : ℕ} {b : Fin n → ℝ × ℝ → U}

/-- **The twist of two strips of a picture.**  Let the bands `b` of the framed link `L` of the
open subset `U` of `ℝ³` show the picture `P` in a chart of positive Jacobian determinant.  Let
two bands have windows in the straight strips with the centres `z₀ + ε h` and `z₀ - ε h` and the
half-width vector `ε w` over the heights within `δ` of `y₀`, where `ε` is a unit complex number,
and let the picture meet the closed round tube of radius `ρ` about the line through `z₀` in
these two strips only.  Let the framed link `LT` show a picture which agrees with `P` outside
the tube and in which the two strips are turned about the line through `z₀` by the angle
`Surface.twistAngle a (y - y₀)` at the height `y`.  Then there are bands which show the picture
with the two strips replaced by the turn-backs, every window of `b` outside the middle part of
the tube being a window of the new bands and the cores of the new bands being the cores of `b`
outside the tube together with the centre lines of the turn-backs, and
`[LT] = A⁸ [L] + (A⁶ - A²) [Le]` for the framed link `Le` of this picture. -/
theorem IsPicture.exists_twistedPair (R : Type*) [CommRing R] (A : Rˣ)
    (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    (hc : IsChartOn (𝓡 3) c c' Z)
    (hdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
      fderiv ℝ (fun q => (c q : EuclideanSpace ℝ (Fin 3))) p (EuclideanSpace.single j (1 : ℝ)))
    (hCZ : C ⊆ Z) (hO : Disjoint O (c '' C)) (hb : IsPicture (𝓡 3) c C O b P)
    {L LT : FramedLink (𝓡 3) U} (hL : (L : Set U) = O ∪ c '' P)
    (hLT : (LT : Set U) = O ∪ c '' PT) (hPTC : PT ⊆ C)
    {y₀ : ℝ} {z₀ ε : ℂ} (hε : ‖ε‖ = 1) {h w a μ δ ρ : ℝ} (hw : 0 < w) (hwh : w < h)
    (hρ : h + w < ρ) (ha : 0 < a) (haδ : a < δ) (hμ : 0 < μ) (hμw : μ ≤ 2 * w)
    (hμh : 40 * μ ≤ h) (hμδ : 35 * μ ≤ δ) (hT : ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ ⊆ C)
    (hwin₁ : HasWindow c b (y₀ - δ) (y₀ + δ) (fun _ => z₀ + ε * h) fun _ => ε * w)
    (hwin₂ : HasWindow c b (y₀ - δ) (y₀ + δ) (fun _ => z₀ - ε * h) fun _ => ε * w)
    (hP : P ∩ ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ =
      (strip (fun _ => z₀ + ε * h) (fun _ => ε * w) ∪
        strip (fun _ => z₀ - ε * h) fun _ => ε * w) ∩ slab (Icc (y₀ - δ) (y₀ + δ)))
    (hPT : PT ∩ ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ =
      (strip (fun y => z₀ + ε * (exp (Surface.twistAngle a (y - y₀) * I) * h))
          (fun y => ε * (exp (Surface.twistAngle a (y - y₀) * I) * w)) ∪
        strip (fun y => z₀ - ε * (exp (Surface.twistAngle a (y - y₀) * I) * h))
          fun y => ε * (exp (Surface.twistAngle a (y - y₀) * I) * w)) ∩
        slab (Icc (y₀ - δ) (y₀ + δ)))
    (hout : P \ ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ = PT \ ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U),
      IsPicture (𝓡 3) c C O b' ((P \ ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ) ∪
        aff y₀ z₀ ε '' TwoStrand.turnBacks h w μ δ) ∧
      (∀ (y₁ y₂ : ℝ) (q d : ℝ → ℂ), y₁ ≤ y₂ → HasWindow c b y₁ y₂ q d →
        (∀ y ∈ Icc y₁ y₂, ∀ t ∈ Icc (-1 : ℝ) 1, pt y (q y + t * d y) ∈ C ∧
          pt y (q y + t * d y) ∉ ctube (Icc (y₀ - 34 * μ) (y₀ + 34 * μ)) z₀ ρ) →
        HasWindow c b' y₁ y₂ q d) ∧
      (∀ x : U, (∃ i t, b' i (t, 0) = x) ↔
        ((∃ i t, b i (t, 0) = x) ∧ x ∉ c '' ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ) ∨
          x ∈ c '' (aff y₀ z₀ ε '' TwoStrand.turnBackCores h μ δ)) ∧
      ∀ Le : FramedLink (𝓡 3) U, (Le : Set U) = O ∪ c '' ((P \ ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ) ∪
          aff y₀ z₀ ε '' TwoStrand.turnBacks h w μ δ) →
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LT =
          ((A ^ 8 : Rˣ) : R) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L +
            (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le := by
  classical
  have hε0 : ε ≠ 0 := fun h0 => by simp [h0] at hε
  have hρ0 : 0 ≤ ρ := by linarith
  have hδ : 0 < δ := by linarith
  set ψ := aff y₀ z₀ ε with hψ
  set χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => (c (ψ p) : EuclideanSpace ℝ (Fin 3)) with hχ
  have hψc : ContDiff ℝ ∞ ψ := contDiff_aff y₀ z₀ ε
  have hZ' : IsOpen (ψ ⁻¹' Z) := hc.isOpen.preimage hψc.continuous
  have hinjc : InjOn c C := hc.injOn.mono hCZ
  have hval : Function.Injective (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    Subtype.val_injective
  have hcylT : ∀ δ' : ℝ, ψ '' TwoStrand.cylinder δ' ρ = ctube (Icc (y₀ - δ') (y₀ + δ')) z₀ ρ :=
    fun δ' => aff_image_cylinder y₀ z₀ hε δ' hρ0
  have hcylZ : TwoStrand.cylinder δ ρ ⊆ ψ ⁻¹' Z := fun p hp =>
    hCZ (hT (hcylT δ ▸ mem_image_of_mem ψ hp))
  have hcE : ContDiffOn ℝ ∞ (fun q => (c q : EuclideanSpace ℝ (Fin 3))) Z :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_subtype_val.comp_contMDiffOn hc.contMDiffOn)
  have hχs : ContDiffOn ℝ ∞ χ (ψ ⁻¹' Z) := hcE.comp hψc.contDiffOn fun p hp => hp
  have hχU : MapsTo χ (ψ ⁻¹' Z) (U : Set (EuclideanSpace ℝ (Fin 3))) := fun p _ => (c (ψ p)).2
  have hχdet : ∀ p ∈ ψ ⁻¹' Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)) := by
    intro p hp
    have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (fun q => (c q : EuclideanSpace ℝ (Fin 3))) (ψ p) :=
      Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 (hdet _ hp)
    have h2 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        ψ p := by
      rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, det_fderiv_aff, hε]
      norm_num
    have h3 := h1.comp h2
      (((hcE.contDiffAt (hc.isOpen.mem_nhds hp)).differentiableAt (by simp)).mdifferentiableAt)
      ((hψc.differentiable (by simp) p).mdifferentiableAt)
    exact Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1 h3
  have hχi : InjOn χ (ψ ⁻¹' Z) := fun p hp q hq hpq =>
    aff_injective hε0 (hc.injOn hp hq (hval hpq))
  have hχimg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), χ '' S = Subtype.val '' (c '' (ψ '' S)) :=
    fun S => by rw [image_image, image_image]
  -- the windows in the parameters of the model
  have hwinL : ∀ (ι : Fin n) (α κ e hh : ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, b ι (α + κ * x, e * t) =
        c (pt (y₀ - δ + (y₀ + δ - (y₀ - δ)) * x) (z₀ + ε * hh + t * (ε * w)))) →
      ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
        (b ι (α + κ / 2 + κ / (2 * δ) * t, e * s) : EuclideanSpace ℝ (Fin 3)) =
          χ (TwoStrand.strip hh w (t, s)) := by
    intro ι α κ e hh hwin t ht s hs
    have hx : (t + δ) / (2 * δ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) (by linarith), by
        rw [div_le_one (by linarith)]
        linarith [ht.2]⟩
    have h1 := hwin _ hx s hs
    have h2 : α + κ / 2 + κ / (2 * δ) * t = α + κ * ((t + δ) / (2 * δ)) := by
      field_simp
      ring
    have h3 : y₀ - δ + (y₀ + δ - (y₀ - δ)) * ((t + δ) / (2 * δ)) = y₀ + t := by
      field_simp
      ring
    rw [h2, h1, h3, hχ, twoStrand_strip_eq]
    have h4 : ψ (pt t ((hh : ℂ) + (s : ℂ) * w)) = pt (y₀ + t) (z₀ + ε * hh + s * (ε * w)) := by
      rw [hψ, ext_iff]
      refine ⟨rfl, ?_⟩
      simp only [cx_aff, cx_pt]
      ring
    simp only [h4]
  obtain ⟨ι₁, α₁, κ₁, e₁, he₁, hκ₁, hw₁⟩ := hwin₁
  obtain ⟨ι₂, α₂, κ₂, e₂, he₂, hκ₂, hw₂⟩ := hwin₂
  have hw₂' : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, b ι₂ (α₂ + κ₂ * x, e₂ * t) =
      c (pt (y₀ - δ + (y₀ + δ - (y₀ - δ)) * x) (z₀ + ε * ((-h : ℝ) : ℂ) + t * (ε * w))) := by
    intro x hx t ht
    rw [hw₂ x hx t ht]
    push_cast
    ring_nf
  have hce₁ : 0 < κ₁ / (2 * δ) * e₁ := by
    rw [div_mul_eq_mul_div]
    exact div_pos hκ₁ (by linarith)
  have hce₂ : 0 < κ₂ / (2 * δ) * e₂ := by
    rw [div_mul_eq_mul_div]
    exact div_pos hκ₂ (by linarith)
  have hin : Subtype.val '' (L : Set U) ∩ χ '' TwoStrand.cylinder δ ρ =
      χ '' TwoStrand.straightPair h w δ := by
    rw [hχimg, hχimg, ← image_inter hval, hL, hcylT, union_image_inter_image hinjc hO hb.subset hT,
      hP, aff_image_straightPair y₀ z₀ hε0 hw hwh δ]
  have hinT : Subtype.val '' (LT : Set U) ∩ χ '' TwoStrand.cylinder δ ρ =
      χ '' TwoStrand.twistedPair h w a δ := by
    rw [hχimg, hχimg, ← image_inter hval, hLT, hcylT, union_image_inter_image hinjc hO hPTC hT,
      hPT, aff_image_twistedPair y₀ z₀ hε0 hw hwh a δ]
  have hout' : Subtype.val '' (L : Set U) \ χ '' TwoStrand.cylinder δ ρ =
      Subtype.val '' (LT : Set U) \ χ '' TwoStrand.cylinder δ ρ := by
    rw [hχimg, ← image_sdiff hval, ← image_sdiff hval, hL, hLT, hcylT,
      union_image_sdiff_image hinjc hO hb.subset hT, union_image_sdiff_image hinjc hO hPTC hT,
      hout]
  obtain ⟨Le, n', b', hb', hLe, hLeset, hpers, hcores, hrel⟩ :=
    SkeinModule.exists_mk_twistedPair_eq_opens_cores U R A hA₁ hA₂ hZ' hχs hχU hχdet hχi hw hwh
      hρ ha haδ hμ hμw hμh hμδ hcylZ hb.isBandFamily (hL.trans hb.bandSet_eq.symm) (i₁ := ι₁)
      (i₂ := ι₂) (t₁ := α₁ + κ₁ / 2) (c₁ := κ₁ / (2 * δ)) (e₁ := e₁) (t₂ := α₂ + κ₂ / 2)
      (c₂ := κ₂ / (2 * δ)) (e₂ := e₂) (left_ne_zero_of_mul hce₁.ne') he₁
      (left_ne_zero_of_mul hce₂.ne') he₂ (hwinL ι₁ α₁ κ₁ e₁ h hw₁) (hwinL ι₂ α₂ κ₂ e₂ (-h) hw₂')
      (fun _ => mul_pos hce₁ hce₂) hin hinT hout'
  have htb : TwoStrand.turnBacks h w μ δ ⊆ TwoStrand.cylinder δ ρ :=
    TwoStrand.turnBacks_subset_cylinder hμ hμw (by linarith) hρ.le
  have htbT : ψ '' TwoStrand.turnBacks h w μ δ ⊆ ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ := by
    rw [← hcylT]
    exact image_mono htb
  have hpic : (Le : Set U) = O ∪ c '' ((P \ ctube (Icc (y₀ - δ) (y₀ + δ)) z₀ ρ) ∪
      ψ '' TwoStrand.turnBacks h w μ δ) := by
    apply hval.image_injective
    rw [hLeset, hχimg, hχimg, ← image_sdiff hval, hL, hcylT,
      union_image_sdiff_image hinjc hO hb.subset hT, ← image_union, image_union c, union_assoc]
  refine ⟨n', b', ⟨hb', hLe.symm.trans hpic, ?_⟩, ?_, fun x => ?_, fun Le' hLe' => ?_⟩
  · rintro p (⟨hp, -⟩ | hp)
    · exact hb.subset hp
    · exact hT (htbT hp)
  · rintro y₁ y₂ q d hy ⟨ι, α, κ, e, he, hκe, hwin⟩ hfar
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, y₁ + (y₂ - y₁) * t ∈ Icc y₁ y₂ := fun t ht =>
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    obtain ⟨i', t₀', c₀', e', hc₀', he', hwin', hsign⟩ := hpers ι α κ e 0 1
      (left_ne_zero_of_mul hκe.ne') he zero_le_one (fun t ht s hs => by
        rw [hwin t ht s hs]
        rintro ⟨p', hp', hpp⟩
        obtain ⟨hC, hnT⟩ := hfar _ (hmem t ht) s hs
        have hp'T : ψ p' ∈ ctube (Icc (y₀ - 34 * μ) (y₀ + 34 * μ)) z₀ ρ := by
          rw [← hcylT]
          exact mem_image_of_mem ψ hp'
        have hp'C : ψ p' ∈ C :=
          hT (ctube_mono (Icc_subset_Icc (by linarith) (by linarith)) z₀ le_rfl hp'T)
        have h5 := hinjc hp'C hC (hval hpp)
        exact hnT (h5 ▸ hp'T))
    refine ⟨i', t₀', c₀', e', he', ?_, fun x hx t ht => ?_⟩
    · have hυ : 0 < (if ι = ι₁ then κ₁ / (2 * δ) * e₁ else
          if ι = ι₂ then κ₂ / (2 * δ) * e₂ else 1) := by
        split_ifs
        · exact hce₁
        · exact hce₂
        · exact one_pos
      exact (mul_pos_iff_of_pos_right hκe).1 ((mul_pos_iff_of_pos_right hυ).1 hsign)
    · rw [hwin' x hx t ht, hwin x hx t ht]
  · rw [hcores x, hχimg, hχimg, hval.mem_set_image, hval.mem_set_image, hcylT]
  · have h6 : Le' = Le := FramedLink.ext (hLe'.trans hpic.symm)
    rw [h6]
    exact hrel

end Skein.StripTube
