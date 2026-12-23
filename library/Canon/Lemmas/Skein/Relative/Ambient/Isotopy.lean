/-
Isotopy of relative framed links in a manifold with boundary is ambient isotopy.
-/
import Canon.Lemmas.Skein.Relative.Ambient.Family
import Canon.Lemmas.Skein.Relative.TransverseMap

/-!
# Isotopy of relative framed links is ambient isotopy

Two relative framed links of a manifold with boundary are isotopic when they are joined by a chain
of smooth families of links, all of them with the given ends and transverse to the boundary
(`Skein.RelIsotopic`).  This file shows that this is ambient isotopy which fixes every point of the
boundary.

A family of links is induced by an ambient isotopy because it satisfies the hypotheses of
`Skein.isotopyCarriesFixing_relFamily`: the ends of the rectangles do not move, and a rectangle
which is transverse to the boundary has an end velocity that is not tangent to it, as every
tangent vector of the boundary is the velocity of a path in the boundary.  In the other direction an
ambient isotopy which fixes the boundary keeps the rectangles transverse to it.

## Main results

* `Skein.RelBandIsotopic.exists_isotopyCarriesFixing`, `Skein.RelBandIsotopic.exists_ambient`:
  isotopies of bands are induced by ambient isotopies.
* `Skein.IsRelLink.relBandIsotopic_image_of_fixing`: ambient isotopies induce isotopies of bands.
* `Skein.relIsotopic_iff_exists_ambient`: isotopy is ambient isotopy which fixes the boundary.
-/

open scoped Manifold ContDiff
open Set Function Filter

noncomputable section

namespace Skein

section HalfSpace

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

/-- Every vector tangent to the boundary is the velocity of a smooth path `[0, 1] → ∂W`. -/
theorem exists_boundary_path_Icc {x : W} (hx : (𝓡∂ n).IsBoundaryPoint x)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v 0 = 0) :
    ∃ p : ℝ → W, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ n) ∞ p ∧ (∀ t, p t ∈ (𝓡∂ n).boundary W) ∧ p 0 = x ∧
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ n) p (Icc 0 1) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin n)) = v := by
  obtain ⟨ε, hε, p, hp, hpb, hp0, hpv⟩ := Manifold.exists_boundary_path hx hv
  let ψ : ℝ → ℝ := fun t => ε / 2 * Real.sin (2 / ε * t)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul contDiff_id))
  have hψI : ∀ t, ψ t ∈ Ioo (-ε) ε := fun t => by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos (by positivity : 0 < ε / 2)]
    calc ε / 2 * |Real.sin (2 / ε * t)| ≤ ε / 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ < ε := by linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψd : HasDerivAt ψ 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 / ε * t) (2 / ε) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 / ε)
    have h2 := (h1.sin).const_mul (ε / 2)
    simp only [mul_zero, Real.cos_zero, one_mul] at h2
    have e : ε / 2 * (2 / ε) = 1 := by field_simp
    rwa [e] at h2
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ n) ∞ (p ∘ ψ) := fun t =>
    ((hp.contMDiffAt (isOpen_Ioo.mem_nhds (hψI t)))).comp t hψ.contMDiff.contMDiffAt
  refine ⟨p ∘ ψ, hs, fun t => hpb _ (hψI t), by simp only [comp_apply, hψ0, hp0], ?_⟩
  have hmd := hs.mdifferentiable (by simp) 0
  rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Icc one_pos 0 ⟨le_rfl, zero_le_one⟩)) hmd]
  have hpd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ n) p (ψ 0) :=
    (hp.contMDiffAt (isOpen_Ioo.mem_nhds (hψI 0))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (0 : ℝ) hpd (hψ.contMDiff.mdifferentiable (by simp) 0)
  rw [hcomp]
  have h1 : ∀ y, y = (0 : ℝ) →
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ n) p y (1 : ℝ) : EuclideanSpace ℝ (Fin n)) = v := by
    rintro _ rfl
    exact hpv
  have h3 : fderiv ℝ ψ 0 (1 : ℝ) = 1 := by
    rw [hψd.hasFDerivAt.fderiv]
    simp
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ 0 (1 : ℝ) = (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact h3
  exact (congrArg (fun w : ℝ => (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ n) p (ψ 0) w : EuclideanSpace ℝ (Fin n)))
    h2).trans (h1 _ hψ0)

/-- A rectangle which is transverse to the boundary leaves it with a velocity whose first
coordinate does not vanish. -/
theorem IsTransverseToBoundary.fderivWithin_apply_zero_ne {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    (h : IsTransverseToBoundary (𝓡∂ n) univ a) {j : Fin m}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) {e : ℝ}
    (he : e ∈ ({0, 1} : Set ℝ)) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hb : a j (e, t) ∈ (𝓡∂ n).boundary W) :
    fderivWithin ℝ (extChartAt (𝓡∂ n) (a j (e, t)) ∘ a j)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (e, t) (1, 0) 0 ≠ 0 := by
  intro h0
  have he01 : e ∈ Icc (0 : ℝ) 1 := by
    rcases he with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hmd := (ha (e, t) ⟨he01, ht⟩).mdifferentiableWithinAt (by simp)
  obtain ⟨p, hp, hpb, hp0, hpv⟩ := exists_boundary_path_Icc hb (v := fderivWithin ℝ
    (extChartAt (𝓡∂ n) (a j (e, t)) ∘ a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (e, t)
      ((1 - e, t) - (e, t))) (by
    rw [show ((1 - e, t) - (e, t) : ℝ × ℝ) = (1 - 2 * e) • ((1, 0) : ℝ × ℝ) by
      ext <;> simp; ring, map_smul, PiLp.smul_apply, h0, smul_zero])
  refine h j (e, t) ⟨he01, ht⟩ he (1 - e, t) ⟨⟨by linarith [he01.2], by linarith [he01.1]⟩, ht⟩ ?_ p
    hp.contMDiffOn (fun u _ => mem_regionBoundary_univ_iff.2 (hpb u)) hp0 ?_
  · rcases he with rfl | rfl <;> norm_num
  · rw [mfderivWithin_eq_fderivWithin_extChartAt hmd]
    exact hpv

end HalfSpace

section Sets

variable {W : Type*} {N m : ℕ} {b : Fin N → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- The union of the bands of a link is the image of the rectangles of parameters. -/
theorem bandSet_union_arcSet_eq_image (hb : ∀ i s t, b i (s + 1, t) = b i (s, t)) :
    bandSet b ∪ arcSet a = (fun x : (Fin N ⊕ Fin m) × ℝ × ℝ => Sum.elim b a x.1 x.2) ''
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  ext x
  constructor
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩)
    · have hp : Function.Periodic (fun s => b i (s, t)) 1 := fun s => hb i s t
      have h3 := hp.sub_int_mul_eq ⌊s⌋ (x := s)
      simp only [mul_one] at h3
      exact ⟨(Sum.inl i, Int.fract s, t), ⟨mem_univ _,
        ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, h3⟩
    · exact ⟨(Sum.inr j, s, t), ⟨mem_univ _, ⟨h0, h1⟩, abs_le.1 ht⟩, rfl⟩
  · rintro ⟨⟨i | j, s, t⟩, ⟨-, hs, ht⟩, rfl⟩
    · exact Or.inl ⟨i, s, t, abs_le.2 ht, rfl⟩
    · exact Or.inr ⟨j, s, t, hs.1, hs.2, abs_le.2 ht, rfl⟩

end Sets

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {M : Set W} {k N m : ℕ} {ξ : Fin k → ℝ → W}

/-- The ends of the rectangles of a family of relative framed links do not move. -/
theorem ends_eq_of_family {b : ℝ → Fin N → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (ha : ∀ j, ContinuousOn (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      IsRelLinkParam I M (fun i t => ξ i (δ i * t)) (b u) (a u)) (j : Fin m) {e : ℝ}
    (he : e ∈ ({0, 1} : Set ℝ)) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) : a u j (e, t) = a u' j (e, t) := by
  have he01 : e ∈ Icc (0 : ℝ) 1 := by
    rcases he with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hfin : ((range fun i => ξ i t) ∪ range fun i => ξ i (-t)).Finite :=
    (finite_range _).union (finite_range _)
  have hcont : Continuous fun u : ℝ => (u, e, t) := by fun_prop
  refine isPreconnected_Icc.constant_of_mapsTo (S := Icc (0 : ℝ) 1)
    (T := (range fun i => ξ i t) ∪ (range fun i => ξ i (-t))) hfin.isDiscrete
    (f := fun u => a u j (e, t))
    ((ha j).comp hcont.continuousOn fun u _ => ⟨mem_univ _, he01, ht⟩) (fun v hv => ?_) hu hu'
  obtain ⟨δ, hδ, hp⟩ := h v hv
  obtain ⟨i, i', hi⟩ := hp.2.2.2.2.2.2.2.1 j
  have hmem : ∀ i, ∀ σ : ℝ, |σ| = 1 →
      ξ i (σ * t) ∈ (range fun i => ξ i t) ∪ (range fun i => ξ i (-t)) := fun i σ hσ => by
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · exact Or.inl ⟨i, by rw [one_mul]⟩
    · exact Or.inr ⟨i, by rw [neg_one_mul]⟩
  rcases he with rfl | rfl
  · have e0 : a v j (0, t) = ξ i (-δ i * t) := (hi t ht).1.trans (by
      show ξ i (δ i * -t) = _
      rw [mul_neg, neg_mul])
    show a v j (0, t) ∈ _
    rw [e0]
    exact hmem i _ (by rw [abs_neg, hδ])
  · show a v j (1, t) ∈ _
    rw [(hi t ht).2]
    exact hmem i' _ (hδ i')

end Ends

section Ambient

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [T2Space W] [IsManifold (𝓡∂ n) ∞ W] {k : ℕ}
  {ξ : Fin k → ℝ → W}

/-- **A family of transverse links is induced by an ambient isotopy** with compact support. -/
theorem RelBandIsotopic.exists_isotopyCarriesFixing {L L' : Set W}
    (h : RelBandIsotopic (𝓡∂ n) univ ξ L L') :
    ∃ f : W → W, IsotopyCarriesFixing (𝓡∂ n) ((𝓡∂ n).boundary W) L id f ∧ f '' L = L' := by
  obtain ⟨N, m, b, a, hb, ha, hp, rfl, rfl⟩ := h
  have hends := ends_eq_of_family (fun j => (ha j).continuousOn) fun u hu => (hp u hu).1
  obtain ⟨Φ, h1, h0, hK, hbd, hA⟩ := isotopyCarriesFixing_relFamily (k := k) hb ha
    (fun u hu => ⟨_, (hp u hu).1.choose_spec.2⟩)
    (fun j e he t ht u hu => hends j he ht hu ⟨le_rfl, zero_le_one⟩) fun u hu j e he t ht => by
      obtain ⟨⟨δ, hδ, hq⟩, htr⟩ := hp u hu
      have he01 : e ∈ Icc (0 : ℝ) 1 := by
        rcases he with rfl | rfl
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩
      exact htr.fderivWithin_apply_zero_ne (hq.2.2.1 j) he ht
        (mem_regionBoundary_univ_iff.1 ((hq.2.2.2.2.2.2.1 j (e, t) ⟨he01, ht⟩).2.2 he))
  refine ⟨fun x => (Φ (1, x)).2, ⟨Φ, h1, h0, hK, hbd, fun x _ => Prod.ext (h1 _) rfl⟩, ?_⟩
  have hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, b u i (s + 1, t) = b u i (s, t) := fun u hu =>
    (hp u hu).1.choose_spec.2.1.2.1
  rw [bandSet_union_arcSet_eq_image (hper 0 ⟨le_rfl, zero_le_one⟩),
    bandSet_union_arcSet_eq_image (hper 1 ⟨zero_le_one, le_rfl⟩), image_image]
  exact image_congr fun x hx => congrArg Prod.snd (hA x hx)

/-- A family of transverse links is induced by a family of diffeomorphisms. -/
theorem RelBandIsotopic.exists_ambient {L L' : Set W}
    (h : RelBandIsotopic (𝓡∂ n) univ ξ L L') :
    ∃ Φ : ℝ → W ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ W,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun z : ℝ × W => Φ z.1 z.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ u, ∀ x ∈ (𝓡∂ n).boundary W, Φ u x = x) ∧ Φ 1 '' L = L' := by
  obtain ⟨f, hf, rfl⟩ := h.exists_isotopyCarriesFixing
  obtain ⟨Φ, hΦ, hΦ0, hΦb, hΦ1⟩ := hf.exists_diffeomorph_family
  exact ⟨Φ, hΦ, hΦ0, hΦb, image_congr hΦ1⟩

end Ambient

section Fixing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {M Z : Set W}

/-- A diffeomorphism which fixes the points of the boundary keeps rectangles transverse to it. -/
theorem IsTransverseToBoundary.comp_of_fixing {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    (h : IsTransverseToBoundary I M a)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (Ξ : W ≃ₘ⟮I, I⟯ W) (hΞ : ∀ x ∈ regionBoundary I M, Ξ x = x) :
    IsTransverseToBoundary I M (fun j p => Ξ (a j p)) :=
  h.comp_left ha Ξ.contMDiff Ξ.symm.contMDiff Ξ.symm_apply_apply fun j q _ _ =>
    Eventually.of_forall fun y hy => by
      rwa [show Ξ.symm y = y from (congrArg Ξ.symm (hΞ y hy).symm).trans (Ξ.symm_apply_apply y)]

variable [T2Space W] [IsManifold I ∞ W] {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **Ambient isotopies which fix the boundary give isotopies of bands.** -/
theorem IsRelLink.relBandIsotopic_image_of_fixing {L : Set W} (hL : IsRelLink I M ξ L)
    (Φ : ℝ → W ≃ₘ⟮I, I⟯ W)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => Φ z.1 z.2) (h0 : ∀ x, Φ 0 x = x)
    (hZ : ∀ u, ∀ x ∈ Z, Φ u x = x) (hM : (interior M)ᶜ ⊆ Z) (hbd : I.boundary W ⊆ Z) :
    RelBandIsotopic I M ξ L (Φ 1 '' L) := by
  obtain ⟨N, m, b, a, ⟨⟨δ, hδ, hp⟩, htr⟩, rfl⟩ := hL
  refine ⟨N, m, fun u i p => Φ u (b i p), fun u j p => Φ u (a j p), fun i => ?_, fun j => ?_,
    fun u _ => ⟨⟨δ, hδ, hp.comp_of_fixing (Φ u) (hZ u) hM hbd⟩, htr.comp_of_fixing hp.2.2.1 (Φ u)
      fun x hx => hZ u x (regionBoundary_subset_of_fixing hM hbd hx)⟩, ?_, ?_⟩
  · exact hΦ.comp ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.prodMk
      ((hp.1.1 i).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff))
  · exact hΦ.comp_contMDiffOn
      ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffOn.prodMk
        ((hp.2.2.1 j).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffOn
          fun q hq => hq.2))
  · simp only [h0]
  · show Φ 1 '' (bandSet b ∪ arcSet a) = bandSet (fun i p => Φ 1 (b i p)) ∪ _
    rw [image_union, bandSet_comp, arcSet_map]

end Fixing

section Iff

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [T2Space W] [IsManifold (𝓡∂ n) ∞ W] {k : ℕ}
  {ξ : Fin k → ℝ → W}

/-- **Isotopy of relative framed links is ambient isotopy which fixes the boundary.** -/
theorem relIsotopic_iff_exists_ambient {L L' : RelLink (𝓡∂ n) (univ : Set W) ξ} :
    RelIsotopic (𝓡∂ n) univ ξ L L' ↔ ∃ Φ : ℝ → W ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ W,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun z : ℝ × W => Φ z.1 z.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ u, ∀ x ∈ (𝓡∂ n).boundary W, Φ u x = x) ∧ Φ 1 '' L.1 = L'.1 := by
  constructor
  · intro h
    induction h with
    | rel L L' h => exact h.exists_ambient
    | refl L =>
      exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
        image_id _⟩
    | symm L L' _ ih =>
      obtain ⟨Φ, hΦ, h0, hb, h1⟩ := ih
      have hb' : ∀ x ∈ (𝓡∂ n).boundary W, (Φ 1).symm x = x := fun x hx => by
        have := (Φ 1).symm_apply_apply x
        rwa [hb 1 x hx] at this
      refine ⟨fun u => (Φ 1).symm.trans (Φ (1 - u)), ?_, fun x => ?_, fun u x hx => ?_, ?_⟩
      · exact hΦ.comp (((contMDiff_const (c := (1 : ℝ))).sub contMDiff_fst).prodMk
          ((Φ 1).symm.contMDiff.comp contMDiff_snd))
      · show Φ (1 - 0) ((Φ 1).symm x) = x
        rw [sub_zero, (Φ 1).apply_symm_apply]
      · show Φ (1 - u) ((Φ 1).symm x) = x
        rw [hb' x hx, hb _ x hx]
      · show (fun x => Φ (1 - 1) ((Φ 1).symm x)) '' L'.1 = L.1
        rw [← h1, image_image]
        simp only [sub_self, h0, (Φ 1).symm_apply_apply, image_id']
    | trans L L' L'' _ _ ih ih' =>
      obtain ⟨Φ, hΦ, h0, hb, h1⟩ := ih
      obtain ⟨Ψ, hΨ, k0, kb, k1⟩ := ih'
      refine ⟨fun u => (Φ u).trans (Ψ u), hΨ.comp (contMDiff_fst.prodMk hΦ), fun x => ?_,
        fun u x hx => ?_, ?_⟩
      · show Ψ 0 (Φ 0 x) = x
        rw [h0, k0]
      · show Ψ u (Φ u x) = x
        rw [hb u x hx, kb u x hx]
      · show (fun x => Ψ 1 (Φ 1 x)) '' L.1 = L''.1
        rw [← k1, ← h1, image_image]
  · rintro ⟨Φ, hΦ, h0, hb, h1⟩
    refine Relation.EqvGen.rel _ _ ?_
    have h := L.2.relBandIsotopic_image_of_fixing (Z := (𝓡∂ n).boundary W) Φ hΦ h0 hb (by simp)
      subset_rfl
    rwa [h1] at h

end Iff

end Skein
