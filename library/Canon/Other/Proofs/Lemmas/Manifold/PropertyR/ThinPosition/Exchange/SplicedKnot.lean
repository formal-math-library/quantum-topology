import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Exchanged
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Splice

/-!
# The knot spliced along two level discs

A knot that is vertical in a slab about the level of two level discs is ambient isotopic, by the
two slides and one push, to the knot that follows the arcs in the level at the heights of given
profiles.

## Main results

* `Canon.ThinPosition.exists_spliced_knot`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.ThinPosition

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {R : E3 ≃ₗᵢ[ℝ] E3}

/-- A curve in the chart with non-zero velocity has non-zero velocity in space, and conversely. -/
lemma deriv_levelChart_comp_eq_zero_iff {N : ℝ → ℂ × ℝ} {t : ℝ} (hN : DifferentiableAt ℝ N t) :
    deriv (fun s => levelChart R (N s)) t = 0 ↔ deriv N t = 0 := by
  have hd : HasDerivAt (fun s => levelChart R (N s))
      (fderiv ℝ (levelChart R) (N t) (deriv N t)) t :=
    ((contDiff_levelChart R).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      hN.hasDerivAt
  refine ⟨fun h => ?_, fun h => by rw [hd.deriv, h, map_zero]⟩
  have hmem : levelChart R (N t) ∈ (levelChart R).target :=
    (levelChart R).map_source (mem_univ _)
  have hinv := (((contDiffOn_levelChart_symm R).contDiffAt
    ((levelChart R).open_target.mem_nhds hmem)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt
      t hd
  have hfun : ((levelChart R).symm ∘ fun s => levelChart R (N s)) = N :=
    funext fun s => (levelChart R).left_inv (mem_univ _)
  rw [hfun] at hinv
  rw [hinv.deriv, ← hd.deriv, h, map_zero]

/-- The knot that follows the arcs of two level discs at given heights is ambient isotopic to the
knot itself. -/
theorem exists_spliced_knot {K : Knot} {r y₀ δ : ℝ} {c : ℝ → ℂ} {L : ℝ → ℝ}
    (hcurve : ∀ t, K.curve t = levelChart R (c t, L t)) (hc : ContDiff ℝ ∞ c)
    (hcp : Periodic c 1) (hy : levelHeight y₀ = r) (hδ : 0 < δ)
    (hvert : ∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c t = 0) (D D' : LevelDisc K r)
    (hDD : D.disc ∩ D'.disc ⊆ D.ends ∩ D'.ends) {a b a' b' : ℝ}
    (hopen : D.beta \ D.ends = sphereCurve K '' Ioo a b)
    (hopen' : D'.beta \ D'.ends = sphereCurve K '' Ioo a' b')
    (hDends : D.ends = {sphereCurve K a, sphereCurve K b})
    (hDends' : D'.ends = {sphereCurve K a', sphereCurve K b'})
    {ι : Type*} [Finite ι] (W : ι → Splice c L y₀ δ)
    (hwin : ∀ i j (k : ℤ), ∀ t ∈ Icc (W i).lo (W i).hi,
      t + k ∈ Icc (W j).lo (W j).hi → i = j)
    (hmid : Pairwise fun i j => Disjoint (W i).mid (W j).mid)
    (harcs : (fun z => chartMap R (z, y₀)) '' (⋃ i, (W i).mid) = D.alpha ∪ D'.alpha)
    (hcover : ∀ t ∈ Ioo a b ∪ Ioo a' b', ∃ i, ∃ k : ℤ, t + k ∈ Ioo (W i).fst (W i).snd)
    (hexact : ∀ i, ∀ t ∈ Ioo (W i).fst (W i).snd,
      sphereCurve K t ∈ D.beta \ D.ends ∪ D'.beta \ D'.ends ∪ D.ends)
    (hends : ∀ t ∈ ({a, b, a', b'} : Set ℝ), ∃ i, ∃ k : ℤ, t + k ∈ Ioo (W i).lo (W i).hi) :
    ∃ K' : Knot, AreAmbientIsotopic K.1.sphereImage K'.1.sphereImage ∧
      (∀ t, K'.curve t ≠ 0) ∧
      (∀ i, ∀ t ∈ Ioo (W i).lo (W i).hi,
        height K' =ᶠ[𝓝 t] fun s => levelHeight ((W i).profile s)) ∧
      ∀ t : ℝ, (∀ i (k : ℤ), t + k ∉ Ioo (W i).lo (W i).hi) →
        height K' =ᶠ[𝓝 t] height K := by
  have hnorm : ∀ t, ‖K.curve t‖ = Real.exp (L t) := fun t => by rw [hcurve, norm_levelChart]
  have hLlog : L = fun t => Real.log ‖K.curve t‖ := funext fun t => by rw [hnorm, Real.log_exp]
  have hne : ∀ t, K.curve t ≠ 0 := fun t h => by
    have := hnorm t
    rw [h, norm_zero] at this
    exact (Real.exp_pos _).ne this
  have hL : ContDiff ℝ ∞ L := hLlog ▸
    (K.contDiff_curve.norm ℝ hne).log fun t => norm_ne_zero_iff.2 (hne t)
  have hLp : Periodic L 1 := hLlog ▸ K.periodic_curve.comp fun x => Real.log ‖x‖
  have hinj : ∀ s t, c s = c t → L s = L t → ∃ k : ℤ, t = s + k := fun s t h h' => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1
      (K.coe_eq_of_curve_eq (show K.curve s = K.curve t by rw [hcurve, hcurve, h, h'])))
    exact ⟨k, by simp at hk; linarith⟩
  have hNd : ∀ {p : ℝ → ℂ} {q : ℝ → ℝ}, ContDiff ℝ ∞ p → ContDiff ℝ ∞ q → ∀ t,
      deriv (fun s => levelChart R (p s, q s)) t = 0 ↔ deriv p t = 0 ∧ deriv q t = 0 := by
    intro p q hp hq t
    have hd := ((hp.differentiable (by simp) t).hasDerivAt.prodMk
      (hq.differentiable (by simp) t).hasDerivAt)
    rw [deriv_levelChart_comp_eq_zero_iff hd.differentiableAt, hd.deriv, Prod.mk_eq_zero]
  have himm : ∀ t, deriv c t ≠ 0 ∨ deriv L t ≠ 0 := fun t => by
    by_contra! h
    exact K.deriv_curve_ne_zero t (by rw [funext hcurve, (hNd hc hL t).2 h])
  have hsc : ∀ t, sphereCurve K t = chartMap R (c t, L t) := fun t =>
    congrArg toSphereThree (hcurve t)
  have hK : D.beta ⊆ K.1.sphereImage :=
    D.disc_inter_sphereImage.symm.subset.trans inter_subset_right
  -- other crossings of the level keep off the arcs
  have hout : ∀ u : ℝ, L u = y₀ → (∀ i (k : ℤ), u + k ∉ Ioo (W i).lo (W i).hi) →
      ∀ i, c u ∉ (W i).mid := by
    intro u hu hu' i hmem
    have hx : sphereCurve K u ∈ D.alpha ∪ D'.alpha := harcs.subset
      ⟨c u, mem_iUnion.2 ⟨i, hmem⟩, by rw [hsc, hu]⟩
    have hKu : sphereCurve K u ∈ K.1.sphereImage := range_sphereCurve K ▸ mem_range_self u
    have hlev : ¬ ∃ t ∈ ({a, b, a', b'} : Set ℝ), sphereCurve K t = sphereCurve K u := by
      rintro ⟨t, ht, he⟩
      obtain ⟨j, k, hk⟩ := hends t ht
      obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.1
        ((QuotientAddGroup.eq).1 (coe_eq_of_sphereCurve_eq he))
      simp only [zsmul_eq_mul, mul_one] at hl
      refine hu' j (k - l) ?_
      push_cast
      rwa [show u + ((k : ℝ) - l) = t + k by linarith]
    have hheight : height K u = r := by
      show (sphereCurve K u).1 3 = r
      rw [hsc, height_chartMap, hu, hy]
    rcases hx with hx | hx
    · obtain ⟨a₁, b₁, -, -, -, -, -, -, -, -⟩ := D.exists_rim
      have hb : sphereCurve K u ∈ D.beta :=
        D.disc_inter_sphereImage ▸ ⟨D.alpha_subset_disc hx, hKu⟩
      by_cases he : sphereCurve K u ∈ D.ends
      · rw [hDends] at he
        rcases he with he | he
        · exact hlev ⟨a, by simp, he.symm⟩
        · exact hlev ⟨b, by simp, he.symm⟩
      · obtain ⟨s, hs, hse⟩ := hopen.subset ⟨hb, he⟩
        obtain ⟨j, k, hk⟩ := hcover s (Or.inl hs)
        obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.1
          ((QuotientAddGroup.eq).1 (coe_eq_of_sphereCurve_eq hse))
        simp only [zsmul_eq_mul, mul_one] at hl
        refine hu' j (k - l) ?_
        push_cast
        rw [show u + ((k : ℝ) - l) = s + k by linarith]
        exact ⟨(W j).lo_lt_fst.trans hk.1, hk.2.trans (W j).snd_lt_hi⟩
    · have hb : sphereCurve K u ∈ D'.beta :=
        D'.disc_inter_sphereImage ▸ ⟨D'.alpha_subset_disc hx, hKu⟩
      by_cases he : sphereCurve K u ∈ D'.ends
      · rw [hDends'] at he
        rcases he with he | he
        · exact hlev ⟨a', by simp, he.symm⟩
        · exact hlev ⟨b', by simp, he.symm⟩
      · obtain ⟨s, hs, hse⟩ := hopen'.subset ⟨hb, he⟩
        obtain ⟨j, k, hk⟩ := hcover s (Or.inr hs)
        obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.1
          ((QuotientAddGroup.eq).1 (coe_eq_of_sphereCurve_eq hse))
        simp only [zsmul_eq_mul, mul_one] at hl
        refine hu' j (k - l) ?_
        push_cast
        rw [show u + ((k : ℝ) - l) = s + k by linarith]
        exact ⟨(W j).lo_lt_fst.trans hk.1, hk.2.trans (W j).snd_lt_hi⟩
  obtain ⟨c', L', hc', hL', hcp', hLp', hinj', himm', hLin, hLout, h, hiso, himg⟩ :=
    exists_spliced (isOpenEmbedding_chartMap R) hc hL hcp hLp hinj himm hδ hvert W hwin hmid hout
  -- the broken curve is the slid knot
  have hbroken : chartMap R '' ((fun t => (c t, L t)) ''
      {t : ℝ | ∀ i (k : ℤ), t + k ∉ Ioo (W i).fst (W i).snd} ∪ ⋃ i, (W i).mid ×ˢ {y₀}) =
      (K.1.sphereImage \ ((D.beta \ D.ends) ∪ (D'.beta \ D'.ends))) ∪ D.alpha ∪ D'.alpha := by
    rw [union_assoc, ← harcs, image_union, image_image]
    have hprod : chartMap R '' ⋃ i, (W i).mid ×ˢ {y₀} =
        (fun z => chartMap R (z, y₀)) '' ⋃ i, (W i).mid := by
      simp only [prod_singleton, image_iUnion, image_image]
    rw [hprod]
    refine Subset.antisymm (union_subset ?_ subset_union_right) (union_subset ?_ subset_union_right)
    · rintro _ ⟨t, ht, rfl⟩
      simp only
      refine Or.inl ⟨range_sphereCurve K ▸ ⟨t, hsc t⟩, ?_⟩
      rw [hopen, hopen', ← hsc]
      rintro (⟨s, hs, hse⟩ | ⟨s, hs, hse⟩)
      all_goals
        obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.1
          ((QuotientAddGroup.eq).1 (coe_eq_of_sphereCurve_eq hse))
        simp only [zsmul_eq_mul, mul_one] at hl
      · obtain ⟨j, k, hk⟩ := hcover s (Or.inl hs)
        refine ht j (k - l) ?_
        push_cast
        rwa [show t + ((k : ℝ) - l) = s + k by linarith]
      · obtain ⟨j, k, hk⟩ := hcover s (Or.inr hs)
        refine ht j (k - l) ?_
        push_cast
        rwa [show t + ((k : ℝ) - l) = s + k by linarith]
    · rintro x ⟨hx, hxb⟩
      rw [← range_sphereCurve] at hx
      obtain ⟨t, rfl⟩ := hx
      by_cases ht : ∀ i (k : ℤ), t + k ∉ Ioo (W i).fst (W i).snd
      · exact Or.inl ⟨t, ht, (hsc t).symm⟩
      · simp only [not_forall, not_not] at ht
        obtain ⟨i, k, hk⟩ := ht
        have := hexact i _ hk
        rw [show sphereCurve K (t + k) = sphereCurve K t by
          simpa using (periodic_sphereCurve K).int_mul k t] at this
        rcases this with h' | h'
        · exact absurd h' hxb
        · exact Or.inr (harcs.superset (Or.inl (D.ends_subset_alpha h')))
  set γ : ℝ → E3 := fun t => levelChart R (c' t, L' t)
  have hγ : ContDiff ℝ ∞ γ := (contDiff_levelChart R).comp (hc'.prodMk hL')
  have hγinj : ∀ s t, γ s = γ t → (s : UnitAddCircle) = t := fun s t he => by
    have := (levelChart R).injOn (mem_univ _) (mem_univ _) he
    obtain ⟨k, hk⟩ := hinj' s t (congrArg Prod.fst this) (congrArg Prod.snd this)
    rw [hk]
    simp
  set K' := Knot.ofCurve γ hγ (fun t => by simp only [γ, hcp' t, hLp' t]) (fun t => by
      rw [Ne, hNd hc' hL']
      exact fun h => (himm' t).elim (· h.1) (· h.2)) hγinj
  have hK' : K'.1.sphereImage = chartMap R '' range fun t => (c' t, L' t) := by
    rw [← range_sphereCurve, ← range_comp]
    rfl
  have hheight : ∀ t, height K' t = levelHeight (L' t) := fun t => height_chartMap R (c' t, L' t)
  refine ⟨K', ?_, fun t ht => ?_, fun i t ht => ?_, fun t ht => ?_⟩
  · exact AreAmbientIsotopic.trans (LevelDisc.areAmbientIsotopic_exchanged hDD)
      ⟨h, hiso, by rw [← hbroken, himg, hK']⟩
  · have h0 : ‖γ t‖ = Real.exp (L' t) := norm_levelChart R _
    rw [show γ t = 0 from ht, norm_zero] at h0
    exact (Real.exp_pos _).ne h0
  · filter_upwards [hLin i t ht] with s hs
    rw [hheight, hs]
  · filter_upwards [hLout t ht] with s hs
    rw [hheight, hs]
    show _ = (sphereCurve K s).1 3
    rw [hsc, height_chartMap]

end Canon.ThinPosition

end
