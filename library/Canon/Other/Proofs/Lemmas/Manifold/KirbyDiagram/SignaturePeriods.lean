import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureTurns
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LinkExteriorClasses
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.TurnParity

/-!
# Periods of cochains closed on a free region

The complement of a link is mapped, by the identity outside closed tubes of radius `R + 2` around
some of the components, off the closed tubes of radius `R` around them. Hence a cochain closed on
the free region of a dotted ball is, on the loops at a radius beyond that of the region that keep
outside the larger tubes, the combination of the linking numbers with the components by some
numbers.

## Main results

* `Canon.Link.IsOpenTubeFamily.exists_pushOffTubes`
* `Canon.Link.exists_eq_sum_linkingNumber_freeRegion`
-/

noncomputable section

open Set Metric Function Filter
open scoped Real Topology

namespace Canon.Link

variable {L : Link} {S : Finset (Fin L.numComponents)}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}

namespace IsOpenTubeFamily

/-- A tube is an open map. -/
theorem isOpenMap (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) : IsOpenMap (τ i) :=
  isOpenMap_iff_nhds_le.2 fun p =>
    have hd := ((h.smooth i).contDiffAt (x := p)).hasStrictFDerivAt (by simp)
    (hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (h.deriv_bijective i p).2)).ge

/-- A tube is continuous. -/
theorem continuous (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) : Continuous (τ i) :=
  (h.smooth i).continuous

/-- Tube points do not depend on the lift. -/
theorem apply_add_int (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) (t : ℝ) (z : ℂ)
    (k : ℤ) : τ i (t + k, z) = τ i (t, z) := by
  have := (show Periodic (fun t => τ i (t, z)) 1 from fun t => h.periodic i t z).int_mul k t
  simpa using this

/-- A closed tube is compact. -/
theorem isCompact_closedTube (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) (R : ℝ) :
    IsCompact (τ i '' (univ ×ˢ closedBall 0 R)) := by
  convert (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod (isCompact_closedBall (0 : ℂ) R)).image
    (h.continuous i) using 1
  refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
  rintro _ ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩
  exact ⟨(Int.fract t, z), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hz⟩, by
    rw [← h.apply_add_int i (Int.fract t) z ⌊t⌋, Int.fract_add_floor]⟩

/-- The complement of a link is mapped off the closed tubes of radius `R` around the components
outside `S`, and off the link, by the identity outside the tubes of radius `R + 2`. -/
theorem exists_pushOffTubes (h : L.IsOpenTubeFamily τ) (S : Finset (Fin L.numComponents)) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ J : C(↥L.complement, EuclideanSpace ℝ (Fin 3)), (∀ p, J p ∈ L.complement) ∧
      (∀ p, ∀ i ∉ S, ∀ t z, ‖z‖ ≤ R → J p ≠ τ i (t, z)) ∧
      ∀ p : ↥L.complement, (∀ i ∉ S, ∀ t z, ‖z‖ < R + 2 → p.1 ≠ τ i (t, z)) → J p = p := by
  classical
  let g : ℂ → ℂ := fun z => (max ‖z‖ (R + 1 + ‖z‖ / (R + 2)) / ‖z‖) • z
  have hgn : ∀ z : ℂ, z ≠ 0 → ‖g z‖ = max ‖z‖ (R + 1 + ‖z‖ / (R + 2)) := fun z hz => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]
  have hgR : ∀ z : ℂ, z ≠ 0 → R < ‖g z‖ := fun z hz => by
    rw [hgn z hz]
    refine lt_max_of_lt_right ?_
    have : 0 ≤ ‖z‖ / (R + 2) := by positivity
    linarith
  have hgid : ∀ z : ℂ, R + 2 ≤ ‖z‖ → g z = z := fun z hz => by
    have hz0 : ‖z‖ ≠ 0 := (by linarith : 0 < ‖z‖).ne'
    have hle : R + 1 + ‖z‖ / (R + 2) ≤ ‖z‖ := by
      have h1 : 1 ≤ ‖z‖ / (R + 2) := (one_le_div (by linarith)).2 hz
      have h2 : ‖z‖ = (R + 2) * (‖z‖ / (R + 2)) := by field_simp
      nlinarith
    simp only [g, max_eq_left hle, div_self hz0, one_smul]
  let J : ↥L.complement → EuclideanSpace ℝ (Fin 3) := fun p =>
    if hp : ∃ iq : Fin L.numComponents × (ℝ × ℂ), iq.1 ∉ S ∧ τ iq.1 iq.2 = p.1 then
      τ hp.choose.1 (hp.choose.2.1, g hp.choose.2.2) else p.1
  have hJτ : ∀ (p : ↥L.complement) (i : Fin L.numComponents) (t : ℝ) (z : ℂ), i ∉ S →
      τ i (t, z) = p.1 → J p = τ i (t, g z) := fun p i t z hi he => by
    have hp : ∃ iq : Fin L.numComponents × (ℝ × ℂ), iq.1 ∉ S ∧ τ iq.1 iq.2 = p.1 :=
      ⟨(i, t, z), hi, he⟩
    simp only [J, dif_pos hp]
    obtain ⟨hi', hz, k, hk⟩ := h.eq_imp _ _ _ _ (he.trans hp.choose_spec.2.symm)
    simp only at hz hk
    rw [← hi', ← hz, hk, h.apply_add_int]
  have hne : ∀ (p : ↥L.complement) (i : Fin L.numComponents) (t : ℝ) (z : ℂ),
      τ i (t, z) = p.1 → z ≠ 0 := fun p i t z he hz =>
    p.2 (mem_iUnion.2 ⟨i, t, by rw [← h.core, ← hz, he]⟩)
  have hgc : ContinuousOn g {z | z ≠ 0} :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => norm_ne_zero_iff.2 hz).smul
      continuousOn_id
  have hJc : Continuous J := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : ∃ iq : Fin L.numComponents × (ℝ × ℂ), iq.1 ∉ S ∧ τ iq.1 iq.2 = p.1
    · obtain ⟨⟨i, t, z⟩, hi, he⟩ := hp
      intro N hN
      have hA : ContinuousAt (fun q : ℝ × ℂ => τ i (q.1, g q.2)) (t, z) :=
        (h.continuous i).continuousAt.comp (continuousAt_fst.prodMk (ContinuousAt.comp
          (hgc.continuousAt (isOpen_ne.mem_nhds (hne p i t z he))) continuousAt_snd))
      rw [hJτ p i t z hi he] at hN
      obtain ⟨U, hU, hUo, htU⟩ := _root_.mem_nhds_iff.1 (hA hN)
      refine mem_map.2 (mem_of_superset
        ((((h.isOpenMap i) U hUo).preimage continuous_subtype_val).mem_nhds
        ⟨(t, z), htU, he⟩) ?_)
      rintro q ⟨⟨t', z'⟩, hq, he'⟩
      show J q ∈ N
      rw [hJτ q i t' z' hi he']
      exact hU hq
    · have hcl : ∀ i, IsClosed (τ i '' (univ ×ˢ closedBall 0 (R + 2))) := fun i =>
        (h.isCompact_closedTube i (R + 2)).isClosed
      have hev : ∀ᶠ q : ↥L.complement in 𝓝 p, J q = q.1 := by
        have hO : IsOpen (⋂ i ∈ Finset.univ \ S, (τ i '' (univ ×ˢ closedBall 0 (R + 2)))ᶜ) :=
          isOpen_biInter_finset fun i _ => (hcl i).isOpen_compl
        filter_upwards [(hO.preimage continuous_subtype_val).mem_nhds (mem_iInter₂.2
          fun i hi ⟨q, _, hq⟩ => hp ⟨(i, q), (Finset.mem_sdiff.1 hi).2, hq⟩)] with q hq
        by_cases hq' : ∃ iq : Fin L.numComponents × (ℝ × ℂ), iq.1 ∉ S ∧ τ iq.1 iq.2 = q.1
        · obtain ⟨⟨i, t, z⟩, hi, he⟩ := hq'
          have hz : R + 2 ≤ ‖z‖ := not_lt.1 fun hz => mem_iInter₂.1 hq i
            (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
            ⟨(t, z), ⟨trivial, mem_closedBall_zero_iff.2 hz.le⟩, he⟩
          rw [hJτ q i t z hi he, hgid z hz, he]
        · simp only [J, dif_neg hq']
      exact continuous_subtype_val.continuousAt.congr (hev.mono fun q hq => hq.symm)
  refine ⟨⟨J, hJc⟩, fun p => ?_, fun p i hi t z hz he => ?_, fun p hp => ?_⟩
  · show J p ∉ L.image
    by_cases hp : ∃ iq : Fin L.numComponents × (ℝ × ℂ), iq.1 ∉ S ∧ τ iq.1 iq.2 = p.1
    · obtain ⟨⟨i, t, z⟩, hi, he⟩ := hp
      intro hm
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
      rw [hJτ p i t z hi he, ← h.core] at hs
      have := (h.eq_imp j i _ _ hs).2.1
      exact (norm_pos_iff.1 (hR.trans_lt (hgR z (hne p i t z he)))) this.symm
    · simp only [J, dif_neg hp]; exact p.2
  · change J p = τ i (t, z) at he
    by_cases hp : ∃ iq : Fin L.numComponents × (ℝ × ℂ), iq.1 ∉ S ∧ τ iq.1 iq.2 = p.1
    · obtain ⟨⟨j, t', z'⟩, hj, he'⟩ := hp
      rw [hJτ p j t' z' hj he'] at he
      have := (h.eq_imp j i _ _ he).2.1
      simp only at this
      linarith [this ▸ hgR z' (hne p j t' z' he')]
    · simp only [J, dif_neg hp] at he
      exact hp ⟨(i, t, z), hi, he.symm⟩
  · show J p = p.1
    by_cases hp' : ∃ iq : Fin L.numComponents × (ℝ × ℂ), iq.1 ∉ S ∧ τ iq.1 iq.2 = p.1
    · obtain ⟨⟨i, t, z⟩, hi, he⟩ := hp'
      rw [hJτ p i t z hi he, hgid z (not_lt.1 fun hz => hp i hi t z hz he.symm), he]
    · simp only [J, dif_neg hp']

end IsOpenTubeFamily

/-- A cochain closed on a free region combines, on loops far from the undotted components, the
linking numbers with the components. -/
theorem exists_eq_sum_linkingNumber_freeRegion (hτ : L.IsOpenTubeFamily τ) {ε ρ R ρ' : ℝ}
    (hρ : (√2)⁻¹ ≤ ρ) (hρ' : ρ' ∈ Ioo ρ 1) (hR : 0 ≤ R)
    {G : SingularSimplex ↥(L.dottedBall S Δ) 1 → ℝ}
    (hG : IsClosedOn G (L.freeRegion S τ Δ ε ρ R)) :
    ∃ d : Fin L.numComponents → ℝ,
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ l, AreDisjointLoops γ (L.curve l)),
        Continuous γ → Periodic γ 1 →
        (∀ i ∉ S, ∀ t s z, ‖z‖ < R + 2 → γ t ≠ τ i (s, z)) →
        ∀ p : C(Circle, ↥(L.dottedBall S Δ)),
          (∀ t : ℝ, (p (Circle.exp (2 * π * t))).1 = ρ' • (toSphereThree (γ t)).1) →
            G (circleEdge p) = ∑ l, (Canon.linkingNumber (hγ l) : ℝ) * d l := by
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := hτ.exists_pushOffTubes S hR
  have h0 : (1 / 2 : ℝ) < ρ' := (half_lt.trans_le hρ).trans hρ'.1
  let Φ : C(↥L.complement, ↥(L.dottedBall S Δ)) :=
    ⟨fun q => ⟨ρ' • (toSphereThree (J q)).1,
        smul_toSphereThree_mem_dottedBall ⟨h0, hρ'.2⟩ (hJ1 q)⟩,
      ((continuous_subtype_val.comp (continuous_toSphereThree.comp J.continuous)).const_smul
        ρ').subtype_mk _⟩
  have hΦ : range Φ ⊆ L.freeRegion S τ Δ ε ρ R := by
    rintro _ ⟨q, rfl⟩
    refine Or.inr ⟨?_, ?_⟩
    · show ρ < ‖ρ' • (toSphereThree (J q)).1‖
      rw [norm_smul_toSphereThree (by linarith)]
      exact hρ'.1
    · rintro ⟨i, hi, t, z, hz, s, hs, he⟩
      exact hJ2 q i hi t z hz (smul_toSphereThree_inj (by linarith)
        (le_trans (by positivity) hs.1) he).2
  obtain ⟨d, hd⟩ := L.exists_eq_sum_linkingNumber_of_isClosedOn (ContinuousMap.id ↥L.complement)
    (hG.comp_of_range_subset Φ hΦ)
  refine ⟨d, fun γ hγ hc hp hout p hpe => ?_⟩
  have hmem : ∀ t, γ t ∈ L.complement := fun t hm => by
    obtain ⟨l, s, hs⟩ := mem_iUnion.1 hm
    exact (hγ l).apply_ne t s hs.symm
  obtain ⟨g, hg⟩ := SpinBall.exists_continuousMap_circle (S := Unit) (Y := ↥L.complement)
    ⟨fun x => ⟨γ x.2, hmem x.2⟩, (hc.comp continuous_snd).subtype_mk _⟩
    fun _ t => Subtype.ext (hp t)
  let q : C(Circle, ↥L.complement) := g.comp ⟨fun z => ((), z), by fun_prop⟩
  have hq : ∀ t h, q (Circle.exp (2 * π * t)) = ⟨γ t, h⟩ := fun t _ => hg _ t
  have he : circleEdge p = Φ.comp (circleEdge q) := by
    refine ContinuousMap.ext fun s => Subtype.ext ?_
    show (p (Circle.exp (2 * π * s.1 1))).1 = ρ' • (toSphereThree (J (q _))).1
    rw [hpe]
    exact congrArg (fun v => ρ' • (toSphereThree v).1) ((congrArg J (hq (s.1 1) (hmem _))).trans
      (hJ3 ⟨γ _, hmem _⟩ fun i hi t z hz => hout i hi _ t z hz)).symm
  rw [he]
  exact hd γ hγ hc hp q fun t h => hq t h

end Canon.Link

end
