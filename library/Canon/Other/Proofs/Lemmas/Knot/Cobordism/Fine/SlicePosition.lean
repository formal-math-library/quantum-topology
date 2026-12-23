import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Regular
import Canon.Other.Proofs.Knot.Cobordism.Elementary

/-!
# General position of a slice and sweeps of moving links

A slice projects in general position over a set where the projected link does. A part of a moving
link of slices is a sweep.

## Main results

* `LinkCobordism.IsSliceAt.isGenericOver`, `LinkCobordism.IsGenericOver.congr`;
* `LinkCobordism.IsSliceFamily.exists_sweep`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {t : ℝ} {L : Link} {U : Set (ℝ × ℝ)}

/-- A slice is in general position over a set where its projection is immersed, crosses itself
transversally and has no triple point. -/
theorem IsSliceAt.isGenericOver (h : T.IsSliceAt t L)
    (himm : ∀ i s, L.shadow i s ∈ U → deriv (L.shadow i) s ≠ 0)
    (htr : ∀ p q, ¬ SameParam p q → L.shadow p.1 p.2 = L.shadow q.1 q.2 → L.shadow p.1 p.2 ∈ U →
      Link.planeCross (deriv (L.shadow p.1) p.2) (deriv (L.shadow q.1) q.2) ≠ 0)
    (hthree : ∀ p q r, L.shadow p.1 p.2 = L.shadow q.1 q.2 →
      L.shadow p.1 p.2 = L.shadow r.1 r.2 → L.shadow p.1 p.2 ∈ U →
      SameParam p q ∨ SameParam p r ∨ SameParam q r) :
    T.IsGenericOver t U := by
  have hpt : ∀ p ∈ T.carrier, p.2 = t → ∃ i s, p = (L.curve i s, t) := fun p hp hpt => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 (h.1.subset (show (p.1, t) ∈ T.carrier from hpt ▸ hp))
    exact ⟨i, s, Prod.ext hs.symm hpt⟩
  have hsame : ∀ p q : Fin L.numComponents × ℝ, SameParam p q →
      ((L.curve p.1 p.2, t) : SpaceTime) = (L.curve q.1 q.2, t) := fun p q hpq => by
    rw [L.curve_eq_of_sameParam hpq]
  have hds : ∀ i s, deriv (L.shadow i) s = shadowPoint (deriv (L.curve i) s, 0) := fun i s => by
    have hd := ((L.smooth i).differentiable (by simp) s).hasDerivAt
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd)).deriv
  -- a horizontal tangent vector is a multiple of the velocity
  have hhor : ∀ i s, ¬ T.IsCriticalPoint (L.curve i s, t) ∧
      ∀ v ∈ tangentSpan T.carrier (L.curve i s, t), v.2 = 0 →
        ∃ c : ℝ, v = c • ((deriv (L.curve i) s, 0) : SpaceTime) := fun i s => by
    obtain ⟨w, hw, hpos⟩ := h.2 i s
    obtain ⟨hwS, hvS⟩ := mem_tangentSpan_of_isPositiveFrame T hpos
    refine ⟨fun hc => hw.ne' (hc.2 w hwS), fun v hv hv2 => ?_⟩
    rw [← T.span_pair_eq_tangentSpan hpos, Submodule.mem_span_pair] at hv
    obtain ⟨x, y, rfl⟩ := hv
    obtain rfl : x = 0 := by simpa [hw.ne'] using hv2
    exact ⟨y, by simp⟩
  have hsh : ∀ i s, shadowPoint ((L.curve i s, t) : SpaceTime) = L.shadow i s := fun i s => rfl
  refine ⟨fun p ⟨hp, hp2, hpU⟩ => ?_, fun p ⟨hp, hp2, hpU⟩ q ⟨hq, hq2, _⟩ he hne => ?_,
    fun p ⟨hp, hp2, hpU⟩ q ⟨hq, hq2, _⟩ r ⟨hr, hr2, _⟩ he he' => ?_⟩
  · obtain ⟨i, s, rfl⟩ := hpt p hp hp2
    refine ⟨(hhor i s).1, fun v hv hv2 hv0 => ?_⟩
    obtain ⟨c, rfl⟩ := (hhor i s).2 v hv hv2
    have h0 : c • deriv (L.shadow i) s = 0 := by
      rw [hds]
      simpa [shadowPoint] using hv0
    rw [(smul_eq_zero.1 h0).resolve_right (himm i s hpU), zero_smul]
  · obtain ⟨i, s, rfl⟩ := hpt p hp hp2
    obtain ⟨j, u, rfl⟩ := hpt q hq hq2
    intro v hv w hw hv2 hw2 hcr
    obtain ⟨c, rfl⟩ := (hhor i s).2 v hv hv2
    obtain ⟨d, rfl⟩ := (hhor j u).2 w hw hw2
    have hX := htr (i, s) (j, u) (fun hsp => hne (hsame (i, s) (j, u) hsp)) he hpU
    have hmul : c * d * Link.planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) u) = 0 := by
      rw [hds, hds]
      simp only [shadowPoint, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul,
        Link.planeCross] at hcr ⊢
      linear_combination hcr
    rcases mul_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hX) with rfl | rfl <;> simp
  · obtain ⟨i, s, rfl⟩ := hpt p hp hp2
    obtain ⟨j, u, rfl⟩ := hpt q hq hq2
    obtain ⟨k, v, rfl⟩ := hpt r hr hr2
    exact (hthree (i, s) (j, u) (k, v) he he' hpU).imp (hsame (i, s) (j, u))
      (Or.imp (hsame (i, s) (k, v)) (hsame (j, u) (k, v)))

/-- General position depends on the surface near the points of the slice only. -/
theorem IsGenericOver.congr_of_isOpen {T' : LinkCobordism K₀ K₁} (h : T.IsGenericOver t U)
    {W : Set SpaceTime} (hW : IsOpen W) (hmem : ∀ z, z.2 = t → shadowPoint z ∈ U → z ∈ W)
    (heq : ∀ z ∈ W, (z ∈ T'.carrier ↔ z ∈ T.carrier)) : T'.IsGenericOver t U := by
  have hspan : ∀ z, z.2 = t → shadowPoint z ∈ U →
      tangentSpan T'.carrier z = tangentSpan T.carrier z :=
    fun z hz hz' => congrArg (Submodule.span ℝ) <| tangentConeAt_congr <|
      nhdsWithin_eq_iff_eventuallyEq.2 <| eventuallyEq_set.2 <|
        eventually_of_mem (hW.mem_nhds (hmem z hz hz')) heq
  obtain ⟨h1, h2, h3⟩ := h
  have hX : ∀ {p : SpaceTime}, p ∈ {p ∈ T'.carrier | p.2 = t ∧ shadowPoint p ∈ U} →
      p ∈ {p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ U} := fun ⟨hp, ht, hpU⟩ =>
    ⟨(heq _ (hmem _ ht hpU)).1 hp, ht, hpU⟩
  refine ⟨fun p hp => ?_, fun p hp q hq he hne => ?_,
    fun p hp q hq r hr => h3 p (hX hp) q (hX hq) r (hX hr)⟩
  · obtain ⟨ha, hb⟩ := h1 p (hX hp)
    refine ⟨fun hc => ha ⟨(hX hp).1, ?_⟩, ?_⟩
    · rw [← hspan p hp.2.1 hp.2.2]
      exact hc.2
    · rw [HasNoVerticalTangent, hspan p hp.2.1 hp.2.2]
      exact hb
  · rw [CrossesAt, hspan p hp.2.1 hp.2.2, hspan q hq.2.1 hq.2.2]
    exact h2 p (hX hp) q (hX hq) he hne

/-- General position over an open set depends on the surface over it only. -/
theorem IsGenericOver.congr {T' : LinkCobordism K₀ K₁} (h : T.IsGenericOver t U) (hU : IsOpen U)
    (heq : ∀ z, shadowPoint z ∈ U → (z ∈ T'.carrier ↔ z ∈ T.carrier)) :
    T'.IsGenericOver t U :=
  h.congr_of_isOpen (hU.preimage (by unfold shadowPoint; fun_prop)) (fun _ _ hz => hz) heq

/-- A part of a moving link of slices is a sweep whose members are slices of it. -/
theorem IsSliceFamily.exists_sweep {a b : ℝ} {F : CurveFamily} (hF : T.IsSliceFamily a b F)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hss' : s ≤ s') :
    ∃ γ : T.Sweep (a + s * (b - a)) (a + s' * (b - a)) (F.link hs) (F.link hs'),
      ∀ τ ∈ Icc (a + s * (b - a)) (a + s' * (b - a)),
        ∃ σ, ∃ hσ : σ ∈ Icc (0 : ℝ) 1, σ ∈ Icc s s' ∧ γ.link τ = F.link hσ := by
  have hab : 0 < b - a := sub_pos.2 hF.1
  let p : ℝ → Icc (0 : ℝ) 1 := fun τ => projIcc 0 1 zero_le_one ((τ - a) / (b - a))
  have hp : Continuous p := continuous_projIcc.comp (by fun_prop)
  have hpτ : ∀ τ ∈ Icc (a + s * (b - a)) (a + s' * (b - a)),
      (p τ).1 = (τ - a) / (b - a) ∧ (p τ).1 ∈ Icc s s' := fun τ hτ => by
    have h₁ : s ≤ (τ - a) / (b - a) := by rw [le_div_iff₀ hab]; linarith [hτ.1]
    have h₂ : (τ - a) / (b - a) ≤ s' := by rw [div_le_iff₀ hab]; linarith [hτ.2]
    have e : (p τ).1 = (τ - a) / (b - a) := by
      simp [p, projIcc_of_mem _ (show (τ - a) / (b - a) ∈ Icc (0 : ℝ) 1 from
        ⟨hs.1.trans h₁, h₂.trans hs'.2⟩)]
    exact ⟨e, e.symm ▸ ⟨h₁, h₂⟩⟩
  have hpe : ∀ σ, ∀ hσ : σ ∈ Icc (0 : ℝ) 1, p (a + σ * (b - a)) = ⟨σ, hσ⟩ := fun σ hσ => by
    simp [p, hab.ne', projIcc_of_mem _ hσ]
  let C : Fin F.numComponents → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i q =>
    !₂[(F.plane i q).1, (F.plane i q).2, F.height i q]
  have hC : ∀ i, ContDiff ℝ ∞ (C i) := fun i => by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [(F.contDiff_plane i).fst, (F.contDiff_plane i).snd, F.contDiff_height i]
  have hcurve : ∀ (i : Fin F.numComponents) (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (x : Icc (0 : ℝ) 1)
      (u : ℝ), x = ⟨σ, hσ⟩ → (F.link x.2).curve i u = (F.link hσ).curve i u := by
    rintro i σ hσ x u rfl
    rfl
  have hpair : Continuous fun q : ℝ × ℝ => ((p q.1).1, q.2) :=
    (continuous_subtype_val.comp (hp.comp continuous_fst)).prodMk continuous_snd
  refine ⟨{
    le := by nlinarith
    link := fun τ => F.link (p τ).2
    component := fun _ => Equiv.refl (Fin F.numComponents)
    final := Equiv.refl _
    start_eq := fun i u => hcurve i s hs _ u (hpe s hs)
    final_eq := fun i => ⟨CircleReparam.id, fun u => (hcurve i s' hs' _ u (hpe s' hs')).symm⟩
    continuousOn := fun i => ((hC i).continuous.comp hpair).continuousOn
    continuousOn_deriv := fun i => (((contDiff_partialParam (hC i)).continuous.comp hpair).congr
      fun q => (hasDerivAt_param ((hC i).differentiable (by simp) _)).deriv.symm).continuousOn
    isSliceAt := fun τ hτ => by
      convert hF.2 _ (p τ).2 using 1
      rw [(hpτ τ hτ).1, div_mul_cancel₀ _ hab.ne']
      ring }, fun τ hτ => ⟨_, (p τ).2, (hpτ τ hτ).2, rfl⟩⟩

end Canon.LinkCobordism
