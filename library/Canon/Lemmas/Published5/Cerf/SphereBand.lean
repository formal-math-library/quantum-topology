/-
Bands and band sums in the unit sphere of four-space.
-/
import Canon.Lemmas.HandleCalculus.KirbyMove.BandSlide
import Canon.Lemmas.RibbonGraph.Cutoff
import Mathlib.Analysis.Convex.Topology

/-!
# Bands in the unit sphere

A smooth map into four-space that takes a compact convex set into the unit sphere agrees there with
a smooth map into the sphere.  So band sums of knots in the sphere may be checked in four-space.
We also show that a band sum runs along each of its two knots in one direction, and that this
direction is kept in a family of band sums.

## Main results

* `Published5.Cerf.Ball.exists_contMDiff_sphere`: smooth maps into the sphere.
* `Published5.Cerf.Ball.isBandSum_sphere`: band sums in the sphere.
* `Published5.Cerf.Ball.exists_codirected_left`, `Published5.Cerf.Ball.exists_codirected_right`: a
  band sum runs along its two knots in one direction.
* `Published5.Cerf.Ball.exists_sign`: the direction is kept in a family.
-/

open Manifold Metric Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Published5.Cerf.Ball

/-! ### Maps into the sphere -/

/-- A smooth map that is the identity on a compact convex set and takes its values in a given
neighbourhood of it. -/
theorem exists_contDiff_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ τ : E → E, ContDiff ℝ ∞ τ ∧ (∀ p ∈ K, τ p = p) ∧ ∀ p, τ p ∈ U := by
  obtain ⟨c, hcK⟩ := hne
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨χ, hχ, h01, h1, h0⟩ := exists_contDiff_one_nhds_of_subset_interior
    (t := thickening δ K) hK.isClosed
    (by rw [isOpen_thickening.interior_eq]; exact self_subset_thickening hδ K)
  refine ⟨fun p => c + χ p • (p - c), ?_, fun p hp => ?_, fun p => ?_⟩
  · exact contDiff_const.add (hχ.smul (contDiff_id.sub contDiff_const))
  · have h := subset_of_mem_nhdsSet h1 hp
    show c + χ p • (p - c) = p
    rw [show χ p = 1 from h, one_smul, add_sub_cancel]
  · by_cases hp : p ∈ thickening δ K
    · exact hδU ((hc.thickening δ).add_smul_sub_mem (self_subset_thickening hδ K hcK) hp (h01 p))
    · simp only [h0 p hp, zero_smul, add_zero]
      exact hKU hcK

/-- A smooth map into four-space that takes a compact convex set into the unit sphere agrees on
this set with a smooth map into the sphere. -/
theorem exists_contMDiff_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) {b : E → EuclideanSpace ℝ (Fin 4)} (hb : ContDiff ℝ ∞ b)
    (h1 : ∀ p ∈ K, ‖b p‖ = 1) :
    ∃ b' : E → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ b' ∧
      ∀ p ∈ K, (b' p : EuclideanSpace ℝ (Fin 4)) = b p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨τ, hτ, hτK, hτU⟩ := exists_contDiff_eq_self hK hc hne
    (isOpen_compl_singleton.preimage hb.continuous : IsOpen (b ⁻¹' {0}ᶜ)) fun p hp h => by
      have := h1 p hp
      rw [show b p = 0 from h, norm_zero] at this
      exact zero_ne_one this
  have h0 : ∀ p, b (τ p) ≠ 0 := hτU
  have hbτ : ContDiff ℝ ∞ fun p => b (τ p) := hb.comp hτ
  have hn : ContDiff ℝ ∞ fun p => ‖b (τ p)‖⁻¹ • b (τ p) :=
    ((hbτ.norm ℝ h0).inv fun p => norm_ne_zero_iff.2 (h0 p)).smul hbτ
  refine ⟨_, ContMDiff.codRestrict_sphere hn.contMDiff fun p => ?_, fun p hp => ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 p))]
  · show ‖b (τ p)‖⁻¹ • b (τ p) = b p
    rw [hτK p hp, h1 p hp, inv_one, one_smul]

/-! ### Band sums -/

/-- Two smooth maps that agree on a convex set with interior points have the same derivative
there. -/
theorem fderiv_eq_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : Convex ℝ K) (hi : (interior K).Nonempty) {b c : E → EuclideanSpace ℝ (Fin 4)}
    (hb : Differentiable ℝ b) (hc : Differentiable ℝ c) (h : ∀ p ∈ K, c p = b p) {p : E}
    (hp : p ∈ K) : fderiv ℝ c p = fderiv ℝ b p :=
  (uniqueDiffOn_convex hK hi p hp).eq ((hc p).hasFDerivAt.hasFDerivWithinAt)
    (((hb p).hasFDerivAt.hasFDerivWithinAt).congr (fun q hq => h q hq) (h p hp))

/-- If a map into the sphere agrees on a convex set with a map into four-space that is immersed
there, then it is immersed there itself. -/
theorem mfderiv_injective_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    {b : E → EuclideanSpace ℝ (Fin 4)} {b' : E → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ b)
    (hb' : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ b')
    (hbb' : ∀ p ∈ K, (b' p : EuclideanSpace ℝ (Fin 4)) = b p) {p : E} (hp : p ∈ K)
    (h : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) b p)) :
    Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 3) b' p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun p => (b' p : EuclideanSpace ℝ (Fin 4)) := contMDiff_coe_sphere.comp hb'
  have hchain : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun p => (b' p : EuclideanSpace ℝ (Fin 4))) p = _ :=
    mfderiv_comp p
      (g := ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)))
      (contMDiff_coe_sphere.contMDiffAt.mdifferentiableAt one_ne_zero)
      (hb'.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h hchain
  rw [fderiv_eq_of_convex hK hi ((contMDiff_iff_contDiff.1 hb).differentiable (by simp))
    ((contMDiff_iff_contDiff.1 hc).differentiable (by simp)) hbb' hp] at hchain
  rw [hchain] at h
  exact Function.Injective.of_comp h

/-- The closed unit square has interior points. -/
theorem nonempty_interior_square : (interior (Icc (0 : ℝ × ℝ) 1)).Nonempty := by
  have h : interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Ioo 0 1 ×ˢ Ioo 0 1 := by
    rw [interior_prod_eq, interior_Icc]
  rw [Icc_prod_Icc] at h
  exact ⟨(1 / 2, 1 / 2), h.ge ⟨by norm_num, by norm_num⟩⟩

/-- Band sums of knots in the unit sphere of four-space may be checked in four-space. -/
theorem isBandSum_sphere {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
    {b' : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hb' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b')
    (hbb' : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, (b' p : EuclideanSpace ℝ (Fin 4)) = b p)
    {K₁ K₂ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L₁ L₂ L : Knot.Link (𝓡 4) (EuclideanSpace ℝ (Fin 4)) 1}
    (h₁ : ∀ x, x ∈ K₁.carrier ↔ (x : EuclideanSpace ℝ (Fin 4)) ∈ L₁.carrier)
    (h₂ : ∀ x, x ∈ K₂.carrier ↔ (x : EuclideanSpace ℝ (Fin 4)) ∈ L₂.carrier)
    (h₃ : ∀ x, x ∈ K.carrier ↔ (x : EuclideanSpace ℝ (Fin 4)) ∈ L.carrier)
    (h : Kirby.IsBandSum b L₁ L₂ L) : Kirby.IsBandSum b' K₁ K₂ K := by
  obtain ⟨⟨hs, hi, hm, hL₁, hL₂⟩, hd, hsub, hd₁, hd₂, hav⟩ := h
  -- an open edge of the band
  have hedge : ∀ c : ℝ, c ∈ Icc (0 : ℝ) 1 → ∀ q : ℝ × ℝ, q.1 = c → q.2 ∈ Ioo (0 : ℝ) 1 →
      q ∈ Icc (0 : ℝ × ℝ) 1 := fun c hc q h1 h2 =>
    ⟨⟨h1 ▸ hc.1, h2.1.le⟩, ⟨h1 ▸ hc.2, h2.2.le⟩⟩
  have himg : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈ b' '' {q | q.1 = c ∧ q.2 ∈ Ioo 0 1} ↔
        (x : EuclideanSpace ℝ (Fin 4)) ∈ b '' {q | q.1 = c ∧ q.2 ∈ Ioo 0 1} := by
    intro c hc x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (hbb' q (hedge c hc q hq.1 hq.2)).symm⟩
    · rintro ⟨q, hq, hqx⟩
      exact ⟨q, hq, Subtype.ext ((hbb' q (hedge c hc q hq.1 hq.2)).trans hqx)⟩
  refine ⟨⟨hb', fun p hp q hq hpq => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact hi hp hq ((hbb' p hp).symm.trans ((congrArg Subtype.val hpq).trans (hbb' q hq)))
  · exact mfderiv_injective_of_convex (convex_Icc _ _) nonempty_interior_square hs hb' hbb' hp
      (hm p hp)
  · rw [h₁, hbb' p hp]
    exact hL₁ p hp
  · rw [h₂, hbb' p hp]
    exact hL₂ p hp
  · rw [Set.disjoint_left] at hd ⊢
    exact fun x hx hx' => hd ((h₁ x).1 hx) ((h₂ x).1 hx')
  · intro x hx
    rcases hsub ((h₃ x).1 hx) with (h | ⟨p, hp, hpx⟩) | h
    · exact Or.inl (Or.inl ((h₁ x).2 h))
    · exact Or.inl (Or.inr ⟨p, hp, Subtype.ext ((hbb' p hp).trans hpx)⟩)
    · exact Or.inr ((h₂ x).2 h)
  · rintro x ⟨hx, hx'⟩
    exact (h₃ x).2 (hd₁ ⟨(h₁ x).1 hx, fun h => hx' ((himg 0 (by simp) x).2 h)⟩)
  · rintro x ⟨hx, hx'⟩
    exact (h₃ x).2 (hd₂ ⟨(h₂ x).1 hx, fun h => hx' ((himg 1 (by simp) x).2 h)⟩)
  · rw [Set.disjoint_left] at hav ⊢
    rintro x hx ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hq : q ∈ Icc (0 : ℝ × ℝ) 1 := by
      rcases hq1 with h | h
      · exact hedge 0 (by simp) q h hq2
      · exact hedge 1 (by simp) q h hq2
    exact hav ((h₃ _).1 hx) ⟨q, ⟨hq1, hq2⟩, (hbb' q hq).symm⟩

/-! ### Directions -/

/-- The velocity of a knot in the sphere as a vector of four-space. -/
theorem deriv_coe_knot (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℝ) :
    deriv (fun s => (K 0 s : EuclideanSpace ℝ (Fin 4))) t =
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (K 0 t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) t (1 : ℝ)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  exact congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) => φ 1)
    (mfderiv_comp t (g := ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4))) (contMDiff_coe_sphere.contMDiffAt.mdifferentiableAt one_ne_zero)
      ((K.contMDiff 0).mdifferentiableAt (by simp)))

/-- The velocity of a knot in the sphere is not zero. -/
theorem deriv_coe_knot_ne_zero
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℝ) :
    deriv (fun s => (K 0 s : EuclideanSpace ℝ (Fin 4))) t ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [deriv_coe_knot]
  exact fun h => K.mfderiv_ne_zero 0 t (ContinuousLinearMap.ext_ring
    (injective_mvfderiv_subtypeVal_sphere (K 0 t) (h.trans (map_zero _).symm)))

/-- If a knot is codirected with another one or its reverse, then the scalar products of the
velocities at the common points have one sign. -/
theorem inner_pos_of_codirected
    {K K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {δ : Bool}
    (h : Kirby.Codirected K (K₁.reorient fun _ => δ)) {s t : ℝ} (hst : K 0 s = K₁ 0 t) :
    0 < (bif δ then (-1 : ℝ) else 1) * ⟪deriv (fun s => (K 0 s : EuclideanSpace ℝ (Fin 4))) s,
      deriv (fun s => (K₁ 0 s : EuclideanSpace ℝ (Fin 4))) t⟫ := by
  set K₁' := K₁.reorient fun _ => δ with hK₁'
  have hflip : ∀ t, K₁' 0 t = K₁ 0 (Knot.Link.flip δ t) := fun _ => rfl
  have hpt : K 0 s = K₁' 0 (Knot.Link.flip δ t) := by
    rw [hflip, Knot.Link.flip_flip, hst]
  obtain ⟨c, hc, hv⟩ := h s (Knot.Link.flip δ t) hpt
  have h1 : deriv (fun s => (K 0 s : EuclideanSpace ℝ (Fin 4))) s =
      c • deriv (fun s => (K₁' 0 s : EuclideanSpace ℝ (Fin 4))) (Knot.Link.flip δ t) := by
    rw [deriv_coe_knot, deriv_coe_knot, hv, ← hpt]
    exact map_smul _ c _
  have h2 : deriv (fun s => (K₁' 0 s : EuclideanSpace ℝ (Fin 4))) (Knot.Link.flip δ t) =
      (bif δ then (-1 : ℝ) else 1) • deriv (fun s => (K₁ 0 s : EuclideanSpace ℝ (Fin 4))) t := by
    cases δ
    · exact (one_smul ℝ _).symm
    · show deriv (fun s => (K₁ 0 (-s) : EuclideanSpace ℝ (Fin 4))) (-t) = _
      rw [deriv_comp_neg (fun s => (K₁ 0 s : EuclideanSpace ℝ (Fin 4))), neg_neg]
      exact (neg_one_smul ℝ _).symm
  rw [h1, h2, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
  have h3 : 0 < ‖deriv (fun s => (K₁ 0 s : EuclideanSpace ℝ (Fin 4))) t‖ ^ 2 := by
    have := deriv_coe_knot_ne_zero K₁ t
    positivity
  cases δ <;> simpa using mul_pos hc h3

/-- A band sum runs along an edge of its band in one direction. -/
theorem exists_codirected_edge {b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K₁ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x : ℝ}
    (hx : x = 0 ∨ x = 1) (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b) (hi : InjOn b (Icc 0 1))
    (h₁ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ K₁.carrier ↔ p.1 = x)
    (h₂ : K₁.carrier \ b '' {p | p.1 = x ∧ p.2 ∈ Ioo 0 1} ⊆ K.carrier)
    (h₃ : Disjoint K.carrier (b '' {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Ioo 0 1})) :
    ∃ δ : Bool, Kirby.Codirected K (K₁.reorient fun _ => δ) := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
  have hedge : b '' {p | p.1 = x ∧ p.2 ∈ Ioo (0 : ℝ) 1} = (fun t => b (x, t)) '' Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨q.2, hq2, by rw [← hq1]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(x, t), ⟨rfl, ht⟩, rfl⟩
  rw [hedge, Kirby.carrier_knot K₁, Kirby.carrier_knot K] at h₂
  obtain ⟨δ, hδ⟩ := HandleCalculus.exists_codirected (K := K) (K₁ := K₁) (e := fun t => b (x, t))
    (hb.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht t' ht' he => (Prod.mk.inj (hi ⟨⟨hx'.1, ht.1⟩, hx'.2, ht.2⟩
      ⟨⟨hx'.1, ht'.1⟩, hx'.2, ht'.2⟩ he)).2)
    (fun t ht => Kirby.carrier_knot K₁ ▸ (h₁ (x, t) ⟨⟨hx'.1, ht.1⟩, hx'.2, ht.2⟩).2 rfl) h₂ (by
      rw [← Kirby.carrier_knot K]
      refine h₃.mono_right ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩)
  exact ⟨δ, hδ _ fun _ => rfl⟩

/-- A band sum runs along its first knot in one direction. -/
theorem exists_codirected_left {b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K₁ K₂ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Kirby.IsBandSum b K₁ K₂ K) : ∃ δ : Bool, Kirby.Codirected K (K₁.reorient fun _ => δ) :=
  exists_codirected_edge (.inl rfl) h.1.1 h.1.2.1 h.1.2.2.2.1 h.2.2.2.1 h.2.2.2.2.2

/-- A band sum runs along its second knot in one direction. -/
theorem exists_codirected_right {b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K₁ K₂ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Kirby.IsBandSum b K₁ K₂ K) : ∃ δ : Bool, Kirby.Codirected K (K₂.reorient fun _ => δ) :=
  exists_codirected_edge (.inr rfl) h.1.1 h.1.2.1 h.1.2.2.2.2 h.2.2.2.2.1 h.2.2.2.2.2

/-- **The direction is kept in a family.**  Let `A (·, u)` and `B (·, u)`, `0 ≤ u ≤ 1`, be smooth
families of closed curves that meet for every `u`.  If for every `u` the velocities at the common
points have scalar products of one sign, this sign does not depend on `u`. -/
theorem exists_sign {A B : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (pA : ∀ t u, A (t + 2 * Real.pi, u) = A (t, u))
    (pB : ∀ t u, B (t + 2 * Real.pi, u) = B (t, u))
    (hmeet : ∀ u ∈ Icc (0 : ℝ) 1, ∃ s t, B (s, u) = A (t, u))
    (hdir : ∀ u ∈ Icc (0 : ℝ) 1, ∃ σ : ℝ, ∀ s t, B (s, u) = A (t, u) →
      0 < σ * ⟪deriv (fun s => B (s, u)) s, deriv (fun t => A (t, u)) t⟫) :
    ∃ δ : Bool, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, B (s, u) = A (t, u) →
      0 < (bif δ then (-1 : ℝ) else 1) *
        ⟪deriv (fun s => B (s, u)) s, deriv (fun t => A (t, u)) t⟫ := by
  have hder : ∀ {C : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}, ContDiff ℝ ∞ C → ∀ t u,
      deriv (fun t => C (t, u)) t = fderiv ℝ C (t, u) (1, 0) := fun {C} hC t u =>
    (((hC.differentiable (by simp)) (t, u)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))).deriv
  set g : ℝ × ℝ × ℝ → ℝ := fun p =>
    ⟪fderiv ℝ B (p.2.1, p.1) (1, 0), fderiv ℝ A (p.2.2, p.1) (1, 0)⟫ with hg
  have hgc : Continuous g := by
    have h1 : Continuous fun p : ℝ × ℝ × ℝ => fderiv ℝ B (p.2.1, p.1) (1, 0) :=
      ((hB.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    have h2 : Continuous fun p : ℝ × ℝ × ℝ => fderiv ℝ A (p.2.2, p.1) (1, 0) :=
      ((hA.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    exact h1.inner h2
  simp only [hder hA, hder hB] at hdir ⊢
  -- common points with parameters between `0` and `2π`
  have hper : ∀ {C : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}, ContDiff ℝ ∞ C →
      (∀ t u, C (t + 2 * Real.pi, u) = C (t, u)) → ∀ t u, ∃ t' ∈ Icc (0 : ℝ) (2 * Real.pi),
        C (t', u) = C (t, u) ∧ fderiv ℝ C (t', u) (1, 0) = fderiv ℝ C (t, u) (1, 0) := by
    intro C hC hp t u
    obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    have h := ThinTube.fderiv_add_int_mul (Φ := C) hp t' m u
    exact ⟨t', Ico_subset_Icc_self ht', (ThinTube.apply_add_int_mul hp t' m u).symm, by rw [h]⟩
  set D : ℝ → Set (ℝ × ℝ × ℝ) := fun σ => (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ
    Icc 0 (2 * Real.pi)) ∩ {p | B (p.2.1, p.1) = A (p.2.2, p.1) ∧ 0 ≤ σ * g p} with hD
  have hcl : ∀ σ, IsClosed (Prod.fst '' D σ) := fun σ => by
    refine (IsCompact.image ?_ continuous_fst).isClosed
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
    refine (isClosed_eq (hB.continuous.comp (by fun_prop)) (hA.continuous.comp (by fun_prop))).inter
      (isClosed_le continuous_const (continuous_const.mul hgc))
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t σ, B (s, u) = A (t, u) →
      0 ≤ σ * ⟪fderiv ℝ B (s, u) (1, 0), fderiv ℝ A (t, u) (1, 0)⟫ → u ∈ Prod.fst '' D σ := by
    intro u hu s t σ h1 h2
    obtain ⟨s', hs', hs1, hs2⟩ := hper hB pB s u
    obtain ⟨t', ht', ht1, ht2⟩ := hper hA pA t u
    refine ⟨(u, s', t'), ⟨⟨hu, hs', ht'⟩, ?_, ?_⟩, rfl⟩
    · show B (s', u) = A (t', u)
      rw [hs1, ht1, h1]
    · show 0 ≤ σ * ⟪fderiv ℝ B (s', u) (1, 0), fderiv ℝ A (t', u) (1, 0)⟫
      rwa [hs2, ht2]
  by_contra hcon
  push Not at hcon
  obtain ⟨u₁, hu₁, s₁, t₁, h₁, h₁'⟩ := hcon false
  obtain ⟨u₂, hu₂, s₂, t₂, h₂, h₂'⟩ := hcon true
  -- the interval would be the union of two disjoint closed sets
  obtain ⟨u, hu, ⟨p, hp, rfl⟩, q, hq, hqp⟩ :=
    isPreconnected_closed_iff.1 (isPreconnected_Icc : IsPreconnected (Icc (0 : ℝ) 1))
      (Prod.fst '' D 1) (Prod.fst '' D (-1)) (hcl 1) (hcl (-1))
      (fun u hu => by
        obtain ⟨s, t, hst⟩ := hmeet u hu
        rcases le_total 0 ⟪fderiv ℝ B (s, u) (1, 0), fderiv ℝ A (t, u) (1, 0)⟫ with h | h
        · exact Or.inl (hmem u hu s t 1 hst (by rwa [one_mul]))
        · exact Or.inr (hmem u hu s t (-1) hst (by linarith)))
      ⟨u₂, hu₂, hmem u₂ hu₂ s₂ t₂ 1 h₂ (by simpa using h₂')⟩
      ⟨u₁, hu₁, hmem u₁ hu₁ s₁ t₁ (-1) h₁ (by simpa using h₁')⟩
  obtain ⟨σ, hσ⟩ := hdir p.1 hu
  have e1 := hσ _ _ hp.2.1
  have e2 := hσ q.2.1 q.2.2 (by rw [← hqp]; exact hq.2.1)
  have e3 : 0 ≤ 1 * ⟪fderiv ℝ B (p.2.1, p.1) (1, 0), fderiv ℝ A (p.2.2, p.1) (1, 0)⟫ := hp.2.2
  have e4 : 0 ≤ -1 * ⟪fderiv ℝ B (q.2.1, p.1) (1, 0), fderiv ℝ A (q.2.2, p.1) (1, 0)⟫ := by
    rw [← hqp]; exact hq.2.2
  have e5 := mul_nonneg (sq_nonneg σ) (mul_nonneg e3 e4)
  have e6 := mul_pos e1 e2
  linarith

end Published5.Cerf.Ball
