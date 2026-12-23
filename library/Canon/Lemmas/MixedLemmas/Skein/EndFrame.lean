/-
The ends of a link of a marked surface and the class of the link in the relative skein module of
the standard ends.
-/
import Canon.Lemmas.MixedLemmas.Skein.EndClass

/-!
# The ends of a link of a marked surface

Each end of a link of a marked surface runs over exactly one marked point.  Near this point it is
taken to be horizontal.  When the ends are listed in the order of the marked points and of their
heights, the relative skein module of these ends maps to that of the standard ends, by cutting the
links down to the horizontal parts of their ends.  This map does not depend on the choice of the
horizontal parts.

## Main definitions

* `MixedLemmas.Skein.IsEnd`, `MixedLemmas.Skein.IsEndFrame`: ends over marked points.
* `MixedLemmas.Skein.IsEndFrame.linearMap`: the map to the relative skein module of the standard
  ends.

## Main results

* `MixedLemmas.Skein.IsEndFrame.linearMap_eq`: the map does not depend on the horizontal parts.
* `MixedLemmas.Skein.IsEndFrame.linearMap_of_reparam`: nor on the parameters of the ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

/-- Two sub-arcs which are neighbourhoods of the point `p` of the interval `[-1, 1]` contain a
common one. -/
theorem exists_common_subArc {ψ ψ' : ℝ → ℝ} (hψ : IsSubArcParam ψ) (hψ' : IsSubArcParam ψ') {p : ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1) (h₀ : ψ (-1) < p ∨ ψ (-1) = -1) (h₁ : p < ψ 1 ∨ ψ 1 = 1)
    (h₀' : ψ' (-1) < p ∨ ψ' (-1) = -1) (h₁' : p < ψ' 1 ∨ ψ' 1 = 1) :
    ∃ χ χ' : ℝ → ℝ, IsSubArcParam χ ∧ IsSubArcParam χ' ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ψ (χ t) = ψ' (χ' t)) ∧ (ψ (χ (-1)) < p ∨ ψ (χ (-1)) = -1) ∧
      (p < ψ (χ 1) ∨ ψ (χ 1) = 1) := by
  have hlow : ∀ {q : ℝ}, q < p ∨ q = -1 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), q ≤ (1 - δ) * p + δ * -1 := by
    intro q hq
    rcases hq with hq | rfl
    · have : Tendsto (fun δ : ℝ => (1 - δ) * p + δ * -1) (𝓝 0) (𝓝 ((1 - 0) * p + 0 * -1)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [sub_zero, one_mul, zero_mul, add_zero] at this
      exact nhdsWithin_le_nhds ((this.eventually_const_lt hq).mono fun _ h => h.le)
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with δ hδ
      nlinarith [hδ.1, hδ.2, hp.1]
  have hupp : ∀ {q : ℝ}, p < q ∨ q = 1 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 - δ) * p + δ * 1 ≤ q := by
    intro q hq
    rcases hq with hq | rfl
    · have : Tendsto (fun δ : ℝ => (1 - δ) * p + δ * 1) (𝓝 0) (𝓝 ((1 - 0) * p + 0 * 1)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [sub_zero, one_mul, zero_mul, add_zero] at this
      exact nhdsWithin_le_nhds ((this.eventually_lt_const hq).mono fun _ h => h.le)
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with δ hδ
      nlinarith [hδ.1, hδ.2, hp.2]
  have hone : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  obtain ⟨δ, hδ, l₀, l₁, l₀', l₁'⟩ := (hone.and
    ((hlow h₀).and ((hupp h₁).and ((hlow h₀').and (hupp h₁'))))).exists
  set φ : ℝ → ℝ := fun t => (1 - δ) * p + δ * t with hφd
  have hφ : IsSubArcParam φ := IsSubArcParam.affine hδ.1 (by nlinarith [hδ.1, hδ.2, hp.1])
    (by nlinarith [hδ.1, hδ.2, hp.2])
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, φ (-1) ≤ φ t ∧ φ t ≤ φ 1 := fun t ht =>
    ⟨by simp only [hφd]; nlinarith [ht.1, hδ.1], by simp only [hφd]; nlinarith [ht.2, hδ.1]⟩
  have hex : ∀ {ψ : ℝ → ℝ}, IsSubArcParam ψ → ψ (-1) ≤ φ (-1) → φ 1 ≤ ψ 1 → ∃ χ : ℝ → ℝ,
      IsSubArcParam χ ∧ ∀ t ∈ Icc (-1 : ℝ) 1, ψ (χ t) = φ t := fun {ψ} hψ h0 h1 => by
    obtain ⟨χ, -, hχ, hχφ⟩ := exists_subArcParam_family (θ := fun _ => ψ)
      (hψ.1.comp contDiff_snd.contDiffOn fun q hq => hq.2) (fun _ => hψ) hφ fun _ t ht =>
      ⟨h0.trans (hmem t ht).1, (hmem t ht).2.trans h1⟩
    exact ⟨χ 0, hχ 0, hχφ 0⟩
  obtain ⟨χ, hχ, hχφ⟩ := hex hψ l₀ l₁
  obtain ⟨χ', hχ', hχφ'⟩ := hex hψ' l₀' l₁'
  refine ⟨χ, χ', hχ, hχ', fun t ht => (hχφ t ht).trans (hχφ' t ht).symm, ?_, ?_⟩
  · rw [hχφ _ (by norm_num)]
    rcases hp.1.eq_or_lt with h | h
    · exact Or.inr (by simp only [hφd, ← h]; ring)
    · exact Or.inl (by simp only [hφd]; nlinarith [hδ.1])
  · rw [hχφ _ (by norm_num)]
    rcases hp.2.eq_or_lt with h | h
    · exact Or.inr (by simp only [hφd, h]; ring)
    · exact Or.inl (by simp only [hφd]; nlinarith [hδ.1])

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r k n m : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- The arc `ζ` is an **end over a marked point** at the height `h`: it contains exactly one point
over the set `B` of marked points, which is the origin of the end chart `κ i`, and near this point,
on the sub-arc `ψ`, it is horizontal and directed along the boundary, with the coordinates `θ`. -/
structure IsEnd (B : Set F) (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (i : Fin r)
    (h : ℝ) (ζ : ℝ → F × ℝ) (ψ θ : ℝ → ℝ) : Prop where
  /-- The function `ψ` runs through a sub-arc. -/
  isSubArcParam : IsSubArcParam ψ
  /-- The coordinate increases. -/
  isSubArcParam_coord : IsSubArcParam θ
  /-- The sub-arc is horizontal, with the given coordinates. -/
  eq_arc : ∀ t ∈ Icc (-1 : ℝ) 1, ζ (ψ t) = ((κ i).symm (halfPoint 0 (θ t)), h)
  /-- There is exactly one point over the marked points, the origin of the chart, and the sub-arc is
  a neighbourhood of it. -/
  exists_mark : ∃ p ∈ Icc (-1 : ℝ) 1, ζ p = ((κ i).symm (halfPoint 0 0), h) ∧
    (ψ (-1) < p ∨ ψ (-1) = -1) ∧ (p < ψ 1 ∨ ψ 1 = 1) ∧
    ∀ t ∈ Icc (-1 : ℝ) 1, (ζ t).1 ∈ B → t = p

/-- The framed points `ζ` are **ends over the marked points** `B`, one for each member of the list
`β` of end charts, in the order of the marked points and of the heights `H`. -/
structure IsEndFrame (B : Set F) (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (β : Fin k → Fin r) (H : Fin k → ℝ) (ζ : Fin k → ℝ → F × ℝ) (ψ θ : Fin k → ℝ → ℝ) : Prop where
  /-- The marked points are in their order. -/
  monotone : Monotone β
  /-- The ends over one marked point are in the order of their heights. -/
  increasing : IsIncreasing β H
  /-- The ends are framed points. -/
  isFramedPoints : IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ζ
  /-- Each of them is an end over its marked point. -/
  isEnd : ∀ e, IsEnd B κ (β e) (H e) (ζ e) (ψ e) (θ e)

namespace IsEndFrame

variable {β : Fin k → Fin r} {H : Fin k → ℝ} {ζ : Fin k → ℝ → F × ℝ} {ψ θ : Fin k → ℝ → ℝ}

/-- The functions `ψ e` run through sub-arcs. -/
theorem isSubArcParam (h : IsEndFrame B κ β H ζ ψ θ) (e : Fin k) : IsSubArcParam (ψ e) :=
  (h.isEnd e).isSubArcParam

/-- The coordinates increase. -/
theorem isSubArcParam_coord (h : IsEndFrame B κ β H ζ ψ θ) (e : Fin k) : IsSubArcParam (θ e) :=
  (h.isEnd e).isSubArcParam_coord

/-- The sub-arcs are horizontal, with the given coordinates. -/
theorem eq_endArc (h : IsEndFrame B κ β H ζ ψ θ) (e : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ζ e (ψ e t) = endArc κ β H θ e t :=
  (h.isEnd e).eq_arc t ht

/-- **The class of a link with given ends.**  There is a linear map from the relative skein module
of the ends `ζ` to that of the standard ends which takes every link to the class of its sub-bands on
the horizontal sub-arcs. -/
theorem exists_linearMap (h : IsEndFrame B κ β H ζ ψ θ) (hκ : IsEndCharts o B κ) {c : F → ℝ}
    (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c)
    (hc1 : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, c ((κ i).symm (halfPoint 0 y)) = i) (R : Type*) [CommRing R]
    (A : Rˣ) : ∃ T : Directed.RelSkeinModule (thickenedOrientation o) univ ζ R A →ₗ[R]
      Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A,
      ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (ν : Fin m → ℝ × ℝ → ℝ),
        IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ζ b a → IsSubBandParam ζ (endArc κ β H θ) a ν →
        IsEndClass hκ β c H θ (bandSet b ∪ arcSet (subRect a ν))
          (T (Directed.RelSkeinModule.mk _ univ ζ R A (bandSet b ∪ arcSet a))) := by
  obtain ⟨Θ, hΘ, hΘo⟩ := exists_diffeomorph_standardHeights o h.monotone hc h.increasing
  have hV : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ζ e (ψ e t)) = fibreEnds κ β e (θ e t) := fun e t ht => by
    rw [hΘ, h.eq_endArc e ht]
    exact standardHeights_apply h.monotone hc1 h.increasing e ((h.isSubArcParam_coord e).2.2 ht)
  obtain ⟨f, hf⟩ :=
    Directed.RelSkeinModule.exists_linearMap_image_diffeomorph (thickenedOrientation o) Θ hΘo
    hV R A
  refine ⟨(subArcEquiv _ (isFramedPoints_fibreEnds hκ β) h.isSubArcParam_coord R A).symm.toLinearMap
    ∘ₗ f ∘ₗ (subArcEquiv _ h.isFramedPoints h.isSubArcParam R A).toLinearMap,
    fun n m b a ν hp hν => ⟨h.isSubArcParam_coord, ?_⟩⟩
  have hν' : IsSubBandParam ζ (fun e t => ζ e (ψ e t)) a ν :=
    isSubBandParam_comp_left Function.injective_id (fun _ _ _ => rfl)
      (fun e t ht => (h.eq_endArc e ht).symm) hν
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, subArcEquiv_mk _ h.isFramedPoints h.isSubArcParam R A hp hν',
    hf _ ⟨_, _, _, _, hν'.isRelLinkParam hp h.isFramedPoints, rfl⟩, hΘ]

/-- The linear map from the relative skein module of the ends `ζ` to that of the standard ends which
takes every link to the class of its sub-bands on the horizontal sub-arcs. -/
def linearMap (h : IsEndFrame B κ β H ζ ψ θ) (hκ : IsEndCharts o B κ) {c : F → ℝ}
    (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c)
    (hc1 : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, c ((κ i).symm (halfPoint 0 y)) = i) (R : Type*) [CommRing R]
    (A : Rˣ) : Directed.RelSkeinModule (thickenedOrientation o) univ ζ R A →ₗ[R]
      Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A :=
  (h.exists_linearMap hκ hc hc1 R A).choose

section LinearMap

variable (hκ : IsEndCharts o B κ) {c : F → ℝ} (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c)
  (hc1 : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, c ((κ i).symm (halfPoint 0 y)) = i) {R : Type*} [CommRing R]
  {A : Rˣ}

/-- The defining property of the linear map. -/
theorem isEndClass_linearMap (h : IsEndFrame B κ β H ζ ψ θ) {b : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} {ν : Fin m → ℝ × ℝ → ℝ}
    (hp : IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ζ b a)
    (hν : IsSubBandParam ζ (endArc κ β H θ) a ν) :
    IsEndClass hκ β c H θ (bandSet b ∪ arcSet (subRect a ν))
      (h.linearMap hκ hc hc1 R A
        (Directed.RelSkeinModule.mk _ univ ζ R A (bandSet b ∪ arcSet a))) :=
  (h.exists_linearMap hκ hc hc1 R A).choose_spec n m b a ν hp hν

/-- **Narrower sub-arcs give the same map.** -/
theorem linearMap_eq_of_comp (h : IsEndFrame B κ β H ζ ψ θ) {χ ψ' θ' : Fin k → ℝ → ℝ}
    (hχ : ∀ e, IsSubArcParam (χ e)) (hθ : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, θ' e t = θ e (χ e t))
    (h' : IsEndFrame B κ β H ζ ψ' θ') :
    h'.linearMap hκ hc hc1 R A = h.linearMap hκ hc hc1 R A := by
  refine Directed.RelSkeinModule.hom_ext fun L hL => ?_
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  obtain ⟨ν, hν, -, -⟩ := hp.exists_isSubBandParam h.isFramedPoints h.isSubArcParam
    (ξ' := endArc κ β H θ) fun e t ht => (h.eq_endArc e ht).symm
  have hp₁ := hν.isRelLinkParam hp h.isFramedPoints
  have hθ₁ : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, endArc κ β H θ' e t = endArc κ β H θ e (χ e t) :=
    fun e t ht => by rw [endArc, endArc, hθ e t ht]
  obtain ⟨ν₁, hν₁, -, -⟩ := hp₁.exists_isSubBandParam (isFramedPoints_endArc hκ
    (fun _ _ => h.increasing.eq) h.isSubArcParam_coord) hχ hθ₁
  have e₁ := (h.isEndClass_linearMap hκ hc hc1 (R := R) (A := A) hp hν).narrow h.monotone hc hc1
    h.increasing hp₁ hχ h'.isSubArcParam_coord hθ hν₁
  exact (h'.isEndClass_linearMap hκ hc hc1 hp (hν.comp hν₁)).unique e₁

/-- The linear map does not depend on the sub-arcs. -/
theorem linearMap_eq (h : IsEndFrame B κ β H ζ ψ θ) {ψ' θ' : Fin k → ℝ → ℝ}
    (h' : IsEndFrame B κ β H ζ ψ' θ') :
    h'.linearMap hκ hc hc1 R A = h.linearMap hκ hc hc1 R A := by
  choose p hp hpζ h₀ h₁ hpu using fun e => (h.isEnd e).exists_mark
  choose p' hp' hpζ' h₀' h₁' hpu' using fun e => (h'.isEnd e).exists_mark
  obtain rfl : p = p' := funext fun e =>
    (h.isFramedPoints.2.2.1 e e _ (hp e) _ (hp' e) ((hpζ e).trans (hpζ' e).symm)).2
  choose χ χ' hχ hχ' hχχ g₀ g₁ using fun e => exists_common_subArc (h.isSubArcParam e)
    (h'.isSubArcParam e) (hp e) (h₀ e) (h₁ e) (h₀' e) (h₁' e)
  have h₂ : IsEndFrame B κ β H ζ (fun e t => ψ e (χ e t)) fun e t => θ e (χ e t) :=
    ⟨h.monotone, h.increasing, h.isFramedPoints, fun e => ⟨(h.isSubArcParam e).comp (hχ e),
      (h.isSubArcParam_coord e).comp (hχ e), fun t ht => h.eq_endArc e ((hχ e).2.2 ht),
      ⟨p e, hp e, hpζ e, g₀ e, g₁ e, hpu e⟩⟩⟩
  rw [← h.linearMap_eq_of_comp hκ hc hc1 hχ (fun _ _ _ => rfl) h₂,
    h'.linearMap_eq_of_comp hκ hc hc1 hχ' (fun e t ht => ?_) h₂]
  have e₁ := h.eq_endArc e ((hχ e).2.2 ht)
  rw [hχχ e t ht, h'.eq_endArc e ((hχ' e).2.2 ht)] at e₁
  exact (hκ.eq_of_symm_eq (congrArg Prod.fst e₁)).2.symm

omit hκ in
/-- Ends run through with other parameters, in the same direction. -/
theorem of_reparam {ζ' : Fin k → ℝ → F × ℝ} (h' : IsEndFrame B κ β H ζ' ψ θ)
    (hζ : IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ζ) {τ : Fin k → ℝ → ℝ}
    (hτ : ∀ e, KRel.IsEndReparam (τ e))
    (hζ' : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, ζ' e t = ζ e (τ e t)) :
    IsEndFrame B κ β H ζ (fun e t => τ e (ψ e t)) θ := by
  refine ⟨h'.monotone, h'.increasing, hζ, fun e => ⟨?_, h'.isSubArcParam_coord e, fun t ht => ?_,
    ?_⟩⟩
  · exact IsSubArcParam.comp ⟨(hτ e).contDiffOn, (hτ e).derivWithin_pos, (hτ e).mapsTo⟩
      (h'.isSubArcParam e)
  · exact (hζ' e _ ((h'.isSubArcParam e).2.2 ht)).symm.trans (h'.eq_endArc e ht)
  · obtain ⟨p, hp, hpζ, h₀, h₁, hpu⟩ := (h'.isEnd e).exists_mark
    have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    refine ⟨τ e p, (hτ e).mapsTo hp, by rw [← hζ' e p hp, hpζ], h₀.imp (fun h => ?_) fun h => ?_,
      h₁.imp (fun h => ?_) fun h => ?_, fun t ht hB => ?_⟩
    · exact (hτ e).strictMonoOn ((h'.isSubArcParam e).2.2 hm) hp h
    · rw [h, (hτ e).apply_neg_one]
    · exact (hτ e).strictMonoOn hp ((h'.isSubArcParam e).2.2 hp1) h
    · rw [h, (hτ e).apply_one]
    · obtain ⟨σ, hσ, hτσ⟩ := (hτ e).exists_inverse
      rw [← hτσ t ht, ← hζ' e _ (hσ.mapsTo ht)] at hB
      rw [← hpu _ (hσ.mapsTo ht) hB, hτσ t ht]

/-- Links have the same class for ends run through with other parameters. -/
theorem linearMap_of_reparam {ζ' : Fin k → ℝ → F × ℝ} (h' : IsEndFrame B κ β H ζ' ψ θ)
    (hζ : IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ζ) {τ : Fin k → ℝ → ℝ}
    (hτ : ∀ e, KRel.IsEndReparam (τ e))
    (hζ' : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, ζ' e t = ζ e (τ e t)) {L : Set (F × ℝ)}
    (hL : Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ζ L) :
    h'.linearMap hκ hc hc1 R A (Directed.RelSkeinModule.mk _ univ ζ' R A L) =
      (h'.of_reparam hζ hτ hζ').linearMap hκ hc hc1 R A
        (Directed.RelSkeinModule.mk _ univ ζ R A L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  obtain ⟨μ, hμ, -, hset⟩ := hp.exists_isSubBandParam hζ (fun e => ⟨(hτ e).contDiffOn,
    (hτ e).derivWithin_pos, (hτ e).mapsTo⟩) hζ'
  have hp' := hμ.isRelLinkParam hp hζ
  obtain ⟨ν, hν, -, -⟩ := hp'.exists_isSubBandParam h'.isFramedPoints h'.isSubArcParam
    (ξ' := endArc κ β H θ) fun e t ht => (h'.eq_endArc e ht).symm
  have e₁ := h'.isEndClass_linearMap hκ hc hc1 (R := R) (A := A) hp' hν
  rw [hset fun e => ⟨(hτ e).apply_neg_one, (hτ e).apply_one⟩] at e₁
  exact e₁.unique ((h'.of_reparam hζ hτ hζ').isEndClass_linearMap hκ hc hc1 hp (hμ.comp hν))

end LinearMap

end IsEndFrame

end MixedLemmas.Skein
