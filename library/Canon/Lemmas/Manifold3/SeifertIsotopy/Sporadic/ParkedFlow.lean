/-
A flow for a knot that differs from another one below a height only.
-/
import Canon.Lemmas.Manifold.AmbientFlow
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPush
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.KnotFlowExists
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ParkedKnot
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Separate
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Position.Straighten

/-!
# Flows of a parked knot

A flow that keeps a knot can be changed below a height to keep a second knot which equals the first
above it, as long as the second has no critical point in the slab: the field of a flow of the second
knot is moved to that of the first by a cut-off in the height, keeping slope one. Where two heights
are above the cut-off the projection is unchanged.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsKnotFlow.exists_isKnotFlow_eq_above`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {γ γ' : ℝ → M} {Θ Θ' : ℝ → M → M} {c d : ℝ}

namespace Thin.IsKnotFlow

/-- The orbit of a flow that keeps a knot has the velocity of its field. -/
theorem isMIntegralCurve_velocity (hΘ : IsKnotFlow h γ Θ c d) (x : M) :
    letI v : Π y : M, TangentSpace (𝓡 3) y := fun y => curveVelocity (fun s => Θ s y) 0
    IsMIntegralCurve (fun r => Θ r x) v :=
  fun r => by
  have hd : ∀ y, MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) fun s => Θ s y := fun y =>
    (hΘ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
  refine (hd x r).hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  have h1 := curveVelocity_comp (Φ := fun s => Θ s (Θ r x)) (k := fun r' => r' - r) (u := r)
    (hd _ _) ((hasDerivAt_id r).sub_const r)
  simp only [← hΘ.map_add, sub_add_cancel] at h1
  exact (h1.trans (congrArg (fun w : ℝ => (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s (Θ r x)) w :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)) (sub_self r))).trans (one_smul ℝ _).symm

/-- The field of a flow that keeps a knot has slope one in the slab. -/
theorem mfderiv_velocity_eq_one (hΘ : IsKnotFlow h γ Θ c d)
    (hh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h) {y : M} (hy : h y ∈ Icc c d) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y (curveVelocity (fun s => Θ s y) 0) = (1 : ℝ) := by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y
  show A (curveVelocity (fun s => Θ s y) 0) = 1
  have hd : HasDerivAt (fun r => h (Θ r y)) (A (curveVelocity (fun s => Θ s y) 0)) 0 := by
    have h' := Manifold.hasDerivAt_comp_of_hasMFDerivAt (hh _)
      (hΘ.isMIntegralCurve_velocity y 0)
    exact h'.congr_deriv (congrArg (fun z =>
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h z : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (curveVelocity (fun s => Θ s z) 0)) (hΘ.map_zero y))
  obtain ⟨h1, h2⟩ := hy
  refine (uniqueDiffOn_Icc (show c - h y < d - h y by linarith [hΘ.lt]) 0
    ⟨by linarith, by linarith⟩).eq_deriv _ hd.hasDerivWithinAt
      (((hasDerivAt_id' (0 : ℝ)).const_add (h y)).hasDerivWithinAt.congr (fun r hr => ?_)
        (by rw [hΘ.map_zero, add_zero]))
  exact hΘ.height r y ⟨h1, h2⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- **Flows that keep equal knots carry their points alike.** -/
theorem eq_of_range_eq [T2Space M] (hΘ : IsKnotFlow h γ Θ c d) (hΘ' : IsKnotFlow h γ' Θ' c d)
    (hfin : ∀ v ∈ Icc c d, (range γ' ∩ h ⁻¹' {v}).Finite) {t₅ : ℝ}
    (hsame : ∀ x, t₅ < h x → h x ≤ d → (x ∈ range γ' ↔ x ∈ range γ)) {y : M}
    (hy : y ∈ range γ') (hy₅ : t₅ < h y) (hyI : h y ∈ Icc c d) {s : ℝ} (hs₅ : t₅ < h y + s)
    (hsI : h y + s ∈ Icc c d) : Θ s y = Θ' s y := by
  set F : ℝ → M := fun r => Θ' (-r) (Θ r y)
  have hF : Continuous F := hΘ'.smooth.continuous.comp
    (continuous_neg.prodMk (hΘ.smooth.continuous.comp (continuous_id.prodMk continuous_const)))
  have hin : F '' uIcc 0 s ⊆ range γ' ∩ h ⁻¹' {h y} := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨hr₅, hrI⟩ : t₅ < h y + r ∧ h y + r ∈ Icc c d := by
      rcases mem_uIcc.1 hr with h' | h' <;>
        exact ⟨by linarith [h'.1], by linarith [h'.1, hyI.1, hsI.1],
          by linarith [h'.2, hyI.2, hsI.2]⟩
    have hz : h (Θ r y) = h y + r := hΘ.height r y hyI hrI
    have hmem : Θ r y ∈ range γ' := by
      rw [hsame _ (hz ▸ hr₅) (hz ▸ hrI.2)]
      obtain ⟨u, rfl⟩ := (hsame y hy₅ hyI.2).1 hy
      exact hΘ.knot r u hyI hrI
    have hI : h (Θ r y) + -r ∈ Icc c d := by rwa [hz, add_neg_cancel_right]
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu⟩ := hmem
      show Θ' (-r) (Θ r y) ∈ range γ'
      rw [← hu] at hI hz ⊢
      exact hΘ'.knot (-r) u (hz ▸ hrI) hI
    · show h (Θ' (-r) (Θ r y)) = h y
      rw [hΘ'.height _ _ (hz ▸ hrI) hI, hz, add_neg_cancel_right]
  have he : F s = F 0 := by
    by_contra hne
    exact IsPreconnected.infinite_of_nontrivial
      (isPreconnected_uIcc.image _ hF.continuousOn)
      ⟨_, mem_image_of_mem F right_mem_uIcc, _, mem_image_of_mem F left_mem_uIcc, hne⟩
      ((hfin _ hyI).subset hin)
  simp only [F, neg_zero, hΘ.map_zero, hΘ'.map_zero] at he
  have h2 := congrArg (Θ' s) he
  rwa [← hΘ'.map_add, add_neg_cancel, hΘ'.map_zero] at h2

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- The fields of two flows that keep equal knots agree on them. -/
theorem velocity_eq_of_range_eq (hΘ : IsKnotFlow h γ Θ c d) (hΘ' : IsKnotFlow h γ' Θ' c d)
    (hfin : ∀ v ∈ Icc c d, (range γ' ∩ h ⁻¹' {v}).Finite) {t₅ : ℝ}
    (hsame : ∀ x, t₅ < h x → h x ≤ d → (x ∈ range γ' ↔ x ∈ range γ)) {y : M}
    (hy : y ∈ range γ') (hy₅ : t₅ < h y) (hyI : h y ∈ Icc c d) :
    curveVelocity (fun s => Θ s y) 0 = curveVelocity (fun s => Θ' s y) 0 := by
  set e := max c ((t₅ + h y) / 2)
  have he : e < d := max_lt hΘ.lt (by linarith [hyI.2])
  have he₅ : t₅ < e := lt_max_of_lt_right (by linarith)
  have hey : e ≤ h y := max_le hyI.1 (by linarith)
  have hd : ∀ {Θ : ℝ → M → M} {γ : ℝ → M}, IsKnotFlow h γ Θ c d →
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s y) (Icc (e - h y) (d - h y)) 0
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s y) 0) := fun {Θ γ} hΘ =>
    (((hΘ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp))
      (0 : ℝ)).hasMFDerivAt.hasMFDerivWithinAt
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (e - h y) (d - h y)) (0 : ℝ) :=
    (uniqueDiffOn_Icc (by linarith) 0
      ⟨by linarith, by linarith [hyI.2]⟩).uniqueMDiffWithinAt
  have heq : ∀ r ∈ Icc (e - h y) (d - h y), Θ r y = Θ' r y := fun r hr =>
    hΘ.eq_of_range_eq hΘ' hfin hsame hy hy₅ hyI (by linarith [hr.1])
      ⟨by linarith [hr.1, le_max_left c ((t₅ + h y) / 2)], by linarith [hr.2]⟩
  have key := hU.eq ((hd hΘ).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall
    fun r hr => (heq r hr).symm) (by rw [hΘ.map_zero, hΘ'.map_zero])) (hd hΘ')
  exact congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) key

/-- **The flow of a parked knot.** If a knot equals `γ` above `t₅` and has no critical height in a
larger slab, a flow keeps it and agrees with that of `γ` between heights above `t₆`. -/
theorem exists_isKnotFlow_eq_above (hΘ : IsKnotFlow h γ Θ c d)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hγ' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ')
    (hper : Periodic γ' 1) (hinj : ∀ s r, γ' s = γ' r → ∃ k : ℤ, r = s + k)
    (himm : ∀ s, curveVelocity γ' s ≠ 0) {c₁ d₁ : ℝ} (hc : c₁ < c) (hd : d < d₁)
    (hreg : ∀ x, h x ∈ Icc c₁ d₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hknot : ∀ s, h (γ' s) ∈ Icc c₁ d₁ → deriv (h ∘ γ') s ≠ 0) {t₅ t₆ : ℝ} (h56 : t₅ < t₆)
    (hsame : ∀ x, t₅ < h x → h x ≤ d → (x ∈ range γ' ↔ x ∈ range γ)) :
    ∃ Θ', IsKnotFlow h γ' Θ' c d ∧ ∀ s x, h x ∈ Icc c d → h x + s ∈ Icc c d →
      t₆ ≤ h x → t₆ ≤ h x + s → Θ' s x = Θ s x := by
  have hcd := hΘ.lt
  obtain ⟨c₂, hc₂⟩ := exists_between hc
  obtain ⟨d₂, hd₂⟩ := exists_between hd
  obtain ⟨Θ₀, hΘ₀⟩ := exists_isKnotFlow hh hγ' hper hinj himm hc₂.1 (show c₂ < d₂ by linarith)
    hd₂.2 hreg hknot
  have hsub : Icc c d ⊆ Icc c₂ d₂ := Icc_subset_Icc hc₂.2.le hd₂.1.le
  have hΘ₁ : IsKnotFlow h γ' Θ₀ c d := ⟨hcd, hΘ₀.smooth, hΘ₀.map_zero, hΘ₀.map_add,
    fun s x hx hs => hΘ₀.height s x (hsub hx) (hsub hs),
    fun s r hr hs => hΘ₀.knot s r (hsub hr) (hsub hs)⟩
  have hfin : ∀ v ∈ Icc c d, (range γ' ∩ h ⁻¹' {v}).Finite := fun v hv =>
    finite_range_inter_level hh hγ' hper fun r hr => hknot r
      (hr.symm ▸ Icc_subset_Icc (by linarith) (by linarith) (hsub hv))
  have hhd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h := hh.mdifferentiable (by simp)
  -- the fields and the cut-off
  have hfield : ∀ {Θ : ℝ → M → M} {γ : ℝ → M} {c d : ℝ}, IsKnotFlow h γ Θ c d →
      ∃ X : (x : M) → TangentSpace (𝓡 3) x,
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
        (∀ x, X x = curveVelocity (fun s => Θ s x) 0) ∧
        ∀ x, h x ∈ Icc c d → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (X x) = (1 : ℝ) :=
    fun {Θ γ c d} hΘ => ⟨fun x => curveVelocity (fun s => Θ s x) 0, contMDiffOn_univ.1
      (Port.contMDiffOn_velocity hΘ.smooth contMDiff_id.contMDiffOn fun x _ => hΘ.map_zero x),
      fun _ => rfl, fun _ hx => hΘ.mfderiv_velocity_eq_one hhd hx⟩
  obtain ⟨X, hX, hXv, hX1⟩ := hfield hΘ
  obtain ⟨Y, hY, hYv, hY1⟩ := hfield hΘ₀
  set m := (t₅ + t₆) / 2
  set χ : M → ℝ := fun x => Real.smoothTransition ((h x - m) / (t₆ - m))
  have hm : t₅ < m ∧ m < t₆ :=
    ⟨show t₅ < (t₅ + t₆) / 2 by linarith, show (t₅ + t₆) / 2 < t₆ by linarith⟩
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const
      (t₆ - m))).contMDiff.comp hh
  set φ : M → ℝ := fun x => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (X x)
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hh (contMDiffOn_univ.2 hX))
  let Z : (x : M) → TangentSpace (𝓡 3) x := fun x => Y x + χ x • (X x - φ x • Y x)
  have hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M) :=
    hY.add_section (hχ.smul_section (hX.sub_section (hφ.smul_section hY)))
  have hZ1 : ∀ x, h x ∈ Icc c₂ d₂ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (Z x) = (1 : ℝ) := fun x hx => by
    let A : TangentSpace (𝓡 3) x →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x
    have hA : A (Y x) = 1 := hY1 x hx
    show A (Y x + χ x • (X x - φ x • Y x)) = 1
    rw [_root_.map_add, map_smul, map_sub, map_smul, hA, smul_eq_mul, smul_eq_mul]
    show (1 : ℝ) + χ x * (φ x - φ x * 1) = 1
    ring
  -- above the cut-off it is the field of `Θ`, along the knot that of `Θ₀`
  have hZX : ∀ x, h x ∈ Icc c d → t₆ ≤ h x → Z x = X x := fun x hx h6 => by
    have h1 : χ x = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by linarith), one_mul]
      linarith)
    have h2 : φ x = 1 := hX1 x hx
    simp only [Z, h1, h2, one_smul, add_sub_cancel]
  have hZY : ∀ x, h x ∈ Icc c d → x ∈ range γ' → Z x = Y x := fun x hx hγx => by
    rcases le_or_gt (h x) m with hle | hgt
    · have h1 : χ x = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      simp only [Z, h1, zero_smul, add_zero]
    · have h2 : φ x = 1 := hX1 x hx
      have h3 : X x = Y x := by
        rw [hXv, hYv]
        exact hΘ.velocity_eq_of_range_eq hΘ₁ hfin hsame hγx (hm.1.trans hgt) hx
      simp only [Z, h2, h3, one_smul, sub_self, smul_zero, add_zero]
  obtain ⟨Θ', hΘ', h0, hint, hadd, -, -, -⟩ := Manifold.exists_contMDiff_flow hZ isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hheight : ∀ s x, h x ∈ Icc c d → h x + s ∈ Icc c d → h (Θ' s x) = h x + s := by
    intro s x hx hs
    have hd' : ∀ r, |h (Θ' r x) - (c₂ + d₂) / 2| ≤ (d₂ - c₂) / 2 →
        HasDerivAt (fun r => h (Θ' r x)) 1 r := fun r hr =>
      (Manifold.hasDerivAt_comp_of_hasMFDerivAt (hhd _) (hint x r)).congr_deriv (hZ1 _ (by
        rw [abs_le] at hr
        constructor <;> linarith))
    have := eq_add_of_slope_one
      (hh.continuous.comp (hΘ'.continuous.comp (continuous_id.prodMk continuous_const))) hd'
      (s := s)
      (by simp only [comp_apply, id_eq, h0]; rw [abs_lt]
          constructor <;> linarith [hx.1, hx.2])
      (by simp only [comp_apply, id_eq, h0]; rw [abs_lt]
          constructor <;> linarith [hs.1, hs.2])
    simpa [h0] using this
  -- orbits of the two given flows on which the fields agree are orbits of the new one
  have horbit : ∀ {Θ : ℝ → M → M} {γ : ℝ → M}, IsKnotFlow h γ Θ c d → ∀ s x,
      (∀ r ∈ uIcc 0 s, Z (Θ r x) = curveVelocity (fun u => Θ u (Θ r x)) 0) → Θ' s x = Θ s x := by
    intro Θ γ hΘ s x hf
    refine Manifold.eqOn_uIcc_of_isMIntegralCurveOn (c := fun r => Θ' r x) (c' := fun r => Θ r x)
      hZ ((hint x).isMIntegralCurveOn _) (fun r hr => ?_) (by simp only [h0, hΘ.map_zero])
      right_mem_uIcc
    rw [hf r hr]
    exact (hΘ.isMIntegralCurve_velocity x r).hasMFDerivWithinAt
  have hbetween : ∀ {u v r : ℝ}, r ∈ uIcc 0 v → ∀ {e : ℝ}, e ≤ u → e ≤ u + v → e ≤ u + r := by
    intro u v r hr e h1 h2
    rcases mem_uIcc.1 hr with h' | h' <;> linarith [h'.1]
  have hstay : ∀ {x : M} {s r : ℝ}, h x ∈ Icc c d → h x + s ∈ Icc c d → r ∈ uIcc 0 s →
      h x + r ∈ Icc c d := fun {x s r} hx hs hr =>
    ⟨hbetween hr hx.1 hs.1, by rcases mem_uIcc.1 hr with h' | h' <;> linarith [h'.2, hx.2, hs.2]⟩
  refine ⟨Θ', ⟨hcd, hΘ', h0, hadd, hheight, fun s r hr hs => ?_⟩, fun s x hx hs h1 h2 => ?_⟩
  · rw [horbit hΘ₁ s (γ' r) fun u hu => (hZY _
      (by rw [hΘ₁.height u _ hr (hstay hr hs hu)]; exact hstay hr hs hu)
      (hΘ₁.knot u r hr (hstay hr hs hu))).trans (hYv _)]
    exact hΘ₁.knot s r hr hs
  · exact horbit hΘ s x fun u hu => (hZX _
      (by rw [hΘ.height u _ hx (hstay hx hs hu)]; exact hstay hx hs hu)
      (by rw [hΘ.height u _ hx (hstay hx hs hu)]; exact hbetween hu h1 h2)).trans (hXv _)

end Thin.IsKnotFlow

end Manifold3.SeifertIsotopy

end
