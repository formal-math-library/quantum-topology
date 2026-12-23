/-
Bands along curves in a manifold with boundary that continue squares.
-/
import Canon.Lemmas.Manifold.AmbientFlow
import Canon.Lemmas.Manifold.PrescribedField
import Canon.Lemmas.FurtherTheorems.FibredClass.TangentFlow
import Canon.Lemmas.Skein.InjectiveNearLine

/-!
# Bands along curves

Curves in a compact manifold with boundary that end at the boundary or on embedded squares are the
middle lines of bands: of embedded rectangles that leave the curves in given directions, end at the
boundary or on the bases of the squares, and are disjoint from each other and, apart from these
ends, from the squares.  The bands are swept by the curves under the flow of a vector field which is
tangent to the boundary and runs along the bases of the squares.

## Main result

* `Manifold.exists_bands`: the bands.
-/

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The flow of a field of the line keeps the intervals between its zeros. -/
theorem exists_flow_Ioo {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hws : HasCompactSupport w) {a b : ℝ}
    (ha : w a = 0) (hb : w b = 0) :
    ∃ φ : ℝ → ℝ → ℝ, (∀ x, φ 0 x = x) ∧ (∀ t x, HasDerivAt (fun s => φ s x) (w (φ t x)) t) ∧
      ∀ t, MapsTo (φ t) (Ioo a b) (Ioo a b) ∧ MapsTo (φ t) (Icc a b) (Icc a b) := by
  obtain ⟨φ, -, h0, hd, hadd, hz⟩ := SmoothFlow.exists_contDiff_flow hw hws
  have hinj : ∀ t x y, φ t x = φ t y → x = y := fun t x y h => by
    have h' := congrArg (φ (-t)) h
    rwa [← hadd, ← hadd, neg_add_cancel, h0, h0] at h'
  have hI : ∀ t, MapsTo (φ t) (Ioo a b) (Ioo a b) := fun t x hx => by
    have hc : Continuous fun s => φ s x := continuous_iff_continuousAt.2 fun s =>
      (hd s x).continuousAt
    have hne : ∀ c, w c = 0 → c ≠ x → c ∉ range fun s => φ s x := by
      rintro c hc hcx ⟨s, hs⟩
      exact hcx (hinj s _ _ ((hz s c hc).trans hs.symm))
    have hoc := (isPreconnected_range hc).ordConnected
    have h0' : x ∈ range fun s => φ s x := ⟨0, h0 x⟩
    constructor <;> by_contra! h
    · exact hne a ha hx.1.ne (hoc.out ⟨t, rfl⟩ h0' ⟨h, hx.1.le⟩)
    · exact hne b hb hx.2.ne' (hoc.out h0' ⟨t, rfl⟩ ⟨hx.2.le, h⟩)
  refine ⟨φ, h0, hd, fun t => ⟨hI t, fun x hx => ?_⟩⟩
  rcases hx.1.eq_or_lt with rfl | h
  · rwa [hz t _ ha]
  · rcases hx.2.eq_or_lt with rfl | h'
    · rwa [hz t _ hb]
    · exact Ioo_subset_Icc_self (hI t ⟨h, h'⟩)

section Injectivity

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ G H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J 1 N]

theorem uniqueDiffOn_univ_prod_Icc : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc one_pos)

/-- Smooth strips which embed their middle lines disjointly do so with thin strips around them. -/
theorem exists_pos_injOn_strips [T2Space N] {l : ℕ} {F : Fin l → ℝ × ℝ → N}
    (hF : ∀ r, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J 1 (F r) (univ ×ˢ Icc 0 1))
    (hline : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, F r (0, s) = F r' (0, s') →
      r = r' ∧ s = s')
    (hd : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (F r) (univ ×ˢ Icc 0 1) (0, s))) :
    ∃ δ > 0, ∀ r r' p p', |p.1| ≤ δ → p.2 ∈ Icc (0 : ℝ) 1 → |p'.1| ≤ δ → p'.2 ∈ Icc (0 : ℝ) 1 →
      F r p = F r' p' → r = r' ∧ p = p' := by
  let g : Fin l × (ℝ × Icc (0 : ℝ) 1) → N := fun p => F p.1 (p.2.1, p.2.2)
  let K : Set (Fin l × (ℝ × Icc (0 : ℝ) 1)) := univ ×ˢ ({0} ×ˢ univ)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_singleton.prod isCompact_univ)
  have hg : Continuous g := by
    refine continuous_prod_of_discrete_left.2 fun r => ?_
    exact (hF r).continuousOn.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, p.2.2⟩
  have hKi : InjOn g K := by
    rintro ⟨r, x, s⟩ ⟨-, (rfl : x = 0), -⟩ ⟨r', x', s'⟩ ⟨-, (rfl : x' = 0), -⟩ h
    obtain ⟨h1, h2⟩ := hline r r' s s.2 s' s'.2 h
    exact Prod.ext h1 (Prod.ext rfl (Subtype.ext h2))
  obtain ⟨W, hW, hWi⟩ := hKi.exists_mem_nhdsSet hK (fun p _ => hg.continuousAt) (by
    rintro ⟨r, x, s⟩ ⟨-, (rfl : x = 0), -⟩
    obtain ⟨U, hU, hUi⟩ := Skein.exists_injOn_nhdsWithin_of_injective_mfderivWithin
      (convex_univ.prod (convex_Icc 0 1)) uniqueDiffOn_univ_prod_Icc (hF r)
      (x := ((0 : ℝ), (s : ℝ))) ⟨mem_univ _, s.2⟩ (hd r s s.2)
    have hm : Continuous fun p : ℝ × Icc (0 : ℝ) 1 => (p.1, (p.2 : ℝ)) := by fun_prop
    have h1 : (fun p : ℝ × Icc (0 : ℝ) 1 => (p.1, (p.2 : ℝ))) ⁻¹' U ∈ 𝓝 ((0 : ℝ), s) :=
      tendsto_nhdsWithin_iff.2
        ⟨hm.continuousAt, .of_forall fun p => mk_mem_prod (mem_univ _) p.2.2⟩ hU
    refine ⟨{r} ×ˢ ((fun p : ℝ × Icc (0 : ℝ) 1 => (p.1, (p.2 : ℝ))) ⁻¹' U),
      prod_mem_nhds (by simp) h1, ?_⟩
    rintro ⟨r₁, p⟩ ⟨(rfl : r₁ = r), hp⟩ ⟨r₂, p'⟩ ⟨(rfl : r₂ = r₁), hp'⟩ h
    obtain ⟨h2, h3⟩ := Prod.mk.inj (hUi hp hp' h)
    exact Prod.ext rfl (Prod.ext h2 (Subtype.ext h3)))
  obtain ⟨O, hO, hKO, hOW⟩ := mem_nhdsSet_iff_exists.1 hW
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, ∀ x : ℝ, |x| < δ → ∀ (r : Fin l) (s : Icc (0 : ℝ) 1),
      (r, x, s) ∈ O := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ p ∈ (univ : Set (Fin l × Icc (0 : ℝ) 1)), (p.1, x, p.2) ∈ O :=
      isCompact_univ.eventually_forall_of_forall_eventually fun p _ => by
        have hm : Continuous fun q : ℝ × (Fin l × Icc (0 : ℝ) 1) => (q.2.1, q.1, q.2.2) := by
          fun_prop
        exact hm.continuousAt (hO.mem_nhds (hKO ⟨mem_univ _, rfl, mem_univ _⟩))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun x hx r s => h (by rwa [Real.dist_eq, sub_zero]) (r, s) (mem_univ _)⟩
  refine ⟨δ / 2, half_pos hδ, fun r r' p p' hp hp2 hp' hp2' h => ?_⟩
  have h1 := hWi (hOW (hδO p.1 (hp.trans_lt (half_lt_self hδ)) r ⟨p.2, hp2⟩))
    (hOW (hδO p'.1 (hp'.trans_lt (half_lt_self hδ)) r' ⟨p'.2, hp2'⟩)) h
  exact ⟨congrArg (fun q => q.1) h1, Prod.ext (congrArg (fun q => q.2.1) h1)
    (congrArg (fun q => (q.2.2 : ℝ)) h1)⟩

end Injectivity

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The flow of a field along the first coordinate of a patch keeps the lines of the patch. -/
theorem exists_flow_eq_patch {P : ℝ × ℝ → M} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hws : HasCompactSupport w) {a b y : ℝ}
    (hP : ∀ x ∈ Icc a b, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) P (x, y)) (ha : w a = 0)
    (hb : w b = 0) {V : ∀ x : M, TangentSpace (𝓡∂ n) x}
    (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ n) M)))
    (hVP : ∀ x ∈ Icc a b, V (P (x, y)) = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) P (x, y) (w x, (0 : ℝ)))
    {Θ : ℝ → M → M} (hΘ₀ : ∀ x, Θ 0 x = x) (hΘ : ∀ x, IsMIntegralCurve (fun t => Θ t x) V) :
    ∃ φ : ℝ → ℝ → ℝ, (∀ t, MapsTo (φ t) (Ioo a b) (Ioo a b) ∧ MapsTo (φ t) (Icc a b) (Icc a b)) ∧
      ∀ t, ∀ x ∈ Icc a b, Θ t (P (x, y)) = P (φ t x, y) := by
  obtain ⟨φ, h0, hd, hφ⟩ := exists_flow_Ioo hw hws ha hb
  refine ⟨φ, hφ, fun t x hx => ?_⟩
  refine eqOn_uIcc_of_isMIntegralCurveOn hV ((hΘ (P (x, y))).isMIntegralCurveOn _)
    (c' := fun s => P (φ s x, y)) ?_ (by simp [hΘ₀, h0]) right_mem_uIcc
  intro s _
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s => (φ s x, y)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (w (φ s x), (0 : ℝ))) :=
    ((hd s x).prodMk (hasDerivAt_const s y)).hasFDerivAt.hasMFDerivAt
  have h2 := ((hP _ ((hφ s).2 hx)).hasMFDerivAt.comp s
    h1).hasMFDerivWithinAt (s := uIcc 0 t)
  refine h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) P (φ s x, y) ((1 : ℝ) • (w (φ s x), (0 : ℝ))) = (1 : ℝ) • V _
  rw [one_smul, one_smul, hVP _ ((hφ s).2 hx)]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ n) ∞ M] in
/-- The maps of a smooth flow are diffeomorphisms. -/
theorem exists_diffeomorph_flow {Θ : ℝ → M → M}
    (hΘs : ContMDiff (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun p : ℝ × M => Θ p.1 p.2))
    (hΘ₀ : ∀ x, Θ 0 x = x) (hΘa : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (t : ℝ) :
    ∃ Φ : M ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ M, ⇑Φ = Θ t := by
  have hs : ∀ t, ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (Θ t) := fun t =>
    hΘs.comp (contMDiff_const.prodMk contMDiff_id)
  exact ⟨{
    toFun := Θ t
    invFun := Θ (-t)
    left_inv := fun x => by rw [← hΘa, neg_add_cancel, hΘ₀]
    right_inv := fun x => by rw [← hΘa, add_neg_cancel, hΘ₀]
    contMDiff_toFun := hs t
    contMDiff_invFun := hs (-t) }, rfl⟩

/-- A flow moves curves through strips. -/
theorem exists_strips_of_flow {V : ∀ x : M, TangentSpace (𝓡∂ n) x} {Θ : ℝ → M → M}
    (hΘs : ContMDiff (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun p : ℝ × M => Θ p.1 p.2))
    (hΘ₀ : ∀ x, Θ 0 x = x) (hΘ : ∀ x, IsMIntegralCurve (fun t => Θ t x) V)
    (hΘa : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) {T : ℝ → M}
    (hT : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ n) ∞ T (Icc 0 1)) (δ : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) ∞ (fun p : ℝ × ℝ => Θ (δ * p.1) (T p.2)) (univ ×ˢ Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ v : ℝ × ℝ, mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (fun p : ℝ × ℝ => Θ (δ * p.1) (T p.2))
        (univ ×ˢ Icc 0 1) (0, s) v = ((v.1 * δ) • @id (EuclideanSpace ℝ (Fin n)) (V (T s)) +
          v.2 • @id (EuclideanSpace ℝ (Fin n))
            (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ n) T (Icc 0 1) s (1 : ℝ)) : EuclideanSpace ℝ (Fin n))) ∧
      ∀ x, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (fun p : ℝ × ℝ => Θ (δ * p.1) (T p.2))
        (univ ×ˢ Icc 0 1) (0, s)) → Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n)
          (fun p : ℝ × ℝ => Θ (δ * p.1) (T p.2)) (univ ×ˢ Icc 0 1) (x, s)) := by
  set R : ℝ × ℝ → M := fun p => Θ (δ * p.1) (T p.2) with hR
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1 with hS
  have hRs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) ∞ R S :=
    hΘs.comp_contMDiffOn ((contDiff_const.mul contDiff_fst).contMDiff.contMDiffOn.prodMk
      (hT.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  have hu : ∀ p ∈ S, UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) S p := fun p hp =>
    (uniqueDiffOn_univ_prod_Icc p hp).uniqueMDiffWithinAt
  refine ⟨hRs, fun s hs => ⟨fun v => ?_, fun x hinj => ?_⟩⟩
  · have hm : ((0 : ℝ), s) ∈ S := ⟨mem_univ _, hs⟩
    set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) R S (0, s) with hD
    have hDd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) R S (0, s) D :=
      ((hRs _ hm).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h1 : D (1, 0) = δ • @id (EuclideanSpace ℝ (Fin n)) (V (T s)) := by
      have h3 := (hDd.comp (0 : ℝ) (f := fun σ : ℝ => (σ, s)) (((hasDerivAt_id (0 : ℝ)).prodMk
        (hasDerivAt_const _ s)).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (s := univ))
          fun σ _ => ⟨mem_univ _, hs⟩)
      have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ n) (fun σ : ℝ => Θ (δ * σ) (T s)) 0 _ :=
        (hΘ (T s) (δ * 0)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul δ).hasFDerivAt.hasMFDerivAt
      have h5 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) => L 1)
        ((uniqueDiffWithinAt_univ.uniqueMDiffWithinAt).eq h3 h4.hasMFDerivWithinAt)
      have h6 : ∀ x, x = T s → @id (EuclideanSpace ℝ (Fin n)) (V x) = V (T s) := by
        rintro _ rfl
        rfl
      have h7 : D ((1 : ℝ) • ((1 : ℝ), (0 : ℝ))) = ((1 : ℝ) • (δ * 1)) •
          @id (EuclideanSpace ℝ (Fin n)) (V (Θ (δ * 0) (T s))) := h5
      rw [one_smul, one_smul, mul_one, h6 _ (by simp [hΘ₀])] at h7
      exact h7
    have h2 : D (0, 1) =
        @id (EuclideanSpace ℝ (Fin n)) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ n) T (Icc 0 1) s (1 : ℝ)) := by
      have h3 := (hDd.comp s (f := fun σ : ℝ => ((0 : ℝ), σ)) (((hasDerivAt_const s (0 : ℝ)).prodMk
        (hasDerivAt_id _)).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (s := Icc 0 1))
          fun σ hσ => ⟨mem_univ _, hσ⟩)
      have h4 := h3.congr_of_eventuallyEq (f₁ := T) (.of_forall fun σ => by simp [hR, hΘ₀])
        (by simp [hR, hΘ₀])
      rw [h4.mfderivWithin (uniqueDiffOn_Icc one_pos s hs).uniqueMDiffWithinAt]
      exact congrArg D (one_smul ℝ ((0 : ℝ), (1 : ℝ))).symm
    have h3 : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    calc D v = D (v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ))) := by rw [← h3]
      _ = v.1 • D (1, 0) + v.2 • D (0, 1) := by rw [map_add, map_smul, map_smul]
      _ = _ := by rw [h1, h2, mul_smul]
  · have hm : ((0 : ℝ), s) ∈ S := ⟨mem_univ _, hs⟩
    have hm' : (x, s) ∈ S := ⟨mem_univ _, hs⟩
    obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_flow hΘs hΘ₀ hΘa (δ * x)
    have h1 := ((hRs _ hm).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p - (x, 0)) (x, s)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
      ((hasFDerivAt_id (x, s)).sub_const _).hasMFDerivAt
    have h0 : ((0 : ℝ), s) = (x, s) - (x, 0) := by simp
    rw [h0] at h1 hinj
    have hΘR : ∀ p, Φ (R (p - (x, 0))) = R p := fun p => by
      simp only [hR, hΦ, Prod.fst_sub, Prod.snd_sub, sub_zero]
      rw [← hΘa]
      ring_nf
    have h3 := (Φ.mdifferentiable (by simp) _).hasMFDerivAt.comp_hasMFDerivWithinAt _
      (h1.comp (x, s) (h2.hasMFDerivWithinAt (s := S)) (show MapsTo _ S S from
        fun p hp => ⟨mem_univ _, by simpa using hp.2⟩))
    replace h3 := h3.congr_of_eventuallyEq (f₁ := R) (.of_forall fun p => (hΘR p).symm) (hΘR _).symm
    rw [h3.mfderivWithin (hu _ hm')]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp hinj

/-- **Bands.** -/
theorem exists_bands {l m : ℕ} {T : Fin l → ℝ → M}
    (hT : ∀ r, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ n) ∞ (T r) (Icc 0 1))
    (hTi : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, T r s = T r' s' → r = r' ∧ s = s')
    {P : Fin m → ℝ × ℝ → M} {O : Fin m → Set (ℝ × ℝ)} (hO : ∀ c, IsOpen (O c))
    (hKO : ∀ c, Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ O c)
    (hP : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) ∞ (P c) (O c))
    (hPi : ∀ c c', ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      P c q = P c' q' → c = c' ∧ q = q')
    (hPd : ∀ c, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (P c) q))
    (hPint : ∀ c, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (𝓡∂ n).IsInteriorPoint (P c q))
    {a : Fin m → ℝ × ℝ → ℝ} (ha : ∀ c, ContDiff ℝ ∞ (a c)) (has : ∀ c, HasCompactSupport (a c))
    (ha₀ : ∀ c y, a c (0, y) = 0) (ha₁ : ∀ c y, a c (1, y) = 0)
    {Q : Fin l → ℝ → Set (EuclideanSpace ℝ (Fin n))} (hQ : ∀ r s, Convex ℝ (Q r s))
    (hQc : ∀ r s, ∀ δ > (0 : ℝ), ∀ v ∈ Q r s, δ • v ∈ Q r s)
    (hQi : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Q r s, LinearIndependent ℝ ![v,
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ n) (T r) (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin n))])
    (hQo : ∀ r (s₀ : Icc (0 : ℝ) 1) (v : Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin n)),
      ContinuousAt (fun s : Icc (0 : ℝ) 1 => (⟨T r s, v s⟩ : TangentBundle (𝓡∂ n) M)) s₀ →
        v s₀ ∈ Q r s₀ → ∀ᶠ s : Icc (0 : ℝ) 1 in 𝓝 s₀, v s ∈ Q r s)
    (hPT : ∀ c, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, P c q = T r s →
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (P c) q (a c q, (0 : ℝ)) ∈ Q r s)
    (hB : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (∀ c, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, P c q ≠ T r s) →
      ∃ v ∈ Q r s, (𝓡∂ n).IsBoundaryPoint (T r s) → v 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ R : Fin l → ℝ × ℝ → M,
      (∀ r, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) ∞ (R r) (univ ×ˢ Icc 0 1)) ∧
      (∀ r s, R r (0, s) = T r s) ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (R r) (univ ×ˢ Icc 0 1) (0, s)
        ((1 : ℝ), (0 : ℝ)) ∈ Q r s) ∧
      (∃ δ > 0, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, T r s = P c q →
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (R r) (univ ×ˢ Icc 0 1) (0, s) ((1 : ℝ), (0 : ℝ)) :
          EuclideanSpace ℝ (Fin n)) = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (P c) q (δ * a c q, (0 : ℝ))) ∧
      (∀ r, ∀ p ∈ univ ×ˢ Icc 0 1,
        Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (R r) (univ ×ˢ Icc 0 1) p)) ∧
      (∀ r r' p p', |p.1| ≤ ρ → p.2 ∈ Icc (0 : ℝ) 1 → |p'.1| ≤ ρ → p'.2 ∈ Icc (0 : ℝ) 1 →
        R r p = R r' p' → r = r' ∧ p = p') ∧
      (∀ r p, (𝓡∂ n).IsBoundaryPoint (R r p) ↔ (𝓡∂ n).IsBoundaryPoint (T r p.2)) ∧
      (∀ r p c, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, R r p = P c q →
        ∃ x ∈ Icc (0 : ℝ) 1, T r p.2 = P c (x, q.2)) ∧
      ∀ r s c, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, T r s = P c (x, y) →
        ∀ u, ∃ x' ∈ Ioo (0 : ℝ) 1, R r (u, s) = P c (x', y) := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨V, hV, hVb, hVP, hVQ⟩ := exists_field_of_compact (A := Fin m × K)
    (B := Fin l × Icc (0 : ℝ) 1) (g := fun a => P a.1 a.2) (f := fun b => T b.1 b.2)
    (w := fun b => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (P b.1) b.2 (a b.1 b.2, (0 : ℝ)))
    (Q := fun b => Q b.1 b.2)
    (continuous_prod_of_discrete_left.2 fun c => ((hP c).continuousOn.mono (hKO c)).domRestrict)
    (fun a b h => by
      obtain ⟨h1, h2⟩ := hPi a.1 b.1 a.2 a.2.2 b.2 b.2.2 h
      exact Prod.ext h1 (Subtype.ext h2))
    (fun a => hPint a.1 a.2 a.2.2)
    (fun a₀ => by
      obtain ⟨U, hU, u, hu, huP⟩ := exists_patchField (hO a₀.1) (hP a₀.1)
        (ξ := fun q => (a a₀.1 q, (0 : ℝ))) ((ha a₀.1).prodMk contDiff_const)
        (hKO a₀.1 a₀.2.2) (hPd a₀.1 a₀.2 a₀.2.2)
      refine ⟨U, hU, u, hu, ?_⟩
      filter_upwards [(continuous_fst.tendsto a₀).eventually
        (by simp : ∀ᶠ c in 𝓝 a₀.1, c = a₀.1),
        ((continuous_subtype_val.comp continuous_snd).tendsto a₀).eventually huP] with b h1 h2
      obtain ⟨c, q⟩ := b
      obtain rfl : c = a₀.1 := h1
      exact h2)
    (continuous_prod_of_discrete_left.2 fun r => (hT r).continuousOn.domRestrict)
    (fun a b h => by
      obtain ⟨h1, h2⟩ := hTi a.1 b.1 a.2 a.2.2 b.2 b.2.2 h
      exact Prod.ext h1 (Subtype.ext h2))
    (fun b => hQ _ _)
    (fun b₀ v hv hvb => by
      have h := hQo b₀.1 b₀.2 (fun s => v (b₀.1, s)) (ContinuousAt.comp (x := b₀.2)
        (f := fun s : Icc (0 : ℝ) 1 => (b₀.1, s)) hv (by fun_prop)) hvb
      filter_upwards [(continuous_fst.tendsto b₀).eventually
        (by simp : ∀ᶠ r in 𝓝 b₀.1, r = b₀.1),
        (continuous_snd.tendsto b₀).eventually h] with b h1 h2
      obtain ⟨r, s⟩ := b
      obtain rfl : r = b₀.1 := h1
      exact h2)
    (fun a b h => hPT a.1 a.2 a.2.2 b.1 b.2 b.2.2 h)
    (fun b hb => hB b.1 b.2 b.2.2 fun c q hq h => hb ⟨(c, ⟨q, hq⟩), h⟩)
  obtain ⟨Θ, hΘs, hΘ₀, hΘ, hΘa⟩ :=
    FurtherTheorems.FibredClass.exists_contMDiff_flow_of_tangent hV hVb
  have hstrip := fun r δ => exists_strips_of_flow hΘs hΘ₀ hΘ hΘa (hT r) δ
  have hinj : ∀ r, ∀ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n)
      (fun p : ℝ × ℝ => Θ (δ * p.1) (T r p.2)) (univ ×ˢ Icc 0 1) (0, s)) := by
    intro r δ hδ s hs
    refine (injective_iff_map_eq_zero (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n)
      (fun p : ℝ × ℝ => Θ (δ * p.1) (T r p.2)) (univ ×ˢ Icc 0 1) (0, s))).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hQi r s hs _ (hVQ (r, ⟨s, hs⟩))) (v.1 * δ) v.2
      ((((hstrip r δ).2 s hs).1 v).symm.trans hv)
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_right hδ.ne') h2
  obtain ⟨δ₀, hδ₀, hδi⟩ := exists_pos_injOn_strips
    (F := fun r (p : ℝ × ℝ) => Θ (1 * p.1) (T r p.2)) (fun r => (hstrip r 1).1.of_le (by simp))
    (fun r r' s hs s' hs' h => hTi r r' s hs s' hs' (by simpa [hΘ₀] using h))
    (fun r => hinj r 1 one_pos)
  have hpatch : ∀ c, ∀ y ∈ Icc (0 : ℝ) 1, ∃ φ : ℝ → ℝ → ℝ,
      (∀ t, MapsTo (φ t) (Ioo 0 1) (Ioo 0 1) ∧ MapsTo (φ t) (Icc 0 1) (Icc 0 1)) ∧
        ∀ t, ∀ x ∈ Icc 0 1, Θ t (P c (x, y)) = P c (φ t x, y) := fun c y hy =>
    exists_flow_eq_patch (w := fun x => a c (x, y)) ((ha c).comp (by fun_prop))
      (.intro ((has c).isCompact.image continuous_fst) fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩)
      (fun x hx => ((hP c).contMDiffAt ((hO c).mem_nhds (hKO c ⟨hx, hy⟩))).mdifferentiableAt
        (by simp)) (ha₀ c y) (ha₁ c y) hV (fun x hx => hVP (c, ⟨(x, y), hx, hy⟩)) hΘ₀ hΘ
  obtain ⟨δ, hδ, hδρ⟩ : ∃ δ > 0, δ * ρ = δ₀ := ⟨δ₀ / ρ, div_pos hδ₀ hρ, div_mul_cancel₀ _ hρ.ne'⟩
  have hder : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n)
      (fun p : ℝ × ℝ => Θ (δ * p.1) (T r p.2)) (univ ×ˢ Icc 0 1) (0, s) ((1 : ℝ), (0 : ℝ)) :
        EuclideanSpace ℝ (Fin n)) = δ • @id (EuclideanSpace ℝ (Fin n)) (V (T r s)) := by
    intro r s hs
    have h := ((hstrip r δ).2 s hs).1 ((1 : ℝ), (0 : ℝ))
    rwa [one_mul, zero_smul, add_zero] at h
  refine ⟨fun r p => Θ (δ * p.1) (T r p.2), fun r => (hstrip r δ).1, fun r s => by simp [hΘ₀],
    fun r s hs => (hder r s hs) ▸ hQc r s δ hδ _ (hVQ (r, ⟨s, hs⟩)),
    ⟨δ, hδ, fun r s hs c q hq h => ?_⟩, fun r p hp => ?_,
    fun r r' p p' hp hp2 hp' hp2' h => ?_, fun r p => ?_, fun r p c q hq h => ?_,
    fun r s c x hx y hy h u => ?_⟩
  · have h1 : @id (EuclideanSpace ℝ (Fin n)) (V (T r s)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (P c) q (a c q, (0 : ℝ)) := by
      rw [h]
      exact hVP (c, ⟨q, hq⟩)
    refine ((hder r s hs).trans (congrArg (δ • ·) h1)).trans
      (((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (P c) q).map_smul δ (a c q, (0 : ℝ))).symm.trans ?_)
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ n) (P c) q)
      (show (δ • (a c q, (0 : ℝ)) : ℝ × ℝ) = (δ * a c q, 0) by simp)
  · exact ((hstrip r δ).2 p.2 hp.2).2 p.1 (hinj r δ hδ p.2 hp.2)
  · have hle : ∀ x : ℝ, |x| ≤ ρ → |δ * x| ≤ δ₀ := fun x hx => by
      rw [abs_mul, abs_of_pos hδ, ← hδρ]
      exact mul_le_mul_of_nonneg_left hx hδ.le
    obtain ⟨h1, h2⟩ := hδi r r' (δ * p.1, p.2) (δ * p'.1, p'.2) (hle _ hp) hp2 (hle _ hp') hp2'
      (by simpa using h)
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact ⟨h1, Prod.ext (mul_left_cancel₀ hδ.ne' h3) h4⟩
  · obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_flow hΘs hΘ₀ hΘa (δ * p.1)
    show (𝓡∂ n).IsBoundaryPoint (Θ (δ * p.1) (T r p.2)) ↔ _
    rw [← hΦ]
    exact ((Φ.isLocalDiffeomorph _).isBoundaryPoint_iff (by simp)).symm
  · obtain ⟨φ, hφ, hφP⟩ := hpatch c q.2 hq.2
    refine ⟨φ (-(δ * p.1)) q.1, (hφ _).2 hq.1, ?_⟩
    rw [← hφP _ _ hq.1, Prod.mk.eta, ← h, ← hΘa, neg_add_cancel, hΘ₀]
  · obtain ⟨φ, hφ, hφP⟩ := hpatch c y hy
    refine ⟨φ (δ * u) x, (hφ _).1 hx, ?_⟩
    rw [← hφP _ _ (Ioo_subset_Icc_self hx), ← h]

end Manifold
