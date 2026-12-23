/-
Extension of a map of a region with smooth boundary to an open embedding.
-/
import Canon.Lemmas.Kirby.ZeroTrace.Seam
import Canon.Lemmas.Manifold.ImplantFamily

/-!
# Extension to an open embedding

Let a map `f` of a compact set `s` of a vector space into a compact manifold be continuous and
injective, and let `K ⊆ s` be compact, sent to interior points, such that near `K` the set `s` has
smooth boundary and `f` is a local diffeomorphism up to it.  Then `f` agrees near `K` with an
injective local diffeomorphism of an open set around `K` into the interior of the manifold, whose
values at points outside `s` are not values of `f`.

## Main results

* `Manifold.exists_openExtension`: the extension.
-/

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]

/-- **Extension to an open embedding.**  A continuous injective map `f` of a compact set `s` that
near the compact `K ⊆ s` is a local diffeomorphism up to the smooth boundary of `s`, with interior
values on `K`, agrees with an injective local diffeomorphism `Γ` of an open set `U ⊇ K`, and
`Γ y` is a value of `f` on `s` only for `y ∈ s`. -/
theorem exists_openExtension {f : E → W} {s K : Set E} (hs : IsCompact s)
    (hc : ContinuousOn f s) (hinj : InjOn f s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hint : ∀ p ∈ K, (𝓡∂ 4).IsInteriorPoint (f p)) (hud : UniqueDiffOn ℝ s)
    (hreg : ∀ p ∈ K, ∃ (ρ : E → ℝ) (v : E), ContDiff ℝ ∞ ρ ∧ fderiv ℝ ρ p v ≠ 0 ∧
      ∀ᶠ y in 𝓝 p, y ∈ s ↔ 0 ≤ ρ y)
    (hd : ∀ p ∈ K, ∀ᶠ y in 𝓝 p, y ∈ s → Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) f s y) :
    ∃ (U : Set E) (Γ : E → W), IsOpen U ∧ K ⊆ U ∧
      (∀ y ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡∂ 4) ∞ Γ y) ∧ InjOn Γ U ∧
      MapsTo Γ U ((𝓡∂ 4).interior W) ∧ EqOn Γ f (U ∩ s) ∧
      ∀ y ∈ U, ∀ x ∈ s, Γ y = f x → y = x := by
  classical
  -- the good points
  set G : Set E := {p | (∃ (ρ : E → ℝ) (v : E), ContDiff ℝ ∞ ρ ∧ fderiv ℝ ρ p v ≠ 0 ∧
    ∀ᶠ y in 𝓝 p, y ∈ s ↔ 0 ≤ ρ y) ∧
    ∀ᶠ y in 𝓝 p, y ∈ s → Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) f s y} with hG
  have hGopen : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro p ⟨⟨ρ, v, hρ, hv, hev⟩, hloc⟩
    have hc' : Continuous fun y => fderiv ℝ ρ y v :=
      (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
    filter_upwards [(hc'.continuousAt.eventually_ne hv), hev.eventually_nhds, hloc.eventually_nhds]
      with y h1 h2 h3
    exact ⟨⟨ρ, v, hρ, h1, h2⟩, h3⟩
  obtain ⟨C₁, hC₁, hKC₁, hC₁G⟩ := exists_compact_between hK hGopen
    fun p hp => ⟨hreg p hp, hd p hp⟩
  set A : Set E := C₁ ∩ s
  have hA : IsCompact A := hC₁.inter hs
  have hC : IsClosed (f '' A) := (hA.image_of_continuousOn (hc.mono inter_subset_right)).isClosed
  set inv : W → E := invFunOn f s
  have hinv : ∀ p ∈ s, inv (f p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  obtain ⟨L, hL, hLeq⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓡∂ 4) hC (f := inv)
    (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨⟨ρ, v, hρ, hv, hev⟩, hloc⟩ := hC₁G hp.1
      obtain ⟨Γ, hpΓ, -, hΓ', hΓf⟩ := Kirby.exists_chart_extension hρ hv hev hp.2 (hud p hp.2)
        (hloc.mono fun y hy hys => (hy hys).1) (hloc.self_of_nhds hp.2)
      set κ := extChartAt (𝓡∂ 4) (f p)
      set B : Set W := f '' (s \ Γ.source)
      have hB : IsClosed B :=
        ((hs.diff Γ.open_source).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
      have hpB : f p ∉ B := by
        rintro ⟨p', ⟨hp', hp'Γ⟩, e⟩
        exact hp'Γ (hinj hp' hp.2 e ▸ hpΓ)
      have hκp : κ (f p) ∈ Γ.target := by
        rw [← ((hΓf p hpΓ).2 hp.2).2]
        exact Γ.map_source hpΓ
      refine ⟨(κ.source ∩ κ ⁻¹' Γ.target) ∩ Bᶜ,
        inter_mem (inter_mem (extChartAt_source_mem_nhds _)
          ((continuousAt_extChartAt _).preimage_mem_nhds (Γ.open_target.mem_nhds hκp)))
          (hB.isOpen_compl.mem_nhds hpB), Γ.symm ∘ κ, ?_, ?_⟩
      · exact (contMDiffOn_iff_contDiffOn.2 hΓ').comp
          (contMDiffOn_extChartAt.mono fun z hz => by
            simpa [κ, extChartAt_source] using hz.1.1) fun z hz => hz.1.2
      · rintro _ ⟨⟨-, hzB⟩, p', hp', rfl⟩
        have hp'Γ : p' ∈ Γ.source := by
          by_contra h
          exact hzB ⟨p', ⟨hp'.2, h⟩, rfl⟩
        show Γ.symm (κ (f p')) = inv (f p')
        rw [← ((hΓf p' hp'Γ).2 hp'.2).2, Γ.left_inv hp'Γ, hinv p' hp'.2])
  have hLA : ∀ p ∈ A, L (f p) = p := fun p hp => by rw [hLeq ⟨p, hp, rfl⟩, hinv p hp.2]
  have hbij : ∀ p ∈ K, Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) L (f p)) := by
    intro p hp
    obtain ⟨-, Af, hAf, hAfb⟩ := (hd p hp).self_of_nhds (hKs hp)
    set dL := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) L (f p)
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) (L ∘ f) s p (dL.comp Af) :=
      ((hL.mdifferentiableAt (by simp)).hasMFDerivAt).comp_hasMFDerivWithinAt p hAf
    have h2 : HasFDerivWithinAt (L ∘ f) ((dL.comp Af : E →L[ℝ] E)) s p :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
    have hA' : A ∈ 𝓝[s] p :=
      inter_mem (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 (hKC₁ hp))) self_mem_nhdsWithin
    have h3 : HasFDerivWithinAt (L ∘ f) (ContinuousLinearMap.id ℝ E) s p := by
      refine (hasFDerivWithinAt_id p _).congr_of_eventuallyEq ?_
        (hLA p (mem_of_mem_nhdsWithin (hKs hp) hA'))
      filter_upwards [hA'] with y hy using hLA y hy
    obtain ⟨M, hM, hMw⟩ : ∃ M : E →L[ℝ] E,
        HasFDerivWithinAt (L ∘ f) M s p ∧ ∀ w, M w = dL (Af w) :=
      ⟨dL.comp Af, h2, fun _ => rfl⟩
    have key : ∀ w : E, (dL (Af w) : E) = w :=
      fun w => (hMw w).symm.trans (by rw [(hud p (hKs hp)).eq hM h3]; rfl)
    refine ⟨fun x y hxy => ?_, fun w => ⟨Af w, key w⟩⟩
    obtain ⟨x', rfl⟩ := hAfb.2 x
    obtain ⟨y', rfl⟩ := hAfb.2 y
    have e : x' = y' := (key x').symm.trans (hxy.trans (key y'))
    rw [e]
  have hfK : IsCompact (f '' K) := hK.image_of_continuousOn (hc.mono hKs)
  let O₁ : Set W := interior {x | Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) L x)} ∩
    (𝓡∂ 4).interior W
  have hO₁ : IsOpen O₁ := isOpen_interior.inter ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp))
  have hld : ∀ x ∈ O₁, IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, E) ∞ L x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx.2
      (.of_forall fun y => hL.contMDiffAt) (interior_subset hx.1 :)
  have hKO₁ : f '' K ⊆ O₁ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_interior_iff_mem_nhds.2
      (Manifold.eventually_bijective_mfderiv (hL.contMDiffAt.of_le (by simp)) (hbij p hp)),
      hint p hp⟩
  have hKinj : InjOn L (f '' K) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ e
    rw [hLA p ⟨interior_subset (hKC₁ hp), hKs hp⟩,
      hLA p' ⟨interior_subset (hKC₁ hp'), hKs hp'⟩] at e
    rw [e]
  obtain ⟨N, hN, hNinj⟩ := hKinj.exists_mem_nhdsSet hfK (fun x _ => hL.continuous.continuousAt)
    fun x hx => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := hld x (hKO₁ hx)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ,
        fun a ha b hb e => Φ.injOn ha hb (by rwa [← hΦ ha, ← hΦ hb])⟩
  set F : Set W := f '' (s \ interior C₁)
  have hF : IsClosed F :=
    ((hs.diff isOpen_interior).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  set O₂ : Set W := O₁ ∩ interior N ∩ Fᶜ
  have hO₂ : IsOpen O₂ := (hO₁.inter isOpen_interior).inter hF.isOpen_compl
  have hKO₂ : ∀ p ∈ K, f p ∈ O₂ := fun p hp =>
    ⟨⟨hKO₁ ⟨p, hp, rfl⟩, subset_interior_iff_mem_nhdsSet.2 hN ⟨p, hp, rfl⟩⟩,
      fun ⟨p', ⟨hp', hp'C⟩, e⟩ => hp'C (hinj hp' (hKs hp) e ▸ hKC₁ hp)⟩
  have hLO₂ : ∀ p ∈ s, f p ∈ O₂ → L (f p) = p := fun p hp hpO =>
    hLA p ⟨interior_subset (not_not.1 fun h => hpO.2 ⟨p, ⟨hp, h⟩, rfl⟩), hp⟩
  obtain ⟨V, hV, hVeq⟩ := (continuousOn_iff'.1 hc) O₂ hO₂
  set O : Set W := O₂ ∩ L ⁻¹' V
  have hO : IsOpen O := hO₂.inter (hV.preimage hL.continuous)
  have hOinj : InjOn L O := hNinj.mono fun x hx => interior_subset hx.1.1.2
  have hOld : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, E) ∞ L x := fun x hx => hld x hx.1.1.1
  have hKO : ∀ p ∈ K, f p ∈ O := fun p hp => ⟨hKO₂ p hp, by
    show L (f p) ∈ V
    rw [hLO₂ p (hKs hp) (hKO₂ p hp)]
    exact ((Set.ext_iff.1 hVeq p).1 ⟨hKO₂ p hp, hKs hp⟩).1⟩
  have hback : ∀ x ∈ O, L x ∈ s → f (L x) = x := fun x hx hxs => by
    have hgO : f (L x) ∈ O₂ := ((Set.ext_iff.1 hVeq (L x)).2 ⟨hx.2, hxs⟩).1
    exact hNinj (interior_subset hgO.1.2) (interior_subset hx.1.1.2) (hLO₂ _ hxs hgO)
  have : Nonempty W := ⟨f 0⟩
  refine ⟨L '' O, invFunOn L O, isOpen_image_of_forall_isLocalDiffeomorphAt hO hOld,
    fun p hp => ⟨f p, hKO p hp, hLO₂ p (hKs hp) (hKO p hp).1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact isLocalDiffeomorphAt_invFunOn hO hOinj hx (hOld x hx)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ e
    rw [hOinj.leftInvOn_invFunOn hx, hOinj.leftInvOn_invFunOn hx'] at e
    rw [e]
  · rintro _ ⟨x, hx, rfl⟩
    rw [hOinj.leftInvOn_invFunOn hx]
    exact hx.1.1.1.2
  · rintro _ ⟨⟨x, hx, rfl⟩, hxs⟩
    rw [hOinj.leftInvOn_invFunOn hx]
    exact (hback x hx hxs).symm
  · rintro _ ⟨x, hx, rfl⟩ p hp e
    rw [hOinj.leftInvOn_invFunOn hx] at e
    rw [e]
    exact hLO₂ p hp (e ▸ hx.1)

end Manifold

end
