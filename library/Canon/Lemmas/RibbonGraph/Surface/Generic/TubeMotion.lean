/-
Families of maps of space given in the coordinates of tubes.
-/
import Canon.Lemmas.RibbonGraph.Surface.Generic.Legs
import Canon.Lemmas.Manifold.CircleExp

/-!
# Motions inside tubes

A smooth family of self-maps `k e t` of the coordinates of disjoint tubes `T c`, the identity
outside a compact set and carrying it into itself, gives a smooth family of self-maps of
`M × ℝ`, the identity outside the tubes. Where `k e t` is an orientation preserving bijection, so
is the map of `M × ℝ`.

## Main statements

* `RibbonGraphB.exists_tube_motion`: the family.
-/

open Set Function Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [T2Space M]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [T2Space M] in
/-- A map of `M × ℝ` conjugate near a point to an orientation preserving map of space keeps the
orientation there. -/
theorem det3_pos_of_semiconj {f : ℝ × ℝ × ℝ → M × ℝ} {k : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {Θ : M × ℝ → M × ℝ} {v : ℝ × ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) f v)
    (hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) f (k v))
    (hΘ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ (f v))
    (hk : DifferentiableAt ℝ k v) (h : (fun u => Θ (f u)) =ᶠ[𝓝 v] fun u => f (k u))
    (hpos : 0 < det3 (spaceDeriv f v (1, 0, 0)) (spaceDeriv f v (0, 1, 0))
      (spaceDeriv f v (0, 0, 1)))
    (hpos' : 0 < det3 (spaceDeriv f (k v) (1, 0, 0)) (spaceDeriv f (k v) (0, 1, 0))
      (spaceDeriv f (k v) (0, 0, 1)))
    (hdet : 0 < det3 (fderiv ℝ k v (1, 0, 0)) (fderiv ℝ k v (0, 1, 0))
      (fderiv ℝ k v (0, 0, 1))) :
    0 < det3 (spaceMapDeriv Θ (f v) (1, 0, 0)) (spaceMapDeriv Θ (f v) (0, 1, 0))
      (spaceMapDeriv Θ (f v) (0, 0, 1)) := by
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => (Θ (f u)).1) v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => (f (k u)).1) v :=
    Filter.EventuallyEq.mfderiv_eq (h.mono fun y hy => congrArg Prod.fst hy)
  have e2 : fderiv ℝ (fun u => (Θ (f u)).2) v = fderiv ℝ (fun u => (f (k u)).2) v :=
    Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrArg Prod.snd hy)
  have e : ∀ w, spaceDeriv (fun u => Θ (f u)) v w = spaceDeriv (fun u => f (k u)) v w := fun w =>
    Prod.ext (congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ => (L w).1) e1 :) (Prod.ext
      (congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ => (L w).2) e1 :)
      (congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ => L w) e2 :))
  obtain ⟨L, hL⟩ := exists_spaceDerivCLM f (k v)
  have key : ∀ w, spaceMapCLM Θ (f v) (spaceDeriv f v w) = L (fderiv ℝ k v w) := fun w => by
    rw [← spaceDeriv_comp_space hΘ hf, e, spaceDeriv_comp_model hf' hk, hL]
  have h1 := det3_map (spaceMapCLM Θ (f v)) (spaceDeriv f v (1, 0, 0)) (spaceDeriv f v (0, 1, 0))
    (spaceDeriv f v (0, 0, 1))
  rw [key, key, key, det3_map L, hL, hL, hL] at h1
  simp only [← spaceMapCLM_apply]
  exact pos_of_mul_pos_left (h1 ▸ mul_pos hpos' hdet) hpos.le

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- **Motions inside tubes.** A family of maps of the coordinates, the identity outside a compact
subset of the tubes, gives a family of maps of `M × ℝ`, bijective and keeping the orientation
where the coordinate maps are. -/
theorem exists_tube_motion {ι : Type*} [Finite ι] {T : ι → ℝ × ℝ × ℝ × ℝ → M × ℝ}
    {W : Set (ℝ × ℝ × ℝ × ℝ)} (hW : IsOpen W)
    (hT : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (T c) W)
    (hdet : ∀ c, ∀ w ∈ W, 0 < det3 (spaceDeriv (fun u => T c (w.1, u)) w.2 (1, 0, 0))
      (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 1, 0))
      (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 0, 1)))
    (hloc : ∀ c, ∀ w ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞ (fun w => (w.1, T c w)) w)
    (hinj : ∀ c c', ∀ w ∈ W, ∀ w' ∈ W, w.1 = w'.1 → T c w = T c' w' → c = c' ∧ w = w')
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (k : P → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hk : ContDiff ℝ ∞ fun z : P × ℝ × ℝ × ℝ × ℝ => k z.1 z.2.1 z.2.2)
    {Z : Set (ℝ × ℝ × ℝ × ℝ)} (hZ : IsCompact Z) (hZW : Z ⊆ W)
    (hid : ∀ e t v, (t, v) ∉ Z → k e t v = v) (hmaps : ∀ e t v, (t, v) ∈ Z → (t, k e t v) ∈ Z) :
    ∃ Φ : P → ℝ → M × ℝ → M × ℝ,
      ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : P × ℝ × M × ℝ => Φ z.1 z.2.1 z.2.2) ∧
      (∀ e c, ∀ w ∈ W, Φ e w.1 (T c w) = T c (w.1, k e w.1 w.2)) ∧
      (∀ e t p, (∀ c, ∀ w ∈ Z, (w.1, T c w) ≠ (t, p)) → Φ e t p = p) ∧
      ∀ e t, Bijective (k e t) → (∀ v, 0 < det3 (fderiv ℝ (k e t) v (1, 0, 0))
        (fderiv ℝ (k e t) v (0, 1, 0)) (fderiv ℝ (k e t) v (0, 0, 1))) →
        Bijective (Φ e t) ∧ ∀ p, 0 < det3 (spaceMapDeriv (Φ e t) p (1, 0, 0))
          (spaceMapDeriv (Φ e t) p (0, 1, 0)) (spaceMapDeriv (Φ e t) p (0, 0, 1)) := by
  classical
  set q : ι → P × ℝ × ℝ × ℝ × ℝ → P × ℝ × M × ℝ :=
    fun c => Prod.map id fun w => (w.1, T c w) with hq
  set W' : Set (P × ℝ × ℝ × ℝ × ℝ) := univ ×ˢ W with hW'
  have hkW : ∀ e t v, (t, v) ∈ W → (t, k e t v) ∈ W := fun e t v hv => by
    by_cases hZv : (t, v) ∈ Z
    · exact hZW (hmaps e t v hZv)
    · rwa [hid e t v hZv]
  have hW'o : IsOpen W' := isOpen_univ.prod hW
  have hq1 : ∀ c, InjOn (q c) W' := by
    rintro c ⟨e, w⟩ ⟨-, hw⟩ ⟨e', w'⟩ ⟨-, hw'⟩ h
    simp only [hq, Prod.map, Prod.mk.injEq, id] at h
    exact Prod.ext h.1 (hinj c c w hw w' hw' h.2.1 h.2.2).2
  have hq2 : Pairwise fun i j => Disjoint (q i '' W') (q j '' W') := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨⟨e, w⟩, ⟨-, hw⟩, rfl⟩ ⟨⟨e', w'⟩, ⟨-, hw'⟩, h⟩
    simp only [hq, Prod.map, Prod.mk.injEq, id] at h
    exact hij (hinj j i w' hw' w hw h.2.1 h.2.2).1.symm
  have hq3 : ∀ c, ∀ z ∈ W', IsLocalDiffeomorphAt (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ))
      (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))) ∞ (q c) z := fun c z hz =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, P) P ∞).isLocalDiffeomorph z.1)
      (hloc c z.2 hz.2)
  set C' : Set (P × ℝ × ℝ × ℝ × ℝ) := univ ×ˢ Z with hC'
  have hC'W : C' ⊆ W' := fun z hz => ⟨trivial, hZW hz.2⟩
  have hclosed : IsClosed (⋃ c, q c '' C') := by
    refine isClosed_iUnion_of_finite fun c => ?_
    rw [show q c '' C' = univ ×ˢ ((fun w => (w.1, T c w)) '' Z) by
      simp only [hq, hC', Set.prodMap_image_prod, Set.image_id]]
    exact isClosed_univ.prod (hZ.image_of_continuousOn
      (continuous_fst.continuousOn.prodMk ((hT c).continuousOn.mono hZW))).isClosed
  set k' : P × ℝ × ℝ × ℝ × ℝ → P × ℝ × ℝ × ℝ × ℝ := fun z => (z.1, z.2.1, k z.1 z.2.1 z.2.2)
    with hk'
  have hk's : ∀ z ∈ W', ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ))
      (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)) ∞ k' z := fun z _ => by
    refine contMDiffAt_fst.prodMk ?_
    exact (((contDiff_fst.comp contDiff_snd).prodMk hk).contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffAt
  have hk'id : ∀ z ∉ C', k' z = z := fun z hz =>
    Prod.ext rfl (Prod.ext rfl (hid _ _ _ fun h => hz ⟨trivial, h⟩))
  have hk'W : MapsTo k' W' W' := fun z hz => ⟨trivial, hkW _ _ _ hz.2⟩
  have hsm := Manifold.contMDiff_implantFamily hW'o hq3 hq1 hq2 hC'W hclosed hk's hk'id hk'W
  set Φ : P → ℝ → M × ℝ → M × ℝ :=
    fun e t p => (Manifold.implantFamily q W' k' (e, t, p)).2.2 with hΦ
  have happ : ∀ e c, ∀ w ∈ W, Φ e w.1 (T c w) = T c (w.1, k e w.1 w.2) := fun e c w hw => by
    have h := Manifold.implantFamily_apply hq1 hq2 k' c (show (e, w) ∈ W' from ⟨trivial, hw⟩)
    exact congrArg (fun z : P × ℝ × M × ℝ => z.2.2) h
  have hout : ∀ e t p, (∀ c, ∀ w ∈ Z, (w.1, T c w) ≠ (t, p)) → Φ e t p = p := by
    intro e t p h
    have h' := Manifold.implantFamily_of_notMem_image hq1 hq2 hk'id (x := (e, t, p)) fun c => by
      rintro ⟨⟨e', w⟩, ⟨-, hw⟩, he⟩
      exact h c w hw (congrArg Prod.snd he)
    exact congrArg (fun z : P × ℝ × M × ℝ => z.2.2) h'
  have hΦs : ∀ e t, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (Φ e t) :=
    fun e t => (contMDiff_snd.comp contMDiff_snd).comp
      (hsm.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)))
  refine ⟨Φ, (contMDiff_snd.comp contMDiff_snd).comp hsm, happ, hout, fun e t hbij hpos => ?_⟩
  have happ' : ∀ c v, (t, v) ∈ W → Φ e t (T c (t, v)) = T c (t, k e t v) := fun c v hv =>
    happ e c (t, v) hv
  have houtW : ∀ p, (∀ c v, (t, v) ∈ W → T c (t, v) ≠ p) → Φ e t p = p := fun p h =>
    hout e t p fun c w hw he => by
      obtain ⟨w₁, w₂⟩ := w
      obtain rfl : w₁ = t := congrArg Prod.fst he
      exact h c w₂ (hZW hw) (congrArg Prod.snd he)
  have hkW' : ∀ v, (t, k e t v) ∈ W → (t, v) ∈ W := fun v hv => by
    by_contra hv'
    rw [hid e t v fun h => hv' (hZW h)] at hv
    exact hv' hv
  refine ⟨⟨fun p p' h => ?_, fun p => ?_⟩, fun p => ?_⟩
  · by_cases hp : ∃ c v, (t, v) ∈ W ∧ T c (t, v) = p
    · obtain ⟨c, v, hv, rfl⟩ := hp
      rw [happ' c v hv] at h
      by_cases hp' : ∃ c' v', (t, v') ∈ W ∧ T c' (t, v') = p'
      · obtain ⟨c', v', hv', rfl⟩ := hp'
        rw [happ' c' v' hv'] at h
        obtain ⟨rfl, h'⟩ := hinj c c' _ (hkW e t v hv) _ (hkW e t v' hv') rfl h
        rw [hbij.1 (Prod.mk.inj h').2]
      · push Not at hp'
        rw [houtW p' hp'] at h
        exact absurd h (hp' c _ (hkW e t v hv))
    · push Not at hp
      rw [houtW p hp] at h
      by_cases hp' : ∃ c' v', (t, v') ∈ W ∧ T c' (t, v') = p'
      · obtain ⟨c', v', hv', rfl⟩ := hp'
        rw [happ' c' v' hv'] at h
        exact absurd h.symm (hp c' _ (hkW e t v' hv'))
      · push Not at hp'
        rwa [houtW p' hp'] at h
  · by_cases hp : ∃ c v, (t, v) ∈ W ∧ T c (t, v) = p
    · obtain ⟨c, v, hv, rfl⟩ := hp
      obtain ⟨u, rfl⟩ := hbij.2 v
      exact ⟨_, happ' c u (hkW' u hv)⟩
    · push Not at hp
      exact ⟨p, houtW p hp⟩
  · by_cases hp : ∃ c v, (t, v) ∈ W ∧ T c (t, v) = p
    · obtain ⟨c, v, hv, rfl⟩ := hp
      have hev : (fun u => Φ e t (T c (t, u))) =ᶠ[𝓝 v] fun u => T c (t, k e t u) := by
        filter_upwards [(Continuous.prodMk_right t).continuousAt.preimage_mem_nhds
          (hW.mem_nhds hv)] with u hu
        exact happ' c u hu
      exact det3_pos_of_semiconj (f := fun u => T c (t, u)) (k := k e t)
        (mdifferentiableAt_slice hW (hT c) hv) (mdifferentiableAt_slice hW (hT c) (hkW e t v hv))
        ((hΦs e t).mdifferentiableAt (by simp))
        ((hk.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
          (by simp) v) hev (hdet c (t, v) hv) (hdet c (t, k e t v) (hkW e t v hv)) (hpos v)
    · push Not at hp
      have hp' : (t, p) ∈ (⋃ c, (fun w => (w.1, T c w)) '' Z)ᶜ := by
        simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
        rintro c ⟨w₁, w₂⟩ hw he
        obtain rfl : w₁ = t := congrArg Prod.fst he
        exact hp c w₂ (hZW hw) (congrArg Prod.snd he)
      have hop : IsOpen (⋃ c, (fun w => (w.1, T c w)) '' Z)ᶜ :=
        (isClosed_iUnion_of_finite fun c => (hZ.image_of_continuousOn
          (continuous_fst.continuousOn.prodMk
            ((hT c).continuousOn.mono hZW))).isClosed).isOpen_compl
      have hev : ∀ᶠ y in 𝓝 p, Φ e t y = y := by
        filter_upwards [(Continuous.prodMk_right t).continuousAt.preimage_mem_nhds
          (hop.mem_nhds hp')] with y hy
        exact hout e t y fun c w hw he => hy (mem_iUnion.2 ⟨c, w, hw, he⟩)
      simp [spaceMapDeriv_of_eventually_eq_id hev, det3]

end RibbonGraphB

end
