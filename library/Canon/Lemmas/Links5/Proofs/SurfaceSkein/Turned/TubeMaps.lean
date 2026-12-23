/-
Tubes around embedded squares in a thickened surface, and maps of the thickened surface that are
given in each tube by a map of the coordinates.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.RibbonGraph.Surface.Generic.TubeMotion
import Canon.Lemmas.RibbonGraph.Surface.SquareTube

/-!
# Maps given in tubes

Disjoint embedded climbing squares in `M × ℝ`, for an oriented surface `M`, have disjoint tubes.
In each tube let a smooth family of maps of the coordinates be given, supported in a compact subset.
Together they are a smooth family of maps of `M × ℝ`. In contrast to
`RibbonGraphB.exists_tube_motion` the tubes stand still, and each has its own maps.

## Main results

* `Links5.SurfaceSkein.exists_stillTubes`: the tubes.
* `Links5.SurfaceSkein.exists_tubeMaps`: the maps of `M × ℝ`.
-/

open Set Function RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

namespace Links5.SurfaceSkein

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- A smooth map of an open set of space to `M × ℝ` is a local diffeomorphism where it keeps the
orientation. -/
theorem isLocalDiffeomorphAt_of_det3_pos {f : ℝ × ℝ × ℝ → M × ℝ} {W : Set (ℝ × ℝ × ℝ)}
    (hW : IsOpen W) (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f W)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ W)
    (h : 0 < det3 (spaceDeriv f x (1, 0, 0)) (spaceDeriv f x (0, 1, 0))
      (spaceDeriv f x (0, 0, 1))) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f x := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) f x :=
    (hf.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  set D : ℝ × ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) f x with hD
  set L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp D with hL
  have hLv : ∀ v, L v = spaceDeriv f x v := fun v => (spaceDeriv_eq_mfderiv hd v).symm
  simp only [← hLv] at h
  have hinj : Injective D := fun u v huv =>
    injective_of_det3_pos L h (congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) huv)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.eventually_of_mem (hW.mem_nhds hx) fun y hy =>
      hf.contMDiffAt (hW.mem_nhds hy)) ?_
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp)).1 hinj⟩

variable [IsOrientedAtlas M] [T2Space M]

/-- **Tubes around squares.** Finitely many disjoint embedded climbing squares in an open set of
`M × ℝ` extend to parametrisations of neighbourhoods of them in it, disjoint and keeping the
orientation. -/
theorem exists_stillTubes {ι : Type*} [Finite ι] {κ : ι → ℝ × ℝ → M × ℝ}
    (hκ : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (κ c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Injective (spaceDeriv (κ c) q))
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (spaceDeriv (κ c) q (0, 1)).2.2)
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c q = κ c' q' → c = c' ∧ q = q')
    {N : Set (M × ℝ)} (hN : IsOpen N) (hκN : ∀ c, ∀ q ∈ unitSquare, κ c q ∈ N) :
    ∃ (T : ι → ℝ × ℝ × ℝ → M × ℝ) (W : Set (ℝ × ℝ × ℝ)), IsOpen W ∧
      (∀ q ∈ unitSquare, flatSquare q ∈ W) ∧
      (∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (T c) W) ∧
      (∀ c q, T c (flatSquare q) = κ c q) ∧
      (∀ c, ∀ v ∈ W, 0 < det3 (spaceDeriv (T c) v (1, 0, 0)) (spaceDeriv (T c) v (0, 1, 0))
        (spaceDeriv (T c) v (0, 0, 1))) ∧
      (∀ c c', ∀ v ∈ W, ∀ v' ∈ W, T c v = T c' v' → c = c' ∧ v = v') ∧
      ∀ c, MapsTo (T c) W N := by
  obtain ⟨T, W, hW, hW0, hT, hT0, -, hdet, -, hTinj, hTN⟩ := exists_tubes
    (κ := fun _ => κ) (N := univ ×ˢ N) (fun c => (hκ c).comp contDiff_snd.contMDiff)
    (fun _ _ => himm) (fun _ _ => hup) (fun _ _ => hinj) (isOpen_univ.prod hN)
    fun _ _ c q hq => ⟨mem_univ _, hκN c q hq⟩
  have h0 : Continuous fun v : ℝ × ℝ × ℝ => ((0 : ℝ), v) := by fun_prop
  refine ⟨fun c v => T c (0, v), (fun v => ((0 : ℝ), v)) ⁻¹' W, hW.preimage h0,
    fun q hq => hW0 0 ⟨le_rfl, zero_le_one⟩ q hq, fun c => (hT c).comp
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun v hv => hv,
    fun c q => hT0 c 0 q.1 q.2, fun c v hv => hdet c (0, v) hv, fun c c' v hv v' hv' h => ?_,
    fun c v hv => (hTN c (0, v) hv).2⟩
  obtain ⟨h1, h2⟩ := hTinj c c' (0, v) hv (0, v') hv' rfl h
  exact ⟨h1, congrArg Prod.snd h2⟩

omit [IsOrientedAtlas M] in
/-- **Maps given in tubes.** Let `T c` be disjoint tubes, and for each of them let `k c t` be a
smooth family of injective maps of its coordinates that keep the orientation, supported in a compact
set. Then there is a smooth family of injective maps of `M × ℝ` that keep the orientation, is `k c`
in the tube `T c`, and is trivial off the tubes. -/
theorem exists_tubeMaps {ι : Type*} [Finite ι] {T : ι → ℝ × ℝ × ℝ → M × ℝ}
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    (hT : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (T c) W)
    (hdet : ∀ c, ∀ v ∈ W, 0 < det3 (spaceDeriv (T c) v (1, 0, 0)) (spaceDeriv (T c) v (0, 1, 0))
      (spaceDeriv (T c) v (0, 0, 1)))
    (hinj : ∀ c c', ∀ v ∈ W, ∀ v' ∈ W, T c v = T c' v' → c = c' ∧ v = v')
    {k : ι → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hk : ∀ c, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => k c z.1 z.2) {K : ι → Set (ℝ × ℝ × ℝ)}
    (hK : ∀ c, IsCompact (K c)) (hKW : ∀ c, K c ⊆ W) (hid : ∀ c t, ∀ v ∉ K c, k c t v = v)
    (hkinj : ∀ c t, Injective (k c t))
    (hkdet : ∀ c t v, 0 < det3 (fderiv ℝ (k c t) v (1, 0, 0)) (fderiv ℝ (k c t) v (0, 1, 0))
      (fderiv ℝ (k c t) v (0, 0, 1))) :
    ∃ R : ℝ → M × ℝ → M × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × M × ℝ => R z.1 z.2) ∧
      (∀ t c, ∀ v ∈ W, R t (T c v) = T c (k c t v)) ∧
      (∀ t x, (∀ c, x ∉ T c '' K c) → R t x = x) ∧ (∀ t, Injective (R t)) ∧
      ∀ t x, 0 < det3 (spaceMapDeriv (R t) x (1, 0, 0)) (spaceMapDeriv (R t) x (0, 1, 0))
        (spaceMapDeriv (R t) x (0, 0, 1)) := by
  classical
  have hTinj (c : ι) : InjOn (T c) W := fun v hv v' hv' h => (hinj c c v hv v' hv' h).2
  have hloc (c : ι) : ∀ v ∈ W,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (T c) v := fun v hv =>
    isLocalDiffeomorphAt_of_det3_pos hW (hT c) hv (hdet c v hv)
  have hmaps (c : ι) (t : ℝ) : MapsTo (k c t) W W := fun v hv => by
    by_contra hv'
    have h := hid c t _ fun hK' => hv' (hKW c hK')
    rw [hkinj c t h] at hv'
    exact hv' hv
  -- the map in one tube
  set g : ι → ℝ → M × ℝ → M × ℝ := fun c t => Manifold.implantOn (T c) W (k c t) with hg
  have hgs (c : ι) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => g c z.1 z.2) :=
    Manifold.contMDiff_implantOn hW (hloc c) (hTinj c) (hK c) (hKW c) (hk c) (hid c)
      fun t v hv => hmaps c t hv
  set R : ℝ → M × ℝ → M × ℝ := fun t x =>
    if h : ∃ c, x ∈ T c '' W then g h.choose t x else x with hR
  have hRc (c : ι) (t : ℝ) {x : M × ℝ} (hx : x ∈ T c '' W) : R t x = g c t x := by
    have h : ∃ c, x ∈ T c '' W := ⟨c, hx⟩
    have hc : h.choose = c := by
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨v', hv', h'⟩ := h.choose_spec
      exact (hinj _ _ v' hv' v hv h').1
    simp only [hR, dif_pos h, hc]
  have hRout (t : ℝ) (x : M × ℝ) (hx : ∀ c, x ∉ T c '' K c) : R t x = x := by
    by_cases h : ∃ c, x ∈ T c '' W
    · obtain ⟨c, hc⟩ := h
      rw [hRc c t hc]
      exact Manifold.implantOn_of_notMem_image (hTinj c) (hid c t) (hx c)
    · simp only [hR, dif_neg h]
  have hRT (t : ℝ) (c : ι) (v : ℝ × ℝ × ℝ) (hv : v ∈ W) : R t (T c v) = T c (k c t v) := by
    rw [hRc c t ⟨v, hv, rfl⟩]
    exact Manifold.implantOn_apply (hTinj c) _ hv
  have hopen (c : ι) : IsOpen (T c '' W) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hW (hloc c)
  have hclosed : IsClosed (⋃ c, T c '' K c) := isClosed_iUnion_of_finite fun c =>
    Manifold.isClosed_image_of_isLocalDiffeomorphAt (hloc c) (hK c) (hKW c)
  have hcases (x : M × ℝ) : (∃ c, ∃ v ∈ W, T c v = x) ∨ x ∈ (⋃ c, T c '' K c)ᶜ := by
    by_cases h : x ∈ ⋃ c, T c '' K c
    · obtain ⟨c, v, hv, rfl⟩ := mem_iUnion.1 h
      exact Or.inl ⟨c, v, hKW c hv, rfl⟩
    · exact Or.inr h
  have hRs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => R z.1 z.2) := fun z => by
    rcases hcases z.2 with ⟨c, v, hv, hz⟩ | h
    · refine (hgs c z).congr_of_eventuallyEq ?_
      filter_upwards [((hopen c).preimage continuous_snd).mem_nhds
        (show z.2 ∈ T c '' W from ⟨v, hv, hz⟩)] with y hy
      exact hRc c y.1 hy
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hclosed.isOpen_compl.preimage continuous_snd).mem_nhds h] with y hy
      exact hRout y.1 y.2 fun c hc => hy (mem_iUnion.2 ⟨c, hc⟩)
  refine ⟨R, hRs, hRT, hRout, fun t x y hxy => ?_, fun t x => ?_⟩
  · by_cases hx : ∃ c, ∃ v ∈ W, T c v = x
    · obtain ⟨c, v, hv, rfl⟩ := hx
      by_cases hy : ∃ c, ∃ v ∈ W, T c v = y
      · obtain ⟨c', v', hv', rfl⟩ := hy
        rw [hRT t c v hv, hRT t c' v' hv'] at hxy
        obtain ⟨rfl, h⟩ := hinj c c' _ (hmaps c t hv) _ (hmaps c' t hv') hxy
        rw [hkinj c t h]
      · rw [hRT t c v hv, hRout t y fun c' ⟨v', hv', h⟩ => hy ⟨c', v', hKW c' hv', h⟩] at hxy
        exact absurd ⟨c, _, hmaps c t hv, hxy⟩ hy
    · rw [hRout t x fun c' ⟨v', hv', h⟩ => hx ⟨c', v', hKW c' hv', h⟩] at hxy
      by_cases hy : ∃ c, ∃ v ∈ W, T c v = y
      · obtain ⟨c', v', hv', rfl⟩ := hy
        rw [hRT t c' v' hv'] at hxy
        exact absurd ⟨c', _, hmaps c' t hv', hxy.symm⟩ hx
      · rwa [hRout t y fun c' ⟨v', hv', h⟩ => hy ⟨c', v', hKW c' hv', h⟩] at hxy
  · rcases hcases x with ⟨c, v, hv, rfl⟩ | h
    · have hd {u : ℝ × ℝ × ℝ} (hu : u ∈ W) :=
        ((hT c).contMDiffAt (hW.mem_nhds hu)).mdifferentiableAt (n := ∞) (by simp)
      have hRt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (R t) :=
        hRs.comp (contMDiff_const.prodMk contMDiff_id)
      exact det3_pos_of_semiconj (k := k c t) (hd hv) (hd (hmaps c t hv))
        (hRt.mdifferentiableAt (by simp))
        (((hk c).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) v)
        (Filter.eventually_of_mem (hW.mem_nhds hv) fun u hu => hRT t c u hu) (hdet c v hv)
        (hdet c _ (hmaps c t hv)) (hkdet c t v)
    · have h' : ∀ᶠ y in 𝓝 x, R t y = y := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds h] with y hy
        exact hRout t y fun c hc => hy (mem_iUnion.2 ⟨c, hc⟩)
      simp [spaceMapDeriv_of_eventually_eq_id h', det3]

end Links5.SurfaceSkein

end
