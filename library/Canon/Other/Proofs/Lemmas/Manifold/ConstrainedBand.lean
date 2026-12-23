import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flows along a band that keep constraints

On a compact band of values of a function `u`, cut out by inequalities on further functions, let
`u` and the functions that vanish at each point be independent there. Then a flow carries each
level in the band to each other at unit speed without leaving the set cut out, and keeps the sets
where chosen functions vanish.

## Main results

* `Canon.exists_mfderiv_single`, `Canon.exists_mfderiv_pair`, `Canon.exists_mfderiv_triple`
* `Canon.eventually_independent`
* `Canon.exists_band_push`
* `Canon.exists_band_deformation`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {ι : Type*} [Fintype ι] {u : M → ℝ} {σ : ι → M → ℝ} {Z : ι → Set M}
  {C : Set M}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A component of a differential is the differential of the component. -/
private theorem comp_mfderiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : M → V} {x : M}
    (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) G x) (L : V →L[ℝ] W) (w : TangentSpace 𝓘(ℝ, E) x) :
    L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x w) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (L ∘ G) x w := by
  rw [(L.hasFDerivAt.hasMFDerivAt.comp x hG.hasMFDerivAt).mfderiv]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A map with independent differentials takes any values on a tangent vector. -/
theorem exists_mfderiv_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → ℝ}
    {g : M → V} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) g x)
    (h : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) (fun y => (f y, g y)) x)) (c : ℝ) (v : V) :
    ∃ w, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x w = c ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g x w = v := by
  obtain ⟨w, hw⟩ := h (c, v)
  have hd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) (fun y => (f y, g y)) x
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x).prod (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g x)) :=
    ⟨hf.hasMFDerivAt.1.prodMk hg.hasMFDerivAt.1, hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  rw [hd.mfderiv] at hw
  exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- Three with independent differentials take any values on a tangent vector. -/
theorem exists_mfderiv_triple {f g e : M → ℝ} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x) (he : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) e x)
    (h : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (f y, g y, e y)) x)) (c v v' : ℝ) :
    ∃ w, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x w = c ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x w = v ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) e x w = v' := by
  have hge : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, e y)) x := hg.prodMk_space he
  obtain ⟨w, hw, hw'⟩ := exists_mfderiv_pair hf hge h c (v, v')
  have hd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, e y)) x
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x).prod (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) e x)) :=
    ⟨hg.hasMFDerivAt.1.prodMk he.hasMFDerivAt.1, hg.hasMFDerivAt.2.prodMk he.hasMFDerivAt.2⟩
  rw [hd.mfderiv] at hw'
  exact ⟨w, hw, congrArg Prod.fst hw', congrArg Prod.snd hw'⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A function whose differential is not zero takes any value on a tangent vector. -/
theorem exists_mfderiv_single {f : M → ℝ} {x : M} (h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0) (c : ℝ) :
    ∃ w, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x w = c := by
  let D : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
  obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
    by_contra! h'
    exact h (ContinuousLinearMap.ext h')
  exact ⟨(c / D v) • v, show D _ = c by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
open Classical in
/-- Independent differentials at a point make the map of the functions attached there submersive. -/
private theorem active_submersion (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u)
    (hσ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (σ i)) {x : M}
    (hind : ∀ (c : ℝ) (v : ι → ℝ), ∃ w, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x w = c ∧
      ∀ i, x ∈ Z i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (σ i) x w = v i) :
    let G : M → ℝ × ({i // x ∈ Z i} → ℝ) := fun y => (u y, fun i => σ i.1 y)
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ({i // x ∈ Z i} → ℝ)) ∞ G ∧
      (∀ y, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ({i // x ∈ Z i} → ℝ)) G y) ∧
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ({i // x ∈ Z i} → ℝ)) G x) := by
  classical
  intro G
  have hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ({i // x ∈ Z i} → ℝ)) ∞ G :=
    hu.prodMk_space (contMDiff_pi_space.2 fun i => hσ i.1)
  have hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ({i // x ∈ Z i} → ℝ)) G y :=
    fun y => (hG y).mdifferentiableAt (by simp)
  refine ⟨hG, hd, fun p => ?_⟩
  obtain ⟨w, hw, hwi⟩ := hind p.1 fun i => if h : x ∈ Z i then p.2 ⟨i, h⟩ else 0
  refine ⟨w, Prod.ext ((comp_mfderiv (hd x) (ContinuousLinearMap.fst ℝ ℝ _) w).trans hw)
    (funext fun i => ?_)⟩
  exact (comp_mfderiv (hd x) ((ContinuousLinearMap.proj (φ := fun _ : {i // x ∈ Z i} => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ ℝ _)) w).trans ((hwi i i.2).trans (dif_pos i.2))

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Where the differentials of the functions attached at a point are independent, so are nearby
those of the functions attached there. -/
theorem eventually_independent (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u)
    (hσ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (σ i)) (hZ : ∀ i, IsClosed (Z i)) {x : M}
    (hind : ∀ (c : ℝ) (v : ι → ℝ), ∃ w, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x w = c ∧
      ∀ i, x ∈ Z i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (σ i) x w = v i) :
    ∀ᶠ y in 𝓝 x, ∀ (c : ℝ) (v : ι → ℝ), ∃ w, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u y w = c ∧
      ∀ i, y ∈ Z i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (σ i) y w = v i := by
  classical
  obtain ⟨hG, hd, hsurj⟩ := active_submersion hu hσ hind
  let b := Module.finBasis ℝ (ℝ × ({i // x ∈ Z i} → ℝ))
  choose U Y hU hxU _ _ hY using fun k =>
    exists_local_field_mfderiv_eq isOpen_univ hG.contMDiffOn (mem_univ x) hsurj (b k)
  have hout : ∀ i, ∀ᶠ y in 𝓝 x, y ∈ Z i → x ∈ Z i := fun i => by
    by_cases hi : x ∈ Z i
    · exact Eventually.of_forall fun _ _ => hi
    · exact ((hZ i).isOpen_compl.eventually_mem hi).mono fun y hy h => absurd h hy
  filter_upwards [eventually_all.2 fun k => (hU k).mem_nhds (hxU k), eventually_all.2 hout]
    with y hy hyZ c v
  let D : E →L[ℝ] ℝ × ({i // x ∈ Z i} → ℝ) :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ({i // x ∈ Z i} → ℝ))
      (fun z => (u z, fun i : {i // x ∈ Z i} => σ i.1 z)) y
  have h : LinearMap.range D.toLinearMap = ⊤ := top_unique <| b.span_eq.ge.trans <|
    Submodule.span_le.2 <| range_subset_iff.2 fun k => ⟨Y k y, hY k y (hy k)⟩
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.1 h (c, fun i : {i // x ∈ Z i} => v i.1)
  refine ⟨w, ((comp_mfderiv (hd y) (ContinuousLinearMap.fst ℝ ℝ _) w).symm.trans
    (congrArg Prod.fst hw) :), fun i hi => ?_⟩
  exact ((comp_mfderiv (hd y) ((ContinuousLinearMap.proj
    (φ := fun _ : {i // x ∈ Z i} => ℝ) ⟨i, hyZ i hi⟩).comp (ContinuousLinearMap.snd ℝ ℝ _))
        w).symm.trans
      (congrArg (fun p => p.2 ⟨i, hyZ i hi⟩) hw) :)

/-- Near the band there is a compactly supported field along which `u` rises at unit speed and
each function is constant near the set where it matters. -/
theorem exists_constrained_field (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u)
    (hσ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (σ i)) (hC : IsCompact C)
    (hZ : ∀ i, IsClosed (Z i))
    (hind : ∀ x ∈ C, ∀ (c : ℝ) (v : ι → ℝ), ∃ w,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x w = c ∧
        ∀ i, x ∈ Z i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (σ i) x w = v i) :
    ∃ (X : (y : M) → TangentSpace 𝓘(ℝ, E) y) (K V : Set M) (W : ι → Set M),
      CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧ IsCompact K ∧
      (∀ y ∉ K, X y = 0) ∧ IsOpen V ∧ C ⊆ V ∧
      (∀ y ∈ V, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u y (X y) = (1 : ℝ)) ∧
      ∀ i, IsOpen (W i) ∧ C ∩ Z i ⊆ W i ∧
        ∀ y ∈ W i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (σ i) y (X y) = (0 : ℝ) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  -- local fields, each on a set which meets only the sets through its centre
  have hloc : ∀ x ∈ C, ∃ (U L : Set M) (Y : (y : M) → TangentSpace 𝓘(ℝ, E) y), IsOpen U ∧
      IsCompact L ∧ L ∈ 𝓝 x ∧ L ⊆ U ∧
      CMDiff[U] ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      (∀ y ∈ U, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u y (Y y) = (1 : ℝ)) ∧
      (∀ i, x ∈ Z i → ∀ y ∈ U, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (σ i) y (Y y) = (0 : ℝ)) ∧
      ∀ i, x ∉ Z i → Disjoint L (Z i) := by
    intro x hx
    obtain ⟨hG, hd, hsurj⟩ := active_submersion hu hσ (hind x hx)
    let Lu := ContinuousLinearMap.fst ℝ ℝ ({i // x ∈ Z i} → ℝ)
    let Lσ := fun i : {i // x ∈ Z i} =>
      (ContinuousLinearMap.proj (φ := fun _ : {i // x ∈ Z i} => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ ℝ ({i // x ∈ Z i} → ℝ))
    obtain ⟨U, Y, hU, hxU, -, hY, hYG⟩ := exists_local_field_mfderiv_eq isOpen_univ
      hG.contMDiffOn (mem_univ x) hsurj ((1, 0) : ℝ × ({i // x ∈ Z i} → ℝ))
    obtain ⟨L, hL, hLs, hLc⟩ := local_compact_nhds (show
      U ∩ ⋂ i ∈ {i | x ∉ Z i}, (Z i)ᶜ ∈ 𝓝 x from inter_mem (hU.mem_nhds hxU)
        ((biInter_mem (toFinite _)).2 fun i hi => (hZ i).isOpen_compl.mem_nhds hi))
    refine ⟨U, L, Y, hU, hLc, hL, hLs.trans inter_subset_left, hY, fun y hy => ?_,
      fun i hi y hy => ?_, fun i hi => disjoint_left.2 fun y hy hyZ => ?_⟩
    · exact ((comp_mfderiv (hd y) Lu (Y y)).symm.trans (congrArg Lu (hYG y hy)) : _)
    · exact ((comp_mfderiv (hd y) (Lσ ⟨i, hi⟩) (Y y)).symm.trans
        (congrArg (Lσ ⟨i, hi⟩) (hYG y hy)) : _)
    · exact mem_iInter₂.1 (hLs hy).2 i hi hyZ
  choose! U L Y hU hLc hL hLU hY hYu hYσ hLZ using hloc
  obtain ⟨s, hs, hcov⟩ := hC.elim_nhds_subcover (fun x => interior (L x))
    fun x hx => interior_mem_nhds.2 (hL x hx)
  set A := ⋃ x ∈ s, L x
  have hA : IsCompact A := s.isCompact_biUnion fun x hx => hLc x (hs x hx)
  have hCA : C ⊆ interior A := fun z hz => by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hz)
    exact interior_mono (subset_biUnion_of_mem (u := L) (show x ∈ (s : Set M) from hx)) hzx
  have hB : ∀ i, ∃ B, IsCompact B ∧ C ∩ Z i ⊆ interior B ∧
      B ⊆ interior A \ ⋃ x ∈ s.filter (fun x => x ∉ Z i), L x := fun i => by
    refine exists_compact_between (hC.inter_right (hZ i))
      (isOpen_interior.sdiff (Finset.isCompact_biUnion _ fun x hx =>
        hLc x (hs x (Finset.mem_filter.1 hx).1)).isClosed) fun z hz => ⟨hCA hz.1, fun h => ?_⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 h
    obtain ⟨hxs, hxZ⟩ := Finset.mem_filter.1 hx
    exact (hLZ x (hs x hxs) i hxZ).le_bot ⟨hzx, hz.2⟩
  choose B hBc hCB hBA using hB
  let t : ∀ y, Set (TangentSpace 𝓘(ℝ, E) y) := fun y =>
    {v | (y ∈ A → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u y v = (1 : ℝ)) ∧
      ∀ i, y ∈ B i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (σ i) y v = (0 : ℝ)}
  have ht : ∀ y, Convex ℝ (t y) := fun y => by
    have key : ∀ (Λ : E →L[ℝ] ℝ) (c : ℝ) (v w : E) (p q : ℝ),
        p + q = 1 → Λ v = c → Λ w = c → Λ (p • v + q • w) = c := fun Λ c v w p q hpq hv hw => by
      rw [map_add, map_smul, map_smul, hv, hw, ← add_smul, hpq, one_smul]
    exact fun v hv w hw p q _ _ hpq => ⟨fun h => key _ _ v w p q hpq (hv.1 h) (hw.1 h),
      fun i h => key _ _ v w p q hpq (hv.2 i h) (hw.2 i h)⟩
  obtain ⟨S, hS⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    (TangentSpace 𝓘(ℝ, E) : M → Type _) t ht fun y => by
    by_cases hy : y ∈ A
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      refine ⟨U x ∩ ⋂ i ∈ {i | y ∉ B i}, (B i)ᶜ, inter_mem ((hU x (hs x hx)).mem_nhds
        (hLU x (hs x hx) hyx)) ((biInter_mem (toFinite _)).2 fun i hi =>
          (hBc i).isClosed.isOpen_compl.mem_nhds hi), Y x,
        (hY x (hs x hx)).mono inter_subset_left, fun z hz => ⟨fun _ => hYu x (hs x hx) z hz.1,
          fun i hzi => hYσ x (hs x hx) i (by_contra fun hxi => ?_) z hz.1⟩⟩
      have hyi : y ∈ B i := by_contra fun hyi => mem_iInter₂.1 hz.2 i hyi hzi
      exact (hBA i hyi).2 (mem_biUnion (Finset.mem_filter.2 ⟨hx, hxi⟩) hyx)
    · exact ⟨Aᶜ, hA.isClosed.isOpen_compl.mem_nhds hy, fun _ => 0,
        (Bundle.contMDiff_zeroSection (n := ∞) (IB := 𝓘(ℝ, E)) (F := E) ℝ
          (TangentSpace 𝓘(ℝ, E) : M → Type _)).contMDiffOn,
        fun z hz => ⟨fun h => absurd h hz, fun i h => absurd (interior_subset (hBA i h).1) hz⟩⟩
  obtain ⟨K, hK, hAK⟩ := exists_compact_superset hA
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, E)) (n := ⊤) hA.isClosed hAK
  have hρA : ∀ y ∈ A, ρ y = 1 := fun y hy => hρ1.self_of_nhdsSet y hy
  refine ⟨fun y => ρ y • S y, K, interior A, fun i => interior (B i),
    ρ.contMDiff.smul_section S.contMDiff, hK, fun y hy => by simp [hρ0 y hy], isOpen_interior,
    hCA, fun y hy => ?_, fun i => ⟨isOpen_interior, hCB i, fun y hy => ?_⟩⟩
  · simp only [hρA y (interior_subset hy), one_smul]
    exact (hS y).1 (interior_subset hy)
  · simp only [hρA y (interior_subset (hBA i (interior_subset hy)).1), one_smul]
    exact (hS y).2 i (interior_subset hy)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [SigmaCompactSpace M] in
/-- A curve of a field that raises `u` at unit speed near the band and keeps each function near the
set where it matters runs through the band, staying in the set cut out and in each `Z i`. -/
theorem mem_band_of_curve {K : Set M} {J : Set ι} {a b : ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u) (hσ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (σ i))
    (hC : IsCompact (K ∩ u ⁻¹' Icc a b)) (hZ : ∀ i, IsClosed (Z i))
    (hZ0 : ∀ i, ∀ x ∈ K ∩ u ⁻¹' Icc a b, x ∈ Z i → σ i x = 0)
    (hJ : ∀ x ∈ K ∩ u ⁻¹' Icc a b, ∀ j ∈ J, 0 ≤ σ j x ∧ (σ j x = 0 → x ∈ Z j))
    (hKloc : ∀ x ∈ K ∩ u ⁻¹' Icc a b, ∀ᶠ y in 𝓝 x,
      u y ∈ Icc a b → (∀ j ∈ J, 0 ≤ σ j y) → (∀ k, x ∈ Z k → σ k y = 0) → y ∈ K)
    (hZloc : ∀ i, ∀ x ∈ K ∩ u ⁻¹' Icc a b, x ∈ Z i → ∀ᶠ y in 𝓝 x,
      y ∈ K ∩ u ⁻¹' Icc a b → (∀ k, x ∈ Z k → σ k y = 0) → y ∈ Z i)
    {X : (y : M) → TangentSpace 𝓘(ℝ, E) y} {V : Set M} {W : ι → Set M} (hV : IsOpen V)
    (hCV : K ∩ u ⁻¹' Icc a b ⊆ V)
    (hXu : ∀ y ∈ V, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u y (X y) = (1 : ℝ))
    (hW : ∀ i, IsOpen (W i) ∧ K ∩ u ⁻¹' Icc a b ∩ Z i ⊆ W i ∧
      ∀ y ∈ W i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (σ i) y (X y) = (0 : ℝ))
    {γ : ℝ → M} (hint : IsMIntegralCurve γ X) (hx : γ 0 ∈ K ∩ u ⁻¹' Icc a b) :
    ∀ t ∈ Icc (a - u (γ 0)) (b - u (γ 0)),
      γ t ∈ K ∧ u (γ t) = u (γ 0) + t ∧ ∀ i, γ t ∈ Z i ↔ γ 0 ∈ Z i := by
  classical
  set C := K ∩ u ⁻¹' Icc a b
  set I := Icc (a - u (γ 0)) (b - u (γ 0))
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hγ : Continuous γ := continuous_iff_continuousAt.2 fun t => (hint t).continuousAt
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  -- in a short time the functions attached to the sets through the point stand still
  have hshort : ∀ t, (γ t) ∈ C → ∀ P : M → Prop, (∀ᶠ y in 𝓝 ((γ t)), P y) →
      ∀ᶠ s in 𝓝 t, P ((γ s)) ∧ u ((γ s)) = u ((γ t)) + (s - t) ∧
        ∀ i, (γ t) ∈ Z i → σ i ((γ s)) = 0 := by
    intro t ht P hP
    have hnh : ∀ᶠ y in 𝓝 ((γ t)), P y ∧ y ∈ V ∧ ∀ i, (γ t) ∈ Z i → y ∈ W i := by
      refine hP.and ((hV.eventually_mem (hCV ht)).and (eventually_all.2 fun i => ?_))
      by_cases hi : (γ t) ∈ Z i
      · exact ((hW i).1.eventually_mem ((hW i).2.1 ⟨ht, hi⟩)).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h => absurd h hi
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hγ.tendsto t).eventually hnh)
    filter_upwards [Metric.ball_mem_nhds t (half_pos hr)] with s hs
    have hsub : ∀ r' ∈ Icc (t - r / 2) (t + r / 2), r' ∈ Metric.ball t r := fun r' hr' => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr'.1, hr'.2]
    have hsI : s ∈ Icc (t - r / 2) (t + r / 2) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      constructor <;> linarith [hs.1, hs.2]
    have htI : t ∈ Icc (t - r / 2) (t + r / 2) := ⟨by linarith, by linarith⟩
    refine ⟨(hball (hsub s hsI)).1, ?_, fun i hi => ?_⟩
    · simpa using map_curve_eq_add_smul hint hu.continuous hV
        (fun y hy => ⟨(hu y).mdifferentiableAt (by simp), hXu y hy⟩) htI
        (fun r' hr' _ => (hball (hsub r' hr')).2.1) s hsI
    · have := map_curve_eq_add_smul hint (hσ i).continuous (hW i).1
        (fun y hy => ⟨(hσ i y).mdifferentiableAt (by simp), (hW i).2.2 y hy⟩) htI
        (fun r' hr' _ => (hball (hsub r' hr')).2.2 i hi) s hsI
      simpa [hZ0 i _ ht hi] using this
  -- the curve stays in the band
  let S : Set I := {t | (γ t) ∈ C ∧ u ((γ t)) = u (γ 0) + t}
  have hScl : IsClosed S := (hC.isClosed.preimage (hγ.comp continuous_subtype_val)).inter
    (isClosed_eq (hu.continuous.comp (hγ.comp continuous_subtype_val)) (by fun_prop))
  have hSop : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    have hP : ∀ᶠ y in 𝓝 ((γ t)), (u y ∈ Icc a b → (∀ j ∈ J, 0 ≤ σ j y) →
          (∀ k, (γ t) ∈ Z k → σ k y = 0) → y ∈ K) ∧
        ∀ j ∈ J, 0 < σ j ((γ t)) → 0 < σ j y :=
      (hKloc _ ht.1).and (eventually_all.2 fun j => eventually_imp_distrib_left.2 fun _ =>
        eventually_imp_distrib_left.2 fun h =>
          ((hσ j).continuous.tendsto _).eventually_const_lt h)
    filter_upwards [(continuous_subtype_val.tendsto t).eventually (hshort t ht.1 _ hP)]
      with s ⟨⟨hK, hpos⟩, hus, hzero⟩
    have hus' : u ((γ s)) = u (γ 0) + s := by rw [hus, ht.2]; ring
    have hband : u ((γ s)) ∈ Icc a b := by
      rw [hus']; exact ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    refine ⟨⟨hK hband (fun j hj => ?_) hzero, hband⟩, hus'⟩
    rcases (hJ _ ht.1 j hj).1.eq_or_lt with h | h
    · exact (hzero j ((hJ _ ht.1 j hj).2 h.symm)).ge
    · exact (hpos j hj h).le
  have hS : ∀ t : I, t ∈ S := fun t => (IsClopen.eq_univ ⟨hScl, hSop⟩
    ⟨⟨0, h0I⟩, by simp [S, hx]⟩).ge (mem_univ t)
  -- and keeps the sets
  refine fun t ht => ⟨(hS ⟨t, ht⟩).1.1, (hS ⟨t, ht⟩).2, fun i => ?_⟩
  let T : Set I := {t | (γ t) ∈ Z i}
  have hTop : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 fun t hti => ?_
    filter_upwards [(continuous_subtype_val.tendsto t).eventually
      (hshort t (hS t).1 _ (hZloc i _ (hS t).1 hti))] with s ⟨hloc, _, hzero⟩
    exact hloc (hS s).1 hzero
  have hT : IsClopen T := ⟨(hZ i).preimage (hγ.comp continuous_subtype_val), hTop⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [T] using (hT.eq_univ ⟨⟨t, ht⟩, h⟩).ge (mem_univ (⟨0, h0I⟩ : I))
  · exact (hT.eq_univ ⟨⟨0, h0I⟩, by simpa [T] using h⟩).ge (mem_univ (⟨t, ht⟩ : I))

/-- A band of levels of `u` in a set cut out by `0 ≤ σ j`, `j ∈ J`, is swept by a flow which
raises `u` at unit speed and keeps each `Z i`; near a point the set may ask the functions attached
there to vanish, and so may each `Z i`. -/
theorem exists_band_push {K : Set M} {J : Set ι} {a b : ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u) (hσ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (σ i))
    (hC : IsCompact (K ∩ u ⁻¹' Icc a b)) (hZ : ∀ i, IsClosed (Z i))
    (hind : ∀ x ∈ K ∩ u ⁻¹' Icc a b, ∀ (c : ℝ) (v : ι → ℝ), ∃ w,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x w = c ∧
        ∀ i, x ∈ Z i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (σ i) x w = v i)
    (hZ0 : ∀ i, ∀ x ∈ K ∩ u ⁻¹' Icc a b, x ∈ Z i → σ i x = 0)
    (hJ : ∀ x ∈ K ∩ u ⁻¹' Icc a b, ∀ j ∈ J, 0 ≤ σ j x ∧ (σ j x = 0 → x ∈ Z j))
    (hKloc : ∀ x ∈ K ∩ u ⁻¹' Icc a b, ∀ᶠ y in 𝓝 x,
      u y ∈ Icc a b → (∀ j ∈ J, 0 ≤ σ j y) → (∀ k, x ∈ Z k → σ k y = 0) → y ∈ K)
    (hZloc : ∀ i, ∀ x ∈ K ∩ u ⁻¹' Icc a b, x ∈ Z i → ∀ᶠ y in 𝓝 x,
      y ∈ K ∩ u ⁻¹' Icc a b → (∀ k, x ∈ Z k → σ k y = 0) → y ∈ Z i) :
    ∃ Φ : ℝ → M → M, (Continuous fun p : ℝ × M => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ∀ x ∈ K ∩ u ⁻¹' Icc a b, ∀ t ∈ Icc (a - u x) (b - u x),
        Φ t x ∈ K ∧ u (Φ t x) = u x + t ∧ ∀ i, Φ t x ∈ Z i ↔ x ∈ Z i := by
  classical
  set C := K ∩ u ⁻¹' Icc a b with hCdef
  obtain ⟨X, K', V, W, hX, hK', hX0, hV, hCV, hXu, hW⟩ := exists_constrained_field hu hσ hC hZ hind
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hX hK' hX0
  have hΦ : Continuous fun p : ℝ × M => Φ p.1 p.2 :=
    (contMDiff_flow_of_eq_zero hX h0 hint hK' hX0).continuous
  refine ⟨Φ, hΦ, h0, hadd, fun x hx => ?_⟩
  simpa only [h0] using mem_band_of_curve hu hσ hC hZ hZ0 hJ hKloc hZloc hV hCV hXu hW (hint x)
    (by simpa only [h0] using hx)

/-- So what of the set lies above the lower level deforms into what lies above the upper one,
fixing that and keeping each `Z i`, and the two levels are homeomorphic. -/
theorem exists_band_deformation {K : Set M} {J : Set ι} {a b : ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u) (hσ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (σ i))
    (hC : IsCompact (K ∩ u ⁻¹' Icc a b)) (hZ : ∀ i, IsClosed (Z i))
    (hind : ∀ x ∈ K ∩ u ⁻¹' Icc a b, ∀ (c : ℝ) (v : ι → ℝ), ∃ w,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x w = c ∧
        ∀ i, x ∈ Z i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (σ i) x w = v i)
    (hZ0 : ∀ i, ∀ x ∈ K ∩ u ⁻¹' Icc a b, x ∈ Z i → σ i x = 0)
    (hJ : ∀ x ∈ K ∩ u ⁻¹' Icc a b, ∀ j ∈ J, 0 ≤ σ j x ∧ (σ j x = 0 → x ∈ Z j))
    (hKloc : ∀ x ∈ K ∩ u ⁻¹' Icc a b, ∀ᶠ y in 𝓝 x,
      u y ∈ Icc a b → (∀ j ∈ J, 0 ≤ σ j y) → (∀ k, x ∈ Z k → σ k y = 0) → y ∈ K)
    (hZloc : ∀ i, ∀ x ∈ K ∩ u ⁻¹' Icc a b, x ∈ Z i → ∀ᶠ y in 𝓝 x,
      y ∈ K ∩ u ⁻¹' Icc a b → (∀ k, x ∈ Z k → σ k y = 0) → y ∈ Z i) (hab : a ≤ b) :
    ∃ H : ℝ × M → M, Continuous H ∧ (∀ x, H (0, x) = x) ∧
      (∀ x, b ≤ u x → ∀ t, H (t, x) = x) ∧
      (∀ x ∈ K, a ≤ u x → b ≤ u (H (1, x)) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        H (t, x) ∈ K ∧ a ≤ u (H (t, x)) ∧ ∀ i, H (t, x) ∈ Z i ↔ x ∈ Z i) ∧
      Nonempty (↥(K ∩ u ⁻¹' {a}) ≃ₜ ↥(K ∩ u ⁻¹' {b})) := by
  obtain ⟨Φ, hΦ, h0, hadd, hpush⟩ := exists_band_push hu hσ hC hZ hind hZ0 hJ hKloc hZloc
  have hu' := hu.continuous
  refine ⟨fun p => Φ (p.1 * max 0 (b - u p.2)) p.2, hΦ.comp ((continuous_fst.mul
    (continuous_const.max (continuous_const.sub (hu'.comp continuous_snd)))).prodMk
      continuous_snd), fun x => by simp [h0], fun x hx t => by simp [hx, h0], fun x hxK hax => ?_,
    ⟨{ toFun := fun x => ⟨Φ (b - a) x, ?_⟩, invFun := fun x => ⟨Φ (a - b) x, ?_⟩,
       left_inv := fun x => Subtype.ext ?_, right_inv := fun x => Subtype.ext ?_,
       continuous_toFun :=
        continuous_induced_rng.2 (hΦ.comp (continuous_const.prodMk continuous_subtype_val)),
       continuous_invFun :=
        continuous_induced_rng.2 (hΦ.comp (continuous_const.prodMk continuous_subtype_val)) }⟩⟩
  · rcases le_total (u x) b with hxb | hxb
    · have key := hpush x ⟨hxK, hax, hxb⟩
      simp only [max_eq_right (sub_nonneg.2 hxb), one_mul]
      refine ⟨(key _ ⟨by linarith, le_rfl⟩).2.1.ge.trans' (by linarith), fun t ht => ?_⟩
      have h1 : 0 ≤ t * (b - u x) := mul_nonneg ht.1 (sub_nonneg.2 hxb)
      have h2 : t * (b - u x) ≤ b - u x := mul_le_of_le_one_left (sub_nonneg.2 hxb) ht.2
      obtain ⟨hK, hv, hZi⟩ := key _ ⟨by linarith, h2⟩
      exact ⟨hK, by rw [hv]; linarith, hZi⟩
    · simp [h0, hxK, hxb, hax]
  · obtain ⟨h1, h2, -⟩ := hpush x ⟨x.2.1, le_of_eq (x.2.2 : u x = a).symm,
      (x.2.2 : u x = a).trans_le hab⟩ (b - a) ⟨by rw [(x.2.2 : u x = a)]; linarith,
        by rw [(x.2.2 : u x = a)]⟩
    exact ⟨h1, show u _ = b by rw [h2, (x.2.2 : u x = a)]; ring⟩
  · obtain ⟨h1, h2, -⟩ := hpush x ⟨x.2.1, hab.trans_eq (x.2.2 : u x = b).symm,
      (x.2.2 : u x = b).le⟩ (a - b) ⟨by rw [(x.2.2 : u x = b)],
        by rw [(x.2.2 : u x = b)]; linarith⟩
    exact ⟨h1, show u _ = a by rw [h2, (x.2.2 : u x = b)]; ring⟩
  · simp only [← hadd, sub_add_sub_cancel, sub_self, h0]
  · simp only [← hadd, sub_add_sub_cancel, sub_self, h0]

end Canon
