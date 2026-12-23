/-
Diffeomorphisms matching families of coordinates near fixed points.
-/
import Canon.Lemmas.StableMappingClass.Recon.Structures.DiscFamily

/-!
# Families of coordinates at fixed points

Over a compact convex set of parameters let smooth families of coordinates at finitely many
points of a manifold be given, each zero at its point.  A smooth family of diffeomorphisms fixing
the points reads the coordinates of every parameter, near the points, as those of one parameter:
over a simplex, a family of curves with coordinates at the marks pulls back to one that is
constant near the marks.

## Main results

* `StableMappingClass.Recon.exists_diffeomorph_family_eq_coord`: the diffeomorphisms.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {N : ℕ} {E E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E₂ X] [IsManifold 𝓘(ℝ, E₂) ∞ X]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] [T2Space X]
  [IsManifold 𝓘(ℝ, E₂) ∞ X] in
/-- The parameter and a family of coordinates together have bijective differential where the
coordinates of that parameter have. -/
theorem bijective_mfderiv_fst_prodMk {ξ : (Fin N → ℝ) × X → E} {p : Fin N → ℝ} {x : X}
    (hξ : MDifferentiableAt (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E) ξ (p, x))
    (hd : Bijective (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E) (fun y => ξ (p, y)) x)) :
    Bijective (mfderiv (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E))
      (fun r => (r.1, ξ r)) (p, x)) := by
  obtain ⟨D, hD⟩ : ∃ D : (Fin N → ℝ) × E₂ →L[ℝ] E,
      HasMFDerivAt (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E) ξ (p, x) D := ⟨_, hξ.hasMFDerivAt⟩
  have hi : HasMFDerivAt 𝓘(ℝ, E₂) (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) (fun y : X => (p, y)) x
      ((0 : E₂ →L[ℝ] (Fin N → ℝ)).prod (ContinuousLinearMap.id ℝ E₂)) :=
    (hasMFDerivAt_const p x).prodMk (hasMFDerivAt_id x)
  have hslice : ∀ v : E₂, mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E) (fun y => ξ (p, y)) x v = D (0, v) :=
    fun v => DFunLike.congr_fun (hD.comp x hi).mfderiv v
  rw [((hasMFDerivAt_fst (p, x)).prodMk hD).mfderiv]
  change Bijective ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) E₂).prod D)
  have hd' : Bijective fun v : E₂ => D (0, v) := by
    have : (fun v : E₂ => D (0, v)) = mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E) (fun y => ξ (p, y)) x :=
      funext fun v => (hslice v).symm
    rw [this]
    exact hd
  refine ⟨fun u w h => ?_, fun ⟨a, c⟩ => ?_⟩
  · have h1 : u.1 = w.1 := (congrArg Prod.fst h :)
    have h2 : D u = D w := (congrArg Prod.snd h :)
    have e : ∀ u : (Fin N → ℝ) × E₂, D u = D (u.1, 0) + D (0, u.2) := fun u => by
      rw [← map_add]; simp
    rw [e u, e w, h1, add_right_inj] at h2
    exact Prod.ext h1 (hd'.1 h2)
  · obtain ⟨v, hv⟩ := hd'.2 (c - D (a, 0))
    refine ⟨(a, v), Prod.ext rfl ?_⟩
    change D (a, v) = c
    rw [show ((a, v) : (Fin N → ℝ) × E₂) = (a, 0) + (0, v) by simp, map_add]
    exact (congrArg (D (a, 0) + ·) hv).trans (add_sub_cancel _ _)

omit [T2Space X] in
/-- The inverses of a family of coordinates are a family of parametrisations. -/
theorem exists_parametrisation_of_coord {ξ : (Fin N → ℝ) × X → E}
    {W : Set ((Fin N → ℝ) × X)} (hW : IsOpen W)
    (hξ : ContMDiffOn (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E) ∞ ξ W)
    {K : Set (Fin N → ℝ)} (hK : IsCompact K) {m : X} (hmW : ∀ p ∈ K, (p, m) ∈ W)
    (h0 : ∀ p ∈ K, ξ (p, m) = 0)
    (hd : ∀ p ∈ K, Bijective (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E) (fun y => ξ (p, y)) m)) :
    ∃ (ψ : (Fin N → ℝ) × E → X) (W' : Set ((Fin N → ℝ) × E)), IsOpen W' ∧
      ContMDiffOn 𝓘(ℝ, (Fin N → ℝ) × E) 𝓘(ℝ, E₂) ∞ ψ W' ∧
      (∀ p ∈ K, (p, (0 : E)) ∈ W' ∧ ψ (p, 0) = m ∧
        Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) (fun z => ψ (p, z)) 0) ∧
        ∀ᶠ y in 𝓝 m, ψ (p, ξ (p, y)) = y) ∧
      ∀ r ∈ W', (r.1, ψ r) ∈ W ∧ ξ (r.1, ψ r) = r.2 := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E₂ := FiniteDimensional.complete ℝ E₂
  have : Nonempty ((Fin N → ℝ) × X) := ⟨(0, m)⟩
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : (Fin N → ℝ) × X → (Fin N → ℝ) × E, Φ = fun r => (r.1, ξ r) :=
    ⟨_, rfl⟩
  have hΦ : ∀ r ∈ W, ContMDiffAt (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂))
      (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E)) ∞ Φ r := fun r hr =>
    hΦdef ▸ contMDiffAt_fst.prodMk (hξ.contMDiffAt (hW.mem_nhds hr))
  let W₁ : Set ((Fin N → ℝ) × X) := {r | IsLocalDiffeomorphAt
    (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E)) ∞ Φ r}
  have hW₁ : IsOpen W₁ := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨e, hye, he⟩ := hy
    exact mem_of_superset (e.open_source.mem_nhds hye) fun z hz => ⟨e, hz, he⟩
  have hmW₁ : K ×ˢ {m} ⊆ W ∩ W₁ := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    obtain rfl : x = m := hx
    exact ⟨hmW p hp, Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (eventually_of_mem (hW.mem_nhds (hmW p hp)) hΦ)
      (hΦdef ▸ bijective_mfderiv_fst_prodMk
        ((hξ.contMDiffAt (hW.mem_nhds (hmW p hp))).mdifferentiableAt (by simp)) (hd p hp))⟩
  obtain ⟨T, hT, hTinj⟩ := InjOn.exists_mem_nhdsSet (f := Φ) (s := K ×ˢ {m}) (by
      rintro ⟨p, z⟩ ⟨-, hz⟩ ⟨p', z'⟩ ⟨-, hz'⟩ h
      obtain rfl : z = m := hz
      obtain rfl : z' = z := hz'
      rw [hΦdef] at h
      obtain rfl : p = p' := congrArg Prod.fst h
      rfl) (hK.prod isCompact_singleton) 
      (fun q hq => (hΦ q (hmW₁ hq).1).continuousAt) fun q hq => by
    obtain ⟨e, hqe, he⟩ := (hmW₁ hq).2
    exact ⟨e.source, e.open_source.mem_nhds hqe,
      fun x hx y hy h => e.injOn hx hy (by rwa [← he hx, ← he hy])⟩
  let S : Set ((Fin N → ℝ) × X) := interior T ∩ (W ∩ W₁)
  have hS : IsOpen S := isOpen_interior.inter (hW.inter hW₁)
  have hmS : ∀ p ∈ K, (p, m) ∈ S := fun p hp =>
    ⟨subset_interior_iff_mem_nhdsSet.2 hT ⟨hp, rfl⟩, hmW₁ ⟨hp, rfl⟩⟩
  have hinj : InjOn Φ S := hTinj.mono (inter_subset_left.trans interior_subset)
  have hloc : ∀ r ∈ S, IsLocalDiffeomorphAt (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂))
      (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E)) ∞ Φ r := fun r hr => hr.2.2
  have hopen : IsOpen (Φ '' S) := isOpen_iff_mem_nhds.2 fun r ⟨y, hy, hyr⟩ => by
    obtain ⟨e, hye, he⟩ := hloc y hy
    have ho : IsOpen (e '' (e.source ∩ S)) :=
      e.toOpenPartialHomeomorph.isOpen_image_of_subset_source (e.open_source.inter hS)
        inter_subset_left
    refine mem_of_superset (ho.mem_nhds ⟨y, ⟨hye, hy⟩, (he hye).symm.trans hyr⟩) ?_
    rintro _ ⟨z, ⟨hze, hz⟩, rfl⟩
    exact ⟨z, hz, he hze⟩
  have hval : ∀ p ∈ K, invFunOn Φ S (p, 0) = (p, m) := fun p hp => by
    rw [show ((p, 0) : (Fin N → ℝ) × E) = Φ (p, m) by rw [hΦdef]; simp [h0 p hp]]
    exact hinj.leftInvOn_invFunOn (hmS p hp)
  have hsec : ∀ r ∈ Φ '' S, (r.1, (invFunOn Φ S r).2) = invFunOn Φ S r ∧
      (r.1, (invFunOn Φ S r).2) ∈ S ∧ ξ (r.1, (invFunOn Φ S r).2) = r.2 := fun r hr => by
    have h := invFunOn_eq hr
    have hm' := invFunOn_mem hr
    rw [congrFun hΦdef] at h
    have he : (r.1, (invFunOn Φ S r).2) = invFunOn Φ S r :=
      Prod.ext (congrArg Prod.fst h :).symm rfl
    rw [he]
    exact ⟨rfl, hm', congrArg Prod.snd h⟩
  have hsmooth : ContMDiffOn 𝓘(ℝ, (Fin N → ℝ) × E) 𝓘(ℝ, E₂) ∞
      (fun r => (invFunOn Φ S r).2) (Φ '' S) := by
    rintro r ⟨y, hy, rfl⟩
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (contMDiffAt_snd.comp _
      (Manifold.isLocalDiffeomorphAt_invFunOn hS hinj hy (hloc y hy)).contMDiffAt).contMDiffWithinAt
  refine ⟨fun r => (invFunOn Φ S r).2, Φ '' S, hopen, hsmooth, fun p hp => ?_,
    fun r hr => ⟨((hsec r hr).2.1).2.1, (hsec r hr).2.2⟩⟩
  have hp0 : ((p, 0) : (Fin N → ℝ) × E) ∈ Φ '' S :=
    ⟨(p, m), hmS p hp, by rw [hΦdef]; simp [h0 p hp]⟩
  have hleft : ∀ᶠ y in 𝓝 m, (invFunOn Φ S (p, ξ (p, y))).2 = y :=
    eventually_of_mem ((hS.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hmS p hp))
      fun y hy => by
        rw [← congrFun hΦdef (p, y),
          hinj.leftInvOn_invFunOn (show (p, y) ∈ S from hy)]
  refine ⟨hp0, congrArg Prod.snd (hval p hp), ?_, hleft⟩
  have hψd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E₂) (fun z => (invFunOn Φ S (p, z)).2) 0 :=
    ((hsmooth.contMDiffAt (hopen.mem_nhds hp0)).comp (f := fun z : E => (p, z)) (0 : E)
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hξd : MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, E) (fun y => ξ (p, y)) m :=
    ((hξ.contMDiffAt (hW.mem_nhds (hmW p hp))).comp (f := fun y : X => (p, y)) m
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] E₂,
      HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E₂) (fun z => (invFunOn Φ S (p, z)).2) 0 L :=
    ⟨_, hψd.hasMFDerivAt⟩
  rw [← h0 p hp] at hL
  have hid : id =ᶠ[𝓝 m] (fun z => (invFunOn Φ S (p, z)).2) ∘ fun y => ξ (p, y) :=
    hleft.mono fun y hy => hy.symm
  have hc :=
    ((hL.comp m hξd.hasMFDerivAt).congr_of_eventuallyEq hid).mfderiv.symm.trans mfderiv_id
  rw [h0 p hp] at hL
  rw [hL.mfderiv]
  obtain ⟨hi, hs⟩ := hd p hp
  have key : ∀ v : E₂, L (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E) (fun y => ξ (p, y)) m v) = v := fun v =>
    DFunLike.congr_fun hc v
  refine ⟨fun u w h => ?_, fun v => ⟨_, key v⟩⟩
  obtain ⟨u', hu'⟩ := hs u
  obtain ⟨w', hw'⟩ := hs w
  have e1 : L u = u' := (congrArg L hu'.symm).trans (key u')
  have e2 : L w = w' := (congrArg L hw'.symm).trans (key w')
  have hh : u' = w' := e1.symm.trans (h.trans e2)
  exact hu'.symm.trans ((congrArg _ hh).trans hw')

/-- **A family of diffeomorphisms reading the coordinates of every parameter as those of one.** -/
theorem exists_diffeomorph_family_eq_coord {ι : Type*} [Finite ι]
    {ξ : ι → (Fin N → ℝ) × X → E} {W : ι → Set ((Fin N → ℝ) × X)} (hW : ∀ j, IsOpen (W j))
    (hξ : ∀ j, ContMDiffOn (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E) ∞ (ξ j) (W j))
    {K : Set (Fin N → ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K) {m : ι → X} (hmi : Injective m)
    (hmW : ∀ j, ∀ p ∈ K, (p, m j) ∈ W j) (h0 : ∀ j, ∀ p ∈ K, ξ j (p, m j) = 0)
    (hd : ∀ j, ∀ p ∈ K, Bijective (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E) (fun y => ξ j (p, y)) (m j)))
    {p₀ : Fin N → ℝ} (hp₀ : p₀ ∈ K) :
    ∃ φ φ' : (Fin N → ℝ) × X → X,
      ContMDiff (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞ φ ∧
      ContMDiff (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞ φ' ∧
      (∀ p x, φ' (p, φ (p, x)) = x ∧ φ (p, φ' (p, x)) = x) ∧
      (∀ j, ∀ p ∈ K, φ (p, m j) = m j) ∧
      ∀ j, ∀ᶠ x in 𝓝 (m j), ∀ p ∈ K, (p, φ (p, x)) ∈ W j ∧
        ξ j (p, φ (p, x)) = ξ j (p₀, x) := by
  choose ψ W' hW' hψ hψK hψW using fun j =>
    exists_parametrisation_of_coord (hW j) (hξ j) hK (hmW j) (h0 j) (hd j)
  obtain ⟨φ, φ', δ, hδ, hφ, hφ', hinv, heq⟩ := exists_diffeomorph_family_eqOn_balls hW' hψ hK hKc
    (fun j p hp => (hψK j p hp).1) hmi (fun j p hp => (hψK j p hp).2.1)
    (fun j p hp => (hψK j p hp).2.2.1) hp₀
  refine ⟨φ, φ', hφ, hφ', hinv, fun j p hp => ?_, fun j => ?_⟩
  · have h := heq j p hp 0 (by rwa [norm_zero])
    rwa [(hψK j p₀ hp₀).2.1, (hψK j p hp).2.1] at h
  · have hc : ContinuousAt (fun x => ξ j (p₀, x)) (m j) :=
      ((hξ j).continuousOn.continuousAt ((hW j).mem_nhds (hmW j p₀ hp₀))).comp
        (f := fun x : X => (p₀, x)) (continuousAt_const.prodMk continuousAt_id)
    have htube : ∀ᶠ z in 𝓝 (0 : E), ∀ p ∈ K, (p, z) ∈ W' j :=
      hK.eventually_forall_of_forall_eventually fun p hp =>
        continuous_swap.continuousAt.preimage_mem_nhds ((hW' j).mem_nhds (hψK j p hp).1)
    have hsmall : ∀ᶠ x in 𝓝 (m j), ‖ξ j (p₀, x)‖ < δ ∧ ∀ p ∈ K, (p, ξ j (p₀, x)) ∈ W' j :=
      (hc.norm.eventually_lt continuousAt_const (by rwa [h0 j p₀ hp₀, norm_zero])).and
        ((h0 j p₀ hp₀ ▸ hc.tendsto).eventually htube)
    filter_upwards [hsmall, (hψK j p₀ hp₀).2.2.2] with x hx hx₀ p hp
    have h := heq j p hp _ hx.1
    rw [hx₀] at h
    rw [h]
    exact hψW j (p, ξ j (p₀, x)) (hx.2 p hp)

end StableMappingClass.Recon
