import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Canon.Lemmas.Port.Manifold.Surgery.ExchangeCircles
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The trace of a sphere as a domain of the plane

Let the complement of the core of a tube in the three-sphere be carried onto the complement of
the core of a second tube in a three-manifold, and let a sphere there meet the second tube in
meridian discs over finitely many marks. The sphere minus open discs about its marks, seen from a
point inside one of them, is a compact domain of the plane. Shrinking a collar of each hole to the
puncture gives a map of the domain to the three-sphere: its interior goes homeomorphically onto
the trace of the sphere off the core and each boundary circle into the core, by the way the discs
are read in the first tube. The shrinking is radial and smooth, so the map is the restriction of a
smooth immersion of a neighbourhood of the domain.

## Main definitions

* `Port.SphereBlowup`

## Main results

* `Port.exists_sphereBlowup`
* `Port.SphereBlowup.continuousOn_toSphere`
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Port

/-- The change of radius in a hole: twice the distance from the unit circle near it, the identity
from radius two on, increasing everywhere. -/
def holeProfile (r : ℝ) : ℝ := r + (r - 2) * Real.smoothTransition (4 - 2 * r)

/-- The radius is kept from two on. -/
theorem holeProfile_of_two_le {r : ℝ} (h : 2 ≤ r) : holeProfile r = r := by
  rw [holeProfile, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- Near the unit circle the profile is linear. -/
theorem holeProfile_of_le {r : ℝ} (h : r ≤ 3 / 2) : holeProfile r = 2 * (r - 1) := by
  rw [holeProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The profile exceeds the identity by an increasing function. -/
theorem monotone_holeProfile_sub : Monotone fun r => holeProfile r - r := by
  intro a b hab
  simp only [holeProfile, add_sub_cancel_left]
  have h : Real.smoothTransition (4 - 2 * b) ≤ Real.smoothTransition (4 - 2 * a) :=
    Real.smoothTransition.monotone (by linarith)
  rcases le_or_gt a 2 with ha | ha
  · calc (a - 2) * Real.smoothTransition (4 - 2 * a)
        ≤ (a - 2) * Real.smoothTransition (4 - 2 * b) :=
          mul_le_mul_of_nonpos_left h (by linarith)
      _ ≤ (b - 2) * Real.smoothTransition (4 - 2 * b) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.smoothTransition.nonneg _)
  · rw [Real.smoothTransition.zero_of_nonpos (show 4 - 2 * a ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show 4 - 2 * b ≤ 0 by linarith)]
    simp

/-- The profile increases. -/
theorem strictMono_holeProfile : StrictMono holeProfile := fun a b hab => by
  have := monotone_holeProfile_sub hab.le
  simp only at this
  linarith

/-- The profile is smooth. -/
theorem contDiff_holeProfile : ContDiff ℝ ∞ holeProfile :=
  contDiff_id.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))

/-- The profile as a homeomorphism of the line. -/
def holeHomeomorph : ℝ ≃ₜ ℝ :=
  (strictMono_holeProfile.orderIsoOfSurjective holeProfile fun y => by
    rcases le_or_gt 2 y with h | h
    · exact ⟨y, holeProfile_of_two_le h⟩
    · refine (intermediate_value_Icc (show min (y / 2 + 1) (3 / 2) ≤ 2 from
        (min_le_right _ _).trans (by norm_num)) contDiff_holeProfile.continuous.continuousOn
        ⟨?_, ?_⟩).imp fun _ h => h.2
      · rw [holeProfile_of_le (min_le_right _ _)]
        linarith [min_le_left (y / 2 + 1) (3 / 2 : ℝ)]
      · rw [holeProfile_of_two_le le_rfl]
        exact h.le).toHomeomorph

/-- The homeomorphism is the profile. -/
theorem holeHomeomorph_apply (r : ℝ) : holeHomeomorph r = holeProfile r := rfl

/-- The inverse of the profile is smooth. -/
theorem contDiff_holeHomeomorph_symm : ContDiff ℝ ∞ holeHomeomorph.symm := by
  have hd : Differentiable ℝ holeProfile := contDiff_holeProfile.differentiable (by simp)
  refine holeHomeomorph.contDiff_symm_deriv (f' := deriv holeProfile) (fun x h => ?_)
    (fun x => (hd x).hasDerivAt) contDiff_holeProfile
  have h' : deriv (fun r => holeProfile r - r) x = deriv holeProfile x - 1 :=
    (((hd x).hasDerivAt).sub (hasDerivAt_id x)).deriv
  linarith [monotone_holeProfile_sub.deriv_nonneg (x := x)]

/-- The profile is positive exactly outside the unit circle. -/
theorem holeProfile_pos_iff {r : ℝ} : 0 < holeProfile r ↔ 1 < r := by
  have h1 : holeProfile 1 = 0 := by rw [holeProfile_of_le (by norm_num)]; norm_num
  rw [← h1, strictMono_holeProfile.lt_iff_lt]

/-- The radius is changed by a function, the direction kept. -/
def holeMap (p : ℝ → ℝ) (z : ℂ) : ℂ := (p ‖z‖ : ℂ) * Circle.exp z.arg

/-- A radius kept keeps the point. -/
theorem holeMap_of_eq {p : ℝ → ℝ} {z : ℂ} (h : p ‖z‖ = ‖z‖) : holeMap p z = z := by
  rw [holeMap, h, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- A positive new radius is the norm of the new point. -/
theorem norm_holeMap {p : ℝ → ℝ} {z : ℂ} (h : 0 < p ‖z‖) : ‖holeMap p z‖ = p ‖z‖ := by
  rw [holeMap, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg h.le]

/-- Changes of radius compose. -/
theorem holeMap_holeMap {p q : ℝ → ℝ} {z : ℂ} (h : 0 < q ‖z‖) :
    holeMap p (holeMap q z) = holeMap (p ∘ q) z := by
  conv_lhs => rw [holeMap, norm_holeMap h, holeMap, Complex.arg_real_mul _ h,
    Circle.exp_arg]
  rfl

/-- The direction of a non-zero complex number depends smoothly on it. -/
private theorem contMDiffAt_exp_arg {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun w : ℂ => Circle.exp w.arg) z :=
  contMDiffAt_fst.comp z (((contMDiffOn_exchangeCircles ((1 : Circle), z) hz).contMDiffAt
    (offCore.isOpen.mem_nhds hz)).comp z (contMDiffAt_const.prodMk contMDiffAt_id))

/-- Away from the origin a continuous change of radius is continuous. -/
theorem continuousAt_holeMap {p : ℝ → ℝ} (hp : Continuous p) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (holeMap p) z :=
  (Complex.continuous_ofReal.comp (hp.comp continuous_norm)).continuousAt.mul
    (continuous_subtype_val.continuousAt.comp (contMDiffAt_exp_arg hz).continuousAt)

/-- A map with a differentiable left inverse is an immersion. -/
private theorem injective_mfderiv_of_eventually_leftInverse {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] {f : E → N} {g : N → E} {x : E}
    (hf : MDifferentiableAt 𝓘(ℝ, E) I f x) (hg : MDifferentiableAt I 𝓘(ℝ, E) g (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) : Function.Injective (mfderiv 𝓘(ℝ, E) I f x) := fun a b hab => by
  have hd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E => y) x
      ((mfderiv I 𝓘(ℝ, E) g (f x)).comp (mfderiv 𝓘(ℝ, E) I f x)) :=
    (hg.hasMFDerivAt.comp x hf.hasMFDerivAt).congr_of_eventuallyEq (h.mono fun y hy => hy.symm)
  have he : ∀ v, mfderiv I 𝓘(ℝ, E) g (f x) (mfderiv 𝓘(ℝ, E) I f x v) = v := fun v =>
    DFunLike.congr_fun (hasMFDerivAt_unique hd (hasMFDerivAt_id x)) v
  rw [← he a, hab, he b]

/-- A trace `T` spread out as a domain of the plane: a compact domain with one hole over each mark,
and a map of it to the three-sphere, on the interior a homeomorphism onto `T` and near the circle
over the mark `u` the composition of `wrap u` with the tube `f`. -/
structure SphereBlowup (f : Circle × ℂ → SphereThree) (T : Set SphereThree)
    (marks : Finset Circle) (wrap : Circle → Circle × ℂ → Circle × ℂ) where
  /-- The domain. -/
  domain : Set ℂ
  /-- The map of the domain to the three-sphere. -/
  toSphere : ℂ → SphereThree
  /-- The rim chart over a mark: `z` runs along the circle and `r` into the domain. -/
  rim : Circle → Circle × ℝ → ℂ
  /-- The hole over a mark. -/
  hole : Circle → Set ℂ
  isCompact_domain : IsCompact domain
  exists_immersion : ∃ (U : Set ℂ) (f : ℂ → SphereThree), IsOpen U ∧ domain ⊆ U ∧
    EqOn f toSphere domain ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U ∧
      ∀ w ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f w)
  mapsTo_trace : MapsTo toSphere (interior domain) T
  isEmbedding_interior : IsEmbedding ((interior domain).domRestrict toSphere)
  surjOn_trace : SurjOn toSphere (interior domain) T
  rim_isOpenEmbedding : ∀ u ∈ marks,
    IsOpenEmbedding ((univ ×ˢ Ioo (-1 : ℝ) 1).domRestrict (rim u))
  rim_mem_iff : ∀ u ∈ marks, ∀ z, ∀ r ∈ Ioo (-1 : ℝ) 1, rim u (z, r) ∈ domain ↔ 0 ≤ r
  rim_mem_interior_iff : ∀ u ∈ marks, ∀ z, ∀ r ∈ Ioo (-1 : ℝ) 1,
    rim u (z, r) ∈ interior domain ↔ 0 < r
  toSphere_wrap : ∀ u ∈ marks, ∀ z, ∀ r ∈ Ico (0 : ℝ) 1,
    toSphere (rim u (z, r)) = f (wrap u (z, (r : ℂ)))
  frontier_eq : frontier domain = ⋃ u ∈ marks, range fun z => rim u (z, 0)
  rim_inj : ∀ u ∈ marks, ∀ v ∈ marks, ∀ z w, rim u (z, 0) = rim v (w, 0) → u = v
  compl_domain : domainᶜ = ⋃ u ∈ marks, hole u
  isPreconnected_hole : ∀ u ∈ marks, IsPreconnected (hole u)

/-- The map of a blown-up domain is continuous on it. -/
theorem SphereBlowup.continuousOn_toSphere {f : Circle × ℂ → SphereThree} {T : Set SphereThree}
    {marks : Finset Circle} {wrap : Circle → Circle × ℂ → Circle × ℂ}
    (B : SphereBlowup f T marks wrap) : ContinuousOn B.toSphere B.domain := by
  obtain ⟨U, g, -, hU, hg, hs, -⟩ := B.exists_immersion
  exact (hs.continuousOn.mono hU).congr hg.symm

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A collared sphere that meets the second tube in meridian discs over finitely many marks, at
least one, has a trace in the first one's complement that spreads out as a domain of the plane. -/
theorem exists_sphereBlowup {f : Circle × ℂ → SphereThree} {σ : Circle × ℂ → N}
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N} {ψ : SphereThree → N}
    {marks : Finset Circle} {wrap : Circle → Circle × ℂ → Circle × ℂ} (hne : marks.Nonempty)
    (hf : IsOpenEmbedding f) (hfd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hσ : IsOpenEmbedding σ) (hσd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ)
    (hc : IsOpenEmbedding c) (hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (hmarks : ∀ z w, σ (z, w) ∈ range (fun x => c (x, 0)) ↔ z ∈ marks)
    (hψd : ∀ x ∉ coreCircle f, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x)
    (hψi : InjOn ψ (coreCircle f)ᶜ) (himg' : ψ '' (coreCircle f)ᶜ = (coreCircle σ)ᶜ)
    (hwrap : ∀ u ∈ marks,
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (wrap u))
    (hwrap_ne : ∀ u ∈ marks, ∀ z, ∀ r : ℝ, 0 < r → (wrap u (z, (r : ℂ))).2 ≠ 0)
    (hglue : ∀ u ∈ marks, ∀ z, ∀ r : ℝ, 0 < r →
      ψ (f (wrap u (z, (r : ℂ)))) = σ (u, (r : ℂ) * z)) :
    Nonempty (SphereBlowup f ((coreCircle f)ᶜ ∩ ψ ⁻¹' range fun x => c (x, 0)) marks wrap) := by
  set Tr : Set SphereThree := (coreCircle f)ᶜ ∩ ψ ⁻¹' range fun x => c (x, 0) with hTr
  classical
  obtain ⟨u₀, hu₀⟩ := hne
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  have : Nonempty marks := ⟨⟨u₀, hu₀⟩⟩
  -- the sphere inside the surgered manifold
  let j : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N := fun x => c (x, 0)
  have hj : IsEmbedding j := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hnew : IsOpenEmbedding σ := hσ
  -- the meridian discs
  let Φ : marks × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p =>
    Function.invFun j (σ (p.1, p.2))
  have hjΦ : ∀ p : marks × ℂ, j (Φ p) = σ (p.1, p.2) := fun p =>
    Function.invFun_eq ((hmarks _ _).2 p.1.2)
  have hmem : ∀ x u z, j x = σ (u, z) → ∃ h : u ∈ marks, Φ (⟨u, h⟩, z) = x := by
    intro x u z h
    have hu : u ∈ marks := (hmarks u z).1 ⟨x, h⟩
    exact ⟨hu, hj.injective ((hjΦ _).trans h.symm)⟩
  have hval : IsEmbedding fun p : marks × ℂ => ((p.1 : Circle), p.2) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have hΦc : Continuous Φ := hj.continuous_iff.2 <| by
    rw [show j ∘ Φ = fun p => σ (p.1, p.2) from funext hjΦ]
    exact hnew.continuous.comp hval.continuous
  have hΦi : Function.Injective Φ := fun p q h => hval.injective <| hnew.injective <| by
    rw [← hjΦ, ← hjΦ, h]
  have hΦo : IsOpenMap Φ := by
    intro W hW
    obtain ⟨W', hW', rfl⟩ := hval.isInducing.isOpen_iff.1 hW
    convert (hnew.isOpenMap _ hW').preimage hj.continuous using 1
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp, (hjΦ p).symm⟩
    · rintro ⟨⟨u, z⟩, hp, h⟩
      obtain ⟨hu, hx⟩ := hmem x u z h.symm
      exact ⟨(⟨u, hu⟩, z), hp, hx⟩
  have hΦ : IsOpenEmbedding Φ := .of_continuous_injective_isOpenMap hΦc hΦi hΦo
  have hΦcl : ∀ r : ℝ, IsClosed (Φ '' (univ ×ˢ closedBall (0 : ℂ) r)) := fun r =>
    ((isCompact_univ.prod (isCompact_closedBall 0 r)).image hΦc).isClosed
  -- the inverse of the gluing map
  have hopen : IsOpen (coreCircle f)ᶜ := (isCompact_range (hf.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have himg : ψ '' (coreCircle f)ᶜ = (coreCircle σ)ᶜ := himg'
  let g : N → SphereThree := Function.invFunOn ψ (coreCircle f)ᶜ
  have hg : ∀ y ∉ coreCircle σ, g y ∉ coreCircle f ∧ ψ (g y) = y := fun y hy =>
    have h : ∃ a ∈ (coreCircle f)ᶜ, ψ a = y := himg.symm.subset hy
    ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hgl : ∀ x ∉ coreCircle f, g (ψ x) = x := fun x hx =>
    hψi.leftInvOn_invFunOn hx
  have hgs : ∀ y ∉ coreCircle σ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y := fun y hy => by
    obtain ⟨ha, hay⟩ := hg y hy
    have hd := hψd (g y) ha
    rw [← hay]
    refine hd.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hd.localInverse_eventuallyEq_right,
      hd.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hopen.mem_nhds
        (show hd.localInverse (ψ (g y)) ∈ (coreCircle f)ᶜ by
          rw [hd.localInverse_left_inv hd.localInverse_mem_target]; exact ha))] with z hz hzc
    exact (congrArg g hz.symm).trans (hgl _ hzc)
  have hpolar : ∀ (u : marks) (e : Circle) (r : ℝ), 0 < r →
      ψ (f (wrap u (e, (r : ℂ)))) = σ (u, (r : ℂ) * e) ∧
        f (wrap u (e, (r : ℂ))) ∉ coreCircle f := fun u e r hr => by
    refine ⟨hglue u u.2 e r hr, ?_⟩
    rintro ⟨w, hw⟩
    exact hwrap_ne u u.2 e r hr (congrArg Prod.snd (hf.injective hw)).symm
  have hoffcore : ∀ x, x ∉ Φ '' (univ ×ˢ {(0 : ℂ)}) → j x ∉ coreCircle σ := by
    rintro x hx ⟨u, hu⟩
    obtain ⟨h, h'⟩ := hmem x u 0 hu.symm
    exact hx ⟨_, ⟨mem_univ _, mem_singleton 0⟩, h'⟩
  -- spreading a radial map over all meridian discs
  let spread : (ℂ → ℂ) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun f x =>
    if x ∈ range Φ then Φ ((Function.invFun Φ x).1, f (Function.invFun Φ x).2) else x
  have hspread : ∀ f p, spread f (Φ p) = Φ (p.1, f p.2) := fun f p => by
    show (if Φ p ∈ range Φ then _ else _) = _
    rw [if_pos (mem_range_self p), Function.leftInverse_invFun hΦi p]
  have hspread' : ∀ f, (∀ z, 2 ≤ ‖z‖ → f z = z) →
      ∀ x, x ∉ Φ '' (univ ×ˢ closedBall (0 : ℂ) 2) → spread f x = x := fun f hf x hx => by
    by_cases h : x ∈ range Φ
    · obtain ⟨p, rfl⟩ := h
      rw [hspread, hf p.2 (le_of_not_ge fun h => hx ⟨p, ⟨mem_univ _, by simpa using h⟩, rfl⟩)]
    · exact if_neg h
  have hspreadc : ∀ f, (∀ z, 2 ≤ ‖z‖ → f z = z) → (∀ z, z ≠ 0 → ContinuousAt f z) →
      ∀ x, x ∉ Φ '' (univ ×ˢ {(0 : ℂ)}) → ContinuousAt (spread f) x := fun f hf hfc x hx => by
    by_cases h : x ∈ range Φ
    · obtain ⟨⟨u, z⟩, rfl⟩ := h
      have hz : z ≠ 0 := fun h => hx ⟨(u, z), ⟨mem_univ _, h⟩, rfl⟩
      rw [← hΦ.continuousAt_iff, show spread f ∘ Φ = fun p => Φ (p.1, f p.2) from
        funext (hspread f)]
      exact hΦc.continuousAt.comp (continuousAt_fst.prodMk
        (ContinuousAt.comp (g := f) (hfc z hz) continuousAt_snd))
    · refine continuousAt_id.congr ?_
      filter_upwards [(hΦcl 2).isOpen_compl.mem_nhds fun hc => h (image_subset_range _ _ hc)]
        with y hy using (hspread' f hf y hy).symm
  -- the sphere without the open discs, and its map
  set A : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := (Φ '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ
    with hA
  have hAcl : IsClosed A := (hΦo _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
  have hΦA : ∀ p, Φ p ∈ A ↔ 1 ≤ ‖p.2‖ := fun p => by
    simp [hA, hΦi.mem_set_image]
  have hint : interior A = (Φ '' (univ ×ˢ closedBall (0 : ℂ) 1))ᶜ := by
    refine subset_antisymm ?_ (interior_maximal (compl_subset_compl.2
      (image_mono (prod_mono_right ball_subset_closedBall))) (hΦcl 1).isOpen_compl)
    rw [subset_compl_comm]
    refine (image_mono ?_).trans
      ((image_closure_subset_closure_image (s := univ ×ˢ ball (0 : ℂ) 1) hΦc).trans ?_)
    · rw [closure_prod_eq, closure_univ, closure_ball 0 one_ne_zero]
    · rw [hA, interior_compl, compl_compl]
  have hΦint : ∀ p, Φ p ∈ interior A ↔ 1 < ‖p.2‖ := fun p => by
    simp [hint, hΦi.mem_set_image]
  let shrink : ℂ → ℂ := holeMap holeProfile
  let stretch : ℂ → ℂ := holeMap holeHomeomorph.symm
  have hshrink : ∀ z, 2 ≤ ‖z‖ → shrink z = z := fun z h =>
    holeMap_of_eq (holeProfile_of_two_le h)
  have hstretch : ∀ z, 2 ≤ ‖z‖ → stretch z = z := fun z h =>
    holeMap_of_eq (holeHomeomorph.symm_apply_eq.2 (holeProfile_of_two_le h).symm)
  let F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → SphereThree := fun x =>
    if x ∈ range Φ then f (wrap (Function.invFun Φ x).1
      (Circle.exp (Function.invFun Φ x).2.arg, (holeProfile ‖(Function.invFun Φ x).2‖ : ℂ)))
    else g (j x)
  have hFΦ : ∀ p : marks × ℂ, F (Φ p) =
      f (wrap p.1 (Circle.exp p.2.arg, (holeProfile ‖p.2‖ : ℂ))) := fun p => by
    show (if Φ p ∈ range Φ then _ else _) = _
    rw [if_pos (mem_range_self p), Function.leftInverse_invFun hΦi p]
  have hpolarΦ : ∀ (u : marks) (z : ℂ), 1 < ‖z‖ →
      g (j (Φ (u, shrink z))) = F (Φ (u, z)) := fun u z hz => by
    have h := hpolar u (Circle.exp z.arg) _ (holeProfile_pos_iff.2 hz)
    rw [hFΦ, hjΦ, ← hgl _ h.2, h.1]
    rfl
  have hFint : ∀ x ∈ interior A, F x = g (j (spread shrink x)) := by
    intro x hx
    by_cases h : x ∈ range Φ
    · obtain ⟨⟨u, z⟩, rfl⟩ := h
      rw [hspread, hpolarΦ u z ((hΦint _).1 hx)]
    · rw [show spread shrink x = x from if_neg h]
      exact if_neg h
  -- the homeomorphism of the interior onto the trace
  have hmaps : ∀ x ∈ interior A, spread shrink x ∉ Φ '' (univ ×ˢ {(0 : ℂ)}) := by
    rintro x hx ⟨q, ⟨-, hq⟩, he⟩
    by_cases h : x ∈ range Φ
    · obtain ⟨p, rfl⟩ := h
      rw [hspread, hΦi.eq_iff] at he
      have hp := holeProfile_pos_iff.2 ((hΦint p).1 hx)
      have := norm_holeMap hp
      subst he
      rw [show holeMap holeProfile p.2 = 0 from hq, norm_zero] at this
      exact hp.ne this
    · rw [show spread shrink x = x from if_neg h] at he
      exact h ⟨q, he⟩
  have hFmem : ∀ x ∈ interior A, F x ∈ Tr ∧ ψ (F x) = j (spread shrink x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hg _ (hoffcore _ (hmaps x hx))
    rw [hFint x hx]
    exact ⟨⟨h1, by rw [mem_preimage, h2]; exact mem_range_self _⟩, h2⟩
  let back : SphereThree → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y =>
    spread stretch (Function.invFun j (ψ y))
  have hback : ∀ y ∈ Tr, back y ∈ interior A ∧ F (back y) = y ∧ ContinuousWithinAt back
      Tr y := by
    intro y hy
    obtain ⟨x, hx⟩ : ψ y ∈ range j := hy.2
    have hxy : Function.invFun j (ψ y) = x := by
      rw [← hx]; exact Function.leftInverse_invFun hj.injective x
    have hx0 : x ∉ Φ '' (univ ×ˢ {(0 : ℂ)}) := by
      rintro ⟨⟨u, z⟩, ⟨-, rfl⟩, rfl⟩
      exact himg.subset (mem_image_of_mem ψ hy.1) ⟨u, by rw [← hx, hjΦ]⟩
    have hb : back y = spread stretch x := congrArg (spread stretch) hxy
    have hin : spread stretch x ∈ interior A ∧
        spread shrink (spread stretch x) = x := by
      by_cases h : x ∈ range Φ
      · obtain ⟨⟨u, z⟩, rfl⟩ := h
        have hz : z ≠ 0 := fun h => hx0 ⟨_, ⟨mem_univ _, mem_singleton_iff.2 h⟩, rfl⟩
        rw [hspread]
        have hp : 1 < holeHomeomorph.symm ‖z‖ := holeProfile_pos_iff.1 <| by
          rw [← holeHomeomorph_apply, Homeomorph.apply_symm_apply]
          exact norm_pos_iff.2 hz
        refine ⟨(hΦint _).2 ?_, ?_⟩
        · show 1 < ‖stretch z‖
          rwa [norm_holeMap (zero_lt_one.trans hp)]
        · rw [hspread]
          show Φ (u, holeMap holeProfile (holeMap holeHomeomorph.symm z)) = _
          rw [holeMap_holeMap (zero_lt_one.trans hp), holeMap_of_eq]
          exact holeHomeomorph.apply_symm_apply _
      · rw [show spread stretch x = x from if_neg h,
          show spread shrink x = x from if_neg h, hint]
        exact ⟨fun hc => h (image_subset_range _ _ hc), rfl⟩
    refine ⟨hb ▸ hin.1, by rw [hb, hFint _ hin.1, hin.2, hx, hgl y hy.1], ?_⟩
    have hc : ContinuousOn (fun y => Function.invFun j (ψ y)) Tr := by
      rw [hj.isInducing.continuousOn_iff]
      refine ContinuousOn.congr (f := ψ) ?_ fun w hw => Function.invFun_eq hw.2
      exact fun w hw => (hψd w hw.1).contMDiffAt.continuousAt
        |>.continuousWithinAt
    exact ContinuousAt.comp_continuousWithinAt (g := spread stretch)
      (hxy ▸ hspreadc _ hstretch (fun z hz => continuousAt_holeMap
        holeHomeomorph.symm.continuous hz) x hx0)
      (hc y hy)
  have hbackF : ∀ x ∈ interior A, back (F x) = x := by
    intro x hx
    show spread stretch (Function.invFun j (ψ (F x))) = x
    rw [(hFmem x hx).2, Function.leftInverse_invFun hj.injective]
    by_cases h : x ∈ range Φ
    · obtain ⟨⟨u, z⟩, rfl⟩ := h
      rw [hspread, hspread]
      show Φ (u, holeMap holeHomeomorph.symm (holeMap holeProfile z)) = _
      rw [holeMap_holeMap (holeProfile_pos_iff.2 ((hΦint _).1 hx)), holeMap_of_eq]
      exact holeHomeomorph.symm_apply_apply _
    · rw [show spread shrink x = x from if_neg h, show spread stretch x = x from if_neg h]
  -- the plane seen from a point inside a hole
  set pole := Φ (⟨u₀, hu₀⟩, 0) with hN
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let e := (stereographic' 2 pole).transHomeomorph
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have hes : e.source = {pole}ᶜ := stereographic'_source pole
  have het : e.target = univ := by
    simp [e, stereographic'_target]
  have hL : IsOpenEmbedding e.symm := e.symm.isOpenEmbedding (by rw [e.symm_source, het])
  have hrt : ∀ w, e (e.symm w) = w := fun w => e.right_inv (het ▸ mem_univ w)
  have hlt : ∀ x, x ≠ pole → e.symm (e x) = x := fun x hx => e.left_inv (hes ▸ hx)
  have hNA : pole ∉ A := fun h => absurd ((hΦA _).1 h) (by simp)
  have hAN : ∀ x ∈ A, x ≠ pole := fun x hx h => hNA (h ▸ hx)
  have hdom : e '' A = e.symm ⁻¹' A := by
    ext w
    exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [mem_preimage, hlt x (hAN x hx)],
      fun hw => ⟨_, hw, hrt w⟩⟩
  have hintdom : interior (e.symm ⁻¹' A) = e.symm ⁻¹' interior A :=
    (hL.isOpenMap.preimage_interior_eq_interior_preimage hL.continuous A).symm
  -- the map is a smooth immersion off the centres of the discs
  have hmax : stereographic' 2 pole ∈ IsManifold.maximalAtlas (𝓡 2) ∞
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    IsManifold.subset_maximalAtlas ⟨pole, rfl⟩
  let L₂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hes' : ∀ x, x ≠ pole → ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ e x := fun x hx =>
    L₂.contDiff.contMDiff.contMDiffAt.comp x ((contMDiffOn_of_mem_maximalAtlas hmax).contMDiffAt
      ((stereographic' 2 pole).open_source.mem_nhds (by rw [stereographic'_source]; exact hx)))
  have hst : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (stereographic' 2 pole).symm univ := by
    simpa [stereographic'_target] using contMDiffOn_symm_of_mem_maximalAtlas hmax
  have hsymm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm :=
    (contMDiffOn_univ.1 hst).comp L₂.symm.contDiff.contMDiff
  have hjs : ContMDiff (𝓡 2) (𝓡 3) ∞ j :=
    hcd.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hci : ∀ x, ∃ ci : N → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ContMDiffAt (𝓡 3) (𝓡 2) ∞ ci (j x) ∧ ∀ᶠ x' in 𝓝 x, ci (j x') = x' := fun x => by
    have hd := hcd (x, (0 : ℝ))
    refine ⟨fun y => (hd.localInverse y).1,
      contMDiffAt_fst.comp _ hd.localInverse_contMDiffAt, ?_⟩
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
      hd.localInverse_eventuallyEq_left] with x' hx'
    exact congrArg Prod.fst hx'
  have himm : ∀ w, e.symm w ∉ Φ '' (univ ×ˢ {(0 : ℂ)}) →
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (F ∘ e.symm) w ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (F ∘ e.symm) w) := by
    intro w hw
    have hwN : e.symm w ≠ pole := hes.subset (e.map_target (het ▸ mem_univ w))
    obtain ⟨ci, hcis, hcil⟩ := hci (e.symm w)
    by_cases h : e.symm w ∈ range Φ
    · obtain ⟨⟨u, z⟩, hp⟩ := h
      have hz : z ≠ 0 := fun h => hw ⟨_, ⟨mem_univ _, mem_singleton_iff.2 h⟩, hp⟩
      have hjw : j (e.symm w) = σ (u, z) := by rw [← hp, hjΦ]
      have hd := hσd ((u : Circle), z)
      let π : ℂ → ℂ := fun w' => (hd.localInverse (j (e.symm w'))).2
      have hπs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π w :=
        contMDiffAt_snd.comp w (ContMDiffAt.comp (g := hd.localInverse) w
          (hjw ▸ hd.localInverse_contMDiffAt) ((hjs _).comp w (hsymm w)))
      have hπ : ∀ᶠ w' in 𝓝 w, e.symm w' = Φ (u, π w') := by
        filter_upwards [hL.continuous.continuousAt.preimage_mem_nhds ((hΦo _
            ((isOpen_discrete {u}).prod isOpen_univ)).mem_nhds
            ⟨_, ⟨mem_singleton u, mem_univ z⟩, hp⟩),
          (hjs.continuous.comp hL.continuous).continuousAt.preimage_mem_nhds
            (hd.localInverse.open_source.mem_nhds (show j (e.symm w) ∈ _ from
              hjw ▸ hd.localInverse_mem_source))] with w' hw' hsrc
        obtain ⟨⟨u', z'⟩, ⟨hu', -⟩, hw'⟩ := hw'
        obtain rfl : u' = u := hu'
        have h' := hd.localInverse_right_inv hsrc
        rw [Function.comp_apply, ← hw', hjΦ] at h'
        rw [← hw']
        refine congrArg (fun t => Φ (u', t)) ?_
        show z' = (hd.localInverse (j (e.symm w'))).2
        rw [← hw', hjΦ, hnew.injective h']
      have hπw : π w = z := congrArg Prod.snd (hΦi (hπ.self_of_nhds.symm.trans hp.symm))
      let Q : ℂ → Circle × ℂ := fun z' =>
        (Circle.exp z'.arg, (holeProfile ‖z'‖ : ℂ))
      have hQ : ContMDiffAt 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Q z :=
        (contMDiffAt_exp_arg hz).prodMk <| ContDiffAt.contMDiffAt <|
          Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiff_holeProfile.contDiffAt.comp z
            (contDiffAt_norm ℝ hz))
      let T : Circle × ℂ → SphereThree := fun q => f (wrap u q)
      have hTd : ∀ q, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T q := fun q =>
        (hwrap u u.2 q).comp (g := f) _ _ (hfd _)
      have hF : F ∘ e.symm =ᶠ[𝓝 w] fun w' => T (Q (π w')) := by
        filter_upwards [hπ] with w' hw'
        rw [Function.comp_apply, hw', hFΦ]
      have hTs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun w' => T (Q (π w'))) w :=
        (hTd _).contMDiffAt.comp w (ContMDiffAt.comp (g := Q) w
          (hπw ▸ hQ) hπs)
      refine ⟨hTs.congr_of_eventuallyEq hF, ?_⟩
      rw [hF.mfderiv_eq]
      have ht := hTd (Q z)
      let R : Circle × ℂ → ℂ := fun q =>
        (holeHomeomorph.symm q.2.re : ℂ) * (q.1 : ℂ)
      have hR : ∀ z', R (Q z') = z' := fun z' => by
        show (holeHomeomorph.symm (holeProfile ‖z'‖ : ℂ).re : ℂ) * _ = _
        rw [Complex.ofReal_re, ← holeHomeomorph_apply, Homeomorph.symm_apply_apply, Circle.coe_exp,
          Complex.norm_mul_exp_arg_mul_I]
      have hRs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ R := by
        refine contDiff_mul.contMDiff.comp (ContMDiff.prodMk_space ?_
          (contMDiff_coe_sphere.comp contMDiff_fst))
        exact ((Complex.ofRealCLM.contDiff.comp contDiff_holeHomeomorph_symm).comp
          Complex.reCLM.contDiff).contMDiff.comp
            contMDiff_snd
      refine injective_mfderiv_of_eventually_leftInverse
        (g := fun y => e (ci (σ (u, R (ht.localInverse y)))))
        (hTs.mdifferentiableAt (by simp)) ?_ ?_
      · rw [hπw]
        refine ((hes' _ ?_).comp _ (ContMDiffAt.comp (g := ci) (I' := 𝓡 3) _ ?_ ?_))
          |>.mdifferentiableAt
          (by simp)
        · show ci (σ (u, R (ht.localInverse (T (Q z))))) ≠ pole
          rw [ht.localInverse_left_inv ht.localInverse_mem_target, hR, ← hjw,
            hcil.self_of_nhds]
          exact hwN
        · show ContMDiffAt _ _ _ ci (σ (u, R (ht.localInverse (T (Q z)))))
          rw [ht.localInverse_left_inv ht.localInverse_mem_target, hR, ← hjw]
          exact hcis
        · exact hσd.contMDiff.contMDiffAt.comp _
            (contMDiffAt_const.prodMk ((hRs _).comp _ ht.localInverse_contMDiffAt))
      · have hc : ContinuousAt (fun w' => Q (π w')) w :=
          ContinuousAt.comp (g := Q) (hπw ▸ hQ.continuousAt) hπs.continuousAt
        have htl := hc.eventually (show ∀ᶠ q in 𝓝 (Q (π w)), ht.localInverse (T q) = q from
          hπw.symm ▸ ht.localInverse_eventuallyEq_left)
        filter_upwards [hπ, htl, hL.continuous.continuousAt.eventually hcil] with w' hw' ht' hc'
        show e (ci (σ (u, R (ht.localInverse (T (Q (π w'))))))) = w'
        rw [ht', hR, ← hjΦ (u, π w'), ← hw', hc', hrt]
    · have hf : e.symm w ∈ (Φ '' (univ ×ˢ closedBall (0 : ℂ) 2))ᶜ := fun hc =>
        h (image_subset_range _ _ hc)
      have hF : F ∘ e.symm =ᶠ[𝓝 w] g ∘ j ∘ e.symm := by
        filter_upwards [hL.continuous.continuousAt.preimage_mem_nhds
          ((hΦcl 2).isOpen_compl.mem_nhds hf)] with w' hw'
        rw [Function.comp_apply, hFint _ (hint.symm.subset fun hc => hw' (image_mono
            (prod_mono_right (closedBall_subset_closedBall one_le_two)) hc)),
          hspread' _ hshrink _ hw', Function.comp_apply, Function.comp_apply]
      have hgw := hg _ (hoffcore _ hw)
      have hTs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (g ∘ j ∘ e.symm) w :=
        (hgs _ (hoffcore _ hw)).comp w ((hjs _).comp w (hsymm w))
      refine ⟨hTs.congr_of_eventuallyEq hF, ?_⟩
      rw [hF.mfderiv_eq]
      refine injective_mfderiv_of_eventually_leftInverse
        (g := fun y => e (ci (ψ y))) (hTs.mdifferentiableAt (by simp)) ?_ ?_
      · refine ((hes' _ ?_).comp _ (ContMDiffAt.comp (g := ci) _ ?_
          (hψd _ hgw.1).contMDiffAt)).mdifferentiableAt (by simp)
        · show ci (ψ (g (j (e.symm w)))) ≠ pole
          rw [hgw.2, hcil.self_of_nhds]
          exact hwN
        · show ContMDiffAt _ _ _ ci (ψ (g (j (e.symm w))))
          rw [hgw.2]
          exact hcis
      · filter_upwards [hL.continuous.continuousAt.eventually hcil,
          hL.continuous.continuousAt.preimage_mem_nhds ((hΦcl 2).isOpen_compl.mem_nhds hf)]
          with w' hc' hw'
        show e (ci (ψ (g (j (e.symm w'))))) = w'
        rw [(hg _ (hoffcore _ fun hc => hw' (image_mono (prod_mono_right
          (singleton_subset_iff.2 (mem_closedBall_self zero_le_two))) hc))).2, hc', hrt]
  have hcentre : IsClosed (Φ '' (univ ×ˢ {(0 : ℂ)})) := by
    simpa [closedBall_zero] using hΦcl 0
  have hFU : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (F ∘ e.symm)
      (e.symm ⁻¹' (Φ '' (univ ×ˢ {(0 : ℂ)}))ᶜ) := fun w hw => (himm w hw).1.contMDiffWithinAt
  have hAU : A ⊆ (Φ '' (univ ×ˢ {(0 : ℂ)}))ᶜ := compl_subset_compl.2
    (image_mono (prod_mono_right (singleton_subset_iff.2 (mem_ball_self one_pos))))
  let pt : Circle × ℝ → ℂ := fun q => ((1 + q.2 / 2 : ℝ) : ℂ) * (q.1 : ℂ)
  have hpt : ∀ q : Circle × ℝ, q.2 ∈ Ioo (-1 : ℝ) 1 → ‖pt q‖ = 1 + q.2 / 2 := fun q hq => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by linarith [hq.1])]
  have hΦN : ∀ (u : marks) (z : ℂ), z ≠ 0 → Φ (u, z) ≠ pole := fun u z hz h =>
    hz (congrArg Prod.snd (hΦi h))
  let rim : Circle → Circle × ℝ → ℂ := fun u q =>
    if h : u ∈ marks then e (Φ (⟨u, h⟩, pt q)) else 0
  have hrimx : ∀ u (hu : u ∈ marks) (q : Circle × ℝ), q.2 ∈ Ioo (-1 : ℝ) 1 →
      rim u q = e (Φ (⟨u, hu⟩, pt q)) ∧ e.symm (rim u q) = Φ (⟨u, hu⟩, pt q) := fun u hu q hq => by
    have h : rim u q = e (Φ (⟨u, hu⟩, pt q)) := dif_pos hu
    have hne : pt q ≠ 0 := norm_pos_iff.1 (by rw [hpt q hq]; linarith [hq.1])
    exact ⟨h, by rw [h, hlt _ (hΦN _ _ hne)]⟩
  have hptopen : IsOpenEmbedding ((univ ×ˢ Ioo (-1 : ℝ) 1).domRestrict pt) := by
    refine .of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => ?_) fun W hW => ?_
    · have hn := congrArg (‖·‖) h
      simp only [domRestrict_apply] at hn h
      rw [hpt _ a.2.2, hpt _ b.2.2] at hn
      have h2 : a.1.2 = b.1.2 := by linarith
      refine Subtype.ext (Prod.ext (Subtype.ext (mul_left_cancel₀ ?_ (h.trans (by
        simp only [pt, h2])))) h2)
      exact mod_cast (by linarith [a.2.2.1] : (1 + a.1.2 / 2 : ℝ) ≠ 0)
    · obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
      have hback : ContinuousOn (fun z : ℂ => (Circle.exp z.arg, 2 * (‖z‖ - 1))) {z | z ≠ 0} :=
        continuousOn_of_forall_continuousAt fun z hz =>
          (contMDiffAt_exp_arg hz).continuousAt.prodMk
          (by fun_prop)
      convert hback.isOpen_inter_preimage isOpen_ne
        (hW'.inter (isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)))) using 1
      ext z
      simp only [mem_image, mem_preimage, Subtype.exists, domRestrict_apply, mem_inter_iff,
        mem_prod, mem_univ, true_and, ne_eq]
      constructor
      · rintro ⟨⟨c, t⟩, hq, hW, rfl⟩
        have hn := hpt (c, t) hq
        have hpos : (0 : ℝ) < 1 + t / 2 := by linarith [hq.1]
        refine ⟨norm_pos_iff.1 (hn ▸ hpos), ?_, by rw [hn]; constructor <;>
          linarith [hq.1, hq.2]⟩
        convert hW
        · simp only [pt]; rw [Complex.arg_real_mul _ hpos, Circle.exp_arg]
        · rw [hn]; ring
      · rintro ⟨hz, hW, hI⟩
        refine ⟨_, hI, hW, ?_⟩
        simp only [pt]
        rw [show (1 + 2 * (‖z‖ - 1) / 2 : ℝ) = ‖z‖ by ring, Circle.coe_exp,
          Complex.norm_mul_exp_arg_mul_I]
  refine ⟨{
    domain := e.symm ⁻¹' A
    toSphere := F ∘ e.symm
    rim := rim
    hole := fun u => if h : u ∈ marks then
      e.symm ⁻¹' (Φ '' ({⟨u, h⟩} ×ˢ ball (0 : ℂ) 1)) else ∅
    isCompact_domain := hdom ▸ hAcl.isCompact.image_of_continuousOn
      (e.continuousOn.mono fun x hx => hes ▸ hAN x hx)
    exists_immersion := ⟨_, _, hcentre.isOpen_compl.preimage hL.continuous, preimage_mono hAU,
      fun _ _ => rfl, hFU, fun w hw => (himm w hw).2⟩
    mapsTo_trace := fun w hw => (hFmem _ (hintdom.subset hw)).1
    isEmbedding_interior := ?_
    surjOn_trace := fun y hy => ?_
    rim_isOpenEmbedding := fun u hu => ?_
    rim_mem_iff := fun u hu z r hr => by
      rw [mem_preimage, (hrimx u hu (z, r) hr).2, hΦA, hpt (z, r) hr]
      constructor <;> intro h <;> linarith
    rim_mem_interior_iff := fun u hu z r hr => by
      rw [hintdom, mem_preimage, (hrimx u hu (z, r) hr).2, hΦint, hpt (z, r) hr]
      constructor <;> intro h <;> linarith
    toSphere_wrap := fun u hu z r hr => by
      have h0 : (0 : ℝ) < 1 + r / 2 := by linarith [hr.1]
      show F (e.symm _) = _
      rw [(hrimx u hu (z, r) ⟨by linarith [hr.1], hr.2⟩).2, hFΦ]
      simp only [pt]
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg h0.le,
        holeProfile_of_le (by linarith [hr.2]), Complex.arg_real_mul _ h0, Circle.exp_arg]
      congr 5
      ring
    frontier_eq := ?_
    rim_inj := fun u hu v hv z w h => by
      have h' := congrArg e.symm h
      rw [(hrimx u hu (z, 0) (by norm_num)).2, (hrimx v hv (w, 0) (by norm_num)).2] at h'
      exact congrArg Subtype.val (congrArg Prod.fst (hΦi h'))
    compl_domain := ?_
    isPreconnected_hole := fun u hu => ?_ }⟩
  · have hm : MapsTo F (interior A) Tr := fun x hx => (hFmem x hx).1
    have hint' : ∀ w : interior (e.symm ⁻¹' A), e.symm w ∈ interior A := fun w => hintdom.subset w.2
    let F' : interior (e.symm ⁻¹' A) → Tr := fun w => ⟨F (e.symm w), hm (hint' w)⟩
    let B : Tr → interior (e.symm ⁻¹' A) := fun y => ⟨e (back y), hintdom.symm.subset <| by
      rw [mem_preimage, hlt _ (hAN _ (interior_subset (hback y y.2).1))]
      exact (hback y y.2).1⟩
    have hF' : IsEmbedding F' := Function.LeftInverse.isEmbedding (f := B)
      (fun w => Subtype.ext (by
        show e (back (F (e.symm w))) = w
        rw [hbackF _ (hint' w), hrt]))
      (Continuous.subtype_mk (ContinuousOn.comp_continuous (e.continuousOn.mono fun x hx => hes ▸
          hAN x (interior_subset hx)) (ContinuousOn.comp_continuous
            (fun y hy => (hback y hy).2.2) continuous_subtype_val fun y => y.2)
          fun y => (hback y y.2).1) _)
      (Continuous.subtype_mk (hFU.continuousOn.comp_continuous continuous_subtype_val
        fun w => hAU (interior_subset (hint' w))) _)
    exact IsEmbedding.subtypeVal.comp hF'
  · obtain ⟨h1, h2, -⟩ := hback y hy
    refine ⟨e (back y), hintdom.symm.subset ?_, ?_⟩
    · rwa [mem_preimage, hlt _ (hAN _ (interior_subset h1))]
    · show F (e.symm (e (back y))) = y
      rw [hlt _ (hAN _ (interior_subset h1)), h2]
  · have hm : ∀ q : ↥((univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1),
        Φ (⟨u, hu⟩, pt q) ∈ e.source := fun q =>
      hes.symm.subset <| hΦN _ (pt q) (norm_pos_iff.1 (by rw [hpt _ q.2.2]; linarith [q.2.2.1]))
    have hcomp : IsOpenEmbedding fun q : ↥((univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1) =>
        Φ (⟨u, hu⟩, pt q) :=
      hΦ.comp (IsOpenEmbedding.comp (g := fun z : ℂ => ((⟨u, hu⟩ : marks), z))
        (f := (univ ×ˢ Ioo (-1 : ℝ) 1).domRestrict pt)
        ⟨isEmbedding_prodMkRight _, by
          rw [show range (fun z : ℂ => ((⟨u, hu⟩ : marks), z)) = {⟨u, hu⟩} ×ˢ univ by
            ext ⟨a, b⟩; simp [eq_comm]]
          exact (isOpen_discrete _).prod isOpen_univ⟩ hptopen)
    rw [show (univ ×ˢ Ioo (-1 : ℝ) 1).domRestrict (rim u) =
        fun q : ↥((univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1) => e (Φ (⟨u, hu⟩, pt q)) from
      funext fun q => (hrimx u hu q q.2.2).1]
    refine .of_continuous_injective_isOpenMap (e.continuousOn.comp_continuous hcomp.continuous hm)
      (fun a b h => hcomp.injective (e.injOn (hm a) (hm b) h)) fun W hW => ?_
    rw [← image_image]
    exact e.isOpen_image_of_subset_source (hcomp.isOpenMap W hW)
      (image_subset_iff.2 fun q _ => hm q)
  · rw [frontier, (hAcl.preimage hL.continuous).closure_eq, hintdom, ← preimage_sdiff]
    ext w
    simp only [mem_preimage, Set.mem_sdiff, mem_iUnion, mem_range, exists_prop]
    constructor
    · rintro ⟨hwA, hwi⟩
      obtain ⟨⟨u, z⟩, ⟨-, hz⟩, hzw⟩ := not_not.1 fun h => hwi (hint ▸ h)
      have h1 : ‖z‖ = 1 := le_antisymm (by simpa using hz) ((hΦA _).1 (hzw ▸ hwA))
      refine ⟨u, u.2, Circle.exp z.arg, ?_⟩
      rw [(hrimx u u.2 (Circle.exp z.arg, 0) (by norm_num)).1, ← hrt w, ← hzw]
      refine congrArg (fun q => e (Φ q)) (Prod.ext (Subtype.ext rfl) ?_)
      simp only [pt]
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [h1] at this
      simpa [Circle.coe_exp] using this
    · rintro ⟨u, hu, z, rfl⟩
      rw [(hrimx u hu (z, 0) (by norm_num)).2, hΦA, hΦint, hpt _ (by norm_num)]
      norm_num
  · rw [← preimage_compl, hA, compl_compl]
    ext w
    simp only [mem_preimage, mem_iUnion, mem_image, mem_prod, mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, z⟩, hz, h⟩
      exact ⟨u, u.2, by rw [dif_pos u.2]; exact ⟨_, ⟨mem_singleton u, hz⟩, h⟩⟩
    · rintro ⟨u, hu, h⟩
      rw [dif_pos hu] at h
      obtain ⟨p, hp, he⟩ := h
      exact ⟨p, hp.2, he⟩
  · rw [dif_pos hu]
    set us : marks := ⟨u, hu⟩
    by_cases hN' : pole ∈ Φ '' ({us} ×ˢ ball (0 : ℂ) 1)
    · obtain ⟨⟨a, b⟩, ⟨ha, -⟩, hab⟩ := hN'
      obtain ⟨hau, -⟩ := Prod.ext_iff.1 (hΦi hab)
      have : e.symm ⁻¹' (Φ '' ({us} ×ˢ ball (0 : ℂ) 1)) = (fun z => e (Φ (us, z))) ''
          ((fun q : ℝ × Circle => (q.1 : ℂ) * q.2) '' (Ioo 0 1 ×ˢ univ)) := by
        ext w
        constructor
        · rintro ⟨⟨a', z⟩, ⟨ha', hz⟩, h⟩
          have hzn : z ≠ 0 := by
            rintro rfl
            refine hes.subset (e.map_target (het ▸ mem_univ w)) ?_
            obtain rfl : a' = us := ha'
            rw [mem_singleton_iff, ← h, hN]
            exact congrArg (fun q => Φ (q, 0)) ((mem_singleton_iff.1 ha).symm.trans hau)
          refine ⟨z, ⟨(‖z‖, Circle.exp z.arg), ⟨⟨norm_pos_iff.2 hzn, by simpa using hz⟩, trivial⟩,
            by simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩, ?_⟩
          obtain rfl : a' = us := ha'
          show e (Φ (us, z)) = w
          rw [h, hrt]
        · rintro ⟨_, ⟨⟨t, c⟩, ⟨ht, -⟩, rfl⟩, rfl⟩
          have hne : (t : ℂ) * c ≠ 0 := mul_ne_zero (mod_cast ht.1.ne') (Circle.coe_ne_zero c)
          refine ⟨_, ⟨mem_singleton us, ?_⟩, (hlt _ (hΦN us _ hne)).symm⟩
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
            Real.norm_of_nonneg ht.1.le]
          exact ht.2
      rw [this]
      refine ((isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)).image _ ?_
      refine e.continuousOn.comp (hΦc.comp (by fun_prop)).continuousOn ?_
      rintro _ ⟨⟨t, c⟩, ⟨ht, -⟩, rfl⟩
      exact hes ▸ hΦN us _ (mul_ne_zero (mod_cast ht.1.ne') (Circle.coe_ne_zero c))
    · have : e.symm ⁻¹' (Φ '' ({us} ×ˢ ball (0 : ℂ) 1)) =
          e '' (Φ '' ({us} ×ˢ ball (0 : ℂ) 1)) := by
        ext w
        exact ⟨fun h => ⟨_, h, hrt w⟩, by
          rintro ⟨x, hx, rfl⟩
          rwa [mem_preimage, hlt x fun h => hN' (h ▸ hx)]⟩
      rw [this]
      exact ((isPreconnected_singleton.prod (convex_ball 0 1).isPreconnected).image _
        hΦc.continuousOn).image _ (e.continuousOn.mono fun x hx => hes ▸ fun h => hN' (h ▸ hx))

end Port

end
