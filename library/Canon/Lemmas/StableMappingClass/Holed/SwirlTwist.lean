/-
The swirl about the disc of a filling is a boundary twist, central, and generates the kernel.
-/
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.StableMappingClass.BoundaryTwist.RightTwist
import Canon.Lemmas.StableMappingClass.Holed.DiscKernel
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The twist about the rim of a filling

The swirl by one turn about the disc of a filling, read on the surface, rotates the circles of an
annulus along the rim.  Interpolating the angles it is isotopic to the twist of that annulus and to
such rotations supported as near the rim as one likes, so its class is a boundary twist or the
inverse of one and commutes with every class.  Its powers are the classes that become trivial
relative to the centre on filling.

## Main definitions

* `StableMappingClass.DiscFilling.rimAnnulus Φ`: the annulus between the radii `1` and `5`.

## Main results

* `StableMappingClass.DiscFilling.exists_leftTwist_kernel`: the twist, central, and the kernel.
-/

open Set Function Metric Topology Filter Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- The point of the plane at radius `1 + 4 h` in the direction of `w`. -/
def rimPlane (p : Circle × Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 2) :=
  (1 + 4 * (p.2 : ℝ)) • Complex.orthonormalBasisOneI.repr (p.1 : ℂ)

/-- The direction and the height of a point of the plane. -/
def rimCoord (v : EuclideanSpace ℝ (Fin 2)) : Circle × ℝ :=
  (PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm v), (‖v‖ - 1) / 4)

theorem rimPlane_eq_circlePlane (p : Circle × Icc (0 : ℝ) 1) :
    rimPlane p = (1 + 4 * (p.2 : ℝ)) • Surface.circlePlane p.1 := by
  rw [rimPlane]
  congr 1

theorem norm_rimPlane (p : Circle × Icc (0 : ℝ) 1) : ‖rimPlane p‖ = 1 + 4 * (p.2 : ℝ) := by
  rw [rimPlane, norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by linarith [p.2.2.1])]

theorem one_le_norm_rimPlane (p : Circle × Icc (0 : ℝ) 1) : 1 ≤ ‖rimPlane p‖ := by
  rw [norm_rimPlane]
  linarith [p.2.2.1]

theorem rimCoord_rimPlane (p : Circle × Icc (0 : ℝ) 1) : rimCoord (rimPlane p) = (p.1, ↑p.2) := by
  refine Prod.ext ?_ ?_
  · show PlanarDomain.dir _ = _
    rw [rimPlane, map_smul, LinearIsometryEquiv.symm_apply_apply]
    exact PlanarDomain.dir_mul_coe (by linarith [p.2.2.1]) p.1
  · show (‖rimPlane p‖ - 1) / 4 = _
    rw [norm_rimPlane]
    ring

theorem exists_rimPlane_eq {z : EuclideanSpace ℝ (Fin 2)} (h1 : 1 ≤ ‖z‖) (h5 : ‖z‖ ≤ 5) :
    ∃ p, rimPlane p = z ∧ (p.2 : ℝ) = (‖z‖ - 1) / 4 := by
  set c := Complex.orthonormalBasisOneI.repr.symm z with hc
  have hn : ‖c‖ = ‖z‖ := LinearIsometryEquiv.norm_map _ _
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; linarith)
  refine ⟨(PlanarDomain.dir c, ⟨(‖z‖ - 1) / 4, by linarith, by linarith⟩), ?_, rfl⟩
  show (1 + 4 * ((‖z‖ - 1) / 4)) • Complex.orthonormalBasisOneI.repr _ = z
  have hd : ((‖z‖ : ℝ) : ℂ) * (PlanarDomain.dir c : ℂ) = c := by
    rw [← hn]
    exact PlanarDomain.norm_mul_dir hc0
  rw [show 1 + 4 * ((‖z‖ - 1) / 4) = ‖z‖ by ring, ← map_smul, Complex.real_smul, hd, hc,
    LinearIsometryEquiv.apply_symm_apply]

theorem contMDiff_rimPlane : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ rimPlane :=
  (contMDiff_const.add (contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_snd))).smul
    ((Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff).comp
      (PlanarDomain.contMDiff_coe_circle.comp contMDiff_fst))

theorem injective_mfderiv_rimPlane (p : Circle × Icc (0 : ℝ) 1) :
    Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) rimPlane p) := by
  have hne : Complex.orthonormalBasisOneI.repr.symm (rimPlane p) ≠ 0 :=
    norm_ne_zero_iff.1 (by
      rw [LinearIsometryEquiv.norm_map]
      linarith [one_le_norm_rimPlane p])
  have hR : MDifferentiableAt (𝓡 2) ((𝓡 1).prod 𝓘(ℝ)) rimCoord (rimPlane p) := by
    refine MDifferentiableAt.prodMk ?_ ?_
    · let L := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
      exact ((PlanarDomain.contMDiffAt_dir hne).mdifferentiableAt (by simp)).comp (rimPlane p)
        L.differentiableAt.mdifferentiableAt
    · have h0 : rimPlane p ≠ 0 := fun h => by
        have h1 := one_le_norm_rimPlane p
        rw [h, norm_zero] at h1
        linarith
      have hn : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖) (rimPlane p) :=
        differentiableAt_id.norm ℝ h0
      have hd : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) => (‖v‖ - 1) / 4)
          (rimPlane p) := by fun_prop
      exact hd.mdifferentiableAt
  have hid : rimCoord ∘ rimPlane = Prod.map id ((↑) : Icc (0 : ℝ) 1 → ℝ) :=
    funext rimCoord_rimPlane
  have hc := mfderiv_comp p hR ((contMDiff_rimPlane p).mdifferentiableAt (by simp))
  rw [hid, mfderiv_prodMap mdifferentiableAt_id
    ((contMDiff_subtypeVal_Icc (n := 1) p.2).mdifferentiableAt one_ne_zero), mfderiv_id] at hc
  intro v w hvw
  have h := (DFunLike.congr_fun hc v).trans
    ((congrArg (mfderiv (𝓡 2) ((𝓡 1).prod 𝓘(ℝ)) rimCoord (rimPlane p)) hvw).trans
      (DFunLike.congr_fun hc w).symm)
  exact Prod.ext (congrArg Prod.fst h :)
    (injective_mfderiv_subtypeVal_Icc p.2 (congrArg Prod.snd h :))

/-- The angle profile of a swirl along the heights of the annulus, continued by `1` below
the bottom. -/
def swirlProfile (h : ℝ) : ℝ :=
  1 + Real.smoothTransition (20 * h - 5) *
    (Real.smoothTransition (2 - 3 * ((1 + 4 * h) / 4) ^ 2) - 1)

theorem swirlProfile_of_le {h : ℝ} (hh : h ≤ 1 / 4) : swirlProfile h = 1 := by
  rw [swirlProfile, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem swirlProfile_of_ge {h : ℝ} (hh : 3 / 4 ≤ h) : swirlProfile h = 0 := by
  rw [swirlProfile, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := 2 - 3 * ((1 + 4 * h) / 4) ^ 2) (by nlinarith)]
  ring

theorem swirlProfile_eq {h : ℝ} (hh : 0 ≤ h) :
    swirlProfile h = Real.smoothTransition (2 - 3 * ((1 + 4 * h) / 4) ^ 2) := by
  rw [swirlProfile]
  rcases le_total h (3 / 10) with h1 | h1
  · rw [Real.smoothTransition.one_of_one_le (x := 2 - 3 * ((1 + 4 * h) / 4) ^ 2) (by nlinarith)]
    ring
  · rw [Real.smoothTransition.one_of_one_le (x := 20 * h - 5) (by linarith)]
    ring

theorem contDiff_swirlProfile : ContDiff ℝ ∞ swirlProfile :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).sub contDiff_const))

/-- The angles joining the swirl to the twist of the annulus squeezed to the height `β`. -/
def rimAngle (β τ : ℝ) : C(ℝ, ℝ) where
  toFun h := 2 * Real.pi *
    ((1 - τ) * swirlProfile h + τ * (1 - Surface.AnnulusTwist.profile (h / β)))
  continuous_toFun := by
    have h1 := Surface.AnnulusTwist.contDiff_profile.continuous
    have h2 : Continuous swirlProfile := contDiff_swirlProfile.continuous
    fun_prop

namespace DiscFilling

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'} (Φ : DiscFilling o o')
  [Nonempty S]

/-- The annulus of the surface between the radii `1` and `5` of the plane of the filling. -/
def rimAnnulus (p : Circle × Icc (0 : ℝ) 1) : S := invFun Φ.map (Φ.disc (rimPlane p))

omit [Nonempty S] in
theorem disc_mem_range_map {z : EuclideanSpace ℝ (Fin 2)} (hz : 1 ≤ ‖z‖) :
    Φ.disc z ∈ range Φ.map := by
  rw [Φ.range_map]
  rintro ⟨w, hw, he⟩
  rw [Φ.injective_disc he] at hw
  exact (mem_ball_zero_iff.1 hw).not_ge hz

theorem map_rimAnnulus (p : Circle × Icc (0 : ℝ) 1) :
    Φ.map (Φ.rimAnnulus p) = Φ.disc (rimPlane p) :=
  invFun_eq (Φ.disc_mem_range_map (one_le_norm_rimPlane p))

theorem injective_rimAnnulus : Injective Φ.rimAnnulus := fun p q h => by
  have h1 := congrArg rimCoord (Φ.injective_disc
    ((Φ.map_rimAnnulus p).symm.trans ((congrArg Φ.map h).trans (Φ.map_rimAnnulus q))))
  rw [rimCoord_rimPlane, rimCoord_rimPlane] at h1
  exact Prod.ext (congrArg Prod.fst h1 :) (Subtype.ext (congrArg Prod.snd h1))

variable [CompactSpace S] [T2Space S] [T2Space S']

omit [T2Space S] in
theorem contMDiff_rimAnnulus :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ Φ.rimAnnulus :=
  (contMDiffOn_invFun Φ.contMDiff_map Φ.injective_map Φ.bijective_mfderiv_map).comp_contMDiff
    (Φ.contMDiff_disc.comp contMDiff_rimPlane)
    fun p => Φ.disc_mem_range_map (one_le_norm_rimPlane p)

omit [T2Space S] in
theorem bijective_mfderiv_rimAnnulus (p : Circle × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) Φ.rimAnnulus p) := by
  have hc := mfderiv_comp (I'' := 𝓡∂ 2) p
    ((Φ.contMDiff_map _).mdifferentiableAt (by simp))
    ((Φ.contMDiff_rimAnnulus p).mdifferentiableAt (by simp))
  rw [show Φ.map ∘ Φ.rimAnnulus = Φ.disc ∘ rimPlane from funext Φ.map_rimAnnulus,
    mfderiv_comp p ((Φ.contMDiff_disc _).mdifferentiableAt (by simp))
      ((contMDiff_rimPlane p).mdifferentiableAt (by simp))] at hc
  have hi : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) Φ.rimAnnulus p) := fun v w h => by
    refine injective_mfderiv_rimPlane p ((Φ.bijective_mfderiv_disc _).1 ?_)
    exact (DFunLike.congr_fun hc v).trans
      ((congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ.map (Φ.rimAnnulus p)) h).trans
        (DFunLike.congr_fun hc w).symm)
  let f : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) Φ.rimAnnulus p).toLinearMap
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) (by simp)).1 hi⟩

omit [CompactSpace S] [T2Space S] [T2Space S'] in
theorem image_bottom_subset :
    Φ.rimAnnulus '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S := by
  rintro _ ⟨p, hp, rfl⟩
  have hm : Φ.disc (rimPlane p) ∈ Φ.map '' (𝓡∂ 2).boundary S := by
    rw [Φ.image_boundary]
    refine Or.inr (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 ?_))
    rw [norm_rimPlane, show (p.2 : ℝ) = 0 from hp, mul_zero, add_zero]
  obtain ⟨b, hb, hbe⟩ := hm
  rwa [← Φ.injective_map (hbe.trans (Φ.map_rimAnnulus p).symm)]

omit [CompactSpace S] [T2Space S] [T2Space S'] in
/-- A point of the surface lying over the disc of radius `5` is on the annulus. -/
theorem mem_range_rimAnnulus {x : S} {z : EuclideanSpace ℝ (Fin 2)} (hz : Φ.disc z = Φ.map x)
    (h5 : ‖z‖ ≤ 5) : ∃ p, Φ.rimAnnulus p = x ∧ (p.2 : ℝ) = (‖z‖ - 1) / 4 := by
  have h1 : 1 ≤ ‖z‖ := not_lt.1 fun h => by
    have hm : Φ.map x ∈ range Φ.map := mem_range_self x
    rw [Φ.range_map] at hm
    exact hm ⟨z, mem_ball_zero_iff.2 h, hz⟩
  obtain ⟨p, hp, hp2⟩ := exists_rimPlane_eq h1 h5
  exact ⟨p, Φ.injective_map ((Φ.map_rimAnnulus p).trans (hp ▸ hz)), hp2⟩

omit [CompactSpace S] [T2Space S] [T2Space S'] in
/-- A restriction of the swirl by one turn rotates the annulus by the swirl profile. -/
theorem swirl_rimAnnulus {t : S ≃ₜ S} (ht : ∀ x, Φ.map (t x) = swirl Φ.disc 1 (Φ.map x))
    (p : Circle × Icc (0 : ℝ) 1) : t (Φ.rimAnnulus p) =
      Φ.rimAnnulus (p.1 * Circle.exp (2 * Real.pi * swirlProfile p.2), p.2) := by
  refine Φ.injective_map ?_
  rw [ht, Φ.map_rimAnnulus, Φ.map_rimAnnulus, swirl_apply Φ.injective_disc]
  refine congrArg Φ.disc ?_
  obtain ⟨w, h⟩ := p
  obtain ⟨θ, rfl⟩ : ∃ u : ℝ, Circle.exp (2 * Real.pi * u) = w :=
    ⟨(w : ℂ).arg / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  rw [rimPlane_eq_circlePlane, rimPlane_eq_circlePlane,
    planeSwirl_smul_circlePlane 1 θ (by linarith [h.2.1]), ← Circle.exp_add, one_mul, mul_add,
    swirlProfile_eq h.2.1]

/-- **The swirl is isotopic to the squeezed twists of the annulus.** -/
theorem exists_squeezedTwist {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {t : nearFixing o}
    (ht : ∀ x, Φ.map ((t : S ≃ₜ S) x) = swirl Φ.disc 1 (Φ.map x)) :
    ∃ f : Surface.diffeoGroup o (∅ : Set S),
      (∀ p, (f : S ≃ₜ S) (Φ.rimAnnulus p) = Φ.rimAnnulus
        (p.1 * Circle.exp (2 * Real.pi * (1 - Surface.AnnulusTwist.profile ((p.2 : ℝ) / β))),
          p.2)) ∧
      (∀ x, x ∉ range Φ.rimAnnulus → (f : S ≃ₜ S) x = x) ∧
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = classHom o t := by
  have hlow : ∀ τ s, s ≤ β / 4 → Circle.exp (rimAngle β τ s) = 1 := fun τ s hs => by
    have h1 : Surface.AnnulusTwist.profile (s / β) = 0 :=
      Surface.AnnulusTwist.profile_of_le (by rw [div_le_iff₀ hβ]; linarith)
    show Circle.exp (2 * Real.pi * _) = 1
    rw [h1, swirlProfile_of_le (by linarith), show (1 - τ) * 1 + τ * (1 - 0) = 1 by ring, mul_one,
      Circle.exp_two_pi]
  obtain ⟨F, hF, hFs, hFa, hFo⟩ := Surface.AnnulusExtension.exists_rotation_family o
    Φ.injective_rimAnnulus Φ.contMDiff_rimAnnulus Φ.bijective_mfderiv_rimAnnulus
    (disjoint_empty _) (a := β / 4) (b := 3 / 4) (by linarith) (by norm_num) (Θ := rimAngle β)
    (by
      have h2 := contDiff_swirlProfile
      exact contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul (h2.comp contDiff_snd)).add
        (contDiff_fst.mul (contDiff_const.sub (Surface.AnnulusTwist.contDiff_profile.comp
          (contDiff_snd.div_const β))))))
    hlow
    (fun τ s hs => by
      show Circle.exp (2 * Real.pi * _) = 1
      rw [swirlProfile_of_ge hs, Surface.AnnulusTwist.profile_of_ge (by
        rw [le_div_iff₀ hβ]; nlinarith)]
      simp)
  have h0 : F 0 = (t : S ≃ₜ S) := Homeomorph.ext fun x => by
    by_cases hx : x ∈ range Φ.rimAnnulus
    · obtain ⟨p, rfl⟩ := hx
      rw [hFa, Φ.swirl_rimAnnulus ht, Surface.AnnulusSpin.rotation_apply]
      simp [rimAngle]
    · rw [hFo 0 x hx]
      refine (Φ.injective_map ?_).symm
      rw [ht]
      refine swirl_of_notMem Φ.injective_disc _ ?_
      rintro ⟨z, hz, hzx⟩
      obtain ⟨p, hp, -⟩ := Φ.mem_range_rimAnnulus hzx ((mem_ball_zero_iff.1 hz).le.trans
        (by norm_num))
      exact hx ⟨p, hp⟩
  refine ⟨⟨F 1, hF 1⟩, fun p => ?_, hFo 1, ?_⟩
  · show F 1 _ = _
    rw [hFa, Surface.AnnulusSpin.rotation_apply]
    simp [rimAngle]
  · exact (Surface.Mod.mk_eq_mk_iff.2 ⟨F, hF, hFs, h0, rfl⟩).symm

/-- **The class of the swirl commutes with every class.** -/
theorem swirl_mem_center {t : nearFixing o}
    (ht : ∀ x, Φ.map ((t : S ≃ₜ S) x) = swirl Φ.disc 1 (Φ.map x)) :
    classHom o t ∈ Subgroup.center (Surface.Mod o (∅ : Set S)) := by
  refine Subgroup.mem_center_iff.2 fun φ => ?_
  obtain ⟨k, rfl⟩ := classHom_surjective o φ
  obtain ⟨R, hR, hR2, hRk⟩ := Φ.exists_radius_extend_eq k
  set β : ℝ := (R - 1) / 4 with hβ
  obtain ⟨f, hfa, hfo, hfc⟩ := Φ.exists_squeezedTwist (β := β) (by linarith) (by linarith) ht
  have hzone : ∀ p, (p.2 : ℝ) < β → (k : S ≃ₜ S) (Φ.rimAnnulus p) = Φ.rimAnnulus p :=
    fun p hp => Φ.injective_map (by
      rw [← Φ.extend_map, Φ.map_rimAnnulus]
      refine hRk _ (mem_ball_zero_iff.2 ?_)
      rw [norm_rimPlane]
      linarith)
  have hout : ∀ x, (∀ p, Φ.rimAnnulus p = x → β ≤ (p.2 : ℝ)) → (f : S ≃ₜ S) x = x := fun x hx => by
    by_cases h : x ∈ range Φ.rimAnnulus
    · obtain ⟨p, rfl⟩ := h
      rw [hfa, Surface.AnnulusTwist.profile_of_ge (by
        rw [le_div_iff₀ (by linarith)]
        nlinarith [hx p rfl]), sub_self, mul_zero, Circle.exp_zero, mul_one]
    · exact hfo x h
  rw [← hfc]
  show (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩ : Surface.Mod o (∅ : Set S)) * QuotientGroup.mk f =
    QuotientGroup.mk f * QuotientGroup.mk ⟨k, nearFixing_le k.2⟩
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
  show (k : S ≃ₜ S) ((f : S ≃ₜ S) x) = (f : S ≃ₜ S) ((k : S ≃ₜ S) x)
  by_cases hx : ∃ p, Φ.rimAnnulus p = x ∧ (p.2 : ℝ) < β
  · obtain ⟨p, rfl, hp⟩ := hx
    rw [hzone p hp, hfa]
    exact hzone _ hp
  · have hk : ∀ q, Φ.rimAnnulus q = (k : S ≃ₜ S) x → β ≤ (q.2 : ℝ) := fun q hq => not_lt.1 fun h =>
      hx ⟨q, (k : S ≃ₜ S).injective ((hzone q h).trans hq), h⟩
    rw [hout x fun p hp => not_lt.1 fun h => hx ⟨p, hp, h⟩, hout _ hk]

/-- **The class of the swirl is a left boundary twist or the inverse of one.** -/
theorem isLeftBoundaryTwist_swirl {t : nearFixing o}
    (ht : ∀ x, Φ.map ((t : S ≃ₜ S) x) = swirl Φ.disc 1 (Φ.map x)) :
    IsLeftBoundaryTwist o (classHom o t) ∨ IsLeftBoundaryTwist o (classHom o t)⁻¹ := by
  obtain ⟨f, hfa, hfo, hfc⟩ := Φ.exists_squeezedTwist one_pos le_rfl ht
  have hfa' : ∀ p, (f : S ≃ₜ S) (Φ.rimAnnulus p) =
      Φ.rimAnnulus (Surface.AnnulusTwist.twist (-1) p) := fun p => by
    rw [hfa, Surface.AnnulusTwist.twist_apply, div_one, mul_sub, mul_one, Circle.exp_sub,
      Circle.exp_two_pi, one_div]
    congr 3
    rw [← Circle.exp_neg]
    congr 1
    ring
  set a := Φ.rimAnnulus
  have has := Φ.contMDiff_rimAnnulus
  have had := Φ.bijective_mfderiv_rimAnnulus
  have hae : IsEmbedding a :=
    (has.continuous.isClosedEmbedding Φ.injective_rimAnnulus).isEmbedding
  set oA := Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)
  rcases oA.preservesAt_or_neg o (had (1, ⊥)) with h | h
  · exact Or.inl ⟨a, f, hae, has, fun p => h.of_isPreconnected (U := univ) isPreconnected_univ
      (fun y _ => (has y).of_le (by simp)) (fun y _ => had y) (mem_univ _) (mem_univ p),
      Φ.image_bottom_subset, hfa', hfo, hfc⟩
  · have hn : oA.Preserves (-o) a := fun p => h.of_isPreconnected (U := univ) isPreconnected_univ
      (fun y _ => (has y).of_le (by simp)) (fun y _ => had y) (mem_univ _) (mem_univ p)
    let M : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := Prod.map (·⁻¹) id
    have hMs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ M :=
      (contMDiff_inv (𝓡 1) ∞).prodMap contMDiff_id
    have hM : oA.Preserves (-oA) M := by
      rw [← Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
        (Manifold.Orientation.Preserves.id _)
        ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero) mdifferentiable_id
    refine Or.inr (isLeftBoundaryTwist_iff_right.2 ⟨a ∘ M, f,
      hae.comp ((Homeomorph.inv Circle).isEmbedding.prodMap .id), has.comp hMs,
      fun p => (Manifold.Orientation.preservesAt_neg_left_iff.2 (hn (M p))).comp (hM p)
        (has.mdifferentiableAt (by simp)) (hMs.mdifferentiableAt (by simp)),
      ?_, fun p => ?_, fun x hx => hfo x fun ⟨p, hp⟩ => hx ⟨M p, ?_⟩, by rw [inv_inv, hfc]⟩)
    · rintro _ ⟨p, hp, rfl⟩
      exact Φ.image_bottom_subset ⟨M p, hp, rfl⟩
    · show (f : S ≃ₜ S) (a (M p)) = a (M (Surface.AnnulusTwist.twist 1 p))
      rw [hfa']
      refine congrArg a (Prod.ext ?_ rfl)
      simp [M, Surface.AnnulusTwist.twist_apply, mul_comm, Circle.exp_neg]
    · show a (M (M p)) = x
      rwa [show M (M p) = p from Prod.ext (inv_inv _) rfl]

/-- **The kernel of filling relative to the centre.**  A left boundary twist is central, becomes
trivial relative to the centre, and generates the classes that do. -/
theorem exists_leftTwist_kernel :
    ∃ t : Surface.Mod o (∅ : Set S), IsLeftBoundaryTwist o t ∧
      t ∈ Subgroup.center (Surface.Mod o (∅ : Set S)) ∧
      (∃ k : nearFixing o, classHom o k = t ∧
        Surface.SmoothIsotopicThrough (𝓡∂ 2) (Surface.diffeoGroup o' ({Φ.centre} : Set S'))
          (Φ.extend k : S' ≃ₜ S') 1) ∧
      ∀ k : nearFixing o, Surface.SmoothIsotopicThrough (𝓡∂ 2)
        (Surface.diffeoGroup o' ({Φ.centre} : Set S')) (Φ.extend k : S' ≃ₜ S') 1 →
          classHom o k ∈ Subgroup.zpowers t := by
  choose T hT using fun n : ℤ => Φ.exists_extend_eq_swirl n
  let hom : Multiplicative ℤ →* Surface.Mod o (∅ : Set S) :=
    MonoidHom.mk' (fun n => classHom o (T n.toAdd)) fun a b => by
      rw [← map_mul]
      refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => Φ.injective_map ?_))
      show Φ.map ((T (a * b).toAdd : S ≃ₜ S) x) =
        Φ.map ((T a.toAdd : S ≃ₜ S) ((T b.toAdd : S ≃ₜ S) x))
      rw [hT, hT, hT, toAdd_mul, Int.cast_add, swirl_add Φ.injective_disc]
  have hpow : ∀ n : ℤ, classHom o (T n) = classHom o (T 1) ^ n := fun n => by
    show hom (Multiplicative.ofAdd n) = hom (Multiplicative.ofAdd 1) ^ n
    rw [← map_zpow, ← ofAdd_zsmul]
    simp
  have hiso : ∀ n : ℤ, Surface.SmoothIsotopicThrough (𝓡∂ 2)
      (Surface.diffeoGroup o' ({Φ.centre} : Set S')) (Φ.extend (T n) : S' ≃ₜ S') 1 := fun n => by
    obtain ⟨P, hPs, hP0, hP⟩ := Φ.exists_isotopy_swirl (α := fun s => (n : ℝ) * s)
      (contDiff_const.mul contDiff_id) (mul_zero _)
    have h1 : P 1 = Φ.extend (T n) := Subtype.ext (Homeomorph.ext fun y => by
      rw [hP, mul_one]
      by_cases hy : y ∈ range Φ.map
      · obtain ⟨x, rfl⟩ := hy
        rw [Φ.extend_map, hT]
      · rw [Φ.extend_of_notMem _ hy]
        rw [Φ.range_map, notMem_compl_iff] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        rw [swirl_apply Φ.injective_disc,
          planeSwirl_intCast_of_le_two n ((mem_ball_zero_iff.1 hz).le.trans one_le_two)])
    refine Surface.SmoothIsotopicThrough.symm ⟨fun s => (P s : S' ≃ₜ S'), fun s => ⟨(P s).2.1, ?_⟩,
      hPs, by simp only [hP0]; rfl, congrArg Subtype.val h1⟩
    show (P s : S' ≃ₜ S') '' {Φ.centre} = {Φ.centre}
    rw [image_singleton, show Φ.centre = Φ.disc 0 from rfl, hP, swirl_apply Φ.injective_disc,
      planeSwirl_apply_zero]
  have hker : ∀ k : nearFixing o, Surface.SmoothIsotopicThrough (𝓡∂ 2)
      (Surface.diffeoGroup o' ({Φ.centre} : Set S')) (Φ.extend k : S' ≃ₜ S') 1 →
        classHom o k ∈ Subgroup.zpowers (classHom o (T 1)) := fun k hk => by
    obtain ⟨n, s, hs, hks⟩ := Φ.exists_classHom_eq_swirl hk
    obtain rfl : s = T n := Subtype.ext (Homeomorph.ext fun x => Φ.injective_map
      ((hs x).trans (hT n x).symm))
    exact ⟨n, by rw [hks, hpow n]⟩
  have hc := Φ.swirl_mem_center (t := T 1) (by simpa using hT 1)
  rcases Φ.isLeftBoundaryTwist_swirl (t := T 1) (by simpa using hT 1) with h | h
  · exact ⟨_, h, hc, ⟨T 1, rfl, hiso 1⟩, hker⟩
  · exact ⟨_, h, inv_mem hc, ⟨T (-1), by rw [hpow (-1), zpow_neg_one], hiso (-1)⟩,
      fun k hk => by rw [Subgroup.zpowers_inv]; exact hker k hk⟩

end DiscFilling

end StableMappingClass
