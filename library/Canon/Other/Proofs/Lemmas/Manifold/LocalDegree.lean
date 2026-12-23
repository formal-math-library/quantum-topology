import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Canon.Other.Proofs.Manifold.TopologicalOrientation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Classes of small spheres

The homotopy class of `u ↦ f (p + r u) - f p` in the punctured space does not depend on the small
radius, is locally constant for an injective continuous map, is multiplicative under composition,
and is that of the derivative for a differentiable map.
-/

noncomputable section

namespace Canon

open Filter Topology Metric Set

variable {n : ℕ}

/-- Composition of classes of maps from the sphere to the punctured space, `F` first. -/
def sphereClassComp
    (G F : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})) :
    C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :=
  G.comp ((unitSphereRetraction (EuclideanSpace ℝ (Fin n))).comp F)

/-- The map of the unit sphere to the punctured space given by an invertible linear map. -/
def linearSphereClass (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) where
  toFun u := ⟨L (u : EuclideanSpace ℝ (Fin n)), fun h ↦
    ne_of_mem_sphere u.2 one_ne_zero (L.injective (h.trans L.map_zero.symm))⟩
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _

/-- Two maps of the sphere to the punctured space are homotopic when some family of maps that
never vanishes joins them. -/
theorem homotopic_of_family
    {F G : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})}
    (H : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))
    (hc : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ H x.1 x.2)
    (hne : ∀ t : unitInterval, ∀ u, H t u ≠ 0) (h0 : ∀ u, H 0 u = F u) (h1 : ∀ u, H 1 u = G u) :
    F.Homotopic G :=
  ⟨{ toFun := fun x ↦ ⟨H x.1 x.2, hne _ _⟩
     continuous_toFun := hc.subtype_mk _
     map_zero_left := fun u ↦ Subtype.ext (h0 u)
     map_one_left := fun u ↦ Subtype.ext (h1 u) }⟩

theorem sphereClassComp_homotopic
    {F F' G G' : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})}
    (hG : G.Homotopic G') (hF : F.Homotopic F') :
    (sphereClassComp G F).Homotopic (sphereClassComp G' F') :=
  hG.comp ((ContinuousMap.Homotopic.refl _).comp hF)

theorem sphereClassComp_sphereToPunctured
    (G : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})) :
    sphereClassComp G (sphereToPunctured n) = G := by
  ext1 u
  change G _ = G u
  congr 1
  refine Subtype.ext ?_
  simp [sphereToPunctured, coe_unitSphereRetraction]

/-- `F` is the class of small spheres of `f` at `p`. -/
def HasLocalClass (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n))
    (F : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})) :
    Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∃ G : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}),
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (G u : EuclideanSpace ℝ (Fin n)) = f (p + r • (u : EuclideanSpace ℝ (Fin n))) - f p) ∧
      G.Homotopic F

theorem isOrientationPreservingAt_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)} :
    IsOrientationPreservingAt f p ↔ HasLocalClass f p (sphereToPunctured n) :=
  Iff.rfl

variable {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {p q : EuclideanSpace ℝ (Fin n)}
  {F G : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})}

theorem HasLocalClass.of_homotopic (h : HasLocalClass f p F) (hFG : F.Homotopic G) :
    HasLocalClass f p G :=
  h.mono fun _ ⟨H, hH, hH'⟩ ↦ ⟨H, hH, hH'.trans hFG⟩

theorem HasLocalClass.homotopic (hF : HasLocalClass f p F) (hG : HasLocalClass f p G) :
    F.Homotopic G := by
  obtain ⟨r, ⟨H, hH, hH'⟩, ⟨K, hK, hK'⟩⟩ := (hF.and hG).exists
  have : H = K := ContinuousMap.ext fun u ↦ Subtype.ext ((hH u).trans (hK u).symm)
  exact hH'.symm.trans (this ▸ hK')

theorem add_smul_mem_closedBall (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r R : ℝ}
    (hr : 0 ≤ r) (hR : r ≤ R) :
    p + r • (u : EuclideanSpace ℝ (Fin n)) ∈ closedBall p R := by
  simpa [dist_eq_norm, norm_smul, abs_of_nonneg hr] using hR

theorem HasLocalClass.congr (h : HasLocalClass f p F) (hfg : f =ᶠ[𝓝 p] g) :
    HasLocalClass g p F := by
  obtain ⟨R, hR, hfg⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hfg
  filter_upwards [h, Ioc_mem_nhdsGT hR] with r ⟨G, hG, hG'⟩ hr
  refine ⟨G, fun u ↦ ?_, hG'⟩
  rw [hG u, hfg (add_smul_mem_closedBall u hr.1.le hr.2), hfg (mem_closedBall_self hR.le)]

theorem add_smul_ne (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : 0 < r)
    (a : EuclideanSpace ℝ (Fin n)) : a + r • (u : EuclideanSpace ℝ (Fin n)) ≠ a := by
  rw [Ne, add_eq_left, smul_eq_zero, not_or]
  exact ⟨hr.ne', ne_of_mem_sphere u.2 one_ne_zero⟩

/-- The map of the unit sphere given by an injective continuous map on a sphere of radius `r`. -/
theorem exists_sphereMap {R r : ℝ} (hc : ContinuousOn f (closedBall p R))
    (hi : InjOn f (closedBall p R)) (hr : r ∈ Ioc 0 R) :
    ∃ G : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}),
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (G u : EuclideanSpace ℝ (Fin n)) = f (p + r • (u : EuclideanSpace ℝ (Fin n))) - f p := by
  have hmem (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    add_smul_mem_closedBall (p := p) u hr.1.le hr.2
  refine ⟨⟨fun u ↦ ⟨f (p + r • (u : EuclideanSpace ℝ (Fin n))) - f p, fun h ↦ ?_⟩, ?_⟩,
    fun u ↦ rfl⟩
  · have := hi (hmem u) (mem_closedBall_self (hr.1.le.trans hr.2)) (sub_eq_zero.1 h)
    exact add_smul_ne u hr.1 p this
  · exact ((hc.comp_continuous (by fun_prop) hmem).sub continuous_const).subtype_mk _

/-- The class of an injective continuous map is that of any sphere in its domain. -/
theorem hasLocalClass_of_injOn {R : ℝ} (hR : 0 < R) (hc : ContinuousOn f (closedBall p R))
    (hi : InjOn f (closedBall p R))
    (hF : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (F u : EuclideanSpace ℝ (Fin n)) = f (p + R • (u : EuclideanSpace ℝ (Fin n))) - f p) :
    HasLocalClass f p F := by
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  obtain ⟨G, hG⟩ := exists_sphereMap hc hi hr
  have hrad (t : unitInterval) : (1 - (t : ℝ)) * r + t * R ∈ Ioc 0 R := by
    refine convex_Ioc 0 R hr ⟨hR, le_rfl⟩ ?_ t.2.1 (sub_add_cancel 1 _)
    linarith [t.2.2]
  refine ⟨G, hG, homotopic_of_family
    (fun t u ↦ f (p + ((1 - t) * r + t * R) • (u : EuclideanSpace ℝ (Fin n))) - f p) ?_
    (fun t u h ↦ ?_) (fun u ↦ by simp [hG]) (fun u ↦ by simp [hF])⟩
  · have hφ : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        p + ((1 - (x.1 : ℝ)) * r + x.1 * R) • (x.2 : EuclideanSpace ℝ (Fin n)) := by
      fun_prop
    exact (hc.comp_continuous hφ fun x ↦
      add_smul_mem_closedBall x.2 (hrad x.1).1.le (hrad x.1).2).sub continuous_const
  · have := hi (add_smul_mem_closedBall u (hrad t).1.le (hrad t).2) (mem_closedBall_self hR.le)
      (sub_eq_zero.1 h)
    exact add_smul_ne u (hrad t).1 p this

/-- An injective continuous map has a class at every interior point of its domain. -/
theorem exists_hasLocalClass {U : Set (EuclideanSpace ℝ (Fin n))} (hc : ContinuousOn f U)
    (hi : InjOn f U) (hp : U ∈ 𝓝 p) : ∃ F, HasLocalClass f p F := by
  obtain ⟨R, hR, hU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hp
  obtain ⟨F, hF⟩ := exists_sphereMap (hc.mono hU) (hi.mono hU) ⟨hR, le_rfl⟩
  exact ⟨F, hasLocalClass_of_injOn hR (hc.mono hU) (hi.mono hU) hF⟩

theorem hasLocalClass_iff_of_mem_closedBall {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn f (closedBall p (2 * R))) (hi : InjOn f (closedBall p (2 * R)))
    (hq : q ∈ closedBall p R) : HasLocalClass f q F ↔ HasLocalClass f p F := by
  have hsub (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ closedBall p R) :
      closedBall z R ⊆ closedBall p (2 * R) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hz])
  have hp : p ∈ closedBall p R := mem_closedBall_self hR.le
  obtain ⟨P, hP⟩ := exists_sphereMap (hc.mono (hsub p hp)) (hi.mono (hsub p hp)) ⟨hR, le_rfl⟩
  obtain ⟨Q, hQ⟩ := exists_sphereMap (hc.mono (hsub q hq)) (hi.mono (hsub q hq)) ⟨hR, le_rfl⟩
  have hP' := hasLocalClass_of_injOn hR (hc.mono (hsub p hp)) (hi.mono (hsub p hp)) hP
  have hQ' := hasLocalClass_of_injOn hR (hc.mono (hsub q hq)) (hi.mono (hsub q hq)) hQ
  have hseg (t : unitInterval) : p + (t : ℝ) • (q - p) ∈ closedBall p R :=
    (convex_closedBall p R).segment_subset hp hq
      (segment_eq_image' ℝ p q ▸ mem_image_of_mem _ t.2)
  have key : P.Homotopic Q := by
    refine homotopic_of_family (fun t u ↦
      f (p + t • (q - p) + R • (u : EuclideanSpace ℝ (Fin n))) - f (p + t • (q - p))) ?_
      (fun t u h ↦ ?_) (fun u ↦ by simp [hP]) (fun u ↦ by simp [hQ])
    · have hφ : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          p + (x.1 : ℝ) • (q - p) + R • (x.2 : EuclideanSpace ℝ (Fin n)) := by
        fun_prop
      have hψ : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          p + (x.1 : ℝ) • (q - p) := by
        fun_prop
      exact (hc.comp_continuous hφ fun x ↦
        hsub _ (hseg x.1) (add_smul_mem_closedBall x.2 hR.le le_rfl)).sub
        (hc.comp_continuous hψ fun x ↦ hsub _ (hseg x.1) (mem_closedBall_self hR.le))
    · have := hi (hsub _ (hseg t) (add_smul_mem_closedBall u hR.le le_rfl))
        (hsub _ (hseg t) (mem_closedBall_self hR.le)) (sub_eq_zero.1 h)
      exact add_smul_ne u hR _ this
  exact ⟨fun h ↦ hP'.of_homotopic (key.trans (hQ'.homotopic h)),
    fun h ↦ hQ'.of_homotopic (key.symm.trans (hP'.homotopic h))⟩

/-- On a connected open set the class of an injective continuous map is constant. -/
theorem hasLocalClass_iff_of_isPreconnected {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hU' : IsPreconnected U) (hc : ContinuousOn f U) (hi : InjOn f U) (hp : p ∈ U) (hq : q ∈ U) :
    HasLocalClass f p F ↔ HasLocalClass f q F := by
  refine hU'.induction₂ (fun a b ↦ HasLocalClass f a F ↔ HasLocalClass f b F) (fun a ha ↦ ?_)
    (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm) hp hq
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ha)
  have hsub : closedBall a (2 * (R / 2)) ⊆ U := by convert hsub using 2; ring
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a (half_pos hR))] with b hb
  exact (hasLocalClass_iff_of_mem_closedBall (half_pos hR) (hc.mono hsub) (hi.mono hsub) hb).symm

/-- The class of a composite is the composite of the classes. -/
theorem HasLocalClass.comp (hG : HasLocalClass g (f p) G) (hF : HasLocalClass f p F)
    (hf : ContinuousAt f p) (hg : ∀ᶠ y in 𝓝 (f p), ContinuousAt g y)
    (hgne : ∀ᶠ y in 𝓝[≠] (f p), g y ≠ g (f p)) :
    HasLocalClass (g ∘ f) p (sphereClassComp G F) := by
  obtain ⟨R, hR, hgR⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hg.and (eventually_nhdsWithin_iff.1 hgne))
  obtain ⟨s, ⟨K, hK, hK'⟩, hs⟩ := (hG.and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨D, hD, hfD⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hf.preimage_mem_nhds (closedBall_mem_nhds _ hR))
  filter_upwards [hF, Ioc_mem_nhdsGT hD] with r ⟨H, hH, hH'⟩ hr
  -- `H` lands in the ball of radius `R`, where `g` is continuous and takes `g (f p)` only at `f p`
  have hHR (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖(H u).val‖ ≤ R := by
    simpa [hH u, dist_eq_norm] using hfD (add_smul_mem_closedBall u hr.1.le hr.2)
  have hmem (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ ≤ R) : f p + w ∈ closedBall (f p) R := by
    simpa [dist_eq_norm]
  have hne (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ ≤ R) (hw0 : w ≠ 0) :
      g (f p + w) - g (f p) ≠ 0 :=
    sub_ne_zero.2 ((hgR (hmem w hw)).2 (by simpa using hw0))
  have hcont : ContinuousOn (fun w ↦ g (f p + w)) (closedBall 0 R) := fun w hw ↦
    ((hgR (hmem w (by simpa using hw))).1.comp (by fun_prop)).continuousWithinAt
  let w : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun t u ↦ (1 - t + t * (s * ‖(H u).val‖⁻¹)) • (H u).val
  have hw (t : unitInterval) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      ‖w t u‖ ≤ R ∧ w t u ≠ 0 := by
    have hpos : 0 < ‖(H u).val‖ := norm_pos_iff.2 (H u).2
    have hc : 0 < (1 - (t : ℝ)) * ‖(H u).val‖ + t * s ∧
        (1 - (t : ℝ)) * ‖(H u).val‖ + t * s ≤ R :=
      convex_Ioc 0 R ⟨hpos, hHR u⟩ hs (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
    have hnorm : (1 - (t : ℝ) + t * (s * ‖(H u).val‖⁻¹)) * ‖(H u).val‖ =
        (1 - (t : ℝ)) * ‖(H u).val‖ + t * s := by
      field_simp
    have hcpos : 0 < 1 - (t : ℝ) + t * (s * ‖(H u).val‖⁻¹) :=
      pos_of_mul_pos_left (hnorm ▸ hc.1) hpos.le
    refine ⟨?_, smul_ne_zero hcpos.ne' (H u).2⟩
    simp only [w, norm_smul, Real.norm_of_nonneg hcpos.le, hnorm, hc.2]
  have hwc : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      w x.1 x.2 := by
    have hHc : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (H x.2).val := continuous_subtype_val.comp (H.continuous.comp continuous_snd)
    have ht : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).add (ht.mul
      (continuous_const.mul (hHc.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (H x.2).2)))).smul hHc
  let C : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :=
    ⟨fun u ↦ ⟨g (f p + (H u).val) - g (f p), hne _ (hHR u) (H u).2⟩,
      ((hcont.comp_continuous (continuous_subtype_val.comp H.continuous)
        fun u ↦ by simpa using hHR u).sub continuous_const).subtype_mk _⟩
  refine ⟨C, fun u ↦ by simp [C, hH u], ?_⟩
  refine (homotopic_of_family (fun t u ↦ g (f p + w t u) - g (f p)) ?_
    (fun t u ↦ hne _ (hw t u).1 (hw t u).2) (fun u ↦ by simp [w, C]) (fun u ↦ ?_)).trans
    (sphereClassComp_homotopic hK' hH')
  · exact (hcont.comp_continuous hwc fun x ↦ by simpa using (hw x.1 x.2).1).sub continuous_const
  · simp [w, sphereClassComp, coe_unitSphereRetraction, hK, smul_smul]

theorem hasLocalClass_linear (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : HasLocalClass L p (linearSphereClass L) :=
  hasLocalClass_of_injOn one_pos L.continuous.continuousOn L.injective.injOn
    fun u ↦ by simp [linearSphereClass, map_add]

theorem hasLocalClass_add_const (a p : EuclideanSpace ℝ (Fin n)) :
    HasLocalClass (· + a) p (sphereToPunctured n) :=
  hasLocalClass_of_injOn one_pos (by fun_prop) (add_left_injective a).injOn
    fun u ↦ by simp [sphereToPunctured]

theorem hasLocalClass_id (p : EuclideanSpace ℝ (Fin n)) :
    HasLocalClass id p (sphereToPunctured n) :=
  hasLocalClass_of_injOn one_pos continuous_id.continuousOn Function.injective_id.injOn
    fun u ↦ by simp [sphereToPunctured]

/-- At a point of differentiability with invertible derivative the class is that of the
derivative. -/
theorem hasLocalClass_of_hasFDerivAt
    {L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : HasFDerivAt f (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) p)
    (hc : ∀ᶠ x in 𝓝 p, ContinuousAt f x) : HasLocalClass f p (linearSphereClass L) := by
  obtain ⟨c, hc0, hcL⟩ : ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖L v‖ := by
    refine ⟨(‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ + 1)⁻¹,
      by positivity, fun v ↦ ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    calc ‖v‖ = ‖L.symm (L v)‖ := by simp
      _ ≤ ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖L v‖ :=
        (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm (L v)
      _ ≤ (‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ + 1) * ‖L v‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  obtain ⟨R, hR, hfR⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((hasFDerivAt_iff_isLittleO_nhds_zero.1 h).def (half_pos hc0)).and
      (((continuous_const_add p).tendsto' 0 p (add_zero p)).eventually hc))
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  have hmem (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    hfR (add_smul_mem_closedBall (p := (0 : EuclideanSpace ℝ (Fin n))) u hr.1.le hr.2)
  have hcont : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (p + r • (u : EuclideanSpace ℝ (Fin n))) - f p := by
    refine (continuous_iff_continuousAt.2 fun u ↦ ?_).sub continuous_const
    exact ContinuousAt.comp' (by simpa using (hmem u).2) (by fun_prop)
  have hne (t : unitInterval) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      (1 - (t : ℝ)) • r⁻¹ • (f (p + r • (u : EuclideanSpace ℝ (Fin n))) - f p) +
        (t : ℝ) • L u ≠ 0 := by
    intro h0
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    have herr := (hmem u).1
    simp only [zero_add, ContinuousLinearEquiv.coe_coe, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr.1, hu, mul_one] at herr
    set e := f (p + r • (u : EuclideanSpace ℝ (Fin n))) - f p - r • L u with he
    have hlin : (L u : EuclideanSpace ℝ (Fin n)) = -((1 - (t : ℝ)) • r⁻¹ • e) := by
      rw [he]
      linear_combination (norm := (simp [smul_sub, smul_smul, hr.1.ne', sub_smul]; abel)) h0
    have : ‖L u‖ ≤ c / 2 := by
      rw [hlin, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2),
        Real.norm_of_nonneg (inv_nonneg.2 hr.1.le)]
      calc (1 - (t : ℝ)) * (r⁻¹ * ‖e‖) ≤ 1 * (r⁻¹ * (c / 2 * r)) :=
            mul_le_mul (by linarith [t.2.1])
              (mul_le_mul_of_nonneg_left herr (inv_nonneg.2 hr.1.le))
              (mul_nonneg (inv_nonneg.2 hr.1.le) (norm_nonneg _)) zero_le_one
        _ = c / 2 := by field_simp [hr.1.ne']
    linarith [hcL u, hu ▸ hcL u]
  let G : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :=
    ⟨fun u ↦ ⟨f (p + r • (u : EuclideanSpace ℝ (Fin n))) - f p,
      fun h0 ↦ by simpa [h0] using hne 0 u⟩, hcont.subtype_mk _⟩
  let G' : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :=
    ⟨fun u ↦ ⟨r⁻¹ • (G u).val, smul_ne_zero (inv_ne_zero hr.1.ne') (G u).2⟩,
      ((continuous_subtype_val.comp G.continuous).const_smul r⁻¹).subtype_mk _⟩
  refine ⟨G, fun u ↦ rfl, ContinuousMap.Homotopic.trans (g := G') ?_ ?_⟩
  · refine homotopic_of_family (fun t u ↦ (1 - t + t * r⁻¹) • (G u).val) ?_ (fun t u ↦ ?_)
      (fun u ↦ by simp) (fun u ↦ by simp [G'])
    · have ht : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ht).add (ht.mul continuous_const)).smul
        (continuous_subtype_val.comp (G.continuous.comp continuous_snd))
    · refine smul_ne_zero (ne_of_gt ?_) (G u).2
      have := mul_nonneg t.2.1 (inv_nonneg.2 hr.1.le)
      rcases t.2.2.eq_or_lt with h1 | h1
      · simp [h1, inv_pos.2 hr.1]
      · linarith
  · refine homotopic_of_family (fun t u ↦ (1 - t) • r⁻¹ • (G u).val + t • L u) ?_ hne
      (fun u ↦ by simp [G']) (fun u ↦ by simp [linearSphereClass])
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (((continuous_subtype_val.comp (G.continuous.comp continuous_snd))).const_smul r⁻¹)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (L.continuous.comp (continuous_subtype_val.comp continuous_snd)))

theorem linearSphereClass_homotopic_iff
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (linearSphereClass L).Homotopic (sphereToPunctured n) ↔
      0 < (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det :=
  homotopic_iff_det_pos (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (linearSphereClass L) (sphereToPunctured n) (fun _ ↦ rfl) fun _ ↦ rfl

/-- A map with invertible derivative preserves orientation exactly when the Jacobian is
positive. -/
theorem isOrientationPreservingAt_iff_det_pos
    {L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : HasFDerivAt f (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) p)
    (hc : ∀ᶠ x in 𝓝 p, ContinuousAt f x) :
    IsOrientationPreservingAt f p ↔
      0 < (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det := by
  have hL := hasLocalClass_of_hasFDerivAt h hc
  rw [isOrientationPreservingAt_iff, ← linearSphereClass_homotopic_iff]
  exact ⟨fun hp ↦ hL.homotopic hp, hL.of_homotopic⟩

theorem isOrientationPreservingAt_linear_iff
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    IsOrientationPreservingAt L p ↔
      0 < (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det :=
  isOrientationPreservingAt_iff_det_pos L.hasFDerivAt
    (Eventually.of_forall fun _ ↦ L.continuous.continuousAt)

theorem IsOrientationPreservingAt.comp
    (hg : IsOrientationPreservingAt g (f p)) (hf : IsOrientationPreservingAt f p)
    (hfc : ContinuousAt f p) (hgc : ∀ᶠ y in 𝓝 (f p), ContinuousAt g y)
    (hgne : ∀ᶠ y in 𝓝[≠] (f p), g y ≠ g (f p)) : IsOrientationPreservingAt (g ∘ f) p := by
  have := HasLocalClass.comp hg hf hfc hgc hgne
  rwa [sphereClassComp_sphereToPunctured] at this

end Canon
