import Canon.Lemmas.Manifold3.SurgeryTubeChange
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.SurgeryOnBelt

/-!
# Surgeries read on a belt

A belt of a 3-manifold `N` is an embedded plane times circle.  The coordinates
`Belt.Coordinates p q M` of the proofs are an exterior of the belt and a solid torus in a manifold
`M`, glued near the core only.  If the exterior of the belt is the complement of a knot `K`, such
coordinates exist exactly when `M` is obtained from the 3-sphere by surgery on `K` with the
coefficient `p / q` in the official sense, `Manifold3.IsOrientedDehnSurgery`.

## Main results

* `Published3.Links.BeltSurgery.isOrientedDehnSurgery_iff_exists_coordinates`
* `Published3.Links.BeltSurgery.exists_belt_isOrientedDehnSurgery_iff`
-/

open Set Function Filter Topology Metric Manifold3
open scoped Manifold ContDiff
open FurtherProofs.RationalSurgery.Knot.CassonGordon (Belt mul_circleExp_eq_exp circleExp_zpow
  discTube discTube_exp discTube_mem_complement)
open Knot.CassonGordon (hyperbolicRadius)

noncomputable section

namespace Published3.Links.BeltSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {β : Belt N}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] {oM : Manifold.Orientation (𝓡 3) M}
  {Φ : ↥β.exterior ≃ₜ ↥K.complement} {p : ℕ} {q : ℤ}

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] in
/-- The gluing of the coordinates in terms of the surgery map of the tube. -/
theorem outer_symm_surgeryMap (D : β.Coordinates p q M)
    (hΦb : ∀ (m : ℝ) (hm : 0 < m), m ≤ 1 → ∀ (a u : Circle)
      (h : β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u) ∈ β.exterior),
      Φ ⟨β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u), h⟩ =
        ⟨discTube T 0 ((m : ℂ) * (u : ℂ), a), discTube_mem_complement T 0
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Circle.coe_ne_zero _)) _⟩)
    {z : ℝ × ℂ} (h0 : z.2 ≠ 0) (h1 : ‖z.2‖ ≤ 1) :
    ∃ h : surgeryMap T (fun _ ↦ D.s) (fun _ ↦ q) (fun _ ↦ D.r) (fun _ ↦ p) (T 0 z) ∈ K.complement,
      D.outer (Φ.symm ⟨_, h⟩) = D.solid (z.2, Circle.exp z.1) := by
  obtain ⟨t, w⟩ := z
  obtain ⟨u, θ, hw : _ = w⟩ := SurgeryData.exists_exp_eq h0
  subst hw
  have hm : Real.exp u ≤ 1 := by simpa [Complex.norm_exp] using h1
  have hmu : (Real.exp u : ℂ) * (Circle.exp θ : ℂ) =
      Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [mul_circleExp_eq_exp (Real.exp_pos u), Real.log_exp]
  have key : surgeryMap T (fun _ ↦ D.s) (fun _ ↦ q) (fun _ ↦ D.r) (fun _ ↦ (p : ℤ))
      (T 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      discTube T 0 ((Real.exp u : ℂ) * ((Circle.exp t ^ D.r * Circle.exp θ ^ (p : ℤ) : Circle) : ℂ),
        Circle.exp t ^ D.s * Circle.exp θ ^ q) := by
    rw [circleExp_zpow, circleExp_zpow, circleExp_zpow, circleExp_zpow, ← Circle.exp_add,
      ← Circle.exp_add, mul_circleExp_eq_exp (Real.exp_pos u), discTube_exp, Real.log_exp,
      add_comm ((D.r : ℝ) * t), add_comm ((D.s : ℝ) * t), ← apply_expCoord_angleChange_eq,
      ← surgeryMap_apply T (fun _ ↦ D.s) (fun _ ↦ q) (fun _ ↦ D.r) (fun _ ↦ (p : ℤ))]
    rfl
  have hmem := discTube_mem_complement T 0 (w := (Real.exp u : ℂ) *
    ((Circle.exp t ^ D.r * Circle.exp θ ^ (p : ℤ) : Circle) : ℂ)) (mul_ne_zero
      (Complex.ofReal_ne_zero.2 (Real.exp_pos u).ne') (Circle.coe_ne_zero _))
        (Circle.exp t ^ D.s * Circle.exp θ ^ q)
  refine ⟨key ▸ hmem, Eq.trans (congrArg D.outer (Φ.symm_apply_eq.2 ?_))
    ((D.glue _ (Real.exp_pos u) hm (Circle.exp t) (Circle.exp θ)).trans ?_)⟩
  · exact (Subtype.ext key).trans (hΦb _ (Real.exp_pos u) hm _ _ _).symm
  · rw [hmu]

/-- **A surgery on the belt is a surgery on the knot.** -/
theorem isOrientedDehnSurgery [T2Space M]
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ)
    (hΦb : ∀ (m : ℝ) (hm : 0 < m), m ≤ 1 → ∀ (a u : Circle)
      (h : β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u) ∈ β.exterior),
      Φ ⟨β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u), h⟩ =
        ⟨discTube T 0 ((m : ℂ) * (u : ℂ), a), discTube_mem_complement T 0
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Circle.coe_ne_zero _)) _⟩)
    (D : β.Coordinates p q M) (hD : (Belt.exteriorOrientation hΦ).Preserves oM D.outer) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ ↦ (p : ℤ)) (fun _ ↦ q) oM := by
  classical
  set σ := surgeryMap T (fun _ ↦ D.s) (fun _ ↦ q) (fun _ ↦ D.r) (fun _ ↦ (p : ℤ)) with hσ
  let k (z : ℝ × ℂ) : M := D.solid (z.2, Circle.exp z.1)
  let e (y : ↥K.complement) : M := D.outer (Φ.symm y)
  let g (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : M :=
    if h : y ∈ K.complement then e ⟨y, h⟩ else k 0
  have hge (y : ↥K.complement) : g y = e y := dif_pos y.2
  have hdet : ∀ _ : Fin 1, D.s * (p : ℤ) - q * D.r = 1 := fun _ ↦ D.det
  -- the complement of the knot
  have hΦs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ.symm := fun y ↦
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt (hΦ _)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 3) ↥K.complement ∞).isLocalDiffeomorph y)
        (Eventually.of_forall fun z ↦ (Φ.apply_symm_apply z).symm))
      Φ.symm.continuous.continuousAt
  have hed : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e := fun y ↦
    IsLocalDiffeomorphAt.comp (𝓡 3) M (g := D.outer) (hΦs y) (D.isLocalDiffeomorph_outer _)
  have heo : ((Manifold.sphereOrientation 3).restrictOpens K.complement).Preserves oM e := by
    intro y
    obtain ⟨x, rfl⟩ := Φ.surjective y
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := Φ) (ψ := e)
      (Manifold.Orientation.preserves_comap _ Φ (hΦ.contMDiff.of_le (by simp)) (fun z ↦
        ((hΦ z).mfderivToContinuousLinearEquiv (by simp)).bijective) x) ?_
      ((hed _).contMDiffAt.mdifferentiableAt (by simp))
      ((hΦ x).contMDiffAt.mdifferentiableAt (by simp))
    rw [show e ∘ Φ = D.outer from funext fun z ↦ congrArg D.outer (Φ.symm_apply_apply z)]
    exact hD x
  have hgd : ∀ y ∈ K.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y := fun y hy ↦ by
    have h : (fun y : ↥K.complement ↦ g y) = e := funext hge
    exact contMDiffAt_subtype_iff.1 (h ▸ (hed ⟨y, hy⟩).contMDiffAt)
  have hgo : ∀ y ∈ K.complement, (Manifold.sphereOrientation 3).PreservesAt oM g y := fun y hy ↦ by
    have h : g ∘ (Subtype.val : ↥K.complement → _) = e := funext hge
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (ψ := g)
      (w := (⟨y, hy⟩ : ↥K.complement)) (Manifold.Orientation.restrictOpens_preserves _ _ _)
      (h ▸ heo _) ((hgd y hy).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
  -- the solid torus
  have hkd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ k := by
    have h : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ k := fun z ↦
      (((Diffeomorph.prodComm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ℝ ℂ ∞).isLocalDiffeomorph z).comp _ _
        (((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph.prodMap
          Manifold.isLocalDiffeomorph_circleExp) _)).comp _ _ (D.isLocalDiffeomorph_solid _)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hσd (z : ℝ × ℂ) (hz : z.2 ≠ 0) : σ (T 0 z) ∈ K.complement ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ σ (T 0 z) ∧ (Manifold.sphereOrientation 3).PreservesAt
        (Manifold.sphereOrientation 3) σ (T 0 z) := by
    obtain ⟨u, θ, hw⟩ := SurgeryData.exists_exp_eq hz
    have hz' : z = expCoord (z.1, (u : ℂ) + (θ : ℂ) * Complex.I) := Prod.ext rfl hw.symm
    rw [hz']
    refine ⟨?_, contMDiffAt_surgeryMap T _ _ _ _ 0 _,
      preservesAt_surgeryMap T hT (fun j ↦ by rw [hdet j]; exact one_pos) 0 _⟩
    rw [hσ, surgeryMap_apply]
    exact T.mem_complement 0 _ (Complex.exp_ne_zero _)
  have hk (z : ℝ × ℂ) (h0 : z.2 ≠ 0) (h1 : ‖z.2‖ ≤ 1) : g (σ (T 0 z)) = k z := by
    obtain ⟨h, h'⟩ := outer_symm_surgeryMap D hΦb h0 h1
    exact (dif_pos h).trans h'
  -- the punctured solid torus lies in the complement of the knot
  have hf (z : ℝ × ℂ) (hz : z.2 ≠ 0) : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (g ∘ σ ∘ T 0) z ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt oM
        (g ∘ σ ∘ T 0) z := by
    obtain ⟨h1, h2, h3⟩ := hσd z hz
    have d1 := (T.contMDiff_self 0 z).mdifferentiableAt (by simp)
    have d2 := h2.mdifferentiableAt (by simp)
    exact ⟨(hgd _ h1).comp z (h2.comp z (T.contMDiff_self 0 z)),
      Manifold.Orientation.PreservesAt.comp (f := σ ∘ T 0) (hgo _ h1)
        (Manifold.Orientation.PreservesAt.comp h3 (hT 0 z) d2 d1)
        ((hgd _ h1).mdifferentiableAt (by simp)) (d2.comp z d1)⟩
  have hlt (z : ℝ × ℂ) (hz : ‖z.2‖ < 1) : ∀ᶠ y in 𝓝 z, ‖y.2‖ < 1 :=
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hz
  have hne (z : ℝ × ℂ) (hz : z.2 ≠ 0) : ∀ᶠ y in 𝓝 z, y.2 ≠ 0 :=
    (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hz
  have hko (z : ℝ × ℂ) : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      stdOrientationRealComplex).PreservesAt oM k z := by
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) isPreconnected_univ (fun x _ ↦ hkd x) (mem_univ ((0, 1 / 2) : ℝ × ℂ)) ?_
      (mem_univ z)
    refine (hf (0, 1 / 2) (by simp)).2.congr_of_eventuallyEq ?_
    filter_upwards [hlt (0, 1 / 2) (by norm_num), hne (0, 1 / 2) (by simp)] with y h1 h0
      using hk y h0 h1.le
  let h (z : ℝ × ℂ) : M := if ‖z.2‖ < 1 then k z else g (σ (T 0 z))
  have hh (z : ℝ × ℂ) (hz : z.2 ≠ 0) : h z = g (σ (T 0 z)) := by
    by_cases h1 : ‖z.2‖ < 1
    · exact (if_pos h1).trans (hk z hz h1.le).symm
    · exact if_neg h1
  have hh1 (z : ℝ × ℂ) (hz : ‖z.2‖ < 1) : h =ᶠ[𝓝 z] k :=
    (hlt z hz).mono fun y hy ↦ if_pos hy
  have hh0 (z : ℝ × ℂ) (hz : ¬ ‖z.2‖ < 1) : z.2 ≠ 0 ∧ h =ᶠ[𝓝 z] g ∘ σ ∘ T 0 := by
    have hz0 : z.2 ≠ 0 := fun h0 ↦ hz (by simp [h0])
    exact ⟨hz0, (hne z hz0).mono hh⟩
  refine ⟨inferInstance, hT, e, fun _ ↦ h, fun _ ↦ D.r, fun _ ↦ D.s,
    D.isOpenEmbedding_outer.comp Φ.symm.isOpenEmbedding, hed.contMDiff,
    ⟨_, Manifold.Orientation.restrictOpens_preserves _ _, heo⟩, fun _ z ↦ ?_, fun _ z ↦ ?_,
    eq_univ_of_forall fun x ↦ ?_, hdet, fun i y t u θ hy ↦ ?_⟩
  · by_cases hz : ‖z.2‖ < 1
    · exact (hkd z).contMDiffAt.congr_of_eventuallyEq (hh1 z hz)
    · exact (hf z (hh0 z hz).1).1.congr_of_eventuallyEq (hh0 z hz).2
  · by_cases hz : ‖z.2‖ < 1
    · exact (hko z).congr_of_eventuallyEq (hh1 z hz).symm
    · exact (hf z (hh0 z hz).1).2.congr_of_eventuallyEq (hh0 z hz).2.symm
  · rcases D.cover.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inl ⟨Φ y, congrArg D.outer (Φ.symm_apply_apply y)⟩
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective v
      exact Or.inr (mem_iUnion.2 ⟨0, (t, 0), if_pos (by simp)⟩)
  · obtain rfl := Subsingleton.elim i 0
    refine (hge y).symm.trans (Eq.trans (congrArg g (hy.trans ?_))
      (hh (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) (Complex.exp_ne_zero _)).symm)
    rw [hσ, show ((t : ℝ), Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      expCoord (t, (u : ℂ) + (θ : ℂ) * Complex.I) from rfl, surgeryMap_apply,
      apply_expCoord_angleChange_eq]

/-- **Surgeries read on a belt.**  Let the exterior of a belt be the complement of a knot `K` of the
3-sphere, the plane of the belt being turned into the punctured discs of a tube `T` about `K`.  A
Hausdorff 3-manifold has coordinates of slope `p / q` on the belt, with the orientation of the
complement, exactly when it is obtained by surgery along `T` with the coefficient `p / q`. -/
theorem isOrientedDehnSurgery_iff_exists_coordinates [T2Space M]
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ)
    (hΦb : ∀ (m : ℝ) (hm : 0 < m), m ≤ 1 → ∀ (a u : Circle)
      (h : β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u) ∈ β.exterior),
      Φ ⟨β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u), h⟩ =
        ⟨discTube T 0 ((m : ℂ) * (u : ℂ), a), discTube_mem_complement T 0
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Circle.coe_ne_zero _)) _⟩) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ ↦ (p : ℤ)) (fun _ ↦ q) oM ↔
      ∃ D : β.Coordinates p q M, (Belt.exteriorOrientation hΦ).Preserves oM D.outer :=
  ⟨Belt.exists_coordinates hΦ hΦb, fun ⟨D, hD⟩ ↦ isOrientedDehnSurgery hT hΦ hΦb D hD⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] in
/-- Every zero-framed tube about a knot of the 3-sphere has such a belt, in the result of the zero
surgery.  So all surgeries on the knot with the coefficients `p / q`, `p ≥ 0`, are given by the
coordinates on one belt. -/
theorem exists_belt_isOrientedDehnSurgery_iff
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (β : Belt N.carrier)
      (o : Manifold.Orientation (𝓡 3) ↥β.exterior), ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M]
      (oM : Manifold.Orientation (𝓡 3) M) (p : ℕ) (q : ℤ),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ ↦ (p : ℤ)) (fun _ ↦ q) oM ↔
        ∃ D : β.Coordinates p q M, o.Preserves oM D.outer := by
  obtain ⟨N, β, Ψ, hΨ, hΨd, hΨr, hΨb⟩ :=
    FurtherProofs.RationalSurgery.Knot.CassonGordon.exists_belt T hT hz
  obtain ⟨Φ, hΦ, hΦb⟩ := Belt.exists_exteriorMap hΨ hΨd hΨr hΨb
  exact ⟨N, β, Belt.exteriorOrientation hΦ, fun M _ _ _ _ _ oM p q ↦
    isOrientedDehnSurgery_iff_exists_coordinates hT hΦ hΦb⟩

end Published3.Links.BeltSurgery
