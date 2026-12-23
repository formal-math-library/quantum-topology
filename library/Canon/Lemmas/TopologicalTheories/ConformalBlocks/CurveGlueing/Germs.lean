/-
Changing the discs of a cut.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Data
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Inverse
import Canon.Lemmas.Manifold.ImplantIsotopy
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.ModelDet
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Germ

/-!
# Changing the discs of a cut

The discs of a cut can be reflected, and a diffeomorphism of the cut surface carries a cut to a
cut.  Two germs of coordinates at one point with the same sign differ by a diffeomorphism
supported as near to the point as wanted.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.exists_flip`: the reflected cut.
* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.diffeomorph_comp`: the image of a cut.
* `FarTopology.ConformalBlocks.CurveGlueing.exists_diffeomorph_germ`: the diffeomorphism.
-/

open Set Function Filter Topology Metric Manifold
open BordismB (ClosedOrientedManifold)
open BordismB.MarkedSurface (polar)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {M M' A : ClosedOrientedManifold 2} {φ : E₂ → M.carrier} {i : Bool → E₂ → A.carrier}
  {R ε : ℝ} {c : M.carrier → A.carrier}

/-- **The reflected cut**: reflecting the shell and the discs in the first axis gives a cut with
the same collapse, circle and centres, whose discs have the opposite signs. -/
theorem IsCutAlong.exists_flip (hc : IsCutAlong M.orientation φ A.orientation i R ε c)
    (hφ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφi : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    {w : _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂))}
    (hw : (Orientation.ofModel (𝓡 2) w).PreservesAt A.orientation (i true) 0) :
    ∃ (φ' : E₂ → M.carrier) (i' : Bool → E₂ → A.carrier),
      IsCutAlong M.orientation φ' A.orientation i' R ε c ∧
      IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ' {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} ∧
      InjOn φ' {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} ∧ φ' '' sphere 0 1 = φ '' sphere 0 1 ∧
      (∀ b, i' b 0 = i b 0) ∧
      (Orientation.ofModel (𝓡 2) (-w)).PreservesAt A.orientation (i' true) 0 := by
  have hne : (1 : ℝ) * -1 - 0 * 0 ≠ 0 := by norm_num
  let F : E₂ ≃L[ℝ] E₂ := (LinearEquiv.ofPlaneMatrix 1 0 0 (-1) hne).toContinuousLinearEquiv
  have hF : ∀ r θ, F (polar r θ) = polar r (-θ) := fun r θ => by
    show LinearEquiv.ofPlaneMatrix 1 0 0 (-1) hne (polar r θ) = _
    rw [LinearEquiv.ofPlaneMatrix_apply]
    ext j
    fin_cases j <;> simp [polar]
  have hFn : ∀ x, ‖F x‖ = ‖x‖ := fun x => by
    obtain ⟨θ, hθ⟩ := exists_polar_eq x
    rw [hθ, hF, norm_polar (norm_nonneg _), norm_polar (norm_nonneg _)]
  have hball : ∀ {x}, x ∈ ball (0 : E₂) R → F x ∈ ball (0 : E₂) R := fun {x} hx => by
    rwa [mem_ball_zero_iff, hFn, ← mem_ball_zero_iff]
  have hsphere : (φ ∘ F) '' sphere 0 1 = φ '' sphere 0 1 := by
    rw [image_comp]
    congr 1
    ext x
    refine ⟨?_, fun hx => ⟨F.symm x, ?_, F.apply_symm_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [mem_sphere_zero_iff_norm, hFn, ← mem_sphere_zero_iff_norm]
    · rwa [mem_sphere_zero_iff_norm, ← hFn, F.apply_symm_apply, ← mem_sphere_zero_iff_norm]
  have hld : ∀ b, ∀ x ∈ ball (0 : E₂) R,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (i b ∘ F) x := fun b x hx =>
    (F.toDiffeomorph.isLocalDiffeomorph x).comp (𝓡 2) A.carrier
      (hc.isLocalDiffeomorphAt_disc b _ (hball hx))
  have hFo : ∀ (w : _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂))) x,
      (Orientation.ofModel (𝓡 2) (-w)).PreservesAt (Orientation.ofModel (𝓡 2) w) F x := by
    intro w x
    rw [← Orientation.neg_ofModel, Orientation.preservesAt_neg_left_iff]
    refine Orientation.preservesAt_neg_of_det_mfderiv_neg
      (rfl : (Orientation.ofModel (𝓡 2) w).toFun x = w) rfl
      (D := (F : E₂ →L[ℝ] E₂)) ((mfderiv_eq_fderiv).trans F.fderiv) ?_
    show LinearMap.det (LinearEquiv.ofPlaneMatrix 1 0 0 (-1) hne : E₂ →ₗ[ℝ] E₂) < 0
    rw [LinearEquiv.det_ofPlaneMatrix]
    norm_num
  refine ⟨φ ∘ F, fun b => i b ∘ F, ⟨hc.radius_pos, hc.width_pos, hld, ?_, ?_, ?_, ?_, ?_, ?_,
    fun r θ hr hr' => ?_, fun r θ hr' hr => ?_⟩, fun x => ?_, ?_, hsphere, fun b => ?_, ?_⟩
  · intro z hz z' hz' he
    have h := hc.injOn_disc (x₁ := (z.1, F z.2)) ⟨trivial, hball hz.2⟩ (x₂ := (z'.1, F z'.2))
      ⟨trivial, hball hz'.2⟩ he
    exact Prod.ext (Prod.ext_iff.1 h).1 (F.injective (Prod.ext_iff.1 h).2)
  · obtain ⟨w', hw'⟩ := hc.preservesAt_disc
    refine ⟨-w', fun x hx => ⟨(hw' _ (hball hx)).1.comp (hFo w' x) ?_ ?_,
      (hw' _ (hball hx)).2.comp (hFo w' x) ?_ ?_⟩⟩
    · exact (hc.isLocalDiffeomorphAt_disc true _ (hball hx)).mdifferentiableAt (by simp)
    · exact F.differentiableAt.mdifferentiableAt
    · exact (hc.isLocalDiffeomorphAt_disc false _ (hball hx)).mdifferentiableAt (by simp)
    · exact F.differentiableAt.mdifferentiableAt
  · rw [hsphere]
    simpa using hc.collapse_circle
  · rw [hsphere]
    simpa using hc.bijOn_collapse
  · rw [hsphere]
    exact hc.isLocalDiffeomorphAt_collapse
  · rw [hsphere]
    exact hc.preservesAt_collapse
  · show c (φ (F _)) = i true (F _)
    rw [hF, hF, hc.collapse_outer r _ hr hr']
  · show c (φ (F _)) = i false (F _)
    rw [hF, hF, hc.collapse_inner r _ hr' hr]
  · refine (F.toDiffeomorph.isLocalDiffeomorph (x : E₂)).comp (𝓡 2) M.carrier
      (hφ ⟨F x, ?_⟩)
    show R⁻¹ < ‖F (x : E₂)‖ ∧ ‖F (x : E₂)‖ < R
    rw [hFn]
    exact x.2
  · intro x hx y hy he
    refine F.injective (hφi ?_ ?_ he)
    · show R⁻¹ < ‖F x‖ ∧ ‖F x‖ < R
      rwa [hFn]
    · show R⁻¹ < ‖F y‖ ∧ ‖F y‖ < R
      rwa [hFn]
  · exact congrArg (i b) (map_zero F)
  · exact Orientation.PreservesAt.comp (f := F) (by rwa [map_zero]) (hFo w 0)
      (by rw [map_zero]; exact (hc.isLocalDiffeomorphAt_disc true 0
        (mem_ball_self hc.radius_pos)).mdifferentiableAt (by simp))
      F.differentiableAt.mdifferentiableAt

/-- **An orientation-preserving diffeomorphism of the cut surface carries a cut to a cut.** -/
theorem IsCutAlong.diffeomorph_comp (hc : IsCutAlong M.orientation φ A.orientation i R ε c)
    (e : A.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier)
    (he : A.orientation.Preserves M'.orientation e) :
    IsCutAlong M.orientation φ M'.orientation (fun b => e ∘ i b) R ε (e ∘ c) := by
  refine ⟨hc.radius_pos, hc.width_pos, fun b x hx => ?_, fun z hz z' hz' h =>
    hc.injOn_disc hz hz' (e.injective h), ?_, fun y hy => congrArg e (hc.collapse_circle y hy),
    ?_, fun y hy => ?_, fun y hy => ?_, fun r θ hr hr' => congrArg e (hc.collapse_outer r θ hr hr'),
    fun r θ hr hr' => congrArg e (hc.collapse_inner r θ hr hr')⟩
  · exact (hc.isLocalDiffeomorphAt_disc b x hx).comp (𝓡 2) M'.carrier (e.isLocalDiffeomorph _)
  · obtain ⟨w, hw⟩ := hc.preservesAt_disc
    refine ⟨w, fun x hx => ⟨(he _).comp (hw x hx).1 ?_ ?_,
      (Orientation.preservesAt_neg_neg_iff.2 (he _)).comp (hw x hx).2 ?_ ?_⟩⟩
    · exact e.mdifferentiable (by simp) _
    · exact (hc.isLocalDiffeomorphAt_disc true x hx).mdifferentiableAt (by simp)
    · exact e.mdifferentiable (by simp) _
    · exact (hc.isLocalDiffeomorphAt_disc false x hx).mdifferentiableAt (by simp)
  · refine ⟨fun y hy h => hc.bijOn_collapse.mapsTo hy ?_, fun y hy y' hy' h =>
      hc.bijOn_collapse.injOn hy hy' (e.injective h), fun a ha => ?_⟩
    · rcases h with h | h
      · exact Or.inl (e.injective h)
      · exact Or.inr (e.injective h)
    · obtain ⟨y, hy, hye⟩ := hc.bijOn_collapse.surjOn
        (show e.symm a ∈ ({i true 0, i false 0} : Set A.carrier)ᶜ from fun h => ha (by
          rcases h with h | h
          · exact Or.inl (by simp [← h])
          · exact Or.inr (by simp [← mem_singleton_iff.1 h])))
      exact ⟨y, hy, by simp [hye]⟩
  · exact (hc.isLocalDiffeomorphAt_collapse y hy).comp (𝓡 2) M'.carrier (e.isLocalDiffeomorph _)
  · exact (he _).comp (hc.preservesAt_collapse y hy) (e.mdifferentiable (by simp) _)
      ((hc.isLocalDiffeomorphAt_collapse y hy).mdifferentiableAt (by simp))

/-- **One germ of coordinates to another of the same sign**, by a diffeomorphism which is the
identity near every point outside a given neighbourhood and fixes the point. -/
theorem exists_diffeomorph_germ {k k' : E₂ → A.carrier}
    (hk : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ k 0) (hk' : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ k' 0)
    (h0 : k' 0 = k 0) {w : _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂))}
    (hw : (Orientation.ofModel (𝓡 2) w).PreservesAt A.orientation k 0)
    (hw' : (Orientation.ofModel (𝓡 2) w).PreservesAt A.orientation k' 0)
    {W : Set A.carrier} (hW : IsOpen W) (hW0 : k 0 ∈ W) :
    ∃ Φ : A.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ A.carrier, A.orientation.Preserves A.orientation Φ ∧
      (∀ x ∉ W, Φ =ᶠ[𝓝 x] id) ∧ Φ (k 0) = k 0 ∧ (fun x => Φ (k x)) =ᶠ[𝓝 0] k' := by
  obtain ⟨Φk, h0Φ, hΦk⟩ := id hk
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Φk.open_source.mem_nhds h0Φ)
    (hk.contMDiffAt.continuousAt.preimage_mem_nhds (hW.mem_nhds hW0)))
  have hinj : InjOn k (ball 0 δ) := fun x hx y hy h => Φk.toPartialEquiv.injOn (hball hx).1
    (hball hy).1 ((hΦk (hball hx).1).symm.trans (h.trans (hΦk (hball hy).1)))
  have hkl : ∀ x ∈ ball (0 : E₂) δ, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ k x := fun x hx =>
    ⟨Φk, (hball hx).1, hΦk⟩
  have hδ0 : (0 : E₂) ∈ ball (0 : E₂) δ := mem_ball_self hδ
  set inv : A.carrier → E₂ := invFunOn k (ball 0 δ)
  obtain ⟨Φ', h0Φ', hΦ'⟩ := id hk'
  obtain ⟨V, hVs, hV, h0V⟩ := _root_.mem_nhds_iff.1 (inter_mem (Φ'.open_source.mem_nhds h0Φ')
    (hk'.contMDiffAt.continuousAt.preimage_mem_nhds
      ((Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball hkl).mem_nhds
        (show k' 0 ∈ k '' ball (0 : E₂) δ from h0 ▸ mem_image_of_mem k hδ0))))
  have hG : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (inv ∘ k') x := fun x hx => by
    obtain ⟨y, hy, he⟩ := (hVs hx).2
    have hx' : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ k' x := ⟨Φ', (hVs hx).1, hΦ'⟩
    refine hx'.comp (𝓡 2) E₂ ?_
    rw [← he]
    exact Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball hinj hy (hkl y hy)
  have hG0 : (inv ∘ k') 0 = 0 := by
    show inv (k' 0) = 0
    rw [h0]
    exact hinj.leftInvOn_invFunOn hδ0
  have hdet : 0 < (fderiv ℝ (inv ∘ k') 0).det := by
    refine Orientation.det_pos_of_preservesAt_ofModel (w := w) ?_
    refine Orientation.PreservesAt.comp (o' := A.orientation) ?_ hw' ?_
      (hk'.mdifferentiableAt (by simp))
    · rw [h0]
      exact preservesAt_invFunOn isOpen_ball hinj hδ0 (hkl 0 hδ0) hw
    · rw [h0]
      exact (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball hinj hδ0
        (hkl 0 hδ0)).mdifferentiableAt (by simp)
  obtain ⟨Θ, hΘ, hΘ0, hΘG⟩ := Manifold.exists_supportedFamily_germ hV h0V
    (contMDiffOn_iff_contDiffOn.1 fun x hx => (hG x hx).contMDiffAt.contMDiffWithinAt)
    hG0 hdet hδ
  obtain ⟨C, hC, hCδ, hid⟩ := hΘ.2.2.2
  obtain ⟨Φ, hΦo, hΦfix, hΦ⟩ := Manifold.exists_diffeomorph_implantOn A.orientation
    (q := k) isOpen_ball hkl hinj (φ := Θ)
    ⟨hΘ.1, hΘ.2.1, hC, fun s p hp => hid s p hp, hΘ.bijective, hΘ.det_fderiv_pos⟩ hCδ
  refine ⟨Φ, hΦo, fun x hx => ?_, (hΦ 0 hδ0).trans (congrArg k (hΘ0 1)), ?_⟩
  · filter_upwards [(Manifold.isClosed_image_of_isLocalDiffeomorphAt hkl hC
      hCδ).isOpen_compl.mem_nhds (show x ∉ k '' C from fun ⟨y, hy, he⟩ =>
        hx (he ▸ (hball (hCδ hy)).2))] with y hy using hΦfix y hy
  · filter_upwards [hΘG, hV.mem_nhds h0V, ball_mem_nhds (0 : E₂) hδ] with x hx hxV hxδ
    rw [hΦ x hxδ, hx]
    obtain ⟨y, hy, he⟩ := (hVs hxV).2
    show k (invFunOn k (ball 0 δ) (k' x)) = k' x
    rw [← he, hinj.leftInvOn_invFunOn hy]

end FarTopology.ConformalBlocks.CurveGlueing

end
