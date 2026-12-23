/-
The potential of the core form of a node component against its node form, off the node.
-/
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold3.KKT.Universality.Node.NodeTriple
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ConePrimitive
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.NodeComponents
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubePrimitive

/-!
# The potential of a node component off its node

The core of a slot of a node is the boundary of a cone in the cylinder of its domes, and the
cylinder does not disconnect a connected manifold.  So a function which is zero at infinity and
whose differential is the one-form of a propagator along the core less the node form, up to the
differential of a function, is at a point outside the cylinder the integral of the propagator over
the cone, and zero if the propagator has no part in the first point alone there.

## Main results

* `Manifold3.KKT.Node.isPreconnected_compl_dome`: the cylinder does not disconnect.
* `Manifold3.KKT.Node.potential_eq_zero`: the potential vanishes.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Function Clasper
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.Node

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- A closed set in an open set which it does not disconnect does not disconnect a preconnected
space. -/
theorem isPreconnected_compl_of_subset {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {C V : Set X} (hC : IsClosed C) (hV : IsOpen V) (hCV : C ⊆ V)
    (h : IsPreconnected (V \ C)) : IsPreconnected Cᶜ := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsub hdisj
  have main : ∀ u v : Set X, IsOpen u → IsOpen v → Cᶜ ⊆ u ∪ v → Cᶜ ∩ (u ∩ v) = ∅ → V \ C ⊆ u →
      Cᶜ ⊆ u ∨ Cᶜ ⊆ v := by
    intro u v hu hv hsub hdisj hVu
    by_contra! hcon
    obtain ⟨y, hy, hy'⟩ := not_subset.1 hcon.1
    obtain ⟨x, hx, hx'⟩ := not_subset.1 hcon.2
    obtain ⟨z, -, hz, hzv, hzC⟩ := isPreconnected_univ (u ∪ V) (v ∩ Cᶜ) (hu.union hV)
      (hv.inter hC.isOpen_compl) (fun z _ => by
        by_cases hz : z ∈ C
        · exact Or.inl (Or.inr (hCV hz))
        · exact (hsub hz).imp Or.inl fun h => ⟨h, hz⟩)
      ⟨x, mem_univ _, Or.inl ((hsub hx).resolve_right hx')⟩
      ⟨y, mem_univ _, (hsub hy).resolve_left hy', hy⟩
    exact (hdisj.subset ⟨hzC, hz.elim id fun hzV => hVu ⟨hzV, hzC⟩, hzv⟩).elim
  rcases isPreconnected_iff_subset_of_disjoint.1 h u v hu hv (fun z hz => hsub hz.2)
    (subset_empty_iff.1 fun z hz => hdisj.subset ⟨hz.1.2, hz.2⟩) with h' | h'
  · exact main u v hu hv hsub hdisj h'
  · exact (main v u hv hu (union_comm u v ▸ hsub) (inter_comm u v ▸ hdisj) h').symm

/-- The box of the winding function less the cylinder of the domes is preconnected. -/
theorem isPreconnected_windingBox_sdiff : IsPreconnected (windingBox \ domeSupport) := by
  set B : Set ℂ := ball 1 (41 / 20)
  set T : Set (ℝ × ℂ) := Ioo (9 / 10) 1 ×ˢ B
  set D : Set (ℝ × ℂ) := Ioo (-1) (-(3 / 8)) ×ˢ B
  set z₁ : ℂ := 1 + (81 / 40 : ℝ)
  have hz₁ : z₁ ∈ B ∧ z₁ ∉ closedBall (1 : ℂ) 2 := by
    constructor <;> simp [z₁, B] <;> norm_num
  have hseg : ∀ z ∈ B, z ∉ closedBall (1 : ℂ) 2 →
      Ioo (-1 : ℝ) 1 ×ˢ ({z} : Set ℂ) ⊆ windingBox \ domeSupport := by
    rintro z hz hz' ⟨t, z'⟩ ⟨ht, rfl : z' = z⟩
    exact ⟨⟨abs_lt.2 ht, mem_ball_iff_norm.1 hz⟩, fun h => hz' h.2⟩
  have hT : T ⊆ windingBox \ domeSupport := fun p hp =>
    ⟨⟨abs_lt.2 ⟨by linarith [hp.1.1], hp.1.2⟩, mem_ball_iff_norm.1 hp.2⟩,
      fun h => absurd h.1.2 (not_le.2 hp.1.1)⟩
  have hD : D ⊆ windingBox \ domeSupport := fun p hp =>
    ⟨⟨abs_lt.2 ⟨hp.1.1, by linarith [hp.1.2]⟩, mem_ball_iff_norm.1 hp.2⟩,
      fun h => absurd h.1.1 (not_le.2 hp.1.2)⟩
  have hBc : IsPreconnected B := (convex_ball _ _).isPreconnected
  have hTc : IsPreconnected T := isPreconnected_Ioo.prod hBc
  have hx₀ : ((19 / 20 : ℝ), (1 : ℂ)) ∈ T := ⟨by norm_num, by simp [B]⟩
  refine isPreconnected_of_forall ((19 / 20 : ℝ), (1 : ℂ)) fun p hp => ?_
  obtain ⟨t, z⟩ := p
  obtain ⟨⟨ht, hz⟩, hout⟩ := hp
  have hz' : z ∈ B := mem_ball_iff_norm.2 hz
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  have hline : ∀ w ∈ B, IsPreconnected (Ioo (-1 : ℝ) 1 ×ˢ ({w} : Set ℂ) ∪ T) := fun w hw =>
    (isPreconnected_Ioo.prod isPreconnected_singleton).union ((19 / 20 : ℝ), w)
      ⟨⟨by norm_num, by norm_num⟩, rfl⟩ ⟨by norm_num, hw⟩ hTc
  by_cases hcl : z ∈ closedBall (1 : ℂ) 2
  · rcases lt_or_ge t (-(3 / 8)) with htl | htl
    · refine ⟨D ∪ (Ioo (-1 : ℝ) 1 ×ˢ ({z₁} : Set ℂ) ∪ T),
        union_subset hD (union_subset (hseg z₁ hz₁.1 hz₁.2) hT), Or.inr (Or.inr hx₀),
        Or.inl ⟨⟨ht1, htl⟩, hz'⟩, ?_⟩
      exact (isPreconnected_Ioo.prod hBc).union ((-(1 / 2) : ℝ), z₁) ⟨by norm_num, hz₁.1⟩
        (Or.inl ⟨by norm_num, rfl⟩) (hline z₁ hz₁.1)
    · refine ⟨T, hT, hx₀, ⟨⟨lt_of_not_ge fun h9 => hout ⟨⟨htl, h9⟩, hcl⟩, ht2⟩, hz'⟩, hTc⟩
  · exact ⟨_, union_subset (hseg z hz' hcl) hT, Or.inr hx₀, Or.inl ⟨⟨ht1, ht2⟩, rfl⟩,
      hline z hz'⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {γ : Set M} {o : Manifold.Orientation (𝓡 3) M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
include h

/-- The image of the cylinder of the domes is closed. -/
theorem isClosed_image_domeSupport (v : Fin nn) (k : Fin 3) :
    IsClosed ((fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' domeSupport) :=
  (isCompact_domeSupport.image_of_continuousOn
    ((h.1 (Sum.inr (Sum.inr v))).continuousOn.comp (contDiff_slotRot k).continuous.continuousOn
      fun _ hp =>
      slotRot_mem_nodeDomain_of_mem_windingBox k (domeSupport_subset_windingBox hp))).isClosed

/-- **The cylinder of the domes of a slot does not disconnect.** -/
theorem isPreconnected_compl_dome [PreconnectedSpace M] (v : Fin nn) (k : Fin 3) :
    IsPreconnected ((fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' domeSupport)ᶜ := by
  set F := fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)
  have hinj : InjOn F windingBox := injOn_windingBox h v k
  refine isPreconnected_compl_of_subset (V := F '' windingBox) (isClosed_image_domeSupport h v k)
    ?_ (image_mono domeSupport_subset_windingBox) ?_
  · have hopen : IsOpen (slotRot k '' windingBox) := by
      rw [show slotRot k '' windingBox = slotRotInv k ⁻¹' windingBox from
        congrFun (image_eq_preimage_of_inverse (slotRotInv_slotRot k) (slotRot_slotRotInv k)) _]
      exact isOpen_windingBox.preimage ((slotRotInvL k).continuous.congr (slotRotInvL_apply k))
    rw [show F '' windingBox = χ (Sum.inr (Sum.inr v)) '' (slotRot k '' windingBox) from
      (image_image _ _ _).symm]
    exact h.isOpen_image _ hopen (image_subset_iff.2 fun p hp =>
      slotRot_mem_nodeDomain_of_mem_windingBox k hp)
  · rw [← hinj.image_sdiff_subset domeSupport_subset_windingBox]
    exact isPreconnected_windingBox_sdiff.image F
      (((h.1 (Sum.inr (Sum.inr v))).continuousOn.comp (contDiff_slotRot k).continuous.continuousOn
        fun _ hp =>
        slotRot_mem_nodeDomain_of_mem_windingBox k hp).mono sdiff_subset)

/-- **The potential of a node component vanishes off the node where the propagator has no part
in the first point alone.**  `g` is a potential of the one-form along the core less the node form
changed by the differential of `f`, both zero at infinity. -/
theorem potential_eq_zero [PreconnectedSpace M] (v : Fin nn) (k : Fin 3) {e : E₃ → M} {r : ℝ}
    {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {o' : Manifold.Orientation (𝓡 3) M} (hη : Manifold.IsPropagator o' e r τ η)
    (he : e 0 ∉ (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' domeSupport)
    {f g : M → ℝ} (hf : ∀ x ∈ (nodeCore χ v k)ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f x)
    (hfe : f (e 0) = 0)
    (hg : ∀ x ∈ (nodeCore χ v k ∪ {e 0})ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g x)
    (hgc : ContinuousAt g (e 0)) (hge : g (e 0) = 0)
    (hd : ∀ x ∈ (nodeCore χ v k ∪ {e 0})ᶜ,
      Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) g) x =
        Manifold.coreForm η (fun t => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0)))) x -
          (Manifold.angularForm (𝓡 3) (nodeWinding χ v k) x -
            Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) f) x))
    {y : M} (hy : y ∉ (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' domeSupport)
    (hye : y ≠ e 0) (hfy : f y = 0)
    (hη0 : ∀ x ∈ (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' domeSupport,
      ∀ a b : E₃, η (x, y) ![(a, 0), (b, 0)] = 0) :
    g y = 0 := by
  set C := (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' domeSupport with hCdef
  set c : ℝ × ℂ := (0, 1)
  have hcD : c ∈ domeSupport := ⟨by norm_num [c], by simp [c]⟩
  have hstd : ∀ t : ℝ, stdTube (t, 0) ∈ domeSupport := fun t => by
    obtain ⟨h1, h2⟩ := rim_stdTube t
    have hb := abs_le.1 (abs_rimHeight_le (stdTube (t, 0)).2)
    exact ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, by rw [mem_closedBall_iff_norm, h1]⟩
  have hconv : Convex ℝ domeSupport := (convex_Icc _ _).prod (convex_closedBall _ _)
  set P : ℝ × ℝ → ℝ × ℂ :=
    fun q => (1 - Real.smoothTransition q.1) • c + Real.smoothTransition q.1 • stdTube (q.2, 0)
  have hP : ContDiff ℝ ∞ P :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        (contDiff_stdTube.comp (contDiff_snd.prodMk contDiff_const)))
  have hPD : ∀ q, P q ∈ domeSupport := fun q =>
    hconv hcD (hstd q.2) (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (by ring)
  set Γ : ℝ × ℝ → M := fun q => χ (Sum.inr (Sum.inr v)) (slotRot k (P q))
  have hΓs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ Γ := fun q =>
    ((h.1 _).contMDiffAt ((isOpen_chartDomain (Sum.inr (Sum.inr v))).mem_nhds
      (slotRot_mem_nodeDomain_of_mem_windingBox k
        (domeSupport_subset_windingBox (hPD q))))).comp q
      ((contDiff_slotRot k).comp hP).contMDiff.contMDiffAt
  have hCc : IsClosed C := isClosed_image_domeSupport h v k
  have hcoreC : nodeCore χ v k ⊆ C := by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, hstd t, rfl⟩
  obtain ⟨G, hG, hG0, hGlim⟩ := hη.exists_primitive_cone hΓs
    (fun u θ => by simp only [Γ, P, stdTube_add_two_pi])
    (fun θ => by simp [Γ, P, Real.smoothTransition.zero])
    hCc (fun q => ⟨_, hPD q, rfl⟩) he
  have hΓ1 : (fun θ : ℝ => Γ (1, θ)) =
      fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))) := funext fun t => by
    simp [Γ, P, Real.smoothTransition.one]
  rw [hΓ1] at hG
  have hsub : (C ∪ {e 0})ᶜ ⊆ (nodeCore χ v k ∪ {e 0})ᶜ :=
    compl_subset_compl.2 (union_subset_union_left _ hcoreC)
  have hfs : ∀ x ∈ (C ∪ {e 0})ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f x := fun x hx =>
    hf x fun h' => hx (Or.inl (hcoreC h'))
  set D : M → ℝ := fun x => g x - f x - G x
  have hDs : ∀ x ∈ (C ∪ {e 0})ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ D x := fun x hx =>
    ((hg x (hsub hx)).sub (hfs x hx)).sub (hG x hx).1
  have hX : IsPreconnected (C ∪ {e 0})ᶜ := by
    rw [compl_union, ← sdiff_eq]
    exact Manifold.isPreconnected_diff_finite (I := 𝓡 3)
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast
        (by norm_num : 1 < 3))
      hCc.isOpen_compl (isPreconnected_compl_dome h v k)
      (fun x _ => BoundarylessManifold.isInteriorPoint) (finite_singleton _)
  have hX' : IsOpen (C ∪ {e 0})ᶜ := (hCc.union isClosed_singleton).isOpen_compl
  have hD0 : ∀ x ∈ (C ∪ {e 0})ᶜ, mfderiv (𝓡 3) 𝓘(ℝ) D x = 0 := by
    intro x hx
    refine ContinuousLinearMap.ext fun u => ?_
    have h1 := congrArg (fun A : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ => A ![u]) (hd x (hsub hx))
    simp only [ContinuousAlternatingMap.sub_apply,
      angularForm_nodeWinding_eq_zero h v k (fun h' => hx (Or.inl h')),
      Manifold.extDeriv_zeroForm_apply (hg x (hsub hx)),
      Manifold.extDeriv_zeroForm_apply (hfs x hx), ← (hG x hx).2,
      Manifold.extDeriv_zeroForm_apply (hG x hx).1] at h1
    rw [show D = (g - f) - G from rfl, mfderiv_sub (f := g - f)
      (((hg x (hsub hx)).mdifferentiableAt (by simp)).sub ((hfs x hx).mdifferentiableAt (by simp)))
      ((hG x hx).1.mdifferentiableAt (by simp)),
      mfderiv_sub ((hg x (hsub hx)).mdifferentiableAt (by simp))
        ((hfs x hx).mdifferentiableAt (by simp))]
    show ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) g x u) - (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f x u)) -
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) G x u) = (0 : ℝ)
    refine sub_eq_zero.2 (sub_eq_iff_eq_add.2 (h1.trans ?_))
    show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) G x u) -
      ((0 : ℝ) - (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f x u)) = _ + _
    ring
  have hconst : ∀ z ∈ (C ∪ {e 0})ᶜ, D z = D y := by
    have hyX : y ∈ (C ∪ {e 0})ᶜ := by simpa [hye] using hy
    intro z hz
    exact Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected hX' hX
      (fun x hx => (hDs x hx).mdifferentiableAt (by simp)) hD0 hz hyX
  obtain ⟨α, hα⟩ : ∃ α : E₃, α ≠ 0 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hray : Tendsto (fun s : ℝ => e (s • α)) (𝓝[>] 0) (𝓝 (e 0)) := by
    have hec : ContinuousAt e 0 :=
      ((hη.1.1.1 ⟨0, mem_ball_self one_pos⟩).contMDiffAt).continuousAt
    refine hec.tendsto.comp (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    exact Continuous.tendsto' (by fun_prop) 0 0 (zero_smul ℝ α)
  have hlim : Tendsto (fun s : ℝ => D (e (s • α))) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (hf _ fun h' => he (hcoreC h')).continuousAt.tendsto.comp hray
    have h3 := hgc.tendsto.comp hray
    rw [hfe] at h2
    rw [hge] at h3
    simpa [D, Function.comp_def] using (h3.sub h2).sub (hGlim α hα)
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, D (e (s • α)) = D y := by
    filter_upwards [hray.eventually (hCc.isOpen_compl.mem_nhds he), self_mem_nhdsWithin,
      (show ∀ᶠ s : ℝ in 𝓝[>] 0, ‖s • α‖ < 1 from
        ((continuous_id.smul (continuous_const (y := α))).norm.tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds |>.eventually_lt_const (by simp))] with s hs hs0 hs1
    refine hconst _ ?_
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or]
    exact ⟨hs, fun h' => smul_ne_zero (ne_of_gt hs0) hα (hη.1.1.2.1 (mem_ball_zero_iff.2 hs1)
      (mem_ball_self one_pos) h')⟩
  have hDy : D y = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    hlim
  have hGy : G y = 0 := hG0 y (by simpa [hye] using hy) fun q a b => hη0 _ ⟨_, hPD q, rfl⟩ a b
  simpa [D, hfy, hGy] using hDy

end Manifold3.KKT.Node

end
