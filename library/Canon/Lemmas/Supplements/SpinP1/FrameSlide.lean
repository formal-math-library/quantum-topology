/-
Moving oriented frames along a collar.
-/
import Canon.Lemmas.Bordism.P1.CollarSlide
import Canon.Lemmas.SpinTQFT.Rigid.Relative

/-!
# Moving oriented frames along a collar

The slide of tangent vectors along a collar (`Manifold.collarSlide`) carries oriented frames to
oriented frames.  When it is trivial at the boundary and far out it is homotopic to the identity
relative to the frames over the boundary, so a spin structure pulls back along it to an isomorphic
one.

## Main results

* `Supplements.SpinP1.exists_frameSlide`: the map of the frames and the homotopy.
* `Supplements.SpinP1.exists_spin_comap_of_homotopy`: the spin structure pulled back along a map
  of the frames that is homotopic to the identity.
* `Supplements.SpinP1.collarSlide_tangentMap_collarTwist`: a slide undoes the self-map that moves
  the collar.
-/

open Set Function Filter Topology Manifold Manifold.OrientedFrameBundle Module
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.SpinP1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {c : EuclideanHalfSpace 1 × Y → W}

/-- A slide along a collar undoes the self-map that moves the collar. -/
theorem collarSlide_tangentMap_collarTwist [CompactSpace Y] [T2Space W]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c) {κ μ σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσ₀ : ∀ t, 0 ≤ t → 0 ≤ σ t) {R : ℝ} (hσR : ∀ t, R ≤ t → σ t = t)
    (h : ∀ t, 0 ≤ t → κ (σ t) = t ∧ μ (σ t) * deriv σ t = 1) (v : TangentBundle I W) :
    collarSlide I J c κ μ (tangentMap I I (collarTwist c σ) v) = v := by
  by_cases hx : v.proj ∈ range c
  · obtain ⟨u, rfl⟩ := exists_tangentMap_eq hc (by simp) hx
    have ht := halfLineCoord_nonneg u.proj.1
    rw [tangentMap_collarTwist hc hinj hσ hσ₀ hσR, collarSlide_cylinderSlide hc hinj _ _ (hσ₀ _ ht),
      (h _ ht).1, (h _ ht).2, cylinderSlide_self]
  · have hcl := isClosed_image_halfLineCoord_le (c := c) hc.contMDiff.continuous R
    have he : collarTwist c σ =ᶠ[nhds v.proj] id := by
      filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩] with w hw
      exact collarTwist_of_notMem_image hinj hσR hw
    have ht : tangentMap I I (collarTwist c σ) v = v :=
      Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq (by
        show mfderiv I I (collarTwist c σ) v.proj v.2 = v.2
        rw [he.mfderiv_eq, mfderiv_id]
        rfl))
    rw [ht, collarSlide_of_notMem _ _ hx]

variable [FiniteDimensional ℝ F] [IsManifold J 1 Y] [IsManifold I 1 W] {oY : Orientation J Y}
  {o : Orientation I W}

/-- A slide along a collar with positive factors carries oriented frames to oriented frames. -/
theorem isOrientedFrame_collarSlide (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hinj : Injective c)
    (ho : (BordismB.halfLine.prod oY).Preserves o c ∨ (BordismB.halfLine.prod oY).Reverses o c)
    {κ μ : ℝ → ℝ} (hμ : ∀ t, 0 ≤ t → 0 < μ t) (a : OrientedFrameBundle o) :
    IsOrientedFrame o ((collarSlide I J c κ μ ⟨a.1.1, 0⟩).proj,
      fun i => collarSlide I J c κ μ (a.1.2 i)) := by
  have hA : ∃ A : TangentSpace I a.1.1 ≃ₗ[ℝ]
      TangentSpace I (collarSlide I J c κ μ ⟨a.1.1, 0⟩).proj,
      (∀ v, (⟨_, A v⟩ : TangentBundle I W) = collarSlide I J c κ μ ⟨a.1.1, v⟩) ∧
      _root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun a.1.1)) = o.toFun _ := by
    rcases ho with ho | ho
    · exact exists_equiv_collarSlide hc hinj ho hμ a.1.1 rfl
    · obtain ⟨A, hA, h⟩ := exists_equiv_collarSlide hc hinj ho hμ a.1.1 rfl
      exact ⟨A, hA, neg_injective (((_root_.Orientation.reindex_neg _ _).symm.trans
        (congrArg _ (_root_.Orientation.map_neg A (o.toFun a.1.1)).symm)).trans h)⟩
  obtain ⟨A, hA, hAo⟩ := hA
  obtain ⟨b, hb, hv⟩ := a.2
  refine ⟨(b.map A).reindex (finCongr A.finrank_eq), ?_, fun i => ?_⟩
  · rw [Basis.orientation_reindex, Basis.orientation_map, hb]
    exact hAo
  · show collarSlide I J c κ μ (a.1.2 i) = _
    rw [hv, ← hA, Basis.reindex_apply, Basis.map_apply]
    rfl

/-- **Moving frames along a collar.**  A slide that is trivial at the boundary and far out is a map
of the oriented frames which is homotopic to the identity relative to the frames over the
boundary. -/
theorem exists_frameSlide [CompactSpace Y] [T2Space W]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (ho : (BordismB.halfLine.prod oY).Preserves o c ∨ (BordismB.halfLine.prod oY).Reverses o c)
    (hb : ∀ p, c p ∈ I.boundary W → halfLineCoord p.1 = 0) {κ μ : ℝ → ℝ} (hκ : Continuous κ)
    (hμ : Continuous μ) (hμ_pos : ∀ t, 0 ≤ t → 0 < μ t) (hκ₀ : κ 0 = 0) (hμ₀ : μ 0 = 1) {R : ℝ}
    (hκR : ∀ t, R ≤ t → κ t = t) (hμR : ∀ t, R ≤ t → μ t = 1) :
    ∃ (Φ : C(OrientedFrameBundle o, OrientedFrameBundle o))
      (F : (ContinuousMap.id (OrientedFrameBundle o)).Homotopy Φ),
      (∀ a, (Φ a).1.1 = (collarSlide I J c κ μ ⟨a.1.1, 0⟩).proj ∧
        ∀ i, (Φ a).1.2 i = collarSlide I J c κ μ (a.1.2 i)) ∧
      ∀ a, a.1.1 ∈ I.boundary W → ∀ s, F (s, a) = a := by
  let κ' : unitInterval → ℝ → ℝ := fun s t => (1 - s) * t + s * κ t
  let μ' : unitInterval → ℝ → ℝ := fun s t => (1 - s) + s * μ t
  have hκ' : Continuous fun q : unitInterval × ℝ => κ' q.1 q.2 := by fun_prop
  have hμ' : Continuous fun q : unitInterval × ℝ => μ' q.1 q.2 := by fun_prop
  have hpos : ∀ s t, 0 ≤ t → 0 < μ' s t := fun s t ht => by
    have h0 := s.2.1
    have h1 := s.2.2
    have h2 := hμ_pos t ht
    rcases h0.lt_or_eq with h | h
    · have := mul_pos h h2
      show 0 < (1 - (s : ℝ)) + s * μ t
      linarith
    · show 0 < (1 - (s : ℝ)) + s * μ t
      rw [← h]
      simp
  have hR := continuous_collarSlide hc hinj hκ' hμ'
    (fun s t ht => show (1 - (s : ℝ)) * t + s * κ t = t by rw [hκR t ht]; ring)
    (fun s t ht => show (1 - (s : ℝ)) + s * μ t = 1 by rw [hμR t ht]; ring)
  have hfix : ∀ s (v : TangentBundle I W), (∀ p, c p = v.proj → κ' s (halfLineCoord p.1) =
      halfLineCoord p.1 ∧ μ' s (halfLineCoord p.1) = 1) →
      collarSlide I J c (κ' s) (μ' s) v = v := fun s v h => by
    by_cases hr : v.proj ∈ range c
    · obtain ⟨u, rfl⟩ := exists_tangentMap_eq hc (by simp) hr
      exact collarSlide_tangentMap_of_eq hc hinj (h _ rfl).1 (h _ rfl).2
    · exact collarSlide_of_notMem _ _ hr
  have h0 : Continuous fun x : W => (⟨x, 0⟩ : TangentBundle I W) :=
    (Bundle.contMDiff_zeroSection (IB := I) (n := 0) ℝ (TangentSpace I : W → Type _)).continuous
  have hp : Continuous fun q : unitInterval × OrientedFrameBundle o => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  let Ψ : C(unitInterval × OrientedFrameBundle o, OrientedFrameBundle o) :=
    ⟨fun q => ⟨_, isOrientedFrame_collarSlide hc hinj ho (hpos q.1) q.2⟩, Continuous.subtype_mk
      (((FiberBundle.continuous_proj E (TangentSpace I)).comp (hR.comp (continuous_fst.prodMk
        (h0.comp (continuous_fst.comp hp))))).prodMk (continuous_pi fun i => hR.comp
          (continuous_fst.prodMk ((continuous_apply i).comp (continuous_snd.comp hp))))) _⟩
  have hΨ : ∀ s (a : OrientedFrameBundle o), (∀ p, c p = a.1.1 → κ' s (halfLineCoord p.1) =
      halfLineCoord p.1 ∧ μ' s (halfLineCoord p.1) = 1) → Ψ (s, a) = a := fun s a h => by
    refine Subtype.ext (Prod.ext (congrArg Bundle.TotalSpace.proj (hfix s ⟨a.1.1, 0⟩ h))
      (funext fun i => hfix s _ ?_))
    rwa [← totalSpaceMk_vec a i]
  refine ⟨Ψ.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)),
    ⟨Ψ, fun a => hΨ 0 a fun p _ => ?_, fun a => rfl⟩, fun a => ?_,
    fun a ha s => hΨ s a fun p hp => ?_⟩
  · simp [κ', μ']
  · have h1 : κ' 1 = κ := by
      funext t
      simp [κ']
    have h2 : μ' 1 = μ := by
      funext t
      simp [μ']
    exact h1 ▸ h2 ▸ ⟨rfl, fun i => rfl⟩
  · have h0 := hb p (hp ▸ ha)
    simp [κ', μ', h0, hκ₀, hμ₀]

/-- **Sliding a spin structure along a collar.**  The structure pulled back along a slide of frames
that is homotopic to the identity relative to a set of frames is isomorphic to the given one
relative to this set. -/
theorem exists_spin_comap_of_homotopy {Φ : C(OrientedFrameBundle o, OrientedFrameBundle o)}
    (F : (ContinuousMap.id (OrientedFrameBundle o)).Homotopy Φ) {A : Set (OrientedFrameBundle o)}
    (hF : ∀ a ∈ A, ∀ s, F (s, a) = a) (q : RigidSpinStructure o) :
    ∃ q' : RigidSpinStructure o, q'.IsPullback id q A ∧ q'.transport = q.transport.comap Φ := by
  refine ⟨q.gauge fun a => q.transport.toFun (F.evalAt a), RigidSpinStructure.isPullback_id_iff.2
    ⟨_, fun a ha => ?_, rfl⟩, (q.transport.comap_eq_gauge_of_homotopy F).symm⟩
  exact (q.transport.toFun_congr _ (Path.refl a) fun s => hF a ha s).trans (q.map_refl a)

end Supplements.SpinP1
