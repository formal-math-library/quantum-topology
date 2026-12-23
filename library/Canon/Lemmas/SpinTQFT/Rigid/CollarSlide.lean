/-
Moving frames and spin structures along a collar.
-/
import Canon.Lemmas.Bordism.P1.CylinderUnit
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.SpinTQFT.Rigid.CylinderEnds
import Canon.Lemmas.SpinTQFT.Rigid.Relative
import Canon.Lemmas.SpinTQFT.Rigid.SpinGluing

/-!
# Moving spin structures along a collar

A shift along a collar carries the frames of a manifold to homotopic ones.  So a spin structure that
a collar shift and a product cylinder below it glue to is the one of the bordism, up to an
isomorphism relative to the ends.

## Main results

* `Manifold.OrientedFrameBundle.exists_homotopy_collarTwist`: the homotopy of the frames.
* `BordismB.isPullback_id_of_inCollar`, `BordismB.isPullback_id_of_outCollar`: the unit laws for
  spin structures.
-/

open Set Function Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J 1 Y]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {oY : Orientation J Y} {o : Orientation I W} {c : EuclideanHalfSpace 1 × Y → W}
  (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
  (ho : (BordismB.halfLine.prod oY).Preserves o c ∨ (BordismB.halfLine.prod oY).Reverses o c)
include hc hinj ho

/-- The vectors of a frame slid along a collar are a frame. -/
theorem isOrientedFrame_collarSlide {κ μ : ℝ → ℝ} (hμ : ∀ t, 0 ≤ t → 0 < μ t)
    (p : OrientedFrameBundle o) :
    IsOrientedFrame o ((collarSlide I J c κ μ ⟨p.1.1, 0⟩).proj,
      fun i => collarSlide I J c κ μ (p.1.2 i)) := by
  obtain ⟨b, hb, hv⟩ := p.2
  obtain ⟨A, hA, hAo⟩ : ∃ A : TangentSpace I p.1.1 ≃ₗ[ℝ]
      TangentSpace I (collarSlide I J c κ μ ⟨p.1.1, 0⟩).proj,
      (∀ v, (⟨_, A v⟩ : TangentBundle I W) = collarSlide I J c κ μ ⟨p.1.1, v⟩) ∧
      _root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun p.1.1)) = o.toFun _ := by
    rcases ho with ho | ho
    · exact exists_equiv_collarSlide hc hinj ho hμ p.1.1 rfl
    · obtain ⟨A, hA, h⟩ := exists_equiv_collarSlide hc hinj ho hμ p.1.1 rfl
      exact ⟨A, hA, neg_injective (((_root_.Orientation.reindex_neg _ _).symm.trans
        (congrArg _ (_root_.Orientation.map_neg A (o.toFun p.1.1)).symm)).trans h)⟩
  refine ⟨b.map A, ?_, fun i => ?_⟩
  · rw [Basis.orientation_map, hb]
    exact (Orientation.reindex_finCongr_self _ _).symm.trans hAo
  · show collarSlide I J c κ μ (p.1.2 i) = _
    rw [hv, Basis.map_apply]
    exact (hA _).symm

/-- The frame `p` over a collar, moved to the height `z.1`, with vertical coordinates multiplied by
`z.2`. -/
def collarFrame (p : OrientedFrameBundle o) (hp : p.1.1 ∈ range c) :
    C({z : ℝ × ℝ // 0 < z.2}, OrientedFrameBundle o) where
  toFun z := ⟨((collarSlide I J c (fun _ => z.1.1) (fun _ => z.1.2) ⟨p.1.1, 0⟩).proj,
    fun i => collarSlide I J c (fun _ => z.1.1) (fun _ => z.1.2) (p.1.2 i)),
    isOrientedFrame_collarSlide hc hinj ho (fun _ _ => z.2) p⟩
  continuous_toFun := by
    have h : ∀ v : TangentBundle I W, v.proj ∈ range c →
        Continuous fun z : {z : ℝ × ℝ // 0 < z.2} =>
          collarSlide I J c (fun _ => z.1.1) (fun _ => z.1.2) v := fun v hv => by
      obtain ⟨u, rfl⟩ := exists_tangentMap_eq hc (by simp) hv
      simp only [collarSlide_tangentMap hc hinj]
      exact (hc.contMDiff.continuous_tangentMap (by simp)).comp
        (continuous_cylinderSlide.comp (continuous_subtype_val.prodMk continuous_const))
    refine Continuous.subtype_mk (Continuous.prodMk ((FiberBundle.continuous_proj E
      (TangentSpace I)).comp (h ⟨p.1.1, 0⟩ hp)) (continuous_pi fun i => h _ ?_)) _
    rw [← totalSpaceMk_vec]
    exact hp

omit [FiniteDimensional ℝ F] [IsManifold J 1 Y] [IsManifold I 1 W] ho in
/-- Slides depend on the functions at the height of the tangent vector only. -/
theorem collarSlide_congr {κ μ κ' μ' : ℝ → ℝ} {v : TangentBundle I W}
    {x : EuclideanHalfSpace 1 × Y} (hv : c x = v.proj)
    (hκ : κ (halfLineCoord x.1) = κ' (halfLineCoord x.1))
    (hμ : μ (halfLineCoord x.1) = μ' (halfLineCoord x.1)) :
    collarSlide I J c κ μ v = collarSlide I J c κ' μ' v := by
  obtain ⟨u, rfl⟩ := exists_tangentMap_eq hc (by simp) ⟨x, hv⟩
  obtain rfl : x = u.proj := hinj hv
  rw [collarSlide_tangentMap hc hinj, collarSlide_tangentMap hc hinj, hκ, hμ]

omit [FiniteDimensional ℝ F] [IsManifold J 1 Y] [IsManifold I 1 W] ho in
/-- The differential of a shift along a collar is a slide of tangent vectors. -/
theorem collarSlide_deriv [T2Space W] [CompactSpace Y] {σ : ℝ → ℝ} (hσ : BordismB.IsCollarShift σ)
    (v : TangentBundle I W) :
    collarSlide I J c σ (deriv σ) v = tangentMap I I (collarTwist c σ) v := by
  by_cases hv : v.proj ∈ range c
  · obtain ⟨u, rfl⟩ := exists_tangentMap_eq hc (by simp) hv
    rw [tangentMap_collarTwist hc hinj hσ.contDiff (fun _ => hσ.nonneg) hσ.eq_self,
      collarSlide_tangentMap hc hinj]
  · have he : collarTwist c σ =ᶠ[nhds v.proj] id := by
      filter_upwards [(isClosed_image_halfLineCoord_le (c := c) hc.contMDiff.continuous
        3).isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => hv ⟨p, hp⟩] with w hw
      exact collarTwist_of_notMem_image hinj hσ.eq_self hw
    rw [collarSlide_of_notMem _ _ hv]
    refine Bundle.TotalSpace.ext he.self_of_nhds.symm (heq_of_eq ?_)
    show v.2 = mfderiv I I (collarTwist c σ) v.proj v.2
    rw [he.mfderiv_eq, mfderiv_id]
    rfl

/-- **A shift along a collar carries frames to homotopic frames**, by slides along the collar. -/
theorem exists_homotopy_collarTwist [T2Space W] [CompactSpace Y] {σ : ℝ → ℝ}
    (hσ : BordismB.IsCollarShift σ) (hf : o.Preserves o (collarTwist c σ))
    (hd : ContMDiff I I 1 (collarTwist c σ)) :
    ∃ Φ : (ContinuousMap.id (OrientedFrameBundle o)).Homotopy (push hf hd), ∀ s p,
      (Φ (s, p)).1 = ((collarSlide I J c (fun t => (1 - s) * t + s * σ t)
        (fun t => 1 - s + s * deriv σ t) ⟨p.1.1, 0⟩).proj, fun i => collarSlide I J c
          (fun t => (1 - s) * t + s * σ t) (fun t => 1 - s + s * deriv σ t) (p.1.2 i)) := by
  let κ : unitInterval → ℝ → ℝ := fun s t => (1 - s) * t + s * σ t
  let μ : unitInterval → ℝ → ℝ := fun s t => 1 - s + s * deriv σ t
  have hσ₁ : ∀ t, 4 ≤ t → σ t = t ∧ deriv σ t = 1 := fun t ht => by
    have he : σ =ᶠ[nhds t] fun t => t := by
      filter_upwards [Ioi_mem_nhds (show (3 : ℝ) < t by linarith)] with u hu
      exact hσ.eq_self u (le_of_lt hu)
    exact ⟨hσ.eq_self t (by linarith), by rw [he.deriv_eq]; simp⟩
  have hσc := hσ.contDiff.continuous
  have hσd : Continuous (deriv σ) := hσ.contDiff.continuous_deriv (by simp)
  have hS := continuous_collarSlide hc hinj (κ := κ) (μ := μ) (by fun_prop) (by fun_prop) (R := 4)
    (fun s t ht => show (1 - (s : ℝ)) * t + s * σ t = t by rw [(hσ₁ t ht).1]; ring)
    (fun s t ht => show 1 - (s : ℝ) + s * deriv σ t = 1 by rw [(hσ₁ t ht).2]; ring)
  have hμ : ∀ s t, 0 ≤ t → 0 < μ s t := fun s t _ => by
    rcases s.2.1.lt_or_eq with h | h
    · have := mul_pos h (hσ.deriv_pos t)
      have h1 := s.2.2
      show 0 < 1 - (s : ℝ) + s * deriv σ t
      linarith
    · show 0 < 1 - (s : ℝ) + s * deriv σ t
      rw [← h]
      simp
  have h0 : ∀ v, collarSlide I J c (κ 0) (μ 0) v = v := fun v => by
    by_cases hv : v.proj ∈ range c
    · obtain ⟨u, rfl⟩ := exists_tangentMap_eq hc (by simp) hv
      exact collarSlide_tangentMap_of_eq hc hinj (by simp [κ]) (by simp [μ])
    · exact collarSlide_of_notMem _ _ hv
  have h1 : ∀ v, collarSlide I J c (κ 1) (μ 1) v = tangentMap I I (collarTwist c σ) v := fun v => by
    rw [← collarSlide_deriv hc hinj hσ, show κ 1 = σ from funext fun t => by simp [κ],
      show μ 1 = deriv σ from funext fun t => by simp [μ]]
  refine ⟨⟨⟨fun q => ⟨((collarSlide I J c (κ q.1) (μ q.1) ⟨q.2.1.1, 0⟩).proj, fun i =>
    collarSlide I J c (κ q.1) (μ q.1) (q.2.1.2 i)),
    isOrientedFrame_collarSlide hc hinj ho (hμ q.1) q.2⟩, ?_⟩, ?_, ?_⟩, fun _ _ => rfl⟩
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_pi fun i => ?_)) _
    · exact (FiberBundle.continuous_proj E (TangentSpace I)).comp (hS.comp (continuous_fst.prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : W → Type _) (IB := I)
          (n := 0)).continuous.comp (continuous_fst.comp
            (continuous_subtype_val.comp continuous_snd)))))
    · exact hS.comp (continuous_fst.prodMk ((continuous_apply i).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
  · exact fun p => Subtype.ext (Prod.ext (congrArg Bundle.TotalSpace.proj (h0 ⟨p.1.1, 0⟩))
      (funext fun i => h0 _))
  · exact fun p => Subtype.ext (Prod.ext (congrArg Bundle.TotalSpace.proj (h1 ⟨p.1.1, 0⟩))
      (funext fun i => h1 _))

/-- **Two ways to move a frame over a collar** from one height and factor to another have the same
transport. -/
theorem toFun_eq_of_collarFrame (τ : PathTransport (OrientedFrameBundle o) ℤˣ)
    (p : OrientedFrameBundle o) (hp : p.1.1 ∈ range c) {a b a' b' : OrientedFrameBundle o}
    (γ : Path a b) (γ' : Path a' b') {z z' : C(unitInterval, {z : ℝ × ℝ // 0 < z.2})}
    (h : ∀ s, γ s = collarFrame hc hinj ho p hp (z s))
    (h' : ∀ s, γ' s = collarFrame hc hinj ho p hp (z' s)) (h0 : z 0 = z' 0) (h1 : z 1 = z' 1) :
    τ.toFun γ = τ.toFun γ' := by
  have : ContractibleSpace {z : ℝ × ℝ // 0 < z.2} :=
    ((convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.snd ℝ ℝ ℝ).isLinear).contractibleSpace
      ⟨(0, 1), show (0 : ℝ) < 1 from one_pos⟩
  let δ : Path (z 0) (z 1) := ⟨z, rfl, rfl⟩
  let δ' : Path (z 0) (z 1) := ⟨z', h0.symm, h1.symm⟩
  rw [τ.toFun_congr γ (δ.map (collarFrame hc hinj ho p hp).continuous) h,
    τ.toFun_congr γ' (δ'.map (collarFrame hc hinj ho p hp).continuous) h']
  exact τ.map_homotopic ((SimplyConnectedSpace.paths_homotopic δ δ').map
    (collarFrame hc hinj ho p hp))

/-- A spin structure that is pulled back along a shift of a collar is isomorphic to the pull-back,
relative to a set of frames that are off the collar or at its foot, if the latter can be moved up
the collar without a sign. -/
theorem isPullback_id_of_collarTwist [T2Space W] [CompactSpace Y] {σ : ℝ → ℝ}
    (hσ : BordismB.IsCollarShift σ) (hf : o.Preserves o (collarTwist c σ))
    (hd : ContMDiff I I 1 (collarTwist c σ)) {q q' : RigidSpinStructure o}
    {A : Set (OrientedFrameBundle o)} (h : q.IsPullback (collarTwist c σ) q' A)
    (hA : ∀ a ∈ A, ∀ ha : a.1.1 ∈ range c, (∃ y, c (halfLineMk 0, y) = a.1.1) ∧
      ∃ (b b' : OrientedFrameBundle o) (γ : Path b b')
        (z : C(unitInterval, {z : ℝ × ℝ // 0 < z.2})),
        (∀ s, γ s = collarFrame hc hinj ho a ha (z s)) ∧ (z 0).1 = (0, 1) ∧ (z 1).1 = (1, 1) ∧
          q'.toFun γ = 1) :
    q.IsPullback id q' A := by
  obtain ⟨Φ, hΦ⟩ := exists_homotopy_collarTwist hc hinj ho hσ hf hd
  obtain ⟨m, hm, e⟩ := (RigidSpinStructure.isPullback_iff hf hd).1 h
  refine RigidSpinStructure.isPullback_id_iff.2
    ⟨fun a => q'.transport.toFun (Φ.evalAt a) * m a, fun a ha => ?_,
      RigidSpinStructure.transport_injective ?_⟩
  · show q'.transport.toFun (Φ.evalAt a) * m a = 1
    rw [hm a ha, mul_one]
    by_cases hx : a.1.1 ∈ range c
    · obtain ⟨⟨y, hy⟩, b, b', γ, z, hγ, h0, h1, e⟩ := hA a ha hx
      have hσ0 : deriv σ 0 = 1 := by
        have he : σ =ᶠ[nhds 0] fun t => t + 1 := by
          filter_upwards [Iio_mem_nhds (zero_lt_one (α := ℝ))] with t ht
          exact hσ.eq_add_one t (le_of_lt ht)
        rw [he.deriv_eq]
        simp
      have key : ∀ (s : unitInterval) (v : TangentBundle I W), v.proj = a.1.1 →
          collarSlide I J c (fun t => (1 - s) * t + s * σ t) (fun t => 1 - s + s * deriv σ t) v =
            collarSlide I J c (fun _ => (s : ℝ)) (fun _ => 1) v := fun s v hv =>
        collarSlide_congr hc hinj (x := (halfLineMk 0, y)) (hy.trans hv.symm)
          (by simp [hσ.apply_zero]) (by simp [hσ0])
      refine (toFun_eq_of_collarFrame hc hinj ho q'.transport a hx (Φ.evalAt a) γ
        (z := ⟨fun s => ⟨(s, 1), one_pos⟩, by fun_prop⟩) (fun s => ?_) hγ (Subtype.ext h0.symm)
        (Subtype.ext h1.symm)).trans e
      exact Subtype.ext ((hΦ s a).trans (Prod.ext (congrArg Bundle.TotalSpace.proj
        (key s ⟨a.1.1, 0⟩ rfl)) (funext fun i => key s _
          (congrArg Bundle.TotalSpace.proj (totalSpaceMk_vec a i)).symm)))
    · refine (q'.transport.toFun_congr (Φ.evalAt a) (Path.refl a) fun s => ?_).trans
        (q'.transport.map_refl a)
      have hv : ∀ v : TangentBundle I W, v.proj = a.1.1 → collarSlide I J c
          (fun t => (1 - s) * t + s * σ t) (fun t => 1 - s + s * deriv σ t) v = v :=
        fun v hv => collarSlide_of_notMem _ _ (hv ▸ hx)
      exact Subtype.ext ((hΦ s a).trans (Prod.ext
        (congrArg Bundle.TotalSpace.proj (hv ⟨a.1.1, 0⟩ rfl))
        (funext fun i => hv _ (congrArg Bundle.TotalSpace.proj (totalSpaceMk_vec a i)).symm)))
  · rw [e, PathTransport.comap_eq_gauge_of_homotopy q'.transport Φ, PathTransport.gauge_gauge]
    rfl

end Manifold.OrientedFrameBundle

namespace BordismB

open Manifold.OrientedFrameBundle

variable {M N P : ClosedOrientedManifold 2} (W : BordismB M N)

/-- The frames of a cylinder that goes into a collar by a function `f` of the heights: a frame moves
along the collar, its vertical coordinates multiplied by the quotient of the derivatives of `f`. -/
theorem tangentMap_cylinderFrame {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hinj : Injective c) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (p : OrientedFrameBundle P.orientation) (r s : Icc (0 : ℝ) 1) (hr : deriv f r ≠ 0) (i) :
    tangentMap (𝓡∂ 3) (𝓡∂ 3) (fun w => c (halfLineMk (f (P1Cylinder.height P w)),
        P1Cylinder.proj P w)) ((cylinderFrame P (s, p)).1.2 i) =
      collarSlide (𝓡∂ 3) (𝓡 2) c (fun _ => f s) (fun _ => deriv f s / deriv f r)
        (tangentMap (𝓡∂ 3) (𝓡∂ 3) (fun w => c (halfLineMk (f (P1Cylinder.height P w)),
          P1Cylinder.proj P w)) ((cylinderFrame P (r, p)).1.2 i)) := by
  let K : ℝ → ℝ → TangentBundle (𝓡 2) P.carrier → TangentBundle (𝓡∂ 3) W.carrier := fun t r T =>
    tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c
      ⟨(halfLineMk t, T.proj), (EuclideanSpace.single (0 : Fin 1) r, T.2)⟩
  let d : Icc (0 : ℝ) 1 → ℝ := fun s => (tangentMap (𝓡∂ 3) 𝓘(ℝ, ℝ) (P1Cylinder.height P)
    ((cylinderFrame P (s, p)).1.2 i)).2
  let T : Icc (0 : ℝ) 1 → TangentBundle (𝓡 2) P.carrier := fun s =>
    tangentMap (𝓡∂ 3) (𝓡 2) (P1Cylinder.proj P) ((cylinderFrame P (s, p)).1.2 i)
  have hs : ∀ s, P1Cylinder.height P ((cylinderFrame P (s, p)).1.2 i).proj = s := fun s => by
    rw [← totalSpaceMk_vec]
    exact congrArg (fun z => (z.1 : ℝ)) (proj_cylinderFrame (s, p))
  have hd : d s = d r ∧ T s = T r := by
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, i = Fin.cast finrank_euclideanSpace_fin.symm k :=
      ⟨Fin.cast finrank_euclideanSpace_fin i, by simp⟩
    obtain ⟨g, g0, g1, g2⟩ := isAdapted_cylinderFrame s p
    obtain ⟨f, f0, f1, f2⟩ := isAdapted_cylinderFrame r p
    cases k using Fin.cases with
    | zero =>
      refine ⟨g0.trans f0.symm, Bundle.TotalSpace.ext ?_ (heq_of_eq (g1.trans f1.symm))⟩
      show P1Cylinder.proj P _ = P1Cylinder.proj P _
      rw [← totalSpaceMk_vec, ← totalSpaceMk_vec]
      exact g.trans f.symm
    | succ k => exact ⟨(g2 k).1.trans (f2 k).1.symm, (g2 k).2.trans (f2 k).2.symm⟩
  have key : ∀ s, tangentMap (𝓡∂ 3) (𝓡∂ 3) (fun w => c (halfLineMk (f (P1Cylinder.height P w)),
      P1Cylinder.proj P w)) ((cylinderFrame P (s, p)).1.2 i) = K (f s) (deriv f s * d s) (T s) :=
    fun s => by
      refine (P1Cobordism.tangentMap_cylinder_collar P hc hf hf₀ _).trans ?_
      rw [hs]
      rfl
  rw [key, key, collarSlide_tangentMap hc hinj, hd.1, hd.2]
  refine congrArg (fun v => tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c
    ⟨(halfLineMk (f s), (T r).proj), (v, (T r).2)⟩) (PiLp.ext fun i => ?_)
  simp [← mul_assoc, div_mul_cancel₀ _ hr]

/-- A product cylinder glued below a collar that is shifted does not change the spin structure. -/
theorem isPullback_id_of_cylinder {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hinj : Injective c)
    (ho : (halfLine.prod P.orientation).Preserves W.orientation c ∨
      (halfLine.prod P.orientation).Reverses W.orientation c) {σ f : ℝ → ℝ} (hσ : IsCollarShift σ)
    (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (hσo : W.orientation.Preserves W.orientation (collarTwist c σ))
    (hσd : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 (collarTwist c σ))
    (hfo : (cylinder P).orientation.Preserves W.orientation fun w =>
      c (halfLineMk (f (P1Cylinder.height P w)), P1Cylinder.proj P w))
    (hfd : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 fun w =>
      c (halfLineMk (f (P1Cylinder.height P w)), P1Cylinder.proj P w))
    {r r' : Icc (0 : ℝ) 1} (θ : Path r r') (hr : f r = 0) (hr' : f r' = 1)
    (hd : ∀ s, 0 < deriv f (θ s) / deriv f r) (hd' : deriv f r' = deriv f r)
    {τ : RigidSpinStructure P.orientation} {q₀ : RigidSpinStructure (cylinder P).orientation}
    (hτ : IsProductSpin τ q₀) {q q' : RigidSpinStructure W.orientation}
    (h₁ : q₀.IsPullback
      (fun w => c (halfLineMk (f (P1Cylinder.height P w)), P1Cylinder.proj P w)) q'
      (cylinder P).endFrames) (h₂ : q.IsPullback (collarTwist c σ) q' W.endFrames)
    (he : ∀ p, cylinderFrame P (r, p) ∈ (cylinder P).endFrames ∧
      cylinderFrame P (r', p) ∈ (cylinder P).endFrames)
    (hA : ∀ a ∈ W.endFrames, a.1.1 ∈ range c → ∃ p, a = OrientedFrameBundle.push hfo hfd
      (cylinderFrame P (r, p))) :
    q.IsPullback id q' W.endFrames := by
  obtain ⟨m, hm, e⟩ := (RigidSpinStructure.isPullback_iff hfo hfd).1 h₁
  have hr₀ : deriv f r ≠ 0 := fun h => by simpa [h] using hd 0
  refine isPullback_id_of_collarTwist hc hinj ho hσ hσo hσd h₂ fun a ha hx => ?_
  obtain ⟨p, rfl⟩ := hA a ha hx
  let δ : Path (cylinderFrame P (r, p)) (cylinderFrame P (r', p)) :=
    (θ.prod (Path.refl p)).map (cylinderFrame P).continuous
  refine ⟨⟨P1Cylinder.proj P (cylinderFrame P (r, p)).1.1, ?_⟩, _, _,
    δ.map (OrientedFrameBundle.push hfo hfd).continuous,
    ⟨fun s => ⟨(f (θ s), deriv f (θ s) / deriv f r), hd s⟩, ?_⟩, fun s => ?_, ?_, ?_, ?_⟩
  · have h : P1Cylinder.height P (cylinderFrame P (r, p)).1.1 = r :=
      congrArg (fun z => (z.1 : ℝ)) (proj_cylinderFrame (r, p))
    exact congrArg (fun t => c (halfLineMk t, _)) (hr.symm.trans (congrArg f h.symm))
  · exact ((hf.continuous.comp (continuous_subtype_val.comp θ.continuous)).prodMk
      (((hf.continuous_deriv (by simp)).comp (continuous_subtype_val.comp
        θ.continuous)).div_const _)).subtype_mk _
  · have ext : ∀ {u v : OrientedFrameBundle W.orientation}, (∀ i, u.1.2 i = v.1.2 i) → u = v :=
      fun {u v} h => Subtype.ext (Prod.ext (by
        have h' := congrArg Bundle.TotalSpace.proj (h ⟨0, by simp⟩)
        rwa [← totalSpaceMk_vec, ← totalSpaceMk_vec] at h') (funext h))
    exact ext fun i => tangentMap_cylinderFrame W hc hinj hf hf₀ p r (θ s) hr₀ i
  · exact Prod.ext ((congrArg (fun t : Icc (0 : ℝ) 1 => f t) θ.source).trans hr)
      ((congrArg (fun t : Icc (0 : ℝ) 1 => deriv f t / deriv f r) θ.source).trans (div_self hr₀))
  · exact Prod.ext ((congrArg (fun t : Icc (0 : ℝ) 1 => f t) θ.target).trans hr')
      ((congrArg (fun t : Icc (0 : ℝ) 1 => deriv f t / deriv f r) θ.target).trans
        ((congrArg (· / _) hd').trans (div_self hr₀)))
  · have h : q₀.transport.toFun δ = 1 :=
      (hτ.toFun_cylinderFrame _ _).trans (τ.transport.map_refl p)
    rw [e, PathTransport.gauge_toFun, hm _ (he p).1, hm _ (he p).2, inv_one, one_mul, mul_one] at h
    exact h

/-- **The left unit law for spin structures.**  Let a product cylinder and a bordism `W` be glued to
`W` by a shift along the in-collar.  A glued spin structure is that of `W` up to an isomorphism
relative to the ends. -/
theorem isPullback_id_of_inCollar {σ β : ℝ → ℝ} (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β)
    (h : IsGluing (cylinder M) W W (fun w => W.inCollar (halfLineMk (β (P1Cylinder.height M w)),
      P1Cylinder.proj M w)) (collarTwist W.inCollar σ)) {τ : RigidSpinStructure M.orientation}
    {r : RigidSpinStructure (cylinder M).orientation} (hr : IsProductSpin τ r)
    {q q' : RigidSpinStructure W.orientation}
    (h₁ : r.IsPullback (fun w => W.inCollar (halfLineMk (β (P1Cylinder.height M w)),
      P1Cylinder.proj M w)) q' (cylinder M).endFrames)
    (h₂ : q.IsPullback (collarTwist W.inCollar σ) q' W.endFrames) :
    q.IsPullback id q' W.endFrames := by
  have hd₁ := h.contMDiff_left.of_le (m := 1) (by simp)
  refine isPullback_id_of_cylinder W W.isLocalDiffeomorph_inCollar W.injective_inCollar
    (.inl W.preserves_inCollar) hσ hβ.contDiff (fun t ht => hβ.nonneg ht.1) h.preserves_right
    (h.contMDiff_right.of_le (by simp)) h.preserves_left hd₁
    (⟨.id _, rfl, rfl⟩ : Path (0 : Icc (0 : ℝ) 1) 1) hβ.apply_zero hβ.apply_one
    (fun s => div_pos (hβ.deriv_pos _) (hβ.deriv_pos _)) (hβ.deriv_one_eq_one.trans
      hβ.deriv_zero.symm) hr h₁ h₂ (fun p => ⟨.inl ⟨p, isEndFrame_cylinderFrame_zero p⟩,
      .inr ⟨p, isEndFrame_cylinderFrame_one p⟩⟩) ?_
  rintro a (⟨p, ha⟩ | ⟨p, ha⟩) hx
  · exact ⟨p, ha.eq (IsEndFrame.push h.preserves_left hd₁
      (cylinder M).isLocalDiffeomorph_inCollar.contMDiff h.exists_inCollar
      (isEndFrame_cylinderFrame_zero p))⟩
  · exact (disjoint_left.1 W.disjoint_range hx ⟨_, ha.1.symm⟩).elim

/-- **The right unit law for spin structures.** -/
theorem isPullback_id_of_outCollar {σ β : ℝ → ℝ} (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β)
    (h : IsGluing W (cylinder N) W (collarTwist W.outCollar σ) (fun w => W.outCollar
      (halfLineMk (1 - β (P1Cylinder.height N w)), P1Cylinder.proj N w)))
    {τ : RigidSpinStructure N.orientation}
    {r : RigidSpinStructure (cylinder N).orientation} (hr : IsProductSpin τ r)
    {q q' : RigidSpinStructure W.orientation}
    (h₁ : q.IsPullback (collarTwist W.outCollar σ) q' W.endFrames)
    (h₂ : r.IsPullback (fun w => W.outCollar (halfLineMk (1 - β (P1Cylinder.height N w)),
      P1Cylinder.proj N w)) q' (cylinder N).endFrames) :
    q.IsPullback id q' W.endFrames := by
  have hd₂ := h.contMDiff_right.of_le (m := 1) (by simp)
  have hd : ∀ t, deriv (fun t => 1 - β t) t = - deriv β t := fun t => by simp
  refine isPullback_id_of_cylinder W (f := fun t => 1 - β t) W.isLocalDiffeomorph_outCollar
    W.injective_outCollar (.inr W.reverses_outCollar) hσ (contDiff_const.sub hβ.contDiff)
    (fun t ht => sub_nonneg.2 (hβ.le_one ht.2)) h.preserves_left
    (h.contMDiff_left.of_le (by simp)) h.preserves_right hd₂
    (⟨.id _, rfl, rfl⟩ : Path (0 : Icc (0 : ℝ) 1) 1).symm ?_ ?_ (fun s => ?_) ?_ hr h₂ h₁
    (fun p => ⟨.inr ⟨p, isEndFrame_cylinderFrame_one p⟩,
      .inl ⟨p, isEndFrame_cylinderFrame_zero p⟩⟩) ?_
  · exact sub_eq_zero.2 hβ.apply_one.symm
  · exact (congrArg _ hβ.apply_zero).trans (sub_zero 1)
  · rw [hd, hd, neg_div_neg_eq]
    exact div_pos (hβ.deriv_pos _) (hβ.deriv_pos _)
  · rw [hd, hd]
    exact congrArg _ (hβ.deriv_zero.trans hβ.deriv_one_eq_one.symm)
  rintro a (⟨p, ha⟩ | ⟨p, ha⟩) hx
  · exact (disjoint_left.1 W.disjoint_range ⟨_, ha.1.symm⟩ hx).elim
  · exact ⟨p, ha.eq (IsEndFrame.push h.preserves_right hd₂
      (cylinder N).isLocalDiffeomorph_outCollar.contMDiff h.exists_outCollar
      (isEndFrame_cylinderFrame_one p))⟩

end BordismB
