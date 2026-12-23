/-
The discs bounded by the standing cylinder.
-/
import Canon.Lemmas.SkeinCount.CurveFamily
import Canon.Lemmas.SkeinCount.Cylinder.Disc
import Canon.Lemmas.SkeinCount.StableArea

/-!
# The discs of the standing cylinder

The discs `z ↦ (z, a, b)` are embedded stable maps of one class, transverse to the standing
cylinder. No two of them are isomorphic, and they depend continuously on `(a, b)`.
-/

noncomputable section

open Set Metric AlgebraicTopology
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

/-- The point `(0, a, b)`. -/
def offset (q : ℝ × ℝ) : Fin 3 → ℂ := ![0, q.1, q.2]

theorem contMDiff_discAt (q : ℝ × ℝ) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun p : Surface => firstAxis (val p) + offset q :=
  ((firstAxis.contDiff.add contDiff_const).contMDiff).comp Disc.contMDiff_val

/-- The disc `z ↦ (z, a, b)`. -/
def discAt (q : ℝ × ℝ) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  discCurve.withMap (fun p => firstAxis (val p) + offset q) (contMDiff_discAt q)

theorem discAt_apply (q : ℝ × ℝ) (p : Surface) : (discAt q).toFun p = ![val p, q.1, q.2] := by
  show firstAxis (val p) + offset q = _
  rw [firstAxis_apply]
  funext k
  fin_cases k <;> simp [offset]

theorem mfderiv_discAt (q : ℝ × ℝ) (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (discAt q).toFun p v =
      firstAxis (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v) := by
  have h := (firstAxis.hasFDerivAt.add_const (offset q)).hasMFDerivAt.comp p
    ((Disc.contMDiff_val.mdifferentiable (by norm_num)) p).hasMFDerivAt
  rw [← Disc.mfderiv_val]
  exact DFunLike.congr_fun h.mfderiv v

theorem partialDeriv_discAt (q : ℝ × ℝ) (p : Surface) (k : Fin 2) :
    (discAt q).partialDeriv p k = discCurve.partialDeriv p k :=
  (mfderiv_discAt q p _).trans (mfderiv_discCurve p _).symm

theorem scale_ne_zero (p : Surface) : Disc.scale (Disc.index p) (val p) ≠ 0 := by
  refine div_ne_zero (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (pow_ne_zero 2 ?_))
    (mul_ne_zero two_ne_zero (centre_ne_zero _))
  exact sub_ne_zero.2 (Disc.val_ne_centre p).symm

theorem isEmbedded_discAt (q : ℝ × ℝ) : (discAt q).IsEmbedded := by
  refine ⟨rfl, fun (p p' : Surface) h => val_injective ?_, fun (p : Surface) v w h => ?_⟩
  · rw [discAt_apply, discAt_apply] at h
    exact congrFun h 0
  · have h' := congrFun ((mfderiv_discAt q p v).symm.trans (h.trans (mfderiv_discAt q p w))) 0
    rw [firstAxis_apply, firstAxis_apply] at h'
    exact Disc.planeEquiv.injective (mul_left_cancel₀ (scale_ne_zero p) h')

theorem mem_standing_discAt (q : ℝ × ℝ) (s : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    (discAt q).toFun p ∈ range (standing.map s) := by
  refine (range_cylinderMap one_pos).symm.subset ?_
  rw [discAt_apply]
  exact ⟨(mem_boundary_iff p).1 hp, by simp, by simp⟩

theorem notMem_standing_discAt (q : ℝ × ℝ) (s : ℝ) {p : Surface}
    (hp : p ∈ (𝓡∂ 2).interior Surface) : (discAt q).toFun p ∉ range (standing.map s) := fun h => by
  have h0 := ((range_cylinderMap one_pos).subset h).1
  rw [discAt_apply] at h0
  exact (norm_lt hp).ne h0

theorem chainMap_ne_discAt (q : ℝ × ℝ) (s : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface)
    (w : Chain) : (discAt q).toFun p ≠ standing.chainMap s w := by
  intro h
  have key : ∀ e : ℝ, e * e = 1 → ∀ v : halfDomain, flapFun 1 e v.1.val ≠ (discAt q).toFun p := by
    intro e he v hv
    have := ((flapFun_mem one_pos he _).1 ⟨v, hv⟩).1
    rw [discAt_apply] at this
    exact (norm_lt hp).ne this
  rcases w with v | v
  · exact key 1 (one_mul 1) v h.symm
  · exact key (-1) (by norm_num) v h.symm

theorem isTransverse_discAt (q : ℝ × ℝ) (s : ℝ) :
    (discAt q).IsTransverse standing.toBraneFamily s := by
  refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => mem_standing_discAt q s hp, fun p hp => ?_,
    fun p hp =>
    ⟨notMem_standing_discAt q s hp.1, fun w hw => absurd hw (chainMap_ne_discAt q s hp.1 w)⟩⟩
  obtain ⟨m', hm'⟩ := mem_standing (p := p) hp.1
  have h := isTransverse.2.1 p hp
  refine ⟨?_, fun m hm => ?_⟩
  · have e := h.1.1
    rw [← partialDeriv_discAt q p 1, ← partialDeriv_discAt q p 0] at e
    exact e
  · have e := h.2 m' hm'
    rw [← partialDeriv_discAt q p 1] at e
    have hv : ∀ m : space, mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap 1) m Flat.field =
        Flat.real Flat.field := fun m =>
      (mfderiv_cylinderMap 1 m Flat.field).trans (fderiv_cylinderFun_axis 1 m.2)
    exact (congrArg (fun v : Fin 3 → ℂ => LinearIndependent ℝ ![(discAt q).partialDeriv p 1, v])
      ((hv m').trans (hv m).symm)).mp e

/-- The discs leave the chain at their boundary. -/
theorem leavesChain_discAt (q : ℝ × ℝ) (s : ℝ) :
    (discAt q).LeavesChain standing.toBraneFamily s :=
  (isTransverse_discAt q s).leavesChain ⟨Flat.isTamed, startsAlongRays 1⟩ fun p hp =>
    (partialDeriv_discAt q p 0).trans ((isHolomorphicAlongBoundary p hp).trans
      (congrArg Flat.mulI (partialDeriv_discAt q p 1).symm))

theorem linkingNumber_discAt (q : ℝ × ℝ) (s : ℝ) : (discAt q).linkingNumber standing s = 0 := by
  classical
  refine (leavesChain_discAt q s).linkingNumber_eq.trans
    (finsum_eq_zero_of_forall_eq_zero fun r => ?_)
  split_ifs with hr
  · rw [Manifold.intersectionSign_of_ne, mul_zero, Finsupp.single_zero]
    exact chainMap_ne_discAt q s hr r.2
  · rfl

theorem hasClass_discAt (q : ℝ × ℝ) (s : ℝ) :
    (discAt q).HasClass standing s (flatDiscClass 0) := by
  refine ⟨Disc.fundamentalClass, fun p hp => mem_standing_discAt q s hp,
    fun ψ h₀ hc hi hm hh => Disc.fundamentalClass_restrict ψ h₀ hc hi hm hh, ?_⟩
  refine (SkeinCount.map_discClass _ _ Disc.retract.continuous.continuousOn
    Disc.mapsTo_retract_sphere).trans ?_
  refine Disc.discClass_eq_of_homotopy
    (fun a z => (![z, (1 - a) * q.1, (1 - a) * q.2], (1 - a) * s)) ?_ ?_ ?_ ?_
  · refine Continuous.continuousOn (Continuous.prodMk (continuous_pi fun k => ?_) (by fun_prop))
    fin_cases k <;> simp <;> fun_prop
  · intro z hz
    show _ = ((discAt q).toFun (Disc.retract z), s)
    rw [discAt_apply, Disc.val_retract, max_eq_left (mem_closedBall_zero_iff.1 hz), inv_one,
      one_smul]
    simp
  · intro z _
    simp [flatDisc]
  · intro a _ z hz
    refine (range_cylinderMap one_pos).symm.subset ⟨mem_sphere_zero_iff_norm.1 hz, ?_, ?_⟩ <;>
      simp

theorem pairing_discAt_pos (q : ℝ × ℝ) (p : Surface) :
    0 < Flat.symplectic.toFun ((discAt q).toFun p)
      ![(discAt q).partialDeriv p 1, (discAt q).partialDeriv p 0] := by
  have h : ∀ k, (discAt q).partialDeriv p k = firstAxis (Disc.scale (Disc.index p) (val p) *
    Disc.planeEquiv (EuclideanSpace.single k 1)) := fun k => mfderiv_discAt q p _
  rw [h 0, h 1, Disc.planeEquiv_single_zero, Disc.planeEquiv_single_one]
  have h0 := Complex.normSq_pos.2 (scale_ne_zero p)
  rw [Complex.normSq_apply] at h0
  refine h0.trans_eq ((Flat.form_apply _ _).trans ?_).symm
  simp [Fin.sum_univ_three, firstAxis_apply]

/-- The discs are stable maps of one class, at each time. -/
theorem isCurveAt_discAt (q : ℝ × ℝ) (s : ℝ) :
    (discAt q).IsCurveAt standing.toBraneFamily (flatDiscClass 0) s :=
  ⟨⟨{ discAt q with
      mapsTo_boundary := fun _ hp => mem_standing_discAt q s hp
      mapsTo_elliptic := fun _ h => absurd h (Finset.notMem_empty _)
      isStable := fun p h => absurd h (NodalMap.componentArea_pos (u := discAt q)
        (fun p' _ => (pairing_discAt_pos q p').le)
        ⟨p, mem_connectedComponent, pairing_discAt_pos q p⟩).ne' }, rfl⟩, hasClass_discAt q s⟩

/-- The discs are not isomorphic to each other. -/
theorem eq_of_isomorphic {q q' : ℝ × ℝ} (h : (discAt q).Isomorphic (discAt q')) : q = q' := by
  obtain ⟨e, -, he, -⟩ := h
  have h := ((discAt_apply q' (e Disc.middle)).symm.trans (he Disc.middle)).trans
    (discAt_apply q Disc.middle)
  exact Prod.ext (by simpa using (congrFun h 1).symm) (by simpa using (congrFun h 2).symm)

theorem continuous_tangentMap_discAt :
    Continuous fun p : (ℝ × ℝ) × TangentBundle (𝓡∂ 2) discCurve.carrier =>
      tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ)
        (fun x : discCurve.carrier => firstAxis (val x) + offset p.1) p.2 := by
  have h1 : Continuous fun p : (ℝ × ℝ) × TangentBundle (𝓡∂ 2) discCurve.carrier =>
      tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) discCurve.toFun p.2 :=
    (discCurve.contMDiff_toFun.continuous_tangentMap (by simp)).comp continuous_snd
  have h2 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 3 → ℂ)).continuous.comp h1
  have h3 : Continuous fun p : (ℝ × ℝ) × TangentBundle (𝓡∂ 2) discCurve.carrier => offset p.1 :=
    continuous_pi fun k => by fin_cases k <;> simp [offset] <;> fun_prop
  refine ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 3 → ℂ)).symm.continuous.comp
    ((h2.fst.add h3).prodMk h2.snd)).congr fun p => ?_
  refine ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 3 → ℂ)).symm_apply_eq).2 (Prod.ext rfl ?_)
  exact (mfderiv_discCurve p.2.proj p.2.2).trans (mfderiv_discAt p.1 p.2.proj p.2.2).symm

/-- The discs depend continuously on their position. -/
theorem hasCurveTopology_discAt : HasCurveTopology discAt :=
  hasCurveTopology_withMap discCurve contMDiff_discAt continuous_tangentMap_discAt

end SkeinsOnBranes.Cylinder
