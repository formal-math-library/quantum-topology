/-
Motions of framed loops in a thickened surface and isotopies of framed links given by bands.
-/
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Lemmas.Links3.Proofs.Skein.SmoothFamily
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Motions of framed loops and isotopies of bands

`Skein.MarkedBridge.LoopMove K L L'` moves the closed components of a system of framed curves of a
thickened surface `F × ℝ` inside a set `K`: it is a smooth family, over the times from `0` to `1`,
of curves with vector fields.  `Skein.IsFramedLinkIsotopy` describes an isotopy of framed links,
over the times from `1` to `2`, by embedded bands.  For a set `K` of interior points the two
notions agree.  On the boundary a vector may point into the surface, and then no band has it across
its core.

## Main results

* `Published3.Links.loopMove_iff_isFramedLinkIsotopy`: the agreement of the two notions.
* `Published3.Links.LoopMotion.exists_loopMove_forall_ne`: framed loops on the boundary that are not
  the core of a band.
-/

open Set Canon.Skein
open scoped Manifold ContDiff Topology

namespace Published3.Links

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Motions of framed loops are isotopies of framed links.**  Let `K` be a set of interior points
of the thickened surface `F × ℝ`.  One smooth motion inside `K` carries the framed loops `L` to the
framed loops `L'` if and only if there is an isotopy of framed links `G`, given by bands whose cores
stay in `K`, such that `L` and `L'` are the cores of its first and its last stage, with a constant
positive multiple `c` of the derivatives across the bands as framing. -/
theorem loopMove_iff_isFramedLinkIsotopy [T2Space F] {K : Set (F × ℝ)}
    (hK : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.1) {n : ℕ} (L L' : Fin n → ℝ → FramedPoint F) :
    Skein.MarkedBridge.LoopMove K L L' ↔
      ∃ (G : ℝ → Fin n → ℝ × ℝ → F × ℝ) (c : ℝ), 0 < c ∧
        Skein.IsFramedLinkIsotopy thickeningModel G ∧
        (∀ t ∈ Icc (1 : ℝ) 2, ∀ i x, G t i (x, 0) ∈ K) ∧
        (∀ i x, tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel (G 1 i) ⟨(x, 0), ((0 : ℝ), c)⟩ = L i x) ∧
        ∀ i x, tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel (G 2 i) ⟨(x, 0), ((0 : ℝ), c)⟩ = L' i x := by
  have hint : ∀ x ∈ K, (thickeningModel).IsInteriorPoint x := fun x hx =>
    Skein.isInteriorPoint_prod_real_iff.2 (hK x hx)
  constructor
  · rintro ⟨Φ, hΦ, hin, h0, h1⟩
    have hσ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    have hα : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((Real.smoothTransition p.1, p.2) : ℝ × ℝ) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    obtain ⟨B, hB, hBg⟩ := Skein.OtherBridge.exists_germ_family
      (fun i (p : ℝ × ℝ) => Φ i (Real.smoothTransition p.1, p.2))
      (fun i => contMDiffOn_univ.1 ((hΦ i).comp hα.contMDiff.contMDiffOn
        fun p _ => ⟨hσ p.1, mem_univ _⟩))
      (fun v _ => (hin _ (hσ v)).loops) (fun i v _ t => hint _ ((hin _ (hσ v)).mem i t))
    obtain ⟨w, hw, hband⟩ := Skein.exists_pos_forall_isBandFamily_thinBand hB fun u _ => (hBg u).1
    have hcore : ∀ u i x, tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel (Skein.thinBand w (B u) i)
        ⟨(x, 0), ((0 : ℝ), w⁻¹)⟩ =
        Φ i (Real.smoothTransition (Real.smoothTransition u), x) := fun u i x => by
      rw [SmoothFamily.tangentMap_thinBand ((hBg u).1.1 i), mul_inv_cancel₀ hw.ne', (hBg u).2]
    refine ⟨fun t => Skein.thinBand w (B (t - 1)), w⁻¹, inv_pos.2 hw,
      SmoothFamily.isFramedLinkIsotopy_of_isBandFamily (fun i => ?_) (fun t ht => ?_),
      fun t _ i x => ?_, fun i x => ?_, fun i x => ?_⟩
    · have hw' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
          ((p.1 - 1, p.2.1, 0 + w * p.2.2) : ℝ × ℝ × ℝ) := by fun_prop
      exact (hB i).comp hw'.contMDiff
    · exact hband (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ w hw le_rfl
    · have h := congrArg (fun p : FramedPoint F => p.proj) (hcore (t - 1) i x)
      exact (congrArg (· ∈ K) h).mpr ((hin _ (hσ _)).mem i x)
    · rw [hcore]
      simp [h0]
    · rw [hcore]
      norm_num [h1]
  · rintro ⟨G, c, hc, hG, hGK, h0, h1⟩
    have hα : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 + p.1, p.2) : ℝ × ℝ) := by fun_prop
    refine ⟨fun i p => tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel (G (1 + p.1) i)
      ⟨(p.2, 0), ((0 : ℝ), c)⟩, fun i => ?_, fun s hs => ⟨?_, fun i t => ?_⟩, fun i t => ?_,
      fun i t => ?_⟩
    · exact ((SmoothFamily.contMDiff_tangentMap_core (g := fun t => G t i) (hG.1 i) c).comp
        hα.contMDiff).contMDiffOn
    · have hb := (hG.2.1 (1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).isBandGerm
      obtain ⟨hband, -⟩ :=
        Skein.OtherBridge.exists_isGermOf_of_isBandGerm (Skein.IsBandGerm.thinBand hb hc.ne')
      convert hband using 3 with i x
      rw [SmoothFamily.tangentMap_thinBand (hb.1 i), mul_one]
    · exact hGK (1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ i t
    · simp [h0]
    · norm_num [h1]

namespace LoopMotion

/-- The point of the boundary of the half-plane with the coordinate `s`. -/
def edgePoint (s : ℝ) : EuclideanHalfSpace 2 := ⟨!₂[0, s], le_rfl⟩

/-- A circle over the boundary of the half-plane, framed by the vectors that point into it. -/
noncomputable def wallLoop (t : ℝ) : FramedPoint (EuclideanHalfSpace 2) :=
  ⟨(edgePoint (Real.cos (2 * Real.pi * t)), Real.sin (2 * Real.pi * t)), (!₂[1, 0], 0)⟩

/-- The boundary of the half-plane is a smooth curve. -/
theorem contMDiff_edgePoint : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ edgePoint := by
  have h : ContDiff ℝ ∞ fun s => (edgePoint s).1 :=
    (contDiff_piLp 2).2 fun i => by fin_cases i <;> simp [edgePoint] <;> fun_prop
  refine contMDiff_iff.2 ⟨Topology.IsInducing.subtypeVal.continuous_iff.2 h.continuous,
    fun a b => ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
  exact h.contDiffOn

/-- The velocity of the boundary of the half-plane. -/
theorem hasMFDerivAt_edgePoint (s : ℝ) : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) edgePoint s
    (ContinuousLinearMap.toSpanSingleton ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) := by
  have h : HasFDerivAt (fun s => (edgePoint s).1)
      (ContinuousLinearMap.toSpanSingleton ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) s :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt s
      (f := fun s => ![0, s]) (f' := ![0, 1]) (hasDerivAt_pi.2 fun i => by
        fin_cases i
        · exact hasDerivAt_const s _
        · exact hasDerivAt_id s)).hasFDerivAt
  refine ⟨contMDiff_edgePoint.continuous.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
    mfld_simps]
  exact h.hasFDerivWithinAt

/-- The circle over the boundary is a framed knot. -/
theorem isFramedLinkBand_wallLoop : Canon.IsFramedLinkBand fun _ : Fin 1 => wallLoop where
  smooth _ := by
    have h1 : ContMDiff 𝓘(ℝ) (𝓡∂ 2).tangent ∞ fun t : ℝ =>
        (⟨edgePoint (Real.cos (2 * Real.pi * t)), !₂[1, 0]⟩ :
          TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2)) := fun t =>
      Bundle.contMDiffAt_totalSpace.2 ⟨contMDiff_edgePoint.comp
        (g := edgePoint) (f := fun t => Real.cos (2 * Real.pi * t))
        (by fun_prop : ContDiff ℝ ∞ fun t => Real.cos (2 * Real.pi * t)).contMDiff t, by
          simpa using contMDiffAt_const⟩
    exact (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2) (M := EuclideanHalfSpace 2)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp (h1.prodMk (Skein.OtherBridge.contMDiff_tangentBundle_mk
        (c := fun t => Real.sin (2 * Real.pi * t)) (g := fun _ => (0 : ℝ)) (by fun_prop)
        (by fun_prop)))
  periodic _ t := by
    have key : ∀ {θ θ' : ℝ}, Real.cos θ = Real.cos θ' → Real.sin θ = Real.sin θ' →
        (⟨(edgePoint (Real.cos θ), Real.sin θ), (!₂[1, 0], 0)⟩ :
          FramedPoint (EuclideanHalfSpace 2)) =
            ⟨(edgePoint (Real.cos θ'), Real.sin θ'), (!₂[1, 0], 0)⟩ := fun hc hs => by rw [hc, hs]
    exact key (by rw [mul_add, mul_one, Real.cos_add_two_pi])
      (by rw [mul_add, mul_one, Real.sin_add_two_pi])
  injective _ _ s t h := ⟨Subsingleton.elim _ _, by
    have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
      simpa [wallLoop, edgePoint] using congrArg (fun p => p.1.1 1) h
    have hs : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := congrArg Prod.snd h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    refine ⟨-k, ?_⟩
    have hπ := Real.two_pi_pos.ne'
    have h2 : 2 * Real.pi * (t - (s - k)) = 0 := by linear_combination -hk
    push_cast
    linear_combination (mul_eq_zero.1 h2).resolve_left hπ⟩
  independent _ t := by
    have hc : HasDerivAt (fun t => Real.cos (2 * Real.pi * t))
        (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (((hasDerivAt_id t).const_mul (2 * Real.pi)).cos).congr_deriv (by simp)
    have hs : HasDerivAt (fun t => Real.sin (2 * Real.pi * t))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (((hasDerivAt_id t).const_mul (2 * Real.pi)).sin).congr_deriv (by simp)
    have h : Canon.curveVelocity thickeningModel (fun u => (wallLoop u).proj) t =
        (!₂[0, -Real.sin (2 * Real.pi * t) * (2 * Real.pi)],
          Real.cos (2 * Real.pi * t) * (2 * Real.pi)) := by
      refine (DFunLike.congr_fun (((hasMFDerivAt_edgePoint _).comp t
        hc.hasFDerivAt.hasMFDerivAt).prodMk hs.hasFDerivAt.hasMFDerivAt).mfderiv 1).trans ?_
      refine Prod.ext ?_ (one_smul ℝ _)
      show (1 * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))) •
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = _
      ext i
      fin_cases i <;> simp
    have key : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
        ![(!₂[0, -Real.sin (2 * Real.pi * t) * (2 * Real.pi)],
          Real.cos (2 * Real.pi * t) * (2 * Real.pi)), (!₂[1, 0], 0)] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h1 : b = 0 := by simpa using congrArg (fun v => v.1 0) hab
      have h2 : a = 0 ∨ Real.sin (2 * Real.pi * t) = 0 := by
        simpa [Real.pi_ne_zero] using congrArg (fun v => v.1 1) hab
      have h3 : a = 0 ∨ Real.cos (2 * Real.pi * t) = 0 := by
        simpa [Real.pi_ne_zero] using congrArg Prod.snd hab
      refine ⟨by_contra fun ha => ?_, h1⟩
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      simp [h2.resolve_left ha, h3.resolve_left ha] at this
    rw [h]
    exact key

/-- No smooth map of the plane has one of the vectors in the image of its differential, as the
vectors point into the half-plane. -/
theorem wallLoop_ne_tangentMap {g : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g) (p v : ℝ × ℝ) (t : ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel g ⟨p, v⟩ ≠ wallLoop t := by
  intro h
  have hD : (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p v : EuclideanSpace ℝ (Fin 2) × ℝ) =
      (!₂[1, 0], 0) := congrArg (fun b : FramedPoint (EuclideanHalfSpace 2) =>
    (b.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) h
  have h0 : (g p).1.1 0 = 0 := by
    rw [show g p = (wallLoop t).proj from congrArg Bundle.TotalSpace.proj h]
    simp [wallLoop, edgePoint]
  have hφ : HasFDerivAt (fun x => (g x).1.1 0) ((EuclideanSpace.proj 0).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p))) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp p
      (hasMFDerivAt_iff_hasFDerivAt.1 ((𝓡∂ 2).hasMFDerivAt.comp p
        ((hasMFDerivAt_fst (g p)).comp p (hg.mdifferentiableAt (by simp)).hasMFDerivAt)))
  have hmin : IsLocalMin (fun x => (g x).1.1 0) p :=
    Filter.Eventually.of_forall fun x => h0.trans_le (g x).1.2
  have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p v : EuclideanSpace ℝ (Fin 2) × ℝ).1 0 = 0 :=
    DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero hφ) v
  rw [hD] at h1
  simp at h1

/-- **The points have to be interior**: over the boundary of the half-plane there is a framed loop,
which can be moved (for example not at all), and which is not the core of any smooth band. -/
theorem exists_loopMove_forall_ne :
    ∃ L : Fin 1 → ℝ → FramedPoint (EuclideanHalfSpace 2), Skein.MarkedBridge.LoopMove univ L L ∧
      ∀ g : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g →
        ∀ c x : ℝ, tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel g ⟨(x, 0), ((0 : ℝ), c)⟩ ≠ L 0 x :=
  ⟨fun _ => wallLoop, ⟨fun _ p => wallLoop p.2, fun i =>
    ((isFramedLinkBand_wallLoop.smooth i).comp contDiff_snd.contMDiff).contMDiffOn,
    fun _ _ => ⟨isFramedLinkBand_wallLoop, fun _ _ => mem_univ _⟩, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ hg _ x => wallLoop_ne_tangentMap hg _ _ x⟩

end LoopMotion

end Published3.Links
