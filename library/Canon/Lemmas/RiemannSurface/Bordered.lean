import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The half-plane and the half-cylinder as Riemann surfaces with boundary

The complex coordinate of the model half-plane, criteria for holomorphy inside, the half-plane
itself, and the half-cylinder `ℝ/ℤ × [0, ∞)` with the coordinate `θ + i s`, whose boundary is one
circle. The speeds along their boundaries are computed.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace EuclideanHalfSpace

theorem toComplex_ofComplex {z : ℂ} (hz : 0 ≤ z.im) : toComplex (ofComplex z) = z := by
  have h : (WithLp.toLp 2 ![z.im, z.re] : EuclideanSpace ℝ (Fin 2)) ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa using hz
  have h' := (𝓡∂ 2).right_inv h
  simp only [modelWithCornersEuclideanHalfSpace_toFun] at h'
  apply Complex.ext <;> simp [toComplex, ofComplex, h']

theorem ofComplex_toComplex (v : EuclideanHalfSpace 2) : ofComplex (toComplex v) = v := by
  have h : (WithLp.toLp 2 ![v.val 0, v.val 1] : EuclideanSpace ℝ (Fin 2)) = v.val :=
    PiLp.ext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  show (𝓡∂ 2).symm (WithLp.toLp 2 ![v.val 0, v.val 1]) = v
  rw [h]
  exact (𝓡∂ 2).left_inv v

theorem ofComplex_val {z : ℂ} (hz : 0 ≤ z.im) :
    (ofComplex z).val 0 = z.im ∧ (ofComplex z).val 1 = z.re := by
  have h := Complex.ext_iff.1 (toComplex_ofComplex hz)
  exact ⟨h.2, h.1⟩

theorem continuous_ofComplex : Continuous ofComplex :=
  (𝓡∂ 2).continuous_symm.comp <| (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi <| Fin.forall_fin_two.2
      ⟨by simpa using Complex.continuous_im, by simpa using Complex.continuous_re⟩

end EuclideanHalfSpace

namespace BorderedRiemannSurface

open EuclideanHalfSpace

/-- Holomorphy inside may be checked germ by germ. -/
theorem isHolomorphicInside_of_eventuallyEq
    {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {s : Set (EuclideanHalfSpace 2)}
    (h : ∀ z : ℂ, 0 < z.im → ofComplex z ∈ s → ∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧
      ∀ᶠ u in 𝓝 z, toComplex (f (ofComplex u)) = g u) :
    IsHolomorphicInside f s := fun z hz => by
  obtain ⟨g, hg, he⟩ := h z hz.1 hz.2
  exact (hg.congr_of_eventuallyEq he).differentiableWithinAt

/-- A map which is `g` in the complex coordinate, with `g` holomorphic, is holomorphic inside. -/
theorem isHolomorphicInside_of_coord {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ u : ℂ, 0 ≤ u.im → toComplex (f (ofComplex u)) = g u) (s : Set (EuclideanHalfSpace 2)) :
    IsHolomorphicInside f s :=
  isHolomorphicInside_of_eventuallyEq fun z hz _ => ⟨g, hg z,
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)).mono fun u hu => h u hu.le⟩

/-- The closed upper half-plane is a Riemann surface with boundary. -/
instance : BorderedRiemannSurface (EuclideanHalfSpace 2) where
  toIsManifold := inferInstance
  toT2Space := inferInstanceAs (T2Space {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 0})
  isHolomorphicInside e he e' he' := by
    rw [chartedSpaceSelf_atlas] at he he'
    subst he he'
    exact isHolomorphicInside_of_coord differentiable_id (fun _ hu => toComplex_ofComplex hu) _

/-- Along the real line of the half-plane the speed is the rate of change of the real part: the
boundary is oriented by increasing real part, with the surface above it. -/
theorem boundarySpeed_line (c d : ℝ) {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) :
    boundarySpeed (fun u : ℝ => ofComplex ((c * u + d : ℝ) : ℂ)) s t = c := by
  have h : (fun u : ℝ => (ofComplex ((c * u + d : ℝ) : ℂ)).val 1) = fun u => c * u + d :=
    funext fun u => ((ofComplex_val (z := ((c * u + d : ℝ) : ℂ)) (by simp)).2).trans
      (Complex.ofReal_re _)
  rw [boundarySpeed, chartAt_self_eq]
  show derivWithin (fun u : ℝ => (ofComplex ((c * u + d : ℝ) : ℂ)).val 1) s t = c
  rw [h]
  simpa using (((hasDerivAt_id t).const_mul c).add_const d).hasDerivWithinAt.derivWithin hs

end BorderedRiemannSurface

namespace BorderedRiemannSurface

/-- The half-cylinder `ℝ/ℤ × [0, ∞)`, with the coordinate `θ + i s`. -/
def HalfCylinder : Type := AddCircle (1 : ℝ) × Ici (0 : ℝ)

namespace HalfCylinder

open EuclideanHalfSpace

instance : TopologicalSpace HalfCylinder :=
  inferInstanceAs (TopologicalSpace (AddCircle (1 : ℝ) × Ici (0 : ℝ)))

instance : T2Space HalfCylinder := inferInstanceAs (T2Space (AddCircle (1 : ℝ) × Ici (0 : ℝ)))

/-- The representative of an angle in `[a, a + 1)`. -/
def rep (a : ℝ) (x : AddCircle (1 : ℝ)) : ℝ := (AddCircle.equivIco 1 a x : ℝ)

theorem coe_rep (a : ℝ) (x : AddCircle (1 : ℝ)) : ((rep a x : ℝ) : AddCircle (1 : ℝ)) = x :=
  (AddCircle.equivIco 1 a).symm_apply_apply x

theorem rep_of_mem {a r : ℝ} (h : r ∈ Ioo a (a + 1)) : rep a (r : AddCircle (1 : ℝ)) = r :=
  AddCircle.equivIco_coe_of_mem (Ioo_subset_Ico_self h)

theorem rep_mem {a : ℝ} {x : AddCircle (1 : ℝ)} (h : x ≠ a) : rep a x ∈ Ioo a (a + 1) := by
  obtain ⟨h0, h1⟩ : rep a x ∈ Ico a (a + 1) := Subtype.coe_prop _
  exact ⟨h0.lt_of_ne fun e => h ((coe_rep a x).symm.trans (by rw [← e])), h1⟩

theorem coe_ne {a r : ℝ} (h : r ∈ Ioo a (a + 1)) : (r : AddCircle (1 : ℝ)) ≠ a := fun e => by
  have e' := congrArg (rep a) e
  rw [rep_of_mem h] at e'
  have ha : rep a (a : AddCircle (1 : ℝ)) = a :=
    AddCircle.equivIco_coe_of_mem (left_mem_Ico.2 (by linarith))
  linarith [h.1]

/-- Away from `a` the representative is locally a translation. -/
theorem rep_eventually {a r₀ : ℝ} (h : (r₀ : AddCircle (1 : ℝ)) ≠ a) :
    ∃ k : ℝ, ∀ᶠ r : ℝ in 𝓝 r₀, rep a (r : AddCircle (1 : ℝ)) = r - k :=
  ⟨toIcoDiv one_pos a r₀, (eventuallyEq_toIcoDiv_nhds one_pos a
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.2 h)).mono fun r hr => by
      have e := self_sub_toIcoDiv_zsmul one_pos a r
      rw [zsmul_one] at e
      simp only at hr
      rw [← hr]
      exact e.symm⟩

/-- The chart cut open at the angle `a`. -/
def chart (a : ℝ) : OpenPartialHomeomorph HalfCylinder (EuclideanHalfSpace 2) where
  toFun p := ⟨WithLp.toLp 2 ![(p.2 : ℝ), rep a p.1], (p.2.2 : (0 : ℝ) ≤ p.2)⟩
  invFun y := ((y.val 1 : ℝ), ⟨y.val 0, y.2⟩)
  source := {p | p.1 ≠ a}
  target := {y | y.val 1 ∈ Ioo a (a + 1)}
  map_source' p hp := by simpa using rep_mem hp
  map_target' y hy := coe_ne hy
  left_inv' p _ := Prod.ext (by simp [coe_rep]) (Subtype.ext (by simp))
  right_inv' y hy := Subtype.ext <| PiLp.ext <| Fin.forall_fin_two.2
    ⟨by simp, by simpa using rep_of_mem hy⟩
  open_source := isOpen_ne.preimage continuous_fst
  open_target := isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)
  continuousOn_toFun p hp := by
    refine ContinuousAt.continuousWithinAt ?_
    refine (Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 (Fin.forall_fin_two.2
      ⟨?_, ?_⟩))
    · exact (continuous_subtype_val.comp continuous_snd).continuousAt
    · exact (continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 a hp)).comp
        continuous_fst.continuousAt
  continuousOn_invFun :=
    (((AddCircle.continuous_mk' 1).comp ((PiLp.continuous_apply 2 _ 1).comp
      continuous_subtype_val)).prodMk (Continuous.subtype_mk
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) _)).continuousOn

instance : ChartedSpace (EuclideanHalfSpace 2) HalfCylinder where
  atlas := range chart
  chartAt p := chart (rep 0 p.1 + 1 / 2)
  mem_chart_source p h := by
    have e : ((rep 0 p.1 : ℝ) : AddCircle (1 : ℝ)) = ((rep 0 p.1 + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
      (coe_rep 0 p.1).trans h
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := rep 0 p.1)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩] at e
    linarith
  chart_mem_atlas p := ⟨_, rfl⟩

instance : IsManifold (𝓡∂ 2) ∞ HalfCylinder := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨a', rfl⟩ v ⟨hv, hvr⟩
  rw [OpenPartialHomeomorph.trans_source] at hv
  have hu := (𝓡∂ 2).right_inv hvr
  simp only [modelWithCornersEuclideanHalfSpace_toFun] at hu
  have hne : ((v 1 : ℝ) : AddCircle (1 : ℝ)) ≠ a' := by
    have := hv.2
    rwa [← hu]
  obtain ⟨k, hk⟩ := rep_eventually hne
  refine ((contDiffAt_id.add contDiffAt_const (g := fun _ => WithLp.toLp 2 ![(0 : ℝ), -k])
    ).contDiffWithinAt).congr_of_eventuallyEq_of_mem ?_ ⟨hv, hvr⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((PiLp.continuous_apply 2 _ 1).continuousAt.eventually hk)] with w hw hw'
  have hw0 := (𝓡∂ 2).right_inv hw.2
  simp only [modelWithCornersEuclideanHalfSpace_toFun] at hw0
  show (WithLp.toLp 2 ![(((𝓡∂ 2).symm w).val 0 : ℝ),
    rep a' ((((𝓡∂ 2).symm w).val 1 : ℝ) : AddCircle (1 : ℝ))] : EuclideanSpace ℝ (Fin 2)) = _
  rw [hw0, hw']
  exact PiLp.ext <| Fin.forall_fin_two.2 ⟨by simp, by simp [sub_eq_add_neg]⟩

instance : BorderedRiemannSurface HalfCylinder where
  toIsManifold := inferInstance
  toT2Space := inferInstance
  isHolomorphicInside := by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    refine isHolomorphicInside_of_eventuallyEq fun z hz hs => ?_
    rw [OpenPartialHomeomorph.trans_source] at hs
    have hne : ((z.re : ℝ) : AddCircle (1 : ℝ)) ≠ a' := by
      rw [← (ofComplex_val hz.le).2]
      exact hs.2
    obtain ⟨k, hk⟩ := rep_eventually hne
    refine ⟨fun u => u - k, differentiableAt_id.sub_const _, ?_⟩
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz),
      Complex.continuous_re.continuousAt.eventually hk] with u hu hu'
    obtain ⟨v0, v1⟩ := ofComplex_val hu.le
    show toComplex ⟨WithLp.toLp 2 ![((ofComplex u).val 0 : ℝ),
      rep a' (((ofComplex u).val 1 : ℝ) : AddCircle (1 : ℝ))], _⟩ = _
    apply Complex.ext <;> simp [toComplex, v0, v1, hu']

/-- The boundary circle, run by increasing angle. -/
def endCircle (θ : AddCircle (1 : ℝ)) : HalfCylinder := (θ, ⟨0, le_refl (0 : ℝ)⟩)

/-- The boundary is the one circle at height `0`. -/
theorem boundary_eq : (𝓡∂ 2).boundary HalfCylinder = range endCircle := by
  ext p
  show (𝓡∂ 2).IsBoundaryPoint p ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  show (0 : ℝ) = (p.2 : ℝ) ↔ _
  exact ⟨fun h => ⟨p.1, Prod.ext rfl (Subtype.ext h)⟩, fun ⟨θ, h⟩ => by rw [← h]; rfl⟩

/-- The boundary circle is smooth and has speed `c` when run at angular speed `c`. -/
theorem endCircle_speed (c t : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun u : ℝ => endCircle ((c * u : ℝ) : AddCircle (1 : ℝ))) t ∧
      boundarySpeed (fun u : ℝ => endCircle ((c * u : ℝ) : AddCircle (1 : ℝ))) univ t = c := by
  have hne : ((c * t : ℝ) : AddCircle (1 : ℝ)) ≠
      ((rep 0 ((c * t : ℝ) : AddCircle (1 : ℝ)) + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
    ChartedSpace.mem_chart_source (H := EuclideanHalfSpace 2)
      (endCircle ((c * t : ℝ) : AddCircle (1 : ℝ)))
  obtain ⟨k, hk⟩ := rep_eventually hne
  have hcont : Continuous fun u : ℝ => c * u := continuous_const.mul continuous_id
  have he := hcont.continuousAt.eventually hk
  constructor
  · refine contMDiffAt_iff.2 ⟨(((AddCircle.continuous_mk' 1).comp hcont).prodMk
      continuous_const).continuousAt, ?_⟩
    refine (((contDiff_piLp 2).2 (Fin.forall_fin_two.2 ⟨by simpa using contDiff_const,
      by simpa using (contDiff_const.mul contDiff_id).sub contDiff_const⟩) :
      ContDiff ℝ ∞ fun u : ℝ => (WithLp.toLp 2 ![(0 : ℝ), c * u - k] :
        EuclideanSpace ℝ (Fin 2))).contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds he] with u hu
      exact congrArg (fun r : ℝ => (WithLp.toLp 2 ![(0 : ℝ), r] : EuclideanSpace ℝ (Fin 2))) hu
    · exact congrArg (fun r : ℝ => (WithLp.toLp 2 ![(0 : ℝ), r] : EuclideanSpace ℝ (Fin 2)))
        he.self_of_nhds
  · have e : (fun u : ℝ => (chartAt (EuclideanHalfSpace 2)
        (endCircle ((c * t : ℝ) : AddCircle (1 : ℝ)))
        (endCircle ((c * u : ℝ) : AddCircle (1 : ℝ)))).val 1) =ᶠ[𝓝 t] fun u => c * u - k :=
      he.mono fun u hu => hu
    rw [boundarySpeed, derivWithin_univ, e.deriv_eq]
    simp

end HalfCylinder

/-! ### Disjoint unions -/

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]

/-- A disjoint union of Riemann surfaces with boundary is one. -/
instance [BorderedRiemannSurface X] [BorderedRiemannSurface Y] :
    BorderedRiemannSurface (X ⊕ Y) where
  toIsManifold := inferInstance
  toT2Space := inferInstance
  isHolomorphicInside e he e' he' := by
    rcases ChartedSpace.mem_atlas_sum he with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ <;>
      rcases ChartedSpace.mem_atlas_sum he' with ⟨f', hf', rfl⟩ | ⟨f', hf', rfl⟩
    · rw [← OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact BorderedRiemannSurface.isHolomorphicInside f hf f' hf'
    · intro z hz
      obtain ⟨y, -, hy⟩ := hz.2.2
      simp at hy
    · intro z hz
      obtain ⟨y, -, hy⟩ := hz.2.2
      simp at hy
    · rw [← OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact BorderedRiemannSurface.isHolomorphicInside f hf f' hf'

end BorderedRiemannSurface
