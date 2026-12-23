/-
Spin structures in rigid form as path transports on the frames.
-/
import Canon.Manifold.RigidSpinStructure
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.Manifold.FramePush

/-!
# Spin structures in rigid form as path transports

A spin structure in rigid form is a transport with values `±1` along the paths of frames that is
`-1` on the turns of planes.  So structures pull back along orientation-preserving differentiable
maps, a pull-back relative to a set of frames is a gauge transformation that fixes the set, and
pull-backs compose.

## Main definitions

* `Manifold.RigidSpinStructure.transport q`: the transport of `q`.
* `Manifold.RigidSpinStructure.comap hf hc q`: the exact pull-back.

## Main results

* `Manifold.RigidSpinStructure.isPullback_iff`
* `Manifold.RigidSpinStructure.IsPullback.comp`
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E H''}
  {M'' : Type v} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
  {o : Orientation I M} {o' : Orientation I' M'} {o'' : Orientation I'' M''}
  {f : M → M'} {g : M' → M''}

namespace OrientedFrameBundle

/-- The frames carried by the differential of an orientation-preserving map between manifolds of
one model space. -/
abbrev push (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f) :
    C(OrientedFrameBundle o, OrientedFrameBundle o') :=
  pushMap hf hc rfl

/-- The carried frame is the image frame. -/
theorem isImageFrame_push (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (p : OrientedFrameBundle o) : IsImageFrame f p (push hf hc p) :=
  ⟨rfl, fun _ => rfl⟩

/-- There is one image frame. -/
theorem IsImageFrame.eq {p : OrientedFrameBundle o} {p' p'' : OrientedFrameBundle o'}
    (h : IsImageFrame f p p') (h' : IsImageFrame f p p'') : p' = p'' :=
  Subtype.ext (Prod.ext (h.1.trans h'.1.symm) (funext fun i => (h.2 i).trans (h'.2 i).symm))

/-- Carrying twice is carrying by the composite. -/
theorem push_push (hf : o.Preserves o' f) (hg : o'.Preserves o'' g) (hgf : o.Preserves o'' (g ∘ f))
    (hc : ContMDiff I I' 1 f) (hd : ContMDiff I' I'' 1 g) (p : OrientedFrameBundle o) :
    push hg hd (push hf hc p) = push hgf (hd.comp hc) p := by
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  show tangentMap I' I'' g (tangentMap I I' f (p.1.2 _)) = tangentMap I I'' (g ∘ f) (p.1.2 _)
  exact (tangentMap_comp_at _ (hd.mdifferentiable (by simp) _)
    (hc.mdifferentiable (by simp) _)).symm

end OrientedFrameBundle

namespace RigidSpinStructure

open OrientedFrameBundle

/-- The transport of a spin structure in rigid form. -/
def transport (q : RigidSpinStructure o) : PathTransport (OrientedFrameBundle o) ℤˣ where
  toFun γ := q.toFun γ
  map_trans := q.map_trans
  map_homotopic h := q.map_homotopic h

@[simp]
theorem transport_toFun (q : RigidSpinStructure o) {a b : OrientedFrameBundle o} (γ : Path a b) :
    q.transport.toFun γ = q.toFun γ :=
  rfl

/-- A structure is its transport. -/
theorem transport_injective :
    Function.Injective (transport : RigidSpinStructure o → PathTransport _ ℤˣ) := by
  intro q q' h
  have key : ∀ {a b : OrientedFrameBundle o} (γ : Path a b), q.toFun γ = q'.toFun γ := fun γ => by
    rw [← transport_toFun, h, transport_toFun]
  cases q
  cases q'
  congr
  funext a b γ
  exact key γ

/-- A transport that is `-1` on the turns of planes is a spin structure in rigid form. -/
def ofTransport (τ : PathTransport (OrientedFrameBundle o) ℤˣ)
    (h : ∀ (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (hij : i ≠ j),
      τ.toFun (FundamentalGroup.circleLoop (rotationLoop p i j hij)) = -1) :
    RigidSpinStructure o where
  toFun γ := τ.toFun γ
  map_homotopic h := τ.map_homotopic h
  map_trans := τ.map_trans
  map_rotationLoop := h

/-- The exact pull-back of a spin structure in rigid form along an orientation-preserving map. -/
def comap (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f) (q : RigidSpinStructure o') :
    RigidSpinStructure o :=
  ofTransport (q.transport.comap (push hf hc)) fun p i j hij =>
    (q.transport.toFun_congr
        ((FundamentalGroup.circleLoop (rotationLoop p i j hij)).map (push hf hc).continuous)
        (FundamentalGroup.circleLoop (rotationLoop (push hf hc p) (Fin.cast rfl i) (Fin.cast rfl j)
          (fun e => hij (Fin.cast_injective rfl e)))) fun _ =>
      DFunLike.congr_fun (pushMap_comp_rotationLoop (hf := hf) (hc := hc) (h := rfl) p hij)
        _).trans
      (q.map_rotationLoop _ _ _ _)

@[simp]
theorem transport_comap (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (q : RigidSpinStructure o') :
    (comap hf hc q).transport = q.transport.comap (push hf hc) :=
  rfl

/-- The structure with the marks changed by a function of the frames. -/
def gauge (q : RigidSpinStructure o) (h : OrientedFrameBundle o → ℤˣ) : RigidSpinStructure o :=
  ofTransport (q.transport.gauge h) fun p i j hij => by
    rw [PathTransport.gauge_toFun, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul, transport_toFun,
      q.map_rotationLoop]

@[simp]
theorem transport_gauge (q : RigidSpinStructure o) (h : OrientedFrameBundle o → ℤˣ) :
    (q.gauge h).transport = q.transport.gauge h :=
  rfl

/-- A pull-back relative to a set of frames is a change of marks fixing the set after the exact
pull-back. -/
theorem isPullback_iff (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    {q : RigidSpinStructure o} {q' : RigidSpinStructure o'}
    {A : Set (OrientedFrameBundle o)} :
    q.IsPullback f q' A ↔ ∃ h : OrientedFrameBundle o → ℤˣ, (∀ p ∈ A, h p = 1) ∧
      q.transport = (q'.transport.comap (push hf hc)).gauge h := by
  refine exists_congr fun h => and_congr_right fun _ => ⟨fun H => ?_, fun H p₁ p₂ γ => ?_⟩
  · refine PathTransport.ext' fun {a b} γ => ?_
    obtain ⟨a', b', γ', hi, hv⟩ := H a b γ
    have he : ∀ t, γ' t = push hf hc (γ t) := fun t => (hi t).eq (isImageFrame_push hf hc _)
    show q.toFun γ = (h a)⁻¹ * q'.transport.toFun (γ.map (push hf hc).continuous) * h b
    rw [hv, Int.units_inv_eq_self,
      q'.transport.toFun_congr (γ.map (push hf hc).continuous) γ' fun t => (he t).symm]
    rfl
  · refine ⟨_, _, γ.map (push hf hc).continuous, fun t => isImageFrame_push hf hc _, ?_⟩
    rw [← transport_toFun, H]
    show (h p₁)⁻¹ * _ * h p₂ = _
    rw [Int.units_inv_eq_self]
    rfl

/-- The exact pull-back is a pull-back relative to all frames. -/
theorem isPullback_comap (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (q : RigidSpinStructure o') : (comap hf hc q).IsPullback f q Set.univ :=
  (isPullback_iff hf hc).2 ⟨fun _ => 1, fun _ _ => rfl, (PathTransport.gauge_one _).symm⟩

/-- Pull-backs compose, relative to the frames fixed by both. -/
theorem IsPullback.comp (hf : o.Preserves o' f) (hg : o'.Preserves o'' g)
    (hgf : o.Preserves o'' (g ∘ f)) (hc : ContMDiff I I' 1 f) (hd : ContMDiff I' I'' 1 g)
    {q : RigidSpinStructure o} {q' : RigidSpinStructure o'} {q'' : RigidSpinStructure o''}
    {A : Set (OrientedFrameBundle o)} {B : Set (OrientedFrameBundle o')}
    (h₁ : q.IsPullback f q' A) (h₂ : q'.IsPullback g q'' B)
    (hAB : ∀ p ∈ A, push hf hc p ∈ B) : q.IsPullback (g ∘ f) q'' A := by
  obtain ⟨h, hA, e⟩ := (isPullback_iff hf hc).1 h₁
  obtain ⟨k, hB, e'⟩ := (isPullback_iff hg hd).1 h₂
  refine (isPullback_iff hgf (hd.comp hc)).2 ⟨fun p => k (push hf hc p) * h p, fun p hp => ?_, ?_⟩
  · simp only [hA p hp, hB _ (hAB p hp), mul_one]
  · rw [e, e', PathTransport.comap_gauge, PathTransport.gauge_gauge, ← PathTransport.comap_comp]
    refine congrArg₂ PathTransport.gauge (congrArg _ (ContinuousMap.ext fun p => ?_)) rfl
    exact push_push hf hg hgf hc hd p

end RigidSpinStructure

end Manifold
