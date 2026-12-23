import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceSpace
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery

/-!
# The end of the trace of integral surgery

Above height one the interior of the trace is the surgered manifold times the positive reals: a
point `r u` of four-space goes to `(ψ u, log r)` and a point `(z, w)` of a handle to the point
`(w / |w|, |w| z)` of the new solid torus, at height `|w|² - |z|²`.

## Main definitions

* `Canon.RokhlinTrace.collarEnd`, `Canon.RokhlinTrace.collarEndDiffeo`.
-/

noncomputable section

open Set Function Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.RokhlinTrace

open SpinBall Link Link.IsOpenTubeFamily

variable {L : Link} [NeZero L.numComponents]
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The end read on the ball piece. -/
def leftEnd (ψ : SphereThree → M) (a : ballPart L) : M × ℝ :=
  (ψ (Ball.direction (a : V)), Real.log ‖(a : V)‖)

/-- The end read on the handles: the new solid torus and the height. -/
def rightEnd (σ : Fin L.numComponents → ℝ × ℂ → M) (b : Handles L.numComponents) : M × ℝ :=
  (onSolidTorus (σ (slot b)) (handleTube ((handleCoord b).2, (handleCoord b).1)).1,
    -(handleTube ((handleCoord b).2, (handleCoord b).1)).2)

omit [NeZero L.numComponents] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem rightEnd_snd (σ : Fin L.numComponents → ℝ × ℂ → M) (b : Handles L.numComponents) :
    (rightEnd σ b).2 = ‖(handleCoord b).2‖ ^ 2 - ‖(handleCoord b).1‖ ^ 2 :=
  neg_sub _ _

/-- The map of the interior of the trace to the surgered manifold times the line; it is
meaningful above height one. -/
def collarEnd (g : L.IsSurgeryGluing o τ ψ σ) : TraceInterior g.tubes → M × ℝ :=
  OpenGluing.desc _ (leftEnd ψ) (rightEnd σ)

theorem collarEnd_left (g : L.IsSurgeryGluing o τ ψ σ) (a : ballPart L) :
    collarEnd g (OpenGluing.left _ a) = (ψ (Ball.direction (a : V)), Real.log ‖(a : V)‖) :=
  rfl

/-- Off the cores the two formulas agree, by the gluing of surgery. -/
theorem collarEnd_right (g : L.IsSurgeryGluing o τ ψ σ) {b : Handles L.numComponents}
    (hw : (handleCoord b).2 ≠ 0) :
    collarEnd g (OpenGluing.right _ b) = rightEnd σ b := by
  by_cases hb : b ∈ (gluingMap g.tubes).source
  · rw [OpenGluing.right_of_mem hb]
    have hz : (handleCoord b).1 ≠ 0 := hb
    show leftEnd ψ (gluingMap g.tubes b) = _
    rw [leftEnd, coe_gluingMap g.tubes hb, attach, direction_polarChart, norm_polarChart,
      Real.log_exp]
    refine Prod.ext ?_ (rightEnd_snd σ b).symm
    set z := (handleCoord b).1
    set w := (handleCoord b).2
    have e₁ : (handleTube (w, z)).1 = (circleDir w, ((‖w‖ * ‖z‖ : ℝ) : ℂ) * circleDir z) := by
      refine Prod.ext rfl ?_
      show (‖w‖ : ℂ) * z = _
      conv_lhs => rw [← norm_mul_circleDir z]
      push_cast
      ring
    show _ = onSolidTorus (σ (slot b)) (handleTube (w, z)).1
    rw [e₁, g.onSolidTorus_eq _ _ _
      (mul_pos (norm_pos_iff.2 hw) (norm_pos_iff.2 hz))]
    refine congrArg (fun p ↦ ψ (sphereTube τ (slot b) p)) (Prod.ext rfl ?_)
    show (‖z‖ : ℂ) * w = _
    conv_lhs => rw [← norm_mul_circleDir w]
    push_cast
    ring
  · rw [OpenGluing.right_of_notMem hb]
    rfl

omit [NeZero L.numComponents] in
theorem snd_ne_zero_of_height {b : Handles L.numComponents}
    (h : 1 < Real.exp (‖(handleCoord b).2‖ ^ 2 - ‖(handleCoord b).1‖ ^ 2)) :
    (handleCoord b).2 ≠ 0 := fun e ↦ by
  rw [Real.one_lt_exp_iff, e, norm_zero] at h
  nlinarith [sq_nonneg ‖(handleCoord b).1‖]

omit [NeZero L.numComponents] in
theorem direction_notMem {a : ballPart L} (ha : 1 < ‖(a : V)‖) :
    (a : V) ≠ 0 ∧ Ball.direction (a : V) ∉ L.sphereImage :=
  (mem_ballPart_iff.1 a.2).resolve_left ha.le.not_gt

/-- The second coordinate of the end is the logarithm of the height. -/
theorem collarEnd_snd (g : L.IsSurgeryGluing o τ ψ σ) {x : TraceInterior g.tubes}
    (hx : 1 < height g.tubes x) : (collarEnd g x).2 = Real.log (height g.tubes x) := by
  obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := OpenGluing.exists_left_or_right x
  · rfl
  · rw [height_right] at hx ⊢
    rw [collarEnd_right g (snd_ne_zero_of_height hx), rightEnd_snd, Real.log_exp]

/-- Above height one the end is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_collarEnd (g : L.IsSurgeryGluing o τ ψ σ)
    {x : TraceInterior g.tubes} (hx : 1 < height g.tubes x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) ((𝓡 3).prod 𝓘(ℝ)) ∞ (collarEnd g) x := by
  obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := OpenGluing.exists_left_or_right x
  · refine (OpenGluing.isLocalDiffeomorph_left a).of_comp_right ?_
    obtain ⟨ha, hd⟩ := direction_notMem (height_left g.tubes a ▸ hx)
    have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, V) ((𝓡 3).prod 𝓘(ℝ)) ∞ polarChart.symm (a : V) :=
      ⟨polarChart.symm, ha, fun _ _ ↦ rfl⟩
    have h₂ := (g.exterior_localDiffeomorph _ hd).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph (Real.log ‖(a : V)‖))
    refine (((ballPart L).isLocalDiffeomorph_val a).comp _ _ h₁).comp _ _ h₂
  · rw [height_right] at hx
    have hw := snd_ne_zero_of_height hx
    refine (OpenGluing.isLocalDiffeomorph_right b).of_comp_right ?_
    let c := handleCoord b
    have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Prod.swap c :=
      (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.isLocalDiffeomorph c
    have h₂ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ∞ handleTube
        (c.2, c.1) := ⟨handleChart, hw, fun _ _ ↦ rfl⟩
    have h₃ := (isLocalDiffeomorph_onSolidTorus (g.solid_periodic (slot b))
      (g.solid_localDiffeomorph (slot b)) (handleTube (c.2, c.1)).1).prodMap
        ((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph (handleTube (c.2, c.1)).2)
    refine ((((isLocalDiffeomorph_handleCoord b).comp _ _ h₁).comp _ _ h₂).comp _ _ h₃
      ).congr_of_eventuallyEq ?_
    filter_upwards [eventually_slot_eq b, (isOpen_ne.preimage
      (continuous_snd.comp contMDiff_handleCoord.continuous)).mem_nhds hw] with d hd hdw
    show collarEnd g (OpenGluing.right _ d) = _
    rw [collarEnd_right g hdw, rightEnd, hd]
    rfl

/-- Above height one the end is injective. -/
theorem injOn_collarEnd (g : L.IsSurgeryGluing o τ ψ σ) :
    InjOn (collarEnd g) {x | 1 < height g.tubes x} := by
  have hne : ∀ b : Handles L.numComponents,
      1 < height g.tubes (OpenGluing.right _ b) → (handleCoord b).2 ≠ 0 := fun b h ↦
    snd_ne_zero_of_height (height_right g.tubes b ▸ h)
  have mixed : ∀ (a : ballPart L) (b : Handles L.numComponents), b ∉ (gluingMap g.tubes).source →
      1 < ‖(a : V)‖ → (handleCoord b).2 ≠ 0 →
      collarEnd g (OpenGluing.left _ a) ≠ collarEnd g (OpenGluing.right _ b) := by
    intro a b hb ha hw e
    rw [collarEnd_right g hw, collarEnd_left, rightEnd] at e
    have hz : (handleCoord b).1 = 0 := not_not.1 hb
    have e₁ := congrArg Prod.fst e
    simp only [handleTube, hz, mul_zero] at e₁
    exact g.core_notMem _ _ ⟨_, (direction_notMem ha).2, e₁⟩
  intro x hx y hy e
  obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x <;>
    obtain ⟨a', rfl⟩ | ⟨b', hb', rfl⟩ := OpenGluing.exists_left_or_right y
  · obtain ⟨ha, hd⟩ := direction_notMem (show 1 < ‖(a : V)‖ from hx)
    obtain ⟨ha', hd'⟩ := direction_notMem (show 1 < ‖(a' : V)‖ from hy)
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact congrArg _ (Subtype.ext (polarChart.symm.injOn ha ha'
      (Prod.ext (g.exterior_injective hd hd' e₁) e₂)))
  · exact absurd e (mixed a b' hb' hx (hne b' hy))
  · exact absurd e.symm (mixed a' b hb hy (hne b hx))
  · have hw := hne b hx
    have hw' := hne b' hy
    rw [collarEnd_right g hw, collarEnd_right g hw'] at e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨hs, h₁, h₂⟩ := g.onSolidTorus_injective e₁
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj (handleChart.injOn (x₁ := ((handleCoord b).2, (handleCoord b).1))
      (x₂ := ((handleCoord b').2, (handleCoord b').1)) hw hw'
      (Prod.ext (Prod.ext h₁ h₂) (neg_injective e₂)))
    exact congrArg _ (handleCoord_injective hs (Prod.ext h₄ h₃))

/-- Every point of the surgered manifold is reached at every positive height. -/
theorem exists_collarEnd_eq (g : L.IsSurgeryGluing o τ ψ σ) (p : M × ℝ) (hp : 0 < p.2) :
    ∃ x, 1 < height g.tubes x ∧ collarEnd g x = p := by
  obtain ⟨y, t⟩ := p
  rcases g.cover y with ⟨q, hq, rfl⟩ | ⟨i, s, rfl⟩
  · refine ⟨OpenGluing.left _ ⟨polarChart (q, t), polarChart_mem_ballPart.2 (.inr hq)⟩, ?_, ?_⟩
    · rw [height_left, norm_polarChart]
      exact Real.one_lt_exp_iff.2 hp
    · rw [collarEnd_left, direction_polarChart, norm_polarChart, Real.log_exp]
  · set q : (Circle × ℂ) × ℝ := (tubeCover (s, 0), -t) with hq
    have hmem : q ∈ handleTarget := .inr (neg_neg_of_pos hp)
    set b := handlePoint i ((handleUntube q).2, (handleUntube q).1) with hb
    have hswap : handleTube ((handleCoord b).2, (handleCoord b).1) = q := by
      rw [hb, handleCoord_handlePoint, Prod.mk.eta, handleTube_handleUntube hmem]
    have hw : (handleCoord b).2 ≠ 0 := by
      rw [hb, handleCoord_handlePoint]
      exact handleChart.map_target hmem
    have he : rightEnd σ b = (σ i (s, 0), t) := by
      rw [rightEnd, hswap, hb, slot_handlePoint, hq, neg_neg,
        onSolidTorus_tubeCover (g.solid_periodic i)]
    refine ⟨OpenGluing.right _ b, ?_, (collarEnd_right g hw).trans he⟩
    rw [height_right, ← rightEnd_snd σ, he]
    exact Real.one_lt_exp_iff.2 hp

/-- Above height one the interior of the trace is the surgered manifold times the positive
reals. -/
def collarEndDiffeo (g : L.IsSurgeryGluing o τ ψ σ) :
    PartialDiffeomorph 𝓘(ℝ, V) ((𝓡 3).prod 𝓘(ℝ)) (TraceInterior g.tubes) (M × ℝ) ∞ :=
  IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (f := collarEnd g)
    (U := {x | 1 < height g.tubes x}) (fun x ↦ isLocalDiffeomorphAt_collarEnd g x.2)
    (injOn_collarEnd g) (isOpen_lt continuous_const (continuous_height _))

theorem collarEndDiffeo_apply (g : L.IsSurgeryGluing o τ ψ σ) (x : TraceInterior g.tubes) :
    collarEndDiffeo g x = collarEnd g x :=
  rfl

theorem target_collarEndDiffeo (g : L.IsSurgeryGluing o τ ψ σ) :
    (collarEndDiffeo g).target = {p | 0 < p.2} := by
  refine Subset.antisymm ?_ fun p hp ↦ exists_collarEnd_eq g p hp
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_ofPred_eq, collarEnd_snd g hx]
  exact Real.log_pos hx

end Canon.RokhlinTrace

end
