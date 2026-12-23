import Canon.Bordism.OpenClosed.Generators
import Canon.Lemmas.Bordism.PantsPlacement

/-!
# Discs and pairs of pants: closed bordisms and open-closed cobordisms

The disc and the pair of pants are defined twice: as surfaces with boundary in the bordism category
of closed one-manifolds, and as surfaces with corners in the category of open-closed cobordisms.
The two surfaces are diffeomorphic, with their orientations and with the parametrisations of their
boundary circles.

## Main definitions

* `SharedLemmasB.IsSameSurface W V a b`: the bordism `W` and the open-closed cobordism `V` are the
  same oriented surface, with the ends compared by `a` and `b`.

## Main results

* `SharedLemmasB.isSameSurface_disc`, `SharedLemmasB.isSameSurface_cap`: the discs agree.
* `SharedLemmasB.isSameSurface_pants`, `SharedLemmasB.isSameSurface_copants`: the pairs of pants agree.
-/

open Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

variable {M N : BordismB.ClosedOrientedManifold 1} {X Y : CompactOrientedCurve}

/-- The bordism `W` between closed one-manifolds and the open-closed cobordism `V` are the same
surface: an orientation-preserving diffeomorphism carries the incoming and the outgoing end of `W`
to those of `V`, the points of the ends being compared by `a` and `b`. -/
def IsSameSurface (W : BordismB M N) (V : OpenClosedBordism X Y) (a : M.carrier → X.carrier)
    (b : N.carrier → Y.carrier) : Prop :=
  ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, quarterPlane⟯ V.carrier,
    W.orientation.Preserves V.orientation ψ ∧
      (∀ x, ψ (W.inCollar (halfLineMk 0, x)) = V.inEnd (a x)) ∧
        ∀ y, ψ (W.outCollar (halfLineMk 0, y)) = V.outEnd (b y)

/-- Reading both surfaces backwards keeps them the same. -/
theorem IsSameSurface.reverse {W : BordismB M N} {V : OpenClosedBordism X Y}
    {a : M.carrier → X.carrier} {b : N.carrier → Y.carrier} (h : IsSameSurface W V a b) :
    IsSameSurface W.reverse V.reverse b a := by
  obtain ⟨ψ, ho, hi, hj⟩ := h
  exact ⟨ψ, Manifold.Orientation.preserves_neg_neg_iff.2 ho, hj, hi⟩

/-- Two surfaces in the plane with the same image and the same boundary parametrisations are the
same surface. -/
theorem isSameSurface_of_isPlanarEmbedding {W : BordismB M N} {V : OpenClosedBordism X Y}
    {a : M.carrier → X.carrier} {b : N.carrier → Y.carrier} {ι : W.carrier → ℂ}
    {κ : V.carrier → ℂ} (h : W.IsPlanarEmbedding ι) (h' : V.IsPlanarEmbedding κ)
    (hr : range ι = range κ) (hin : ∀ x, ι (W.inCollar (halfLineMk 0, x)) = κ (V.inEnd (a x)))
    (hout : ∀ y, ι (W.outCollar (halfLineMk 0, y)) = κ (V.outEnd (b y))) :
    IsSameSurface W V a b := by
  let e : W.carrier ≃ V.carrier := (Equiv.ofInjective ι h.1).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective κ h'.isSmoothDomain.injective).symm)
  have he : ∀ w, κ (e w) = ι w := fun w =>
    Equiv.apply_ofInjective_symm h'.isSmoothDomain.injective _
  have he' : ∀ v, ι (e.symm v) = κ v := fun v => by rw [← he (e.symm v), e.apply_symm_apply]
  let ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, quarterPlane⟯ V.carrier :=
    { toEquiv := e
      contMDiff_toFun := h'.isSmoothDomain.contMDiff_of_comp (by
        rw [show κ ∘ e = ι from funext he]
        exact h.isSmoothDomain.contMDiff)
      contMDiff_invFun := h.isSmoothDomain.contMDiff_of_comp (by
        rw [show ι ∘ e.symm = κ from funext he']
        exact h'.isSmoothDomain.contMDiff) }
  refine ⟨ψ, fun w => ?_, fun x => h'.isSmoothDomain.injective ((he _).trans (hin x)),
    fun y => h'.isSmoothDomain.injective ((he _).trans (hout y))⟩
  refine Manifold.Orientation.PreservesAt.of_comp_left (h'.2 (ψ w)) ?_
    ((h'.isSmoothDomain.contMDiff _).mdifferentiableAt (by simp))
    ((ψ.contMDiff w).mdifferentiableAt (by simp))
  rw [show κ ∘ ψ = ι from funext he]
  exact h.preserves w

/-- A point of the circle, as a point of the circle over the half line. -/
def circlePoint (z : BordismB.circle.carrier) : CompactOrientedCurve.circle.carrier :=
  OverHalfSpace.diffeomorph 1 Circle ∞ z

/-- The number of a point of the circle is the same in the two senses. -/
theorem circleVal_circlePoint (z : Circle) :
    CompactOrientedCurve.circleVal (circlePoint z) = z :=
  congrArg (fun w : Circle => (w : ℂ)) ((OverHalfSpace.diffeomorph 1 Circle ∞).symm_apply_apply z)

/-- The two discs from the empty manifold to the circle are the same surface. -/
theorem isSameSurface_disc :
    IsSameSurface BordismB.disc OpenClosedBordism.disc isEmptyElim circlePoint := by
  obtain ⟨ι, hι, hr, hout⟩ := BordismB.disc_spec
  obtain ⟨κ, hκ, hr', hout'⟩ : ∃ κ, OpenClosedBordism.IsStandardDisc OpenClosedBordism.disc κ :=
    Classical.choose_spec OpenClosedBordism.exists_isStandardDisc
  refine isSameSurface_of_isPlanarEmbedding hι hκ (hr.trans hr'.symm) (fun x => isEmptyElim x)
    fun z : Circle => ?_
  have h0 : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
  have h := hout (halfLineMk 0, z)
  simp only [h0, Real.arctan_zero, zero_div, sub_zero, Complex.ofReal_one, one_mul] at h
  exact h.trans ((hout' (circlePoint z)).trans (circleVal_circlePoint z)).symm

/-- The two discs from the circle to the empty manifold are the same surface. -/
theorem isSameSurface_cap :
    IsSameSurface BordismB.cap OpenClosedBordism.cap circlePoint isEmptyElim :=
  isSameSurface_disc.reverse

/-- The two pairs of pants from two circles to one are the same surface, the first incoming circle
corresponding to the first. -/
theorem isSameSurface_pants :
    IsSameSurface BordismB.pants OpenClosedBordism.pants (Sum.map circlePoint circlePoint)
      circlePoint := by
  obtain ⟨ι, hι, hr, h₁, h₂, h₃⟩ := BordismB.exists_isPlanarEmbedding_pants_quarter
  obtain ⟨κ, hκ, hr', h₁', h₂', h₃'⟩ :
      ∃ κ, OpenClosedBordism.IsStandardPants OpenClosedBordism.pants κ :=
    Classical.choose_spec OpenClosedBordism.exists_isStandardPants
  refine isSameSurface_of_isPlanarEmbedding hι hκ ?_ ?_ fun z =>
    (h₃ z).trans ((h₃' (circlePoint z)).trans (circleVal_circlePoint z)).symm
  · rw [hr, hr']
    ext z
    have h : z - -1 / 2 = z + 1 / 2 := by ring
    simp [dist_eq_norm, h]
  · rintro (z | z)
    · exact (h₁ z).trans ((h₁' (circlePoint z)).trans
        (congrArg (fun w : ℂ => -1 / 2 + w / 4) (circleVal_circlePoint z))).symm
    · exact (h₂ z).trans ((h₂' (circlePoint z)).trans
        (congrArg (fun w : ℂ => 1 / 2 + w / 4) (circleVal_circlePoint z))).symm

/-- The two pairs of pants from one circle to two are the same surface, the first outgoing circle
corresponding to the first. -/
theorem isSameSurface_copants :
    IsSameSurface BordismB.copants OpenClosedBordism.copants circlePoint
      (Sum.map circlePoint circlePoint) :=
  isSameSurface_pants.reverse

end SharedLemmasB
