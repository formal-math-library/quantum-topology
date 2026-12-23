/-
Framed tori from fields of matrices with chosen values at the common points.
-/
import Canon.Lemmas.FloerAnalysis.CR.MatrixSmooth
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.RigidFrames

/-!
# Framed tori of crossing fields

A field of invertible matrices along a torus combines the velocities of the circles to a frame.  If
the fields along two or three tori have the chosen values at the common points, the frames are
standard there, so the tori are framed.  Two rigid frames are joined by a path of such fields, which
does not move near the common points.

## Main definitions

* `RefinedNotions.SignedNaturality.CrossingField`: fields with the chosen values.
* `RefinedNotions.SignedNaturality.IsRigidPath`: paths of fields that stand still near the common
  points.
* `RefinedNotions.SignedNaturality.CrossingField.tori`,
  `RefinedNotions.SignedNaturality.CrossingField.triple`: the framed tori of two and of three fields.

## Main results

* `RefinedNotions.SignedNaturality.RigidFrame.exists_isRigidPath`: two rigid frames are joined.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {L L' L'' U U' U'' : Set (Fin d → Circle → S)}

/-- A family of disjoint smooth circles. -/
structure IsSmoothFamily (c : Fin d → Circle → S) : Prop where
  isCurveFamily : IsCurveFamily c
  contMDiff : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)

/-- A field of invertible matrices along the torus of `c`, smooth in the angles, with the chosen
values at the common points with the tori of the families `L` below and `U` above. -/
structure CrossingField (c : Fin d → Circle → S) (L U : Set (Fin d → Circle → S)) where
  /-- The field of matrices. -/
  matrix : (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ
  contDiff : ∀ i j, ContDiff ℝ ∞ fun φ : Fin d → ℝ => matrix (fun k => Circle.exp (φ k)) i j
  det_ne_zero : ∀ σ, (matrix σ).det ≠ 0
  lower : ∀ a ∈ L, ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ c),
    matrix (torusParam c x) = (crossingFrame a c x).2 1 1
  upper : ∀ b ∈ U, ∀ x ∈ torus (range ∘ c) ∩ torus (range ∘ b),
    matrix (torusParam c x) = (crossingFrame c b x).2 0 1

/-- The field at the end of the path of a rigid frame. -/
@[simps] def RigidFrame.field (R : RigidFrame c L U) : CrossingField c L U where
  matrix := R.path 1
  contDiff i j := (R.contDiff i j).comp (contDiff_const.prodMk contDiff_id)
  det_ne_zero := R.det_ne_zero 1
  lower a ha x hx := (R.lower a ha x hx).self_of_nhds 1
  upper b hb x hx := (R.upper b hb x hx).self_of_nhds 1

/-- A smooth path of such fields that does not move near the common points. -/
structure IsRigidPath (K : ℝ → CrossingField c L U) : Prop where
  contDiff : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) =>
    (K p.1).matrix (fun k => Circle.exp (p.2 k)) i j
  lower : ∀ a ∈ L, ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ c), ∀ᶠ σ in 𝓝 (torusParam c x),
    ∀ u, (K u).matrix σ = (K 0).matrix σ
  upper : ∀ b ∈ U, ∀ x ∈ torus (range ∘ c) ∩ torus (range ∘ b), ∀ᶠ σ in 𝓝 (torusParam c x),
    ∀ u, (K u).matrix σ = (K 0).matrix σ

namespace CrossingField

/-- The frame of a field. -/
def frame (A : CrossingField c L U) (x : SymmetricProductSpace S d) :
    (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  torusFrame c (torusParam c x) (A.matrix (torusParam c x))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  (A : CrossingField a L U) (B : CrossingField b L' U') (C : CrossingField c L'' U'')
  (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hc : IsSmoothFamily c)

/-- The framed tori of two fields. -/
@[simps] def tori (hab : Crosses a b) (hU : b ∈ U) (hL : a ∈ L') :
    FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b)) where
  frameα := A.frame
  frameβ := B.frame
  angle x := (crossingFrame a b x).1
  bijective_α _ _ := bijective_torusFrame ha.1 _ (A.det_ne_zero _)
  bijective_β _ _ := bijective_torusFrame hb.1 _ (B.det_ne_zero _)
  image_α _ hx := image_torusFrame ha.1 ha.2 A.det_ne_zero hx
  image_β _ hx := image_torusFrame hb.1 hb.2 B.det_ne_zero hx
  smooth_α _ _ hγ hm v := contMDiffOn_torusFrame ha.1 ha.2 A.contDiff hγ hm v
  smooth_β _ _ hγ hm v := contMDiffOn_torusFrame hb.1 hb.2 B.contDiff hγ hm v
  isGeneric _ hx := (isCrossingFrame ha.1 hb.1 hab hx).isGeneric
  rotation x hx v := by
    rw [frame, frame, A.upper b hU x hx, B.lower a hL x hx]
    exact (isCrossingFrame ha.1 hb.1 hab hx).rotation v

/-- The frames extend smoothly near each point. -/
theorem extendsLocally_tori (hab : Crosses a b) (hU : b ∈ U) (hL : a ∈ L') :
    (A.tori B ha hb hab hU hL).ExtendsLocally :=
  ⟨extendsLocallyAlong_torusFrame ha.1 ha.2 A.contDiff,
    extendsLocallyAlong_torusFrame hb.1 hb.2 B.contDiff⟩

variable (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c) (hUb : b ∈ U) (hUc : c ∈ U)
  (hLa : a ∈ L') (hUc' : c ∈ U') (hLa' : a ∈ L'') (hLb : b ∈ L'')

/-- The framed triple of three fields. -/
@[simps] def triple :
    FramedTriple (d := d) (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) where
  ab := A.tori B ha hb hab hUb hLa
  bc := B.tori C hb hc hbc hUc' hLb
  ac := A.tori C ha hc hac hUc hLa'
  frame_α _ _ := rfl
  frame_β _ _ := rfl
  frame_γ _ _ := rfl

/-- The frames extend smoothly near each point. -/
theorem extendsLocally_triple :
    (A.triple B C ha hb hc hab hbc hac hUb hUc hLa hUc' hLa' hLb).ExtendsLocally :=
  ⟨A.extendsLocally_tori B ha hb hab hUb hLa, B.extendsLocally_tori C hb hc hbc hUc' hLb,
    A.extendsLocally_tori C ha hc hac hUc hLa'⟩

end CrossingField

namespace RigidFrame

/-- A rigid frame is one for fewer families. -/
@[simps] def mono (R : RigidFrame c L U) (hL : L' ⊆ L) (hU : U' ⊆ U) : RigidFrame c L' U' where
  path := R.path
  contDiff := R.contDiff
  det_ne_zero := R.det_ne_zero
  start := R.start
  lower a ha := R.lower a (hL ha)
  upper b hb := R.upper b (hU hb)

omit [RiemannSurface S] [Nonempty S] in
/-- **Two rigid frames are joined.** -/
theorem exists_isRigidPath (R R' : RigidFrame c L U) :
    ∃ K : ℝ → CrossingField c L U, IsRigidPath K ∧ K 0 = R.field ∧ K 1 = R'.field := by
  have hu : ∀ u σ, IsUnit (R.path u σ).det := fun u σ => (R.det_ne_zero u σ).isUnit
  have hs : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) =>
      (R.path 1 (fun k => Circle.exp (p.2 k)) * ((R.path p.1 fun k => Circle.exp (p.2 k))⁻¹ *
        R'.path p.1 fun k => Circle.exp (p.2 k))) i j :=
    contDiff_mul_entries (fun i j => (R.contDiff i j).comp (contDiff_const.prodMk contDiff_snd))
      (contDiff_mul_entries (CR.contDiff_matrix_inv R.contDiff fun p => R.det_ne_zero _ _)
        R'.contDiff)
  have hn : ∀ {σ}, (∀ t, R.path t σ = R'.path t σ) → ∀ u,
      R.path 1 σ * ((R.path u σ)⁻¹ * R'.path u σ) = R.path 1 σ := fun {σ} h u => by
    rw [← h, Matrix.nonsing_inv_mul _ (hu u σ), mul_one]
  have hl : ∀ a ∈ L, ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ c), ∀ᶠ σ in 𝓝 (torusParam c x),
      ∀ t, R.path t σ = R'.path t σ := fun a ha x hx => by
    filter_upwards [R.lower a ha x hx, R'.lower a ha x hx] with σ h h' t
    rw [h, h']
  have hr : ∀ b ∈ U, ∀ x ∈ torus (range ∘ c) ∩ torus (range ∘ b), ∀ᶠ σ in 𝓝 (torusParam c x),
      ∀ t, R.path t σ = R'.path t σ := fun b hb x hx => by
    filter_upwards [R.upper b hb x hx, R'.upper b hb x hx] with σ h h' t
    rw [h, h']
  have h0 : ∀ σ, R.path 1 σ * ((R.path 0 σ)⁻¹ * R'.path 0 σ) = R.path 1 σ := fun σ => by
    rw [R.start, R'.start, inv_one, one_mul, mul_one]
  refine ⟨fun u =>
    { matrix := fun σ => R.path 1 σ * ((R.path u σ)⁻¹ * R'.path u σ)
      contDiff := fun i j => (hs i j).comp (contDiff_const.prodMk contDiff_id)
      det_ne_zero := fun σ => by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact mul_ne_zero (R.det_ne_zero 1 σ)
          (mul_ne_zero (inv_ne_zero (R.det_ne_zero u σ)) (R'.det_ne_zero u σ))
      lower := fun a ha x hx => (hn (hl a ha x hx).self_of_nhds u).trans
        (R.field.lower a ha x hx)
      upper := fun b hb x hx => (hn (hr b hb x hx).self_of_nhds u).trans
        (R.field.upper b hb x hx) }, ⟨hs, fun a ha x hx => ?_, fun b hb x hx => ?_⟩, ?_, ?_⟩
  · filter_upwards [hl a ha x hx] with σ h u
    exact (hn h u).trans (h0 σ).symm
  · filter_upwards [hr b hb x hx] with σ h u
    exact (hn h u).trans (h0 σ).symm
  · simp only [h0]
    rfl
  · simp only [Matrix.mul_nonsing_inv_cancel_left _ _ (hu 1 _)]
    rfl

end RigidFrame

end RefinedNotions.SignedNaturality

end
