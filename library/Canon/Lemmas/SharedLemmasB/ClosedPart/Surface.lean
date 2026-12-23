import Canon.Bordism.Category
import Canon.Bordism.OpenClosed.Category
import Canon.Manifold.Orientation.ModelChange

/-!
# Surfaces with boundary as surfaces with corners

A surface with boundary is a surface with corners without corner points. This file reads closed
oriented curves as compact oriented curves and the bordisms between them as open-closed cobordisms.

## Main definitions

* `SharedLemmasB.ClosedPart.OverQuarter W`: a surface with boundary with charts in the quarter plane.
* `SharedLemmasB.ClosedPart.curve M`: a closed oriented curve as a compact oriented curve.
* `SharedLemmasB.ClosedPart.cobordism W`: a bordism as an open-closed cobordism.
-/

open Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.ClosedPart

/-- The half plane as an open part of the quarter plane: the first coordinate is kept and the
exponential is applied to the second. -/
def quarterChart : OpenPartialHomeomorph (EuclideanHalfSpace 2)
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) :=
  (halfSpaceProdHomeomorph 1).symm.toOpenPartialHomeomorph ≫ₕ
    (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod (EuclideanHalfSpace.expChart 1)

/-- The embedding of the half plane is defined everywhere. -/
theorem mem_source_quarterChart (x : EuclideanHalfSpace 2) : x ∈ quarterChart.source :=
  ⟨mem_univ _, mem_univ _, mem_univ _⟩

/-- The embedding of the half plane in the quarter plane is smooth. -/
theorem contMDiffOn_quarterChart (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ 2) quarterPlane k quarterChart quarterChart.source := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun y : EuclideanSpace ℝ (Fin 2) =>
      ((WithLp.toLp 2 fun _ => y.ofLp 0 : EuclideanSpace ℝ (Fin 1)),
        (WithLp.toLp 2 fun _ => Real.exp (y.ofLp 1) : EuclideanSpace ℝ (Fin 1))))
    quarterChart.continuousOn ?_ (subset_univ _) fun x _ => ?_
  · refine ContDiff.contDiffOn (ContDiff.prodMk ?_ ?_)
    · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2
    · exact contDiff_piLp' 2 fun _ => (contDiff_piLp_apply 2).exp
  · refine Prod.ext rfl ?_
    ext i
    rw [Subsingleton.elim i 0]
    rfl

/-- The inverse of the embedding of the half plane in the quarter plane is smooth. -/
theorem contMDiffOn_quarterChart_symm (k : WithTop ℕ∞) :
    ContMDiffOn quarterPlane (𝓡∂ 2) k quarterChart.symm quarterChart.target := by
  refine contMDiffOn_of_model_eq
    (U := {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | 0 < p.2 0})
    (Φ := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      (WithLp.toLp 2 ![p.1.ofLp 0, Real.log (p.2.ofLp 0)] : EuclideanSpace ℝ (Fin 2)))
    quarterChart.symm.continuousOn ?_ ?_ fun x _ => ?_
  · refine contDiffOn_piLp' 2 fun i => ?_
    fin_cases i
    · exact ((contDiff_piLp_apply 2).comp contDiff_fst).contDiffOn
    · exact ((contDiff_piLp_apply 2).comp contDiff_snd).contDiffOn.log fun p hp => ne_of_gt hp
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.1.2
  · ext i
    fin_cases i
    · rfl
    · rfl

/-- A surface with boundary, with charts in the quarter plane. -/
abbrev OverQuarter (W : Type*) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W] :
    Type _ :=
  ModelChange quarterChart W fun _ => mem_source_quarterChart _

section Surface

variable (W : Type*) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]

instance {k : WithTop ℕ∞} [IsManifold (𝓡∂ 2) k W] : IsManifold quarterPlane k (OverQuarter W) :=
  ModelChange.isManifold (𝓡∂ 2) quarterPlane (contMDiffOn_quarterChart k)
    (contMDiffOn_quarterChart_symm k) W _

/-- The identity of a surface with boundary, as a diffeomorphism between its two atlases. -/
def toQuarter [IsManifold (𝓡∂ 2) ∞ W] : W ≃ₘ^∞⟮𝓡∂ 2, quarterPlane⟯ OverQuarter W :=
  ModelChange.diffeomorph (𝓡∂ 2) quarterPlane (contMDiffOn_quarterChart ∞)
    (contMDiffOn_quarterChart_symm ∞) W _

/-- A surface with boundary has no corner points. -/
theorem not_isCornerPoint (w : OverQuarter W) : ¬IsCornerPoint w := by
  intro h
  have h₁ : (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) w w).2.1 0 = 0 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => p.2 0) h
  have h₂ := (quarterChart.map_source (mem_source_quarterChart (chartAt (EuclideanHalfSpace 2)
    (M := W) w w))).1.2
  exact h₂.ne' h₁

end Surface

variable {M N : BordismB.ClosedOrientedManifold 1}

/-- A closed oriented curve as a compact oriented curve. -/
def curve (M : BordismB.ClosedOrientedManifold 1) : CompactOrientedCurve :=
  haveI : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 1)) M.carrier
  { carrier := OverHalfSpace 1 M.carrier
    orientation := OverHalfSpace.orientation 1 M.orientation }

/-- The identity of a closed curve, as a diffeomorphism onto the compact curve. -/
def toCurve (M : BordismB.ClosedOrientedManifold 1) :
    M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡∂ 1⟯ (curve M).carrier :=
  OverHalfSpace.diffeomorph 1 M.carrier ∞

/-- The closed curve and the compact curve have the same orientation. -/
theorem preserves_toCurve_symm (M : BordismB.ClosedOrientedManifold 1) :
    (curve M).orientation.Preserves M.orientation (toCurve M).symm :=
  ModelChange.preserves_equiv_symm (contMDiffOn_expChart 1 1) (contMDiffOn_expChart_symm 1 1)
    M.orientation

/-- The orientation of a surface with boundary, for its charts in the quarter plane. -/
def quarterOrientation {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
    [IsManifold (𝓡∂ 2) ∞ W] (o : Manifold.Orientation (𝓡∂ 2) W) :
    Manifold.Orientation quarterPlane (OverQuarter W) :=
  ModelChange.orientation (contMDiffOn_quarterChart 1) (contMDiffOn_quarterChart_symm 1) o

/-- The two atlases of a surface with boundary have the same orientation. -/
theorem preserves_toQuarter {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
    [IsManifold (𝓡∂ 2) ∞ W] (o : Manifold.Orientation (𝓡∂ 2) W) :
    o.Preserves (quarterOrientation o) (toQuarter W) :=
  ModelChange.preserves_equiv (contMDiffOn_quarterChart 1) (contMDiffOn_quarterChart_symm 1) o

section Collar

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] {o : Manifold.Orientation (𝓡∂ 2) W}
  {c : EuclideanHalfSpace 1 × M.carrier → W}

/-- A collar in a surface with boundary, read in the surface with corners. -/
def quarterCollar (c : EuclideanHalfSpace 1 × M.carrier → W)
    (p : EuclideanHalfSpace 1 × (curve M).carrier) : OverQuarter W :=
  toQuarter W (c (p.1, (toCurve M).symm p.2))

/-- The half line times the compact curve is the half line times the closed curve. -/
def collarDomain (M : BordismB.ClosedOrientedManifold 1) :
    (EuclideanHalfSpace 1 × (curve M).carrier) ≃ₘ^∞⟮quarterPlane, (𝓡∂ 1).prod (𝓡 1)⟯
      (EuclideanHalfSpace 1 × M.carrier) :=
  (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr (toCurve M).symm

/-- The two half lines times a curve have the same orientation. -/
theorem preserves_collarDomain (M : BordismB.ClosedOrientedManifold 1) :
    (BordismB.halfLine.prod (curve M).orientation).Preserves
      (BordismB.halfLine.prod M.orientation) (collarDomain M) :=
  (Manifold.Orientation.preserves_diffeomorph_refl _).prodMap (preserves_toCurve_symm M)
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).mdifferentiable (by simp))
    ((toCurve M).symm.mdifferentiable (by simp))

/-- A collar stays a local diffeomorphism. -/
theorem isLocalDiffeomorph_quarterCollar (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) :
    IsLocalDiffeomorph quarterPlane quarterPlane ∞ (quarterCollar c) := fun p =>
  IsLocalDiffeomorphAt.comp quarterPlane (OverQuarter W)
    (IsLocalDiffeomorphAt.comp (𝓡∂ 2) W ((collarDomain M).isLocalDiffeomorph p) (hc _))
    ((toQuarter W).isLocalDiffeomorph _)

/-- A collar which preserves orientation does so in the surface with corners. -/
theorem preserves_quarterCollar (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c)
    (h : (BordismB.halfLine.prod M.orientation).Preserves o c) :
    (BordismB.halfLine.prod (curve M).orientation).Preserves (quarterOrientation o)
      (quarterCollar c) := by
  have h₁ := preserves_collarDomain M
  intro p
  exact Manifold.Orientation.PreservesAt.comp (preserves_toQuarter o _)
    (Manifold.Orientation.PreservesAt.comp (h _) (h₁ p) ((hc _).mdifferentiableAt (by simp))
      ((collarDomain M).mdifferentiable (by simp) p))
    ((toQuarter W).mdifferentiable (by simp) _)
    (((hc _).mdifferentiableAt (by simp)).comp p ((collarDomain M).mdifferentiable (by simp) p))

/-- A collar which reverses orientation does so in the surface with corners. -/
theorem reverses_quarterCollar (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c)
    (h : (BordismB.halfLine.prod M.orientation).Reverses o c) :
    (BordismB.halfLine.prod (curve M).orientation).Reverses (quarterOrientation o)
      (quarterCollar c) := by
  have h₁ : quarterOrientation (-o) = -quarterOrientation o := ModelChange.orientation_neg _ _ o
  unfold Manifold.Orientation.Reverses
  rw [← h₁]
  exact preserves_quarterCollar hc h

end Collar

/-- A bordism between closed oriented curves as an open-closed cobordism between them: the same
surface with the same ends. -/
def cobordism (W : BordismB M N) : OpenClosedBordism (curve M) (curve N) where
  carrier := OverQuarter W.carrier
  orientation := quarterOrientation W.orientation
  inEnd x := quarterCollar W.inCollar (halfLineMk 0, x)
  outEnd y := quarterCollar W.outCollar (halfLineMk 0, y)
  exists_collars :=
    ⟨quarterCollar W.inCollar, quarterCollar W.outCollar,
      ⟨isLocalDiffeomorph_quarterCollar W.isLocalDiffeomorph_inCollar,
        fun _ _ h => (collarDomain M).injective (W.injective_inCollar h),
        preserves_quarterCollar W.isLocalDiffeomorph_inCollar W.preserves_inCollar, fun _ => rfl⟩,
      ⟨isLocalDiffeomorph_quarterCollar W.isLocalDiffeomorph_outCollar,
        fun _ _ h => (collarDomain N).injective (W.injective_outCollar h),
        reverses_quarterCollar W.isLocalDiffeomorph_outCollar W.reverses_outCollar, fun _ => rfl⟩,
      disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
        disjoint_left.1 W.disjoint_range ⟨_, hp⟩ ⟨_, hq⟩⟩
  corner_mem w hw := (not_isCornerPoint W.carrier w hw).elim

end SharedLemmasB.ClosedPart
