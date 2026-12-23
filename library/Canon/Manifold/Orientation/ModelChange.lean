/-
Orientations of a manifold charted over another model space.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Manifold.ModelChangeEuclidean

/-!
# Orientations and changes of model space

An orientation of a manifold `M` gives an orientation of the same manifold charted over another
model space, `Manifold.ModelChange ψ M h`: the pull-back along the identity map.

## Main definitions

* `Manifold.ModelChange.orientation hψ hψ' o`: the orientation of `ModelChange ψ M h` that
  corresponds to the orientation `o` of `M`.
* `Manifold.ProdOverHalfSpace.orientation`, `Manifold.RealProdOverHalfSpace.orientation`,
  `Manifold.OverEuclidean.orientation`, `Manifold.OverHalfSpace.orientation`: the same for the
  changes between the Euclidean models.

## Main results

* `Manifold.ModelChange.preserves_equiv`, `Manifold.ModelChange.preserves_equiv_symm`: the
  identity map preserves orientation in both directions.
* `Manifold.ModelChange.eq_orientation_of_preserves`: this determines the orientation.
* `Manifold.ModelChange.preservesAt_equiv_comp_iff`,
  `Manifold.ModelChange.preservesAt_comp_equiv_symm_iff` and their global forms: a map into or
  out of `M` preserves (or reverses) orientation exactly when it does so as a map into or out of
  `ModelChange ψ M h`.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

namespace ModelChange

variable {ψ : OpenPartialHomeomorph H H'} {h : ∀ x : M, chartAt H x x ∈ ψ.source}

/-- The orientation of `ModelChange ψ M h` that corresponds to the orientation `o` of `M`: the
identity map carries one to the other. -/
def orientation [FiniteDimensional ℝ E'] (hψ : ContMDiffOn I I' 1 ψ ψ.source)
    (hψ' : ContMDiffOn I' I 1 ψ.symm ψ.target) [IsManifold I' 1 (ModelChange ψ M h)]
    (o : Orientation I M) : Orientation I' (ModelChange ψ M h) :=
  o.comap (diffeomorph I I' hψ hψ' M h).symm (diffeomorph I I' hψ hψ' M h).symm.contMDiff
    fun x => ((diffeomorph I I' hψ hψ' M h).symm.isLocalDiffeomorph x).bijective_mfderiv
      one_ne_zero

variable [FiniteDimensional ℝ E'] (hψ : ContMDiffOn I I' 1 ψ ψ.source)
  (hψ' : ContMDiffOn I' I 1 ψ.symm ψ.target) [IsManifold I' 1 (ModelChange ψ M h)]

/-- The identity map from `ModelChange ψ M h` to `M` preserves orientation. -/
theorem preserves_equiv_symm (o : Orientation I M) :
    (orientation hψ hψ' o).Preserves o (equiv ψ M h).symm :=
  Orientation.preserves_comap o _ _ _

/-- The identity map from `M` to `ModelChange ψ M h` preserves orientation. -/
theorem preserves_equiv (o : Orientation I M) :
    o.Preserves (orientation hψ hψ' o) (equiv ψ M h) := by
  intro x
  have hid : (orientation hψ hψ' o).PreservesAt (orientation hψ hψ' o)
      (equiv ψ M h ∘ (equiv ψ M h).symm) (equiv ψ M h x) :=
    (orientation hψ hψ' o).preservesAt_id _
  exact Orientation.PreservesAt.of_comp_right (preserves_equiv_symm hψ hψ' o (equiv ψ M h x)) hid
    ((diffeomorph I I' hψ hψ' M h).mdifferentiable one_ne_zero _)
    ((diffeomorph I I' hψ hψ' M h).symm.mdifferentiable one_ne_zero _)

/-- The orientation of `ModelChange ψ M h` is determined by the orientation of `M`: it is the
only one that the identity map carries to it. -/
theorem eq_orientation_of_preserves {o : Orientation I M}
    {o' : Orientation I' (ModelChange ψ M h)} (ho : o'.Preserves o (equiv ψ M h).symm) :
    o' = orientation hψ hψ' o :=
  ho.eq_left (preserves_equiv_symm hψ hψ' o)

/-- Reversing the orientation of `M` reverses the orientation of `ModelChange ψ M h`. -/
theorem orientation_neg (o : Orientation I M) :
    orientation hψ hψ' (-o) = -orientation hψ hψ' o :=
  (eq_orientation_of_preserves hψ hψ'
    (Orientation.preserves_neg_neg_iff.2 (preserves_equiv_symm hψ hψ' o))).symm

section Maps

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {X : Type*} [TopologicalSpace X] [ChartedSpace G X]
  [IsManifold J 1 X] {o : Orientation I M} {oX : Orientation J X}

/-- A map into `M` that is differentiable at `x` preserves orientation at `x` exactly when it
does so as a map into `ModelChange ψ M h`. -/
theorem preservesAt_equiv_comp_iff {c : X → M} {x : X} (hc : MDifferentiableAt J I c x) :
    oX.PreservesAt (orientation hψ hψ' o) (fun y => equiv ψ M h (c y)) x ↔
      oX.PreservesAt o c x := by
  have hΦ : MDifferentiableAt I I' (equiv ψ M h) (c x) :=
    (diffeomorph I I' hψ hψ' M h).mdifferentiable one_ne_zero (c x)
  have hΦ' : MDifferentiableAt I' I (equiv ψ M h).symm (equiv ψ M h (c x)) :=
    (diffeomorph I I' hψ hψ' M h).symm.mdifferentiable one_ne_zero _
  constructor
  · intro hx
    exact Orientation.PreservesAt.comp (o' := orientation hψ hψ' o) (g := (equiv ψ M h).symm)
      (f := fun y => equiv ψ M h (c y)) (preserves_equiv_symm hψ hψ' o (equiv ψ M h (c x))) hx
      hΦ' (hΦ.comp x hc)
  · intro hx
    exact Orientation.PreservesAt.comp (o' := o) (g := equiv ψ M h) (f := c)
      (preserves_equiv hψ hψ' o (c x)) hx hΦ hc

/-- A differentiable map into `M` preserves orientation exactly when it does so as a map into
`ModelChange ψ M h`. -/
theorem preserves_equiv_comp_iff {c : X → M} (hc : MDifferentiable J I c) :
    oX.Preserves (orientation hψ hψ' o) (fun y => equiv ψ M h (c y)) ↔ oX.Preserves o c :=
  forall_congr' fun x => preservesAt_equiv_comp_iff hψ hψ' (hc x)

/-- A differentiable map into `M` reverses orientation exactly when it does so as a map into
`ModelChange ψ M h`. -/
theorem reverses_equiv_comp_iff {c : X → M} (hc : MDifferentiable J I c) :
    oX.Reverses (orientation hψ hψ' o) (fun y => equiv ψ M h (c y)) ↔ oX.Reverses o c := by
  unfold Orientation.Reverses
  rw [← orientation_neg]
  exact preserves_equiv_comp_iff hψ hψ' hc

/-- A map out of `M` that is differentiable at `x` preserves orientation at `x` exactly when it
does so as a map out of `ModelChange ψ M h`. -/
theorem preservesAt_comp_equiv_symm_iff {f : M → X} {x : M} (hf : MDifferentiableAt I J f x) :
    (orientation hψ hψ' o).PreservesAt oX (fun y => f ((equiv ψ M h).symm y)) (equiv ψ M h x) ↔
      o.PreservesAt oX f x := by
  have hΦ : MDifferentiableAt I I' (equiv ψ M h) x :=
    (diffeomorph I I' hψ hψ' M h).mdifferentiable one_ne_zero x
  have hΦ' : MDifferentiableAt I' I (equiv ψ M h).symm (equiv ψ M h x) :=
    (diffeomorph I I' hψ hψ' M h).symm.mdifferentiable one_ne_zero _
  constructor
  · intro hx
    exact Orientation.PreservesAt.comp (o' := orientation hψ hψ' o)
      (g := fun y => f ((equiv ψ M h).symm y)) (f := equiv ψ M h) hx (preserves_equiv hψ hψ' o x)
      (MDifferentiableAt.comp (equiv ψ M h x) (g := f) (f := (equiv ψ M h).symm) hf hΦ') hΦ
  · intro hx
    exact Orientation.PreservesAt.comp (o' := o) (g := f) (f := (equiv ψ M h).symm) hx
      (preserves_equiv_symm hψ hψ' o (equiv ψ M h x)) hf hΦ'

/-- A differentiable map out of `M` preserves orientation exactly when it does so as a map out
of `ModelChange ψ M h`. -/
theorem preserves_comp_equiv_symm_iff {f : M → X} (hf : MDifferentiable I J f) :
    (orientation hψ hψ' o).Preserves oX (fun y => f ((equiv ψ M h).symm y)) ↔
      o.Preserves oX f :=
  (equiv ψ M h).symm.forall_congr fun {y} =>
    preservesAt_comp_equiv_symm_iff hψ hψ' (hf ((equiv ψ M h).symm y))

end Maps

end ModelChange

/-- The orientation of `ProdOverHalfSpace m P` that corresponds to an orientation of `P`. -/
abbrev ProdOverHalfSpace.orientation (m : ℕ) {P : Type*} [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) P]
    [IsManifold ((𝓡∂ 1).prod (𝓡 m)) 1 P] (o : Orientation ((𝓡∂ 1).prod (𝓡 m)) P) :
    Orientation (𝓡∂ (m + 1)) (ProdOverHalfSpace m P) :=
  ModelChange.orientation (contMDiffOn_halfSpaceProdHomeomorph m 1 _)
    (contMDiffOn_halfSpaceProdHomeomorph_symm m 1 _) o

/-- The orientation of `RealProdOverHalfSpace m P` that corresponds to an orientation of `P`. -/
abbrev RealProdOverHalfSpace.orientation (m : ℕ) {P : Type*} [TopologicalSpace P]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) P]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) 1 P] (o : Orientation (𝓘(ℝ, ℝ).prod (𝓡 m)) P) :
    Orientation (𝓡∂ (m + 1)) (RealProdOverHalfSpace m P) :=
  ModelChange.orientation (contMDiffOn_realProdHalfSpace m 1)
    (contMDiffOn_realProdHalfSpace_symm m 1) o

/-- The orientation of `OverEuclidean m M` that corresponds to an orientation of `M`. -/
abbrev OverEuclidean.orientation (m : ℕ) [NeZero m] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace m) M] [BoundarylessManifold (𝓡∂ m) M]
    [IsManifold (𝓡∂ m) 1 M] (o : Orientation (𝓡∂ m) M) : Orientation (𝓡 m) (OverEuclidean m M) :=
  ModelChange.orientation (contMDiffOn_halfSpaceInterior m 1)
    (contMDiffOn_halfSpaceInterior_symm m 1) o

/-- The orientation of `OverHalfSpace m M` that corresponds to an orientation of `M`. -/
abbrev OverHalfSpace.orientation (m : ℕ) [NeZero m] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) 1 M]
    (o : Orientation (𝓡 m) M) : Orientation (𝓡∂ m) (OverHalfSpace m M) :=
  ModelChange.orientation (contMDiffOn_expChart m 1) (contMDiffOn_expChart_symm m 1) o

end Manifold
