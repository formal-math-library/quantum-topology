/-
Connections that agree at the points of an open set.
-/
import Canon.Lemmas.Manifold.Pontryagin.ConnectionIndependence
import Canon.Lemmas.Manifold.Pontryagin.Cutoff
import Canon.Lemmas.Manifold.Pontryagin.DataConnection

/-!
# Replacing a connection by a flat one

Two connections agree at a point if they have the same derivatives there of all vector fields; it
suffices that they have the same derivatives of the fields of a frame.  If tangent data are flat on
an open set `O` and their connection agrees with a given one off a closed subset `A` of `O`, then
the given connection can be replaced on `A` by that of the data, and the Pontryagin form of the new
one is that of the old one off `A`, and zero on `A`.

## Main definitions

* `Manifold.ConnectionsAgreeAt cov cov' x`.

## Main results

* `Manifold.ConnectionsAgreeAt.of_frame`: connections that agree on the fields of a frame.
* `Manifold.exists_connection_flattened`: a connection made flat on a closed set.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) W]
  [IsManifold boundingCorners ∞ W]
  (cov cov' : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x))

/-- The vector field `s` is differentiable at the point `x`. -/
abbrev IsDifferentiableFieldAt (s : (y : W) → TangentSpace boundingCorners y) (x : W) : Prop :=
  MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
    (fun y => Bundle.TotalSpace.mk' BoundingModel y (s y)) x

/-- Two connections agree at `x`: every vector field has the same covariant derivatives there. -/
def ConnectionsAgreeAt (x : W) : Prop :=
  ∀ s : (y : W) → TangentSpace boundingCorners y, IsDifferentiableFieldAt s x → cov s x = cov' s x

variable {cov cov'}

/-- Connections agree at a point if they have the same derivatives of the fields of a frame. -/
theorem ConnectionsAgreeAt.of_frame {ι : Type*} {x : W}
    {s : ι → (y : W) → TangentSpace boundingCorners y}
    (hs : ∀ i, IsDifferentiableFieldAt (s i) x)
    (hb : Submodule.span ℝ (range fun i => (s i x : BoundingModel)) = ⊤)
    (h : ∀ i, cov (s i) x = cov' (s i) x) : ConnectionsAgreeAt cov cov' x := by
  intro σ hσ
  have hd (σ : (y : W) → TangentSpace boundingCorners y) (hσ : IsDifferentiableFieldAt σ x) :
      cov.difference cov' x (σ x) = cov σ x - cov' σ x :=
    IsCovariantDerivativeOn.difference_apply cov.isCovariantDerivativeOnUniv
      cov'.isCovariantDerivativeOnUniv (mem_univ x) hσ
  have h0 : ∀ v : BoundingModel, cov.difference cov' x v = 0 := fun v => by
    have hv : v ∈ Submodule.span ℝ (range fun i => (s i x : BoundingModel)) := hb ▸ trivial
    induction hv using Submodule.span_induction with
    | mem _ h' =>
      obtain ⟨i, rfl⟩ := h'
      exact (hd (s i) (hs i)).trans (sub_eq_zero.2 (h i))
    | zero => exact map_zero _
    | add a b _ _ ha hb => exact (map_add _ _ _).trans (by rw [ha, hb, add_zero])
    | smul c a _ ha => exact (map_smul _ _ _).trans (by rw [ha, smul_zero])
  exact sub_eq_zero.1 ((hd σ hσ).symm.trans (h0 (σ x)))

/-- Agreement at a point is symmetric. -/
theorem ConnectionsAgreeAt.symm {x : W} (h : ConnectionsAgreeAt cov cov' x) :
    ConnectionsAgreeAt cov' cov x := fun s hs => (h s hs).symm

variable [T2Space W]

/-- Connections that agree on an open set have the same Pontryagin form there. -/
theorem pontryaginForm_eq_of_agree
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivative cov' ∞) {O : Set W} (hO : IsOpen O)
    (h : ∀ x ∈ O, ConnectionsAgreeAt cov cov' x) {x : W} (hx : x ∈ O) :
    pontryaginForm cov x = pontryaginForm cov' x := by
  refine sub_eq_zero.1 (pontryaginForm_sub_eq_zero hcov' hcov hO.isClosed_compl
    (fun c y hy hyO => ?_) fun h' => h' hx)
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun v => ?_
  rw [connectionForm_eq cov hy, connectionForm_eq cov' hy,
    h y (not_not.1 hyO) _ (mdifferentiableAt_coordField hy v)]

variable [CompactSpace W] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- **A connection made flat on a closed set.**  If the connection `cov` agrees off the closed set
`A`, on an open set around it, with the connection of data that are flat there, then some connection
agrees with `cov` off `A` and with the data on the open set, and its Pontryagin form is zero on
`A`. -/
theorem exists_connection_flattened
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (D : TangentData boundingCorners W F) {A O : Set W} (hA : IsClosed A) (hO : IsOpen O)
    (hAO : A ⊆ O) (h0 : ∀ x ∈ O, D.form x = 0)
    (h : ∀ x ∈ O \ A, ConnectionsAgreeAt cov D.connection x) :
    ∃ cov' : CovariantDerivative boundingCorners BoundingModel
        (fun x : W => TangentSpace boundingCorners x),
      CovariantDerivative.ContMDiffCovariantDerivative cov' ∞ ∧
      (∀ x ∉ A, ConnectionsAgreeAt cov' cov x) ∧
      (∀ x ∈ O, ConnectionsAgreeAt cov' D.connection x) ∧
      (∀ x ∉ A, pontryaginForm cov' x = pontryaginForm cov x) ∧
      ∀ x ∈ A, pontryaginForm cov' x = 0 := by
  obtain ⟨f, hf, hfO, hf1⟩ := exists_contMDiff_cutoff (I := boundingCorners) hA hO hAO
  have hD := D.contMDiffCovariantDerivative_connection
  have hc := CovariantDerivative.ContMDiffCovariantDerivative.affineCombination D.connection cov hf
    hD hcov
  have h1 (x : W) (hx : x ∈ A) : f x = 1 := hf1.self_of_nhdsSet x hx
  have h2 (x : W) (hx : x ∉ O) : f x = 0 := by
    by_contra h'
    exact hx (hfO (subset_tsupport f h'))
  have hoff (x : W) (hx : x ∉ A) : ConnectionsAgreeAt
      (CovariantDerivative.affineCombination D.connection cov f) cov x := fun s hs => by
    show f x • D.connection s x + (1 - f x) • cov s x = cov s x
    by_cases hxO : x ∈ O
    · rw [h x ⟨hxO, hx⟩ s hs, ← add_smul, add_sub_cancel, one_smul]
    · rw [h2 x hxO, zero_smul, sub_zero, one_smul, zero_add]
  have hon (x : W) (hx : x ∈ O) : ConnectionsAgreeAt
      (CovariantDerivative.affineCombination D.connection cov f) D.connection x := fun s hs => by
    by_cases hxA : x ∈ A
    · show f x • D.connection s x + (1 - f x) • cov s x = D.connection s x
      rw [h1 x hxA, one_smul, sub_self, zero_smul, add_zero]
    · exact (hoff x hxA s hs).trans (h x ⟨hx, hxA⟩ s hs)
  exact ⟨_, hc, hoff, hon, fun x hx => pontryaginForm_eq_of_agree hc hcov hA.isOpen_compl hoff hx,
    fun x hx => (pontryaginForm_eq_of_agree hc hD hO hon (hAO hx)).trans
      ((D.pontryaginForm_connection x).trans (h0 x (hAO hx)))⟩

end Manifold

end
