/-
Renumbering a positive ordering of a simplex.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.ShortProofs.TuraevViro.ClosedValues.FundamentalCycle
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering

/-!
# Renumbering a positive ordering

Renumbering the vertices of a simplex by a permutation `σ` changes the barycentric coordinates by
an affine map of determinant `sign σ`, so it turns an ordering that is positive over a map into one
that is positive for the orientation, or for the opposite one when `σ` is odd.

## Main results

* `TriangulationB.IsPositiveOrderingOver.comp_perm`
-/

open Set Module ShortProofs.TVClosedValues
open scoped Manifold

noncomputable section

namespace TriangulationB

variable {d : ℕ}

/-- The renumbering `σ` read on the coordinates of the open simplex, as a map of `ℝᵈ`. -/
def renumberCoordinates (σ : Equiv.Perm (Fin (d + 1))) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  permVertex σ.symm 0 + (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ
    (fun j => permVertex σ.symm j.succ - permVertex σ.symm 0) y

/-- The derivative of the renumbering has determinant `sign σ`. -/
theorem det_fderiv_renumberCoordinates (σ : Equiv.Perm (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det
        (fun j => fderiv ℝ (renumberCoordinates σ) x (EuclideanSpace.single j (1 : ℝ))) =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  have h := (((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ
    (fun j => permVertex σ.symm j.succ - permVertex σ.symm 0)).toContinuousLinearMap.hasFDerivAt
      (x := x)).const_add (permVertex σ.symm 0)
  rw [show fderiv ℝ (renumberCoordinates σ) x = _ from h.fderiv]
  refine Eq.trans (congrArg _ (funext fun j => ?_))
    ((det_permVertex_sub σ.symm).trans (by rw [Equiv.Perm.sign_symm]))
  show (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ _ (EuclideanSpace.single j (1 : ℝ)) = _
  rw [show EuclideanSpace.single j (1 : ℝ) = (EuclideanSpace.basisFun (Fin d) ℝ).toBasis j by simp,
    Basis.constr_basis]

/-- The renumbering is differentiable. -/
theorem differentiable_renumberCoordinates (σ : Equiv.Perm (Fin (d + 1))) :
    Differentiable ℝ (renumberCoordinates σ) := fun _ =>
  ((((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ
    (fun j => permVertex σ.symm j.succ - permVertex σ.symm 0)).toContinuousLinearMap.hasFDerivAt
      ).const_add _).differentiableAt

/-- The renumbering carries barycentric coordinates to permuted ones. -/
theorem renumberCoordinates_apply (σ : Equiv.Perm (Fin (d + 1))) (t : openSimplex d) (i : Fin d) :
    renumberCoordinates σ t.1 i = stdSimplex.map σ (barycentric t) i.succ := by
  rw [map_perm_apply, renumberCoordinates, Basis.constr_apply_fintype]
  simp only [PiLp.add_apply, Basis.equivFun_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, PiLp.sub_apply, smul_eq_mul]
  simp only [show ∀ j, ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.repr t.1) j = t.1 j from
    fun j => by simp]
  refine Fin.cases ?_ (fun k => ?_) (σ.symm i.succ) (motive := fun m =>
    ((if m = 0 then (1 : ℝ) else 0) + ∑ j, t.1 j * ((if m = j.succ then (1 : ℝ) else 0) -
      if m = 0 then 1 else 0)) = barycentric t m)
  · show _ = 1 - ∑ j, t.1 j
    simp [(Fin.succ_ne_zero _).symm, sub_eq_add_neg]
  · show _ = t.1 k
    simp [Fin.succ_ne_zero, Fin.succ_inj]

/-- The renumbering as a map of the open simplex. -/
def renumberOpenSimplex (σ : Equiv.Perm (Fin (d + 1))) (t : openSimplex d) : openSimplex d :=
  ⟨renumberCoordinates σ t.1, fun i => by
    rw [renumberCoordinates_apply, map_perm_apply]
    exact barycentric_pos t _, by
    simp only [renumberCoordinates_apply]
    have h := stdSimplex.sum_eq_one (stdSimplex.map σ (barycentric t))
    rw [Fin.sum_univ_succ] at h
    have h0 : 0 < stdSimplex.map σ (barycentric t) 0 := by
      rw [map_perm_apply]
      exact barycentric_pos t _
    linarith⟩

/-- The barycentric coordinates after renumbering. -/
theorem barycentric_renumberOpenSimplex (σ : Equiv.Perm (Fin (d + 1))) (t : openSimplex d) :
    barycentric (renumberOpenSimplex σ t) = stdSimplex.map σ (barycentric t) := by
  refine stdSimplex.ext (funext fun m => Fin.cases ?_ (fun i => renumberCoordinates_apply σ t i) m)
  show 1 - ∑ i, renumberCoordinates σ t.1 i = _
  simp only [renumberCoordinates_apply]
  have h := stdSimplex.sum_eq_one (stdSimplex.map σ (barycentric t))
  rw [Fin.sum_univ_succ] at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {π : M → X}
  {o : Manifold.Orientation I M}

/-- An ordering that is positive stays so after an even renumbering and becomes positive for the
opposite orientation after an odd one. -/
theorem IsPositiveOrderingOver.comp_perm [NeZero d] {s : Fin (d + 1) → Fin T.numVertices}
    (h : T.IsPositiveOrderingOver o π s) (σ : Equiv.Perm (Fin (d + 1))) :
    (Equiv.Perm.sign σ = 1 → T.IsPositiveOrderingOver o π (s ∘ σ)) ∧
      (Equiv.Perm.sign σ = -1 → T.IsPositiveOrderingOver (-o) π (s ∘ σ)) := by
  obtain ⟨hinj, hs, F, hF, hpres⟩ := h
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [NeZero.pos d])
  have hs' : Finset.univ.image (s ∘ σ) ∈ T.faces := by
    rwa [← Finset.image_image, Finset.image_univ_equiv]
  have hF' : ∀ t, π (F (renumberOpenSimplex σ t)) = T.toHomeomorph
      ⟨stdSimplex.map (s ∘ σ) (barycentric t), T.complex.map_mem_realization _ hs'
        (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) (barycentric t)⟩ := fun t => by
    refine (hF _).trans (congrArg T.toHomeomorph (Subtype.ext ?_))
    exact congrArg (fun z : stdSimplex ℝ _ => (z : _ → ℝ))
      ((congrArg (stdSimplex.map s) (barycentric_renumberOpenSimplex σ t)).trans
        (stdSimplex.map_comp_apply _ _ _))
  have hjd : ∀ x, MDifferentiableAt (𝓡 d) (𝓡 d) (renumberCoordinates σ) x := fun x =>
    (differentiable_renumberCoordinates σ x).mdifferentiableAt
  have hΛd : ∀ t, MDifferentiableAt (𝓡 d) (𝓡 d) (renumberOpenSimplex σ) t := fun t => by
    have hc : ContinuousAt (renumberOpenSimplex σ) t :=
      (((differentiable_renumberCoordinates σ).continuous.comp
        continuous_subtype_val).subtype_mk _).continuousAt
    have hv := Manifold.isLocalDiffeomorph_subtype_val (n := 1) (I := 𝓡 d)
      (openSimplex d) (renumberOpenSimplex σ t)
    refine MDifferentiableAt.congr_of_eventuallyEq ?_
      ((hc.eventually hv.localInverse_eventuallyEq_left).mono fun u hu => hu.symm)
    exact (hv.localInverse_contMDiffAt.mdifferentiableAt one_ne_zero).comp t
      ((hjd _).comp t ((contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero))
  have key : ∀ (oe : Manifold.Orientation (𝓡 d) (EuclideanSpace ℝ (Fin d)))
      (o' : Manifold.Orientation I M),
      (∀ x, (Manifold.Orientation.euclidean d).PreservesAt oe (renumberCoordinates σ) x) →
      (∀ u, (oe.restrictOpens (openSimplex d)).PreservesAt o' F u) →
      T.IsPositiveOrderingOver o' π (s ∘ σ) := fun oe o' hj hg =>
    ⟨hinj.comp σ.injective, hs', F ∘ renumberOpenSimplex σ, hF', fun t =>
      Manifold.Orientation.PreservesAt.comp (hg _)
        (Manifold.Orientation.preserves_restrictOpens_of_comp (j := renumberCoordinates σ)
          (fun _ => rfl) hΛd (fun x _ => hjd x) (fun x _ => hj x) t)
        (ShortProofs.TuraevViroExtended.mdifferentiableAt_of_preservesAt (hpres _)) (hΛd t)⟩
  constructor <;> intro hσ
  · refine key _ o (fun x => Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_) hpres
    rw [det_fderiv_renumberCoordinates, hσ]
    norm_num
  · refine key (-Manifold.Orientation.euclidean d) (-o) (fun x => ?_) fun u =>
      Manifold.Orientation.preservesAt_neg_neg_iff.2 (hpres u)
    refine (Manifold.Orientation.preservesAt_or_neg _ _ ?_).resolve_left fun h => ?_
    · rw [mfderiv_eq_fderiv]
      refine ((fderiv ℝ (renumberCoordinates σ) x).toContinuousLinearEquivOfDetNeZero ?_
        ).bijective
      show LinearMap.det (fderiv ℝ (renumberCoordinates σ) x).toLinearMap ≠ 0
      rw [← Manifold.Orientation.basisFun_det_apply_single]
      simp [det_fderiv_renumberCoordinates, hσ]
    · have h' := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1 h
      rw [det_fderiv_renumberCoordinates, hσ] at h'
      norm_num at h'

end TriangulationB
