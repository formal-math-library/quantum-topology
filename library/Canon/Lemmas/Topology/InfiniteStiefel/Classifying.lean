import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.Topology.InfiniteStiefel.Contraction
import Canon.Lemmas.Topology.InfiniteStiefel.Metric
import Canon.Topology.ClassifyingReduction

/-!
# The classifying pair of the orthogonal group

The orthonormal frames of `n` vectors of `ℝ^∞` are the orthonormal frames of the universal bundle
over the infinite Grassmannian.  By the Gram–Schmidt process they are a retract of all frames, so
they are contractible.  Hence they form with the universal bundle the classifying pair of the
identity of `O(n)`.

## Main definitions and results

* `RealInfinity.OrthonormalFrames n`: the orthonormal frames, with the action of `O(n)`.
* `RealInfinity.OrthonormalFrames.homeomorphFrames`: the frames of the universal bundle.
* `RealInfinity.OrthonormalFrames.contractibleSpace`: they are contractible.
* `RealInfinity.OrthonormalFrames.isClassifyingReduction_frame`: the classifying pair.
-/

open Bundle Topology InnerProductSpace
open scoped RealInfinity BO.universalBundle

noncomputable section

/-- A principal bundle composed with an equivariant homeomorphism onto its total space is a
principal bundle. -/
theorem IsPrincipalBundle.comp_homeomorph {G P P' X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace X] [MulAction G P] [MulAction G P']
    {pr : P' → X} (h : IsPrincipalBundle G pr) (f : P ≃ₜ P')
    (hf : ∀ (g : G) p, f (g • p) = g • f p) : IsPrincipalBundle G (pr ∘ f) := by
  intro x
  obtain ⟨e, hx, he⟩ := h x
  refine ⟨e.compHomeomorph f, hx, fun p hp g => ?_⟩
  have hs : ∀ q, q ∈ (e.compHomeomorph f).source ↔ f q ∈ e.source := fun q => by
    rw [(e.compHomeomorph f).mem_source, e.mem_source]
    rfl
  have h' := he (f p) ((hs p).1 hp) g
  rw [← hf] at h'
  exact ⟨(hs _).2 h'.1, h'.2⟩

namespace RealInfinity

variable {n : ℕ}

/-- The infinite Stiefel manifold of orthonormal frames: the orthonormal tuples of `n` vectors of
`ℝ^∞`. -/
def OrthonormalFrames (n : ℕ) : Type :=
  {v : Fin n → RealInfinity // ∀ i j, form (v i) (v j) = if i = j then 1 else 0}

instance : TopologicalSpace (OrthonormalFrames n) :=
  inferInstanceAs (TopologicalSpace
    {v : Fin n → RealInfinity // ∀ i j, form (v i) (v j) = if i = j then 1 else 0})

namespace OrthonormalFrames

/-- The vectors of an orthonormal frame are independent. -/
theorem linearIndependent (v : OrthonormalFrames n) : LinearIndependent ℝ v.1 := by
  refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
  have h := congrArg (form (v.1 j)) hc
  simpa [v.2] using h

/-- The plane of an orthonormal frame. -/
def plane (v : OrthonormalFrames n) : BO n := StiefelManifold.span ⟨v.1, v.linearIndependent⟩

/-- The vectors of an orthonormal frame as vectors of its plane. -/
def vectors (v : OrthonormalFrames n) (i : Fin n) : BO.universalBundle n v.plane :=
  ⟨v.1 i, Submodule.subset_span ⟨i, rfl⟩⟩

/-- The vectors of an orthonormal frame are orthonormal in its plane. -/
theorem orthonormal_vectors (v : OrthonormalFrames n) : Orthonormal ℝ v.vectors :=
  orthonormal_iff_ite.2 v.2

/-- An orthonormal frame as an orthonormal basis of its plane. -/
def frame (v : OrthonormalFrames n) : OrthonormalFrameB n (BO.universalBundle n) :=
  haveI := BO.finiteDimensional v.plane
  .mk v.plane (OrthonormalBasis.mk v.orthonormal_vectors
    (v.orthonormal_vectors.linearIndependent.span_eq_top_of_card_eq_finrank'
      ((Fintype.card_fin n).trans (BO.finrank_eq v.plane).symm)).ge)

/-- The vectors of the orthonormal basis of an orthonormal frame. -/
theorem coe_frame_basis (v : OrthonormalFrames n) (i : Fin n) :
    (v.frame.basis i : RealInfinity) = v.1 i :=
  congrArg Subtype.val (congrFun (OrthonormalBasis.coe_mk v.orthonormal_vectors _) i)

/-- Orthonormal bases of planes with the same vectors are equal. -/
theorem frame_ext {p q : OrthonormalFrameB n (BO.universalBundle n)}
    (h : ∀ i, (p.basis i : RealInfinity) = q.basis i) : p = q := by
  obtain ⟨X, b⟩ := p
  obtain ⟨Y, c⟩ := q
  have hspan : ∀ (Z : BO n) (d : OrthonormalBasis (Fin n) ℝ (BO.universalBundle n Z)),
      Submodule.span ℝ (Set.range fun i => (d i : RealInfinity)) = Z.1 := fun Z d => by
    have h := congrArg (Submodule.map Z.1.subtype) d.toBasis.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
    simpa [Function.comp_def] using h
  obtain rfl : X = Y := Subtype.ext ((hspan X b).symm.trans
    ((congrArg (fun f => Submodule.span ℝ (Set.range f)) (funext h)).trans (hspan Y c)))
  exact congrArg (OrthonormalFrameB.mk X) (DFunLike.ext _ _ fun i => Subtype.ext (h i))

/-- The plane of an orthonormal frame depends continuously on it. -/
theorem continuous_plane : Continuous (plane (n := n)) :=
  Continuous.comp (f := fun v : OrthonormalFrames n =>
    (⟨v.1, v.linearIndependent⟩ : StiefelManifold ℝ RealInfinity n)) continuous_coinduced_rng
      (continuous_subtype_val.subtype_mk _)

/-- The vectors of an orthonormal basis of a plane depend continuously on it. -/
theorem continuous_coe_basis (i : Fin n) : Continuous
    fun p : OrthonormalFrameB n (BO.universalBundle n) => (p.basis i : RealInfinity) := by
  have h : Continuous fun q : TotalSpace (EuclideanSpace ℝ (Fin n)) (BO.universalBundle n) =>
    (q.proj, (q.2 : RealInfinity)) := continuous_induced_dom
  exact h.snd.comp (OrthonormalFrameB.continuous_basis_apply i)

/-- Orthonormal frames are the orthonormal bases of the planes. -/
def homeomorphFrames : OrthonormalFrames n ≃ₜ OrthonormalFrameB n (BO.universalBundle n) where
  toFun := frame
  invFun p := ⟨fun i => p.basis i, orthonormal_iff_ite.1 p.basis.orthonormal⟩
  left_inv v := Subtype.ext (funext v.coe_frame_basis)
  right_inv _ := frame_ext fun i => coe_frame_basis _ i
  continuous_toFun := OrthonormalFrameB.isInducing_toProd.continuous_iff.2 <|
    continuous_plane.prodMk <| continuous_pi fun i => continuous_induced_rng.2 <|
      continuous_plane.prodMk <| ((continuous_apply i).comp continuous_subtype_val).congr
        fun v : OrthonormalFrames n => (v.coe_frame_basis i).symm
  continuous_invFun := (continuous_pi continuous_coe_basis).subtype_mk _

/-- The vectors of a frame as vectors of its plane. -/
def spanVectors (v : StiefelManifold ℝ RealInfinity n) (i : Fin n) :
    BO.universalBundle n (StiefelManifold.span v) :=
  ⟨v.1 i, Submodule.subset_span ⟨i, rfl⟩⟩

/-- The vectors of a frame are independent in its plane. -/
theorem linearIndependent_spanVectors (v : StiefelManifold ℝ RealInfinity n) :
    LinearIndependent ℝ (spanVectors v) :=
  LinearIndependent.of_comp (StiefelManifold.span v).1.subtype v.2

/-- The orthonormal basis of the plane of a frame by the Gram–Schmidt process. -/
def spanBasis (v : StiefelManifold ℝ RealInfinity n) :
    OrthonormalBasis (Fin n) ℝ (BO.universalBundle n (StiefelManifold.span v)) :=
  haveI := BO.finiteDimensional (StiefelManifold.span v)
  gramSchmidtOrthonormalBasis
    ((BO.finrank_eq (StiefelManifold.span v)).trans (Fintype.card_fin n).symm) (spanVectors v)

/-- Its vectors are those of the Gram–Schmidt process. -/
theorem spanBasis_apply (v : StiefelManifold ℝ RealInfinity n) (i : Fin n) :
    spanBasis v i = gramSchmidtNormed ℝ (spanVectors v) i := by
  have := BO.finiteDimensional (StiefelManifold.span v)
  refine gramSchmidtOrthonormalBasis_apply _ fun h => ?_
  simpa [h] using gramSchmidtNormed_unit_length (𝕜 := ℝ) i (linearIndependent_spanVectors v)

/-- The Gram–Schmidt process depends continuously on the frame. -/
theorem continuous_spanBasis : Continuous fun v : StiefelManifold ℝ RealInfinity n =>
    OrthonormalFrameB.mk (E := BO.universalBundle n) (StiefelManifold.span v) (spanBasis v) := by
  have hspan : Continuous (StiefelManifold.span (K := ℝ) (V := RealInfinity) (n := n)) :=
    continuous_coinduced_rng
  refine OrthonormalFrameB.isInducing_toProd.continuous_iff.2 (hspan.prodMk (continuous_pi
    fun i => (continuous_gramSchmidtNormed (F := EuclideanSpace ℝ (Fin n)) spanVectors (fun j => ?_)
      linearIndependent_spanVectors i).congr fun v => congrArg (TotalSpace.mk' _ _)
        (spanBasis_apply v i).symm))
  exact continuous_induced_rng.2 (hspan.prodMk ((continuous_apply j).comp continuous_subtype_val))

/-- The Gram–Schmidt process fixes orthonormal frames. -/
theorem spanBasis_eq (v : OrthonormalFrames n) (i : Fin n) :
    spanBasis ⟨v.1, v.linearIndependent⟩ i = v.vectors i := by
  refine (spanBasis_apply _ i).trans ?_
  have h : Orthonormal ℝ (spanVectors ⟨v.1, v.linearIndependent⟩) := v.orthonormal_vectors
  rw [gramSchmidtNormed, gramSchmidt_of_orthogonal ℝ h.2, h.1 i, RCLike.ofReal_one, inv_one,
    one_smul]
  rfl

/-- **The infinite Stiefel manifold of orthonormal frames is contractible**, as a retract of that of
all frames. -/
instance contractibleSpace (n : ℕ) : ContractibleSpace (OrthonormalFrames n) := by
  have := StiefelManifold.contractibleSpace n
  let i : C(OrthonormalFrames n, StiefelManifold ℝ RealInfinity n) :=
    ⟨fun v => ⟨v.1, v.linearIndependent⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(StiefelManifold ℝ RealInfinity n, OrthonormalFrames n) :=
    ⟨_, homeomorphFrames.symm.continuous.comp continuous_spanBasis⟩
  have hr : r.comp i = ContinuousMap.id _ := ContinuousMap.ext fun v =>
    Subtype.ext (funext fun j => congrArg Subtype.val (spanBasis_eq v j))
  refine (contractible_iff_id_nullhomotopic _).2 ?_
  rw [← hr, ← r.comp_id]
  exact ((id_nullhomotopic _).comp_right r).comp_left i

/-- The orthogonal group acts on orthonormal frames as on the orthonormal bases of the planes. -/
instance : MulAction (Matrix.orthogonalGroup (Fin n) ℝ) (OrthonormalFrames n) :=
  homeomorphFrames.toEquiv.mulAction _

/-- The action of a matrix on an orthonormal frame. -/
theorem smul_apply (g : Matrix.orthogonalGroup (Fin n) ℝ) (v : OrthonormalFrames n) (j : Fin n) :
    (g • v).1 j = ∑ i, (g : Matrix (Fin n) (Fin n) ℝ) j i • v.1 i := by
  refine (congrArg Subtype.val (rotateBasis_apply g v.frame.basis j)).trans ?_
  rw [Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg
    (fun x : RealInfinity => (g : Matrix (Fin n) (Fin n) ℝ) j i • x) (v.coe_frame_basis i)

/-- The map to the orthonormal bases of the planes is equivariant. -/
theorem frame_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (v : OrthonormalFrames n) :
    (g • v).frame = g • v.frame :=
  homeomorphFrames.apply_symm_apply _

/-- **The classifying pair of the orthogonal group**: the infinite Stiefel manifold of orthonormal
frames over the infinite Grassmannian with its universal bundle. -/
theorem isClassifyingReduction_frame (n : ℕ) :
    IsClassifyingReduction (E := BO.universalBundle n)
      (MonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) (plane (n := n)) frame := by
  refine ⟨(orthonormalFrameBundle n (BO.universalBundle n)).isPrincipalBundle.comp_homeomorph
    homeomorphFrames frame_smul, ⟨inferInstance, fun k v => ?_⟩, homeomorphFrames.continuous,
      fun _ => rfl, frame_smul⟩
  rcases k with _ | k
  · exact (HomotopyGroup.pi0EquivZerothHomotopy (X := OrthonormalFrames n) (x := v)).subsingleton
  · exact HomotopyGroup.subsingleton_of_contractibleSpace v

end OrthonormalFrames

end RealInfinity

end
