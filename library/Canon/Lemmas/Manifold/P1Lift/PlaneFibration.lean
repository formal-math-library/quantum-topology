/-
The planes with complex frames are a Serre fibration over the planes.
-/
import Canon.Lemmas.Manifold.P1Lift.FrameDeterminant
import Canon.Lemmas.Manifold.P1Lift.FrameMaps
import Canon.Lemmas.Topology.CompactTransport
import Canon.Lemmas.Topology.OrientedSubspace
import Canon.Topology.Category.DeltaGenerated.Quillen.Cube

/-!
# The planes with complex frames are a Serre fibration over the planes

Over the planes for which the orthogonal projections of three given vectors are a positive basis a
complex frame is moved from one plane to another by keeping its matrix in these bases.

## Main definitions

* `Manifold.P1Fibre.plane`: the projection.

## Main results

* `Manifold.P1Fibre.isSerreFibration_plane`
-/

open CobordismProgram.Theta Module TopCat Topology

noncomputable section

namespace Manifold.P1Fibre

/-- The projection of the space of the oriented planes with a complex frame. -/
def plane : C(FramedPlane, infiniteOrientedGrassmannian 3) :=
  ⟨FramedPlane.plane, continuous_plane⟩

/-- Every oriented plane is spanned by an orthonormal frame. -/
theorem exists_span_eq (W : infiniteOrientedGrassmannian 3) :
    ∃ (q : ℕ) (v : Frames q), infiniteOrientedGrassmannianSpan v = W := by
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin 3) ℝ (subspace W),
    b.orientation (M := subspace W) = orientation W := W.2.2
  obtain ⟨q, p, h⟩ := exists_ofFrame_eq
    (framed _ (Submodule.linearIndependent_coe_basis b) ⟨1, 1, one_pos, by simp⟩)
  refine ⟨q, p.1, (congrArg FramedPlane.plane h).trans (Eq.trans (b := planeOf b) ?_
    (congrArg (Sigma.mk W.1) (Subtype.ext hb)))⟩
  refine planeOf_eq_iff.2 ⟨1, by simp, fun j => ?_⟩
  simp [Matrix.one_apply, Basis.span_apply]

/-- The orthogonal projection of a vector to a plane. -/
def project (W : infiniteOrientedGrassmannian 3) (w : ℕ →₀ ℝ) : subspace W :=
  ∑ m ∈ w.support, w m • ⟨projColumn W.1 m, (projColumn_spec W.1 m).1⟩

/-- The orthogonal projection to the plane of an orthonormal frame. -/
theorem coe_project_span {q : ℕ} (v : Frames q) (w : ℕ →₀ ℝ) :
    (project (infiniteOrientedGrassmannianSpan v) w : ℕ →₀ ℝ) =
      ∑ k, dot w (finiteCoordinates q (v.1 k)) • finiteCoordinates q (v.1 k) := by
  have h (m : ℕ) : projColumn (infiniteOrientedGrassmannianSpan v).1 m =
      ∑ k, finiteCoordinates q (v.1 k) m • finiteCoordinates q (v.1 k) := projColumn_plane v m
  simp only [project, Submodule.coe_sum, Submodule.coe_smul, h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, dot, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  rfl

/-- The planes for which the projections of given vectors are a positive basis. -/
def goodPlanes (w : Fin 3 → (ℕ →₀ ℝ)) : Set (infiniteOrientedGrassmannian 3) :=
  {W | ∃ h : LinearIndependent ℝ fun j => (project W (w j) : ℕ →₀ ℝ), orientedSpan _ h = W}

variable {w : Fin 3 → (ℕ →₀ ℝ)}

/-- The projections of vectors to the plane of a frame are a positive basis exactly when the
determinant of the coefficients is positive. -/
theorem span_mem_goodPlanes_iff {q : ℕ} (v : Frames q) :
    infiniteOrientedGrassmannianSpan v ∈ goodPlanes w ↔
      0 < (Matrix.of fun k j => dot (w j) (finiteCoordinates q (v.1 k))).det := by
  have hv := independent_finiteCoordinates v.2.linearIndependent
  have hw := fun j => coe_project_span v (w j)
  constructor
  · rintro ⟨h, he⟩
    obtain ⟨g, hg, hgj⟩ := (planeOf_eq_iff (b := Basis.span hv) (b' := Basis.span h)).1 he.symm
    rwa [show (Matrix.of fun k j => dot (w j) (finiteCoordinates q (v.1 k))) = g from ?_]
    ext k j
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hv (fun k =>
      dot (w j) (finiteCoordinates q (v.1 k)) - g k j) ?_ k)
    have h1 := hgj j
    simp only [Basis.span_apply, hw] at h1
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  · intro hd
    have h : LinearIndependent ℝ fun j =>
        (project (infiniteOrientedGrassmannianSpan v) (w j) : ℕ →₀ ℝ) := by
      refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
      refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd.ne' (funext fun k => ?_)) j
      refine Fintype.linearIndependent_iff.1 hv _ ?_ k
      rw [← hc]
      simp only [hw, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    refine ⟨h, ((planeOf_eq_iff (b := Basis.span hv) (b' := Basis.span h)).2
      ⟨_, hd, fun j => ?_⟩).symm⟩
    simp only [Basis.span_apply]
    exact hw j

/-- The planes for which the projections of given vectors are a positive basis are an open set. -/
theorem isOpen_goodPlanes (w : Fin 3 → (ℕ →₀ ℝ)) : IsOpen (goodPlanes w) := by
  refine (isOpen_iSup_iff (t := fun q => TopologicalSpace.coinduced
    (infiniteOrientedGrassmannianSpan (n := 3) (q := q)) instTopologicalSpaceSubtype)).2 fun q => ?_
  refine isOpen_coinduced.2 ?_
  rw [show infiniteOrientedGrassmannianSpan ⁻¹' goodPlanes w = {v : Frames q | 0 <
    (Matrix.of fun k j => dot (w j) (finiteCoordinates q (v.1 k))).det} from
      Set.ext span_mem_goodPlanes_iff]
  refine isOpen_lt continuous_const (Continuous.matrix_det (continuous_matrix fun k j => ?_))
  exact ((dot (w j) ∘ₗ finiteCoordinates q).continuous_of_finiteDimensional).comp
    ((continuous_apply k).comp continuous_subtype_val)

/-- The plane of a frame is one for which the projections of the frame are a positive basis. -/
theorem span_mem_goodPlanes {q : ℕ} (v : Frames q) :
    infiniteOrientedGrassmannianSpan v ∈ goodPlanes fun j => finiteCoordinates q (v.1 j) := by
  refine (span_mem_goodPlanes_iff v).2 ?_
  rw [show (Matrix.of fun k j => dot (finiteCoordinates q (v.1 j)) (finiteCoordinates q (v.1 k))) =
    1 from ?_, Matrix.det_one]
  · exact one_pos
  · ext k j
    rw [Matrix.of_apply, dot_finiteCoordinates, orthonormal_iff_ite.1 v.2, Matrix.one_apply]
    simp only [eq_comm]

/-- The vectors that span an oriented plane are a positive basis of it. -/
theorem exists_basis_of_orientedSpan_eq {u : Fin 3 → (ℕ →₀ ℝ)} {h : LinearIndependent ℝ u}
    {W : infiniteOrientedGrassmannian 3} (hW : orientedSpan u h = W) :
    ∃ b : Basis (Fin 3) ℝ (subspace W), b.orientation (M := subspace W) = orientation W ∧
      ∀ j, (b j : ℕ →₀ ℝ) = u j := by
  subst hW
  exact ⟨spanBasis h, rfl, coe_spanBasis h⟩

/-- A plane with a map in terms of the projections of given vectors. -/
theorem exists_eq_framed_project {x : FramedPlane} (hx : x.plane ∈ goodPlanes w) :
    ∃ hA : (Matrix.of fun i j => x.map (project x.plane (w j)) i) ∈ positiveMatrices,
      x = framed (fun j => (project x.plane (w j) : ℕ →₀ ℝ)) hx.1 ⟨_, hA⟩ := by
  obtain ⟨b, hb, hbw⟩ := exists_basis_of_orientedSpan_eq hx.2
  have hA := x.det_mem b hb
  rw [show (fun i j => x.map (b j) i) = fun i j => x.map (project x.plane (w j)) i from
    funext fun i => funext fun j => by rw [show b j = project x.plane (w j) from
      Subtype.ext (hbw j)]] at hA
  exact ⟨hA, eq_framed x hb hx.1 (fun j => (hbw j).symm) fun i j =>
    congrFun (congrArg x.map (Subtype.ext (hbw j).symm)) i⟩

/-- The plane `u` with the map that has the matrix of another one in the projections of given
vectors. -/
def move {u : infiniteOrientedGrassmannian 3} (hu : u ∈ goodPlanes w) {x : FramedPlane}
    (hx : x.plane ∈ goodPlanes w) : FramedPlane :=
  framed (fun j => (project u (w j) : ℕ →₀ ℝ)) hu.1 ⟨_, (exists_eq_framed_project hx).1⟩

/-- The coordinates of a projection depend continuously on the plane. -/
theorem continuous_project (w : ℕ →₀ ℝ) (m : ℕ) :
    Continuous fun W : infiniteOrientedGrassmannian 3 => (project W w : ℕ →₀ ℝ) m := by
  simp only [project, Submodule.coe_sum, Submodule.coe_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply]
  refine continuous_finsetSum _ fun n _ => continuous_const.fun_smul ?_
  exact (continuous_projColumn n m).comp (orientedGrassmannianCover 3).hom.continuous

/-- The moved map depends continuously on the plane and the map. -/
theorem continuous_move {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {u : Z → infiniteOrientedGrassmannian 3} (huc : Continuous u) {x : Z → FramedPlane}
    (hxc : Continuous x) (hu : ∀ z, u z ∈ goodPlanes w) (hx : ∀ z, (x z).plane ∈ goodPlanes w) :
    Continuous fun z => move (hu z) (hx z) := by
  obtain ⟨q, hq⟩ := exists_le_finiteCoordinates
    (isCompact_range ((orientedGrassmannianCover 3).hom.continuous.comp huc))
  -- the projections as vectors of one `ℝ^q`
  let v : Z → Fin 3 → EuclideanSpace ℝ (Fin q) := fun z j =>
    WithLp.toLp 2 fun k => (project (u z) (w j) : ℕ →₀ ℝ) k
  have hv (z : Z) : (fun j => finiteCoordinates q (v z j)) =
      fun j => (project (u z) (w j) : ℕ →₀ ℝ) := by
    funext j
    obtain ⟨y, hy⟩ := hq _ ⟨z, rfl⟩ (project (u z) (w j)).2
    refine Finsupp.ext fun k => ?_
    rw [finiteCoordinates_apply]
    split_ifs with hk
    · rfl
    · rw [← hy, finiteCoordinates_apply, dif_neg hk]
  have hvc : Continuous v := continuous_pi fun j => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => (continuous_project (w j) k).comp huc)
  have hA : Continuous fun z => (⟨_, (exists_eq_framed_project (hx z)).1⟩ : positiveMatrices) :=
    (continuous_matrix fun i j => (continuous_apply i).comp (continuous_eval hxc
      (fun m => (continuous_project (w j) m).comp (continuous_plane.comp hxc)) fun z =>
        (project (x z).plane (w j)).2)).subtype_mk _
  refine (continuous_framed hvc (fun z => LinearIndependent.of_comp (finiteCoordinates q) ?_)
    hA).congr fun z => ?_
  · rw [show ⇑(finiteCoordinates q) ∘ v z = _ from hv z]
    exact (hu z).1
  · unfold move
    congr 1
    exact hv z

open Classical in
/-- **The planes with complex frames are a Serre fibration** over the planes. -/
theorem isSerreFibration_plane : DeltaGeneratedQuillen.IsSerreFibration plane := by
  refine isSerreFibration_of_hasCompactTransport _ fun L _ W _ => ?_
  obtain ⟨q₀, v, rfl⟩ := exists_span_eq W
  refine ⟨goodPlanes fun j => finiteCoordinates q₀ (v.1 j), isOpen_goodPlanes _,
    span_mem_goodPlanes v, HasCompactTransport.mono ?_ Set.inter_subset_left⟩
  generalize (fun j => (finiteCoordinates q₀ (v.1 j) : ℕ →₀ ℝ)) = w
  let τ (u : infiniteOrientedGrassmannian 3) (x : FramedPlane) : FramedPlane :=
    if h : u ∈ goodPlanes w ∧ x.plane ∈ goodPlanes w then move h.1 h.2 else x
  have hτ (u : infiniteOrientedGrassmannian 3) (x : FramedPlane) (hu : u ∈ goodPlanes w)
      (hx : x.plane ∈ goodPlanes w) : τ u x = move hu hx := dif_pos ⟨hu, hx⟩
  refine ⟨τ, fun u hu x hx => ?_, fun x hx => ?_, fun Z _ _ _ u x hu hx => ?_⟩
  · exact (congrArg FramedPlane.plane (hτ u x hu hx)).trans hu.2
  · exact (hτ x.plane x hx hx).trans (exists_eq_framed_project hx).2.symm
  · exact (continuous_move u.continuous x.continuous hu hx).congr fun z =>
      (hτ (u z) (x z) (hu z) (hx z)).symm

end Manifold.P1Fibre
