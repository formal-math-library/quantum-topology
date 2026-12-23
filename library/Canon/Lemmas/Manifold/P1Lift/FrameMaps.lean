/-
Maps and homotopies of oriented planes with complex frames, given on orthonormal frames.
-/
import Canon.Lemmas.Manifold.P1Lift.FrameDeterminant

/-!
# Maps given on orthonormal frames

Every oriented plane of `ℝ^∞` with a map to `ℂ³` comes from an orthonormal frame of some `ℝ^q` and a
matrix, and two such frames with matrices differ by an orthogonal matrix.  So a map on frames and
matrices that does not see this change is a map of the space `FramedPlane`, and it is continuous if
it is so on frames.  The same holds for homotopies.

## Main results

* `Manifold.P1Fibre.exists_ofFrame_eq`: every point comes from a frame.
* `Manifold.P1Fibre.exists_orthogonal`: two frames of a point differ by an orthogonal matrix.
* `Manifold.P1Fibre.exists_continuousMap`, `Manifold.P1Fibre.exists_homotopy`: maps and homotopies.
-/

open Module TopCat InnerProductSpace unitInterval

noncomputable section

namespace Manifold.P1Fibre

/-- The sum of the products of the coordinates of two vectors of `ℝ^∞`. -/
def dot : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun n => Finsupp.lapply n

/-- On the vectors of `ℝ^q` it is the inner product. -/
theorem dot_finiteCoordinates {q : ℕ} (a b : EuclideanSpace ℝ (Fin q)) :
    dot (finiteCoordinates q a) (finiteCoordinates q b) = inner ℝ a b := by
  have h : (finiteCoordinates q a).support ⊆ Finset.range q := fun n hn => by
    rw [Finsupp.mem_support_iff, finiteCoordinates_apply] at hn
    exact Finset.mem_range.2 (by_contra fun h => hn (dif_neg h))
  rw [dot, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h _ (by simp),
    LinearMap.sum_apply, Finset.sum_range, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [finiteCoordinates_apply, mul_comm]

/-- **Two frames of a point** differ by an orthogonal matrix. -/
theorem exists_orthogonal {q q' : ℕ} {p : Frames q × positiveMatrices}
    {p' : Frames q' × positiveMatrices} (h : ofFrame q p = ofFrame q' p') :
    ∃ g : Matrix (Fin 3) (Fin 3) ℝ, 0 < g.det ∧ g.transpose * g = 1 ∧
      (∀ j, finiteCoordinates q' (p'.1.1 j) = ∑ i, g i j • finiteCoordinates q (p.1.1 i)) ∧
      p'.2.1 = p.2.1 * g.map (↑) := by
  obtain ⟨g, hg, hv, hA⟩ := framed_eq_framed_iff.1 h
  refine ⟨g, hg, ?_, hv, hA⟩
  ext j k
  have h1 := dot_finiteCoordinates (p'.1.1 j) (p'.1.1 k)
  rw [hv, hv, orthonormal_iff_ite.1 p'.1.2 j k] at h1
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, dot_finiteCoordinates,
    orthonormal_iff_ite.1 p.1.2] at h1
  rw [Matrix.one_apply, ← h1, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- Finitely many vectors of `ℝ^∞` are in one of the spaces `ℝ^q`. -/
theorem exists_finiteCoordinates_eq {ι : Type*} [Fintype ι] (w : ι → (ℕ →₀ ℝ)) :
    ∃ q, ∃ v : ι → EuclideanSpace ℝ (Fin q), ∀ i, finiteCoordinates q (v i) = w i := by
  refine ⟨(Finset.univ.sup fun i => (w i).support.sup id) + 1,
    fun i => WithLp.toLp 2 fun n => w i n, fun i => Finsupp.ext fun n => ?_⟩
  rw [finiteCoordinates_apply]
  split_ifs with hn
  · rfl
  · refine (Finsupp.notMem_support_iff.1 fun h => hn (Nat.lt_succ_of_le ?_)).symm
    exact (Finset.le_sup (f := id) h).trans
      (Finset.le_sup (f := fun i => (w i).support.sup id) (Finset.mem_univ i))

/-- **Every point comes from an orthonormal frame with a matrix.** -/
theorem exists_ofFrame_eq (x : FramedPlane) : ∃ q p, ofFrame q p = x := by
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin 3) ℝ (subspace x.plane),
      b.orientation (M := subspace x.plane) = orientation x.plane := x.plane.2.2
  obtain ⟨q, w, hw⟩ := exists_finiteCoordinates_eq fun i => (b i : ℕ →₀ ℝ)
  have hb' : LinearIndependent ℝ fun i => (b i : ℕ →₀ ℝ) := linearIndependent_coe b
  have hi : LinearIndependent ℝ w := LinearIndependent.of_comp (finiteCoordinates q) (by
    rwa [show finiteCoordinates q ∘ w = fun i => (b i : ℕ →₀ ℝ) from funext hw])
  let A : positiveMatrices := ⟨_, x.det_mem b hb⟩
  have h := eq_framed x hb (independent_finiteCoordinates hi) hw (A := A) fun i j => rfl
  exact ⟨q, orthonormalized hi A, (ofFrame_orthonormalized hi A).trans h.symm⟩

variable {Z : Type*} [TopologicalSpace Z]

/-- The point of a frame with a matrix depends continuously on them, also when the vectors of the
frame are the images of vectors of another space. -/
theorem continuous_framed_map {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] (ℕ →₀ ℝ)) {v : Z → Fin 3 → V} (hv : Continuous v)
    (hi : ∀ z, LinearIndependent ℝ fun i => T (v z i)) {A : Z → positiveMatrices}
    (hA : Continuous A) : Continuous fun z => framed (fun i => T (v z i)) (hi z) (A z) := by
  obtain ⟨q, w, hw⟩ := exists_finiteCoordinates_eq fun i => T (finBasis ℝ V i)
  have hT : finiteCoordinates q ∘ₗ (finBasis ℝ V).constr ℝ w = T :=
    (finBasis ℝ V).ext fun i => by rw [LinearMap.comp_apply, Basis.constr_basis, hw]
  generalize (finBasis ℝ V).constr ℝ w = T' at hT
  subst hT
  have hv' : Continuous fun z i => T' (v z i) :=
    continuous_pi fun i => (LinearMap.continuous_of_finiteDimensional T').comp
      ((continuous_apply i).comp hv)
  have hi' : ∀ z, LinearIndependent ℝ fun i => T' (v z i) := fun z =>
    LinearIndependent.of_comp (finiteCoordinates q) (hi z)
  exact continuous_framed hv' hi' hA

/-- **Maps given on frames.**  A continuous map on orthonormal frames and matrices which does not
change under orthogonal matrices is a continuous map of oriented planes with maps. -/
theorem exists_continuousMap {F : ∀ q, Frames q × positiveMatrices → Z}
    (hF : ∀ q, Continuous (F q))
    (h : ∀ q q' p p', ofFrame q p = ofFrame q' p' → F q p = F q' p') :
    ∃ f : C(FramedPlane, Z), ∀ q p, f (ofFrame q p) = F q p := by
  choose q p hp using exists_ofFrame_eq
  have hf : ∀ q' p', F (q (ofFrame q' p')) (p (ofFrame q' p')) = F q' p' :=
    fun q' p' => h _ _ _ _ (hp _)
  exact ⟨⟨fun x => F (q x) (p x), continuous_iff.2 fun q' => (hF q').congr fun p' =>
    (hf q' p').symm⟩, hf⟩

/-- **Homotopies given on frames.** -/
theorem exists_homotopy {F : ∀ q, (Frames q × positiveMatrices) × I → Z}
    (hF : ∀ q, Continuous (F q))
    (h : ∀ q q' p p' s, ofFrame q p = ofFrame q' p' → F q (p, s) = F q' (p', s)) :
    ∃ f : C(FramedPlane × I, Z), ∀ q p s, f (ofFrame q p, s) = F q (p, s) := by
  obtain ⟨f, hf⟩ := exists_continuousMap (Z := C(I, Z))
    (F := fun q p => ⟨fun s => F q (p, s), (hF q).comp (by fun_prop)⟩)
    (fun q => (ContinuousMap.curry ⟨F q, hF q⟩).continuous)
    fun q q' p p' hp => ContinuousMap.ext fun s => h q q' p p' s hp
  exact ⟨f.uncurry, fun q p s => congrArg (fun g : C(I, Z) => g s) (hf q p)⟩

end Manifold.P1Fibre
