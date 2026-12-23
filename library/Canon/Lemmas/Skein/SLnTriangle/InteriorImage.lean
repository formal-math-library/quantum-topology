/-
The images respect the interior relations.
-/
import Canon.Lemmas.SLnSkein.TriangleEntries
import Canon.Lemmas.Skein.SLnCut.WallRelations
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.SLnTriangle.LocalEnds
import Canon.Lemmas.Skein.SLnTriangle.MovePush
import Canon.Lemmas.Skein.SLnTriangle.TriangleInvariance

/-!
# The interior relations

The webs of a move in a ball have the same ends with the same states, and stated by any other
states they form a move again, so their images satisfy the relation, the value at the triangle
being linear in the entries.

## Main results

* `Skein.SLnTriangle.exists_family_of_mem_interiorRelators`: the relators as combinations of the
  webs of moves.
* `Skein.SLnTriangle.IsBandModel.sum_triangleImage_eq_zero_of_interior`: the images of an interior
  relator sum to zero.
-/

open scoped Manifold ContDiff
open Set SLnSkein SLnSkein.VectorCat

noncomputable section

universe w

namespace Skein.SLnTriangle

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **An interior relator is a combination of the webs of a move**, and the same combination of
the webs of a move of the half-plane with the same pictures is an interior relator there. -/
theorem exists_family_of_mem_interiorRelators {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {o : Manifold.Orientation I S} {p : Rˣ} {x : FramedWeb I S n →₀ R}
    (hx : x ∈ FramedWeb.interiorRelators n o p) :
    ∃ (κ : Type) (_ : Fintype κ) (W : κ → FramedWeb I S n)
      (A : κ → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
      (V : κ → Set (EuclideanSpace ℝ (Fin 3))) (c : κ → R),
      FramedWeb.IsBallMove o W A V ∧ x = ∑ i, Finsupp.single (W i) (c i) ∧
        ∀ W' : κ → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n,
          FramedWeb.IsBallMove halfPlaneOrientation W' A V → ∑ i, Finsupp.single (W' i) (c i) ∈
            FramedWeb.interiorRelators n halfPlaneOrientation p := by
  rcases hx with ((⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩) | ⟨W, hW, rfl⟩) | ⟨W₀, W, hW, rfl⟩
  · refine ⟨Fin 3, inferInstance, W, _, _,
      ![(p : R), -((p⁻¹ : Rˣ) : R), -(((p ^ n : Rˣ) : R) - (((p ^ n)⁻¹ : Rˣ) : R))], hW, ?_,
      fun W' hW' => Or.inl (Or.inl (Or.inl ⟨W', hW', ?_⟩))⟩ <;>
    simp [Fin.sum_univ_three, Finsupp.single_neg, sub_eq_add_neg, add_assoc]
  · refine ⟨Fin 2, inferInstance, W, _, _,
      ![1, -((-1) ^ (n - 1) * ((p ^ (n ^ 2 - 1) : Rˣ) : R))], hW, ?_,
      fun W' hW' => Or.inl (Or.inl (Or.inr ⟨W', hW', ?_⟩))⟩ <;>
    simp [Fin.sum_univ_two, Finsupp.single_neg, sub_eq_add_neg]
  · refine ⟨Fin 2, inferInstance, W, _, _, ![1, -((-1) ^ (n - 1) *
      ∑ k ∈ Finset.range n, (((p ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R))], hW, ?_,
      fun W' hW' => Or.inl (Or.inr ⟨W', hW', ?_⟩)⟩ <;>
    simp [Fin.sum_univ_two, Finsupp.single_neg, sub_eq_add_neg]
  · refine ⟨Option (Equiv.Perm (Fin n)), inferInstance, fun i => i.elim W₀ W, _, _,
      fun i => i.elim 1 fun σ => -((-((p ^ n : Rˣ) : R)) ^ n.choose 2 *
        (-((p ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ), hW, ?_,
      fun W' hW' => Or.inr ⟨W' none, fun σ => W' (some σ), ?_, ?_⟩⟩
    · simp [Fintype.sum_option, Finsupp.single_neg, sub_eq_add_neg]
    · convert hW' using 1
      funext i
      cases i <;> rfl
    · simp [Fintype.sum_option, Finsupp.single_neg, sub_eq_add_neg]

/-- **A ball in the thickened half-plane lies over the interior.** -/
theorem notMem_boundary_of_isOrientedBall {φ : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 2 × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation halfPlaneOrientation) φ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    (φ q).1 ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  obtain ⟨A, hA, -⟩ := hφ.2.1 q
  have h : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (φ q) :=
    (hφ.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (fun w => ⟨A.symm w, (hA _).symm.trans (A.apply_symm_apply w)⟩)
      BoundarylessManifold.isInteriorPoint
  rw [← (𝓡∂ 2).compl_interior, mem_compl_iff, not_not]
  exact (Set.mem_prod.1 ((ModelWithCorners.interior_prod (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ))
    (M := EuclideanHalfSpace 2) (N := ℝ)).le h)).1

variable {v : Rˣ} {B : Type w} [Ring B] [Algebra R B]
  {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R} {T T' : Bool → Fin n → Fin n → B}

/-- **The images of the webs of a move satisfy its relation.** -/
theorem sum_image_eq_zero_of_interior (hε : IsEvaluation ε) {κ : Type} [Fintype κ]
    {W : κ → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {A : κ → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : κ → Set (EuclideanSpace ℝ (Fin 3))} {c : κ → R}
    (hW : FramedWeb.IsBallMove halfPlaneOrientation W A V) (hb : ∀ i, IsBanded (W i))
    (hrel : ∀ W' : κ → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n,
      FramedWeb.IsBallMove halfPlaneOrientation W' A V → ∑ i, Finsupp.single (W' i) (c i) ∈
        FramedWeb.interiorRelators n halfPlaneOrientation (v ^ 2))
    {X : κ → B} (hX : ∀ i, IsTriangleImage ε T T' (W i) (X i)) : ∑ i, c i • X i = 0 := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
  · simp
  obtain ⟨φ, hφ, hpic, hag⟩ := hW
  have hB : IsClosed (φ '' standardBall) :=
    (isCompact_standardBall.image hφ.1.continuous).isClosed
  have hbd : ∀ p ∈ φ '' standardBall, p.1 ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    rintro _ ⟨q, -, rfl⟩
    exact notMem_boundary_of_isOrientedBall hφ q
  obtain ⟨A₀, M, C, hw₀⟩ := (hb i₀).exists_isBandWord
  have hw : ∀ i, IsBandWord (W i) A₀ M C := fun i =>
    ⟨isEndWord_of_agreeOutside hB hbd (hag i₀ i) hw₀.isEndWord, hw₀.first, hw₀.middle, hw₀.last⟩
  have hout : ∀ (i : κ) k, (W i).states k \ φ '' standardBall = (W i).states k := fun i k => by
    refine sdiff_eq_left.2 (Set.disjoint_left.2 fun p hp hpB => ?_)
    obtain ⟨nC, nE, c', e', s', -, -, -, hs'⟩ := (W i).exists_param
    rw [hs'] at hp
    exact hbd p hpB hp.1
  obtain ⟨⟨a, b, cc⟩, hj⟩ := (hw i₀).isEndWord.exists_states_eq (R := R) (v := v)
  have hst : ∀ i, (W i).states = endStates (R := R) (v := v) (.tensor A₀ (.tensor M C))
      (a, (b, cc)) := fun i => funext fun k => by
    rw [← hj, ← hout i k, ← hout i₀ k]
    exact (hag i i₀).2.2 k
  choose G hG using fun i => hε.exists_isValue (W i) _ (hw i).isEndWord
  have hXi : ∀ i, X i = triangleValue T T' (A := A₀.map Prod.snd) (M := M.map Prod.snd)
      (C := C.map Prod.snd) (G i) a b cc := fun i =>
    (hX i).unique ⟨A₀, M, C, G i, a, b, cc, hw i, hG i, hst i, rfl⟩
  have hentry : ∀ j, ∑ i, c i * mat (G i) PUnit.unit j = 0 := fun j => by
    choose W' hf' hv' hs' using fun i => (hw i).isEndWord.exists_restate (R := R) (v := v) j
    have hnone : ∀ i k, Disjoint ((W' i).states k) (φ '' standardBall) := fun i k => by
      refine Set.disjoint_left.2 fun p hp hpB => ?_
      rw [hs'] at hp
      obtain ⟨d, hd⟩ := exists_mem_leaves_of_mem_endStates _ _ hp
      exact hbd p hpB ((hw i).isEndWord.mem_carrier hd).2
    have hmove : FramedWeb.IsBallMove halfPlaneOrientation W' A V := by
      refine ⟨φ, hφ, fun i => ⟨by rw [hf']; exact (hpic i).1, by rw [hv']; exact (hpic i).2.1,
        fun k => ?_⟩, fun i i' => ⟨by rw [hf', hf']; exact (hag i i').1,
          by rw [hv', hv']; exact (hag i i').2.1, fun k => by rw [hs', hs']⟩⟩
      rw [(hnone i k).inter_eq, empty_inter, image_empty]
    have h := congrArg ε (StatedSLnSkein.linearCombination_mk_eq_zero (Or.inl (hrel W' hmove)))
    rw [map_zero] at h
    rw [← h, ← Finsupp.linearCombination_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.linearCombination_single, map_smul, smul_eq_mul,
      hG i (W' i) j (hf' i) (hv' i) (hs' i)]
  refine (Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ((hXi i).trans
    (triangleValue_eq_sum (G i) a b cc))).trans ?_
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a' _ => ?_
  rw [← Finset.sum_smul]
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  erw [hentry]
  rw [zero_mul, zero_mul, zero_smul]

namespace IsBandModel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ι : S → EuclideanHalfSpace 2}

/-- **The images of an interior relator sum to zero.** -/
theorem sum_triangleImage_eq_zero_of_interior (hι : IsBandModel o ι) (hε : IsEvaluation ε)
    {x : FramedWeb (𝓡∂ 2) S n →₀ R} (hx : x ∈ FramedWeb.interiorRelators n o (v ^ 2)) :
    (x.sum fun W r => r • hι.triangleImage ε T T' W) = 0 := by
  obtain ⟨κ, _, W, A, V, c, hW, rfl, hrel⟩ := exists_family_of_mem_interiorRelators hx
  rw [← Finsupp.linearCombination_apply, map_sum]
  simp only [Finsupp.linearCombination_single]
  have hg := hι.isBandHeight_bandAngle
  refine sum_image_eq_zero_of_interior hε (hι.isBallMove_pushWeb hg hW)
    (fun i => hι.isBanded_pushWeb hg (W i)) hrel
    fun i => hι.isTriangleImage_triangleImage hε hg (W i)

end IsBandModel

end Skein.SLnTriangle
