import Canon.Lemmas.Cluster.Scattering.Cells
import Canon.Published5.ClusterScattering.GenericPath
import Canon.Published5.ClusterScattering.InitialWall
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Initial walls and generic paths

The initial walls and the generic paths of `Published5.Scattering` are those of
`Canon.Lemmas.Cluster`.

## Main statements

* `Published5.Scattering.initialWall_eq`: the same initial walls. Both take an exchange matrix whose
  exchangeable square is skew-symmetric and whose columns are independent.
* `Published5.Scattering.isGenericPath_iff`: the same generic paths, when the walls are all rational
  hyperplanes.
-/

open Matrix

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι]

/-- **The two initial walls agree.** -/
theorem initialWall_eq {ex : Finset ι} {B : Matrix ι ex ℤ} (hB : ∀ i j : ex, B i j = -B j i)
    (hI : Function.Injective B.mulVec) (k : Type*) [CommRing k] (j : ex) :
    initialWall hB hI k j = Cluster.initialWall hB hI j :=
  rfl

/-! ### Generic paths -/

open Cluster (intPairing)

/-- Independent linear equations cut out a subspace of the expected codimension. -/
theorem finrank_span_setOf_dotProduct_add {m : Type*} [Fintype m] {v : m → ι → ℝ}
    (hv : LinearIndependent ℝ v) :
    Module.finrank ℝ (Submodule.span ℝ {x | ∀ i, v i ⬝ᵥ x = 0}) + Fintype.card m =
      Fintype.card ι := by
  have h : {x | ∀ i, v i ⬝ᵥ x = 0} = (LinearMap.ker (Matrix.of v).mulVecLin : Set (ι → ℝ)) := by
    ext x
    simp [funext_iff, Matrix.mulVec]
  rw [h, Submodule.span_eq, ← LinearIndependent.rank_matrix (M := Matrix.of v) hv, Matrix.rank,
    add_comm, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- The hyperplane of a non-zero integer covector has codimension one. -/
theorem finrank_span_hyperplane {n : ι → ℤ} (hn : n ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {x : ι → ℝ | intPairing n x = 0}) + 1 =
      Fintype.card ι := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have h : {x : ι → ℝ | intPairing n x = 0} =
      {x | ∀ j, (fun _ : Unit => (Int.cast ∘ n : ι → ℝ)) j ⬝ᵥ x = 0} :=
    Set.ext fun _ => ⟨fun h _ => h, fun h => h ()⟩
  rw [h]
  exact finrank_span_setOf_dotProduct_add
    (LinearIndependent.of_subsingleton () fun h => hi (by simpa using congrFun h i))

/-- The hyperplanes of two integer covectors that are not proportional meet in codimension two. -/
theorem finrank_span_inter_hyperplane {n n' : ι → ℤ} (hn : n ≠ 0)
    (h : ¬∃ a b : ℤ, a ≠ 0 ∧ a • n' = b • n) :
    Module.finrank ℝ (Submodule.span ℝ ({x : ι → ℝ | intPairing n x = 0} ∩
      {x | intPairing n' x = 0})) + 2 = Fintype.card ι := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have hv : LinearIndependent ℝ ![(Int.cast ∘ n : ι → ℝ), Int.cast ∘ n'] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have ht : t = 0 := by
      by_contra ht
      exact h ⟨n i, n' i, hi, Cluster.zsmul_eq_zsmul_of_real ht (q := -s) (by
        rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, hst])⟩
    subst ht
    have h1 := congrFun hst i
    simp only [zero_smul, add_zero, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      Pi.zero_apply, mul_eq_zero, Int.cast_eq_zero] at h1
    exact ⟨h1.resolve_right hi, rfl⟩
  have h2 : {x : ι → ℝ | intPairing n x = 0} ∩ {x | intPairing n' x = 0} =
      {x | ∀ j, ![(Int.cast ∘ n : ι → ℝ), Int.cast ∘ n'] j ⬝ᵥ x = 0} :=
    Set.ext fun x => (Fin.forall_fin_two (p := fun j =>
      ![(Int.cast ∘ n : ι → ℝ), Int.cast ∘ n'] j ⬝ᵥ x = 0)).symm
  rw [h2]
  exact finrank_span_setOf_dotProduct_add hv

/-- **The two notions of generic path agree**, when the walls are all rational hyperplanes. -/
theorem isGenericPath_iff {γ : ℝ → ι → ℝ} :
    IsGenericPath (rationalHyperplanes ι) γ ↔ Cluster.IsGenericPath γ := by
  constructor
  · intro h
    refine ⟨h.contDiff, h.deriv_ne_zero, Cluster.isGenericOn_zero fun c hc => ?_,
      Cluster.isGenericOn_zero fun c hc => ?_, fun t ht c hc hx => ⟨⟨hx, fun c' hx' => ?_⟩, ?_⟩⟩
    · exact h.source_notMem _ ⟨c, hc, rfl⟩
    · exact h.target_notMem _ ⟨c, hc, rfl⟩
    · by_contra hcc
      have hc' : c' ≠ 0 := fun h0 => hcc ⟨1, 0, one_ne_zero, by rw [h0, smul_zero, zero_smul]⟩
      exact h.notMem_inter t ht _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
        (finrank_span_inter_hyperplane hc hcc) ⟨hx, hx'⟩
    · exact fun h0 => h.transversal t ht _ ⟨c, hc, rfl⟩ hx (Submodule.subset_span h0)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hspan : ∀ (n : ι → ℤ) (y : ι → ℝ),
        y ∈ Submodule.span ℝ {x | intPairing n x = 0} → intPairing n y = 0 := fun n y hy =>
      (Submodule.span_eq (LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ n : ι → ℝ)))).le hy
    refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨n, hn, rfl⟩ h0
      exact hn (h3.eq_zero h0)
    · rintro _ ⟨n, hn, rfl⟩ h0
      exact hn (h4.eq_zero h0)
    · rintro t - _ ⟨n, hn, rfl⟩ h0
      have hu : ((↑) ⁻¹' {x : ι → ℝ | intPairing n x = 0} :
          Set (affineSpan ℝ {x : ι → ℝ | intPairing n x = 0})) = Set.univ :=
        Set.eq_univ_of_forall fun x => hspan n x (affineSpan_subset_span x.2)
      change γ t ∈ intrinsicFrontier ℝ {x : ι → ℝ | intPairing n x = 0} at h0
      rw [intrinsicFrontier, hu, frontier_univ, Set.image_empty] at h0
      exact h0
    · rintro t ht _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩ hdim ⟨hx, hx'⟩
      obtain ⟨a, b, ha, hab⟩ := (h5 t ht n hn hx).1.2 n' hx'
      have hle : {x : ι → ℝ | intPairing n x = 0} ⊆ {x | intPairing n' x = 0} := fun y hy => by
        have h := congrArg (fun c => intPairing c y) hab
        simp only [Cluster.intPairing_zsmul_left, hy.out, mul_zero, mul_eq_zero,
          Int.cast_eq_zero] at h
        exact h.resolve_left ha
      change Module.finrank ℝ (Submodule.span ℝ
        ({x : ι → ℝ | intPairing n x = 0} ∩ {x | intPairing n' x = 0})) + 2 = _ at hdim
      rw [Set.inter_eq_left.2 hle] at hdim
      have := finrank_span_hyperplane hn
      omega
    · rintro t ht _ ⟨n, hn, rfl⟩ hx h0
      exact (h5 t ht n hn hx).2 (hspan n _ h0)

end Published5.Scattering
