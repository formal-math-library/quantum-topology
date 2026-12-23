/-
The commutation theorem for Connes fusion.
-/
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence
import Canon.Lemmas.VonNeumann.ConnesFusion.Faithful

/-!
# The commutation theorem for Connes fusion

An operator on `X ⊠ Y` that commutes with the operators `A ⊠ 1`, where `A` commutes with the right
action on `X`, is `1 ⊠ B`, where `B` commutes with the left action on `Y`. So if on `X` and on `Y`
the two actions are the commutants of each other, they are so on `X ⊠ Y`.

## Main results

* `Supplements.ConnesFusion.exists_mapSecond_eq`: the operators that commute with the first
  factor.
* `Supplements.ConnesFusion.centralizer_left`: the commutant of the left action on a fusion.
-/

universe u

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm
open scoped InnerProductSpace

noncomputable section

namespace Supplements.ConnesFusion

section Families

variable {ι E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  (x : ι → E)

/-- Operators that agree on a family and on its orthogonal complement are equal. -/
theorem ext_family {f g : E →L[ℂ] F} (h : ∀ i, f (x i) = g (x i))
    (h' : ∀ v, (∀ i, ⟪x i, v⟫_ℂ = 0) → f v = g v) : f = g := by
  set p := (Submodule.span ℂ (Set.range x)).topologicalClosure with hp
  have : CompleteSpace p := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hle : p ≤ LinearMap.eqLocus f.toLinearMap g.toLinearMap :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i))
      (isClosed_eq f.continuous g.continuous)
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := p.exists_add_mem_mem_orthogonal v
  rw [map_add, map_add, show f a = g a from hle ha, h' b fun i => hb _
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))]

variable {x} [CompleteSpace F]

/-- **A family dominated by another one** is its image under an operator that vanishes on the
orthogonal complement. -/
theorem exists_operator {y : ι → F} {z : ι → G} {r : ℝ}
    (h : ∀ i j, ⟪y i, y j⟫_ℂ + ⟪z i, z j⟫_ℂ = (r ^ 2 : ℝ) * ⟪x i, x j⟫_ℂ) :
    ∃ B : E →L[ℂ] F, (∀ i, B (x i) = y i) ∧ ∀ v, (∀ i, ⟪x i, v⟫_ℂ = 0) → B v = 0 := by
  let a := Finsupp.linearCombination ℂ x
  let b := Finsupp.linearCombination ℂ y
  let c := Finsupp.linearCombination ℂ z
  have hinner : ∀ t, ⟪b t, b t⟫_ℂ + ⟪c t, c t⟫_ℂ = (r ^ 2 : ℝ) * ⟪a t, a t⟫_ℂ := fun t => by
    simp only [a, b, c, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    linear_combination t i * (starRingEnd ℂ) (t j) * h j i
  have hnorm : ∀ t, ‖b t‖ ≤ |r| * ‖a t‖ := fun t => by
    have h1 : ‖b t‖ ^ 2 + ‖c t‖ ^ 2 = r ^ 2 * ‖a t‖ ^ 2 := by
      have h0 := congrArg Complex.re (hinner t)
      rw [Complex.add_re, Complex.re_ofReal_mul] at h0
      rwa [← inner_self_eq_norm_sq (𝕜 := ℂ) (b t), ← inner_self_eq_norm_sq (𝕜 := ℂ) (c t),
        ← inner_self_eq_norm_sq (𝕜 := ℂ) (a t)]
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, sq_abs]
    linarith [sq_nonneg ‖c t‖]
  set p := (Submodule.span ℂ (Set.range x)).topologicalClosure with hp
  have : CompleteSpace p := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hx : ∀ t, a t ∈ Submodule.span ℂ (Set.range x) := fun t =>
    (Finsupp.range_linearCombination (R := ℂ) (v := x)).le ⟨t, rfl⟩
  let e : (ι →₀ ℂ) →ₗ[ℂ] p := a.codRestrict p fun t => Submodule.le_topologicalClosure _ (hx t)
  have he : DenseRange e := fun w => by
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨_, hu, hw⟩ := Metric.mem_closure_iff.1 w.2 ε hε
    obtain ⟨t, rfl⟩ := (Finsupp.range_linearCombination (R := ℂ) (v := x)).ge hu
    exact ⟨t, hw⟩
  refine ⟨b.extendOfNorm e ∘L p.orthogonalProjectionOnto, fun i => ?_, fun v hv => ?_⟩
  · have hi : p.orthogonalProjectionOnto (x i) = e (Finsupp.single i 1) := by
      rw [show x i = (e (Finsupp.single i 1) : E) by simp [e, a],
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [ContinuousLinearMap.comp_apply, hi, b.extendOfNorm_eq he ⟨_, hnorm⟩]
    simp [b]
  · have hv' : v ∈ pᗮ := by
      rw [hp, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
      exact fun u hu => by
        induction hu using Submodule.span_induction with
        | mem _ h => obtain ⟨i, rfl⟩ := h; exact hv i
        | zero => exact inner_zero_left _
        | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
        | smul _ _ _ h => rw [inner_smul_left, h, mul_zero]
    rw [ContinuousLinearMap.comp_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.2 hv',
      map_zero]

end Families

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P} (F : RelativeTensorProduct S X Y)

/-- The creation operator of `ξ n`. -/
theorem creation_comp_rep (ξ : S.boundedVectors X) (n : N.toStarSubalgebra) :
    F.creation ⟨ξ.1 ∘L S.rep n, comp_rep_mem_boundedVectors ξ n⟩ = F.creation ξ ∘L Y.left n :=
  ContinuousLinearMap.ext fun η => F.tmul_balanced ξ _ n η rfl

/-- The adjoint of a creation operator followed by the left action. -/
theorem left_comp_adjoint_creation (ξ : S.boundedVectors X) (n : N.toStarSubalgebra) :
    Y.left n ∘L ContinuousLinearMap.adjoint (F.creation ξ) = ContinuousLinearMap.adjoint
      (F.creation ⟨ξ.1 ∘L S.rep (star n), comp_rep_mem_boundedVectors ξ (star n)⟩) := by
  rw [creation_comp_rep, ContinuousLinearMap.adjoint_comp, adjoint_left, star_star]

/-- **The operators that commute with the first factor** of a fusion come from the second. -/
theorem exists_mapSecond_eq {T : F.toBimodule.space →L[ℂ] F.toBimodule.space}
    (hT : ∀ ξ ξ' : S.boundedVectors X,
      Commute (F.creation ξ ∘L ContinuousLinearMap.adjoint (F.creation ξ')) T) :
    ∃ (B : Y.space →L[ℂ] Y.space) (hB : ∀ n, B ∘L Y.left n = Y.left n ∘L B),
      F.mapSecond F B hB = T := by
  obtain ⟨D, hD, hDT⟩ := exists_complement T
  have hD' : ∀ ξ ξ' : S.boundedVectors X,
      Commute (F.creation ξ ∘L ContinuousLinearMap.adjoint (F.creation ξ')) D := fun ξ ξ' => by
    have h := (hT ξ' ξ).star_star
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.star_eq_adjoint] at h
    exact (hDT _ (h.symm.mul_left (hT ξ ξ').symm)).symm
  obtain ⟨B, hB, hB0⟩ := exists_operator (ι := S.boundedVectors X × F.toBimodule.space)
    (x := fun i => ContinuousLinearMap.adjoint (F.creation i.1) i.2)
    (y := fun i => ContinuousLinearMap.adjoint (F.creation i.1) (T i.2))
    (z := fun i => ContinuousLinearMap.adjoint (F.creation i.1) (D i.2)) (r := ‖T‖) fun i j => by
      have e : ∀ A : F.toBimodule.space →L[ℂ] F.toBimodule.space,
          Commute (F.creation i.1 ∘L ContinuousLinearMap.adjoint (F.creation j.1)) A →
          ⟪ContinuousLinearMap.adjoint (F.creation i.1) (A i.2),
            ContinuousLinearMap.adjoint (F.creation j.1) (A j.2)⟫_ℂ =
          ⟪A i.2, A (F.creation i.1 (ContinuousLinearMap.adjoint (F.creation j.1) j.2))⟫_ℂ :=
        fun A hA => by
          rw [ContinuousLinearMap.adjoint_inner_left]
          exact congrArg _ (DFunLike.congr_fun hA.eq j.2)
      rw [e T (hT _ _), e D (hD' _ _), hD, ContinuousLinearMap.adjoint_inner_left]
  have hzero : ∀ v, (∀ i : S.boundedVectors X × F.toBimodule.space,
      ⟪ContinuousLinearMap.adjoint (F.creation i.1) i.2, v⟫_ℂ = 0) → ∀ ξ, F.tmul ξ v = 0 :=
    fun v hv ξ => ext_inner_left ℂ fun w => by
      rw [inner_zero_right, ← hv (ξ, w), ContinuousLinearMap.adjoint_inner_left, F.creation_apply]
  have hBn : ∀ n, B ∘L Y.left n = Y.left n ∘L B := fun n => ext_family
    (fun i : S.boundedVectors X × F.toBimodule.space =>
      ContinuousLinearMap.adjoint (F.creation i.1) i.2) (fun i => by
      have e := left_comp_adjoint_creation F i.1 n
      exact ((congrArg B (DFunLike.congr_fun e i.2)).trans (hB (_, i.2))).trans
        ((DFunLike.congr_fun e (T i.2)).symm.trans (congrArg (Y.left n) (hB i)).symm))
    fun v hv => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hB0 v hv, map_zero]
      refine hB0 _ fun i => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, F.creation_apply, ← F.tmul_balanced i.1
        ⟨_, comp_rep_mem_boundedVectors i.1 n⟩ n v rfl, hzero v hv, inner_zero_right]
  refine ⟨B, hBn, F.ext_tmul fun ξ η => ?_⟩
  rw [F.mapSecond_tmul]
  refine DFunLike.congr_fun (ext_family (f := F.creation ξ ∘L B) (g := T ∘L F.creation ξ)
    (fun i : S.boundedVectors X × F.toBimodule.space =>
      ContinuousLinearMap.adjoint (F.creation i.1) i.2) (fun i => ?_) fun v hv => ?_) η
  · exact (congrArg (F.creation ξ) (hB i)).trans (DFunLike.congr_fun (hT ξ i.1).eq i.2)
  · rw [ContinuousLinearMap.comp_apply, hB0 v hv, ContinuousLinearMap.comp_apply,
      F.creation_apply ξ v, hzero v hv, map_zero, map_zero]

/-- **Commutation theorem**: if on `X` and on `Y` the operators that commute with the inner actions
of `N` are the outer actions, the commutant of the left action on `X ⊠ Y` is the right one. -/
theorem centralizer_left
    (hX : Set.centralizer (Set.range fun y => (X.right y).unop) ⊆ Set.range X.left)
    (hY : Set.centralizer (Set.range Y.left) ⊆ Set.range fun z => (Y.right z).unop) :
    Set.centralizer (Set.range F.toBimodule.left) =
      Set.range fun z => (F.toBimodule.right z).unop := by
  refine Set.Subset.antisymm (fun T hT => ?_) ?_
  · obtain ⟨B, hB, rfl⟩ := exists_mapSecond_eq F (T := T) fun ξ ξ' => by
      have hc : ∀ y, (ξ.1 ∘L ContinuousLinearMap.adjoint ξ'.1) ∘L (X.right y).unop =
          (X.right y).unop ∘L (ξ.1 ∘L ContinuousLinearMap.adjoint ξ'.1) := fun y => by
        simpa using RelativeTensorProduct.sum_comp_adjoint_comp_right (fun _ : Unit => ξ)
          (fun _ => ξ') y
      obtain ⟨x, hx⟩ := hX (a := ξ.1 ∘L ContinuousLinearMap.adjoint ξ'.1)
        (by rintro _ ⟨y, rfl⟩; exact (hc y).symm)
      have e := F.mapFirst_sum_comp_adjoint (fun _ : Unit => ξ) (fun _ => ξ') _ (by simp) hc
      rw [Finset.univ_unique, Finset.sum_singleton] at e
      rw [← e, ← (F.ext_tmul fun ζ v => (F.left_tmul x ζ _ v
        (by rw [coe_boundedVectorsComp, hx])).trans (F.mapFirst_tmul F _ hc ζ v).symm :
          F.toBimodule.left x = F.mapFirst F _ hc)]
      exact hT _ ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := @hY B (by rintro _ ⟨n, rfl⟩; exact (hB n).symm)
    exact ⟨z, F.ext_tmul fun ξ η => by rw [F.tmul_right, F.mapSecond_tmul]⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨x, rfl⟩
    exact F.toBimodule.left_right_comm x z

end Supplements.ConnesFusion
