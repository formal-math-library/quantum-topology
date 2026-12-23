import Canon.Lemmas.GroupTheory.MagnusLie
import Canon.Lemmas.StatementNotions.CompleteHopf.TensorFiltration
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The completed tensor square of a graded algebra

The completion of a graded algebra by its degree is complete, and the completed tensor square of it
is the completion of the tensor square by the total degree.

## Main results

* `StatementNotions.isCompletion_degreeGE`
* `StatementNotions.isCompletion_gradedSquare`
-/

open GoldmanTuraev GradedCompletion
open scoped TensorProduct

noncomputable section

namespace StatementNotions

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℕ → Submodule k A}

/-- The parts of total degree `d` of the tensor square of a graded algebra multiply like those of a
graded algebra. -/
instance gradedMonoid_tensorFiltration [SetLike.GradedMonoid 𝒜] :
    SetLike.GradedMonoid (tensorFiltration 𝒜 𝒜) where
  one_mem := tmul_mem_tensorFiltration (add_zero 0) SetLike.GradedOne.one_mem
    SetLike.GradedOne.one_mem
  mul_mem i j s t hs ht := by
    refine (tensorFiltration_le (S := (tensorFiltration 𝒜 𝒜 (i + j)).comap
      (LinearMap.mulRight k t))).2 (fun a b hab x hx y hy => ?_) hs
    refine (tensorFiltration_le (S := (tensorFiltration 𝒜 𝒜 (i + j)).comap
      (LinearMap.mulLeft k (x ⊗ₜ[k] y)))).2 (fun a' b' hab' x' hx' y' hy' => ?_) ht
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_tensorFiltration (i := a + a') (j := b + b') (by omega)
      (SetLike.GradedMul.mul_mem hx hx') (SetLike.GradedMul.mul_mem hy hy')

/-- The completion of a graded algebra by its degree is complete. -/
theorem isCompletion_degreeGE [SetLike.GradedMonoid 𝒜] :
    IsCompletion (degreeGE 𝒜) (degreeGE 𝒜) LinearMap.id := by
  refine isCompletion_of_forall (degreeGE_antitone 𝒜) (degreeGE_antitone 𝒜) (fun _ _ => Iff.rfl)
    (fun m z => ⟨z, by simp⟩) (fun z hz => ext fun d => ?_) fun a ha => ?_
  · rw [mem_degreeGE.1 (hz (d + 1)) d (Nat.lt_succ_self d), map_zero]
  · refine ⟨mk 𝒜 fun d => ⟨component 𝒜 d (a (d + 1)), component_mem d _⟩, fun m =>
      mem_degreeGE.2 fun d hd => ?_⟩
    have h := mem_degreeGE.1 (ha (d + 1) m hd) d (Nat.lt_succ_self d)
    rw [map_sub, sub_eq_zero] at h
    rw [LinearMap.id_apply, map_sub, component_mk, h, sub_self]

section Square

variable (𝒜) [SetLike.GradedMonoid 𝒜]

/-- The inclusion `x ↦ x ⊗ 1` into the completed tensor square. -/
def gradedLeft : GradedCompletion 𝒜 →ₐ[k] GradedCompletion (tensorFiltration 𝒜 𝒜) :=
  GradedCompletion.map Algebra.TensorProduct.includeLeft fun d a ha => by
    rw [Algebra.TensorProduct.includeLeft_apply]
    exact tmul_mem_tensorFiltration (add_zero d) ha SetLike.GradedOne.one_mem

/-- The inclusion `x ↦ 1 ⊗ x` into the completed tensor square. -/
def gradedRight : GradedCompletion 𝒜 →ₐ[k] GradedCompletion (tensorFiltration 𝒜 𝒜) :=
  GradedCompletion.map Algebra.TensorProduct.includeRight fun d a ha => by
    rw [Algebra.TensorProduct.includeRight_apply]
    exact tmul_mem_tensorFiltration (zero_add d) SetLike.GradedOne.one_mem ha

variable {𝒜}

/-- The terms of `x ⊗ 1`. -/
theorem component_gradedLeft (d : ℕ) (x : GradedCompletion 𝒜) :
    component (tensorFiltration 𝒜 𝒜) d (gradedLeft 𝒜 x) = component 𝒜 d x ⊗ₜ 1 :=
  component_map _ _ d x

/-- The terms of `1 ⊗ x`. -/
theorem component_gradedRight (d : ℕ) (x : GradedCompletion 𝒜) :
    component (tensorFiltration 𝒜 𝒜) d (gradedRight 𝒜 x) = 1 ⊗ₜ component 𝒜 d x :=
  component_map _ _ d x

/-- The two factors of the completed tensor square commute. -/
theorem commute_gradedLeft_gradedRight (x y : GradedCompletion 𝒜) :
    Commute (gradedLeft 𝒜 x) (gradedRight 𝒜 y) := GradedCompletion.ext fun d => by
  rw [component_mul, component_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [component_gradedLeft, component_gradedRight, component_gradedLeft, component_gradedRight,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    mul_one, one_mul]
  rfl

/-- The map `x ↦ x ⊗ 1` respects the filtrations by degree. -/
theorem gradedLeft_mem (m : ℕ) : degreeGE 𝒜 m ≤
    (degreeGE (tensorFiltration 𝒜 𝒜) m).comap (gradedLeft 𝒜).toLinearMap := fun x hx =>
  mem_degreeGE.2 fun d hd => by
    rw [AlgHom.toLinearMap_apply, component_gradedLeft, mem_degreeGE.1 hx d hd,
      TensorProduct.zero_tmul]

/-- The map `x ↦ 1 ⊗ x` respects the filtrations by degree. -/
theorem gradedRight_mem (m : ℕ) : degreeGE 𝒜 m ≤
    (degreeGE (tensorFiltration 𝒜 𝒜) m).comap (gradedRight 𝒜).toLinearMap := fun x hx =>
  mem_degreeGE.2 fun d hd => by
    rw [AlgHom.toLinearMap_apply, component_gradedRight, mem_degreeGE.1 hx d hd,
      TensorProduct.tmul_zero]

/-- The first term of `x ⊗ y` is the tensor product of the first terms. -/
theorem component_tensorLift_tmul {i j : ℕ} {x y : GradedCompletion 𝒜} (hx : x ∈ degreeGE 𝒜 i)
    (hy : y ∈ degreeGE 𝒜 j) : component (tensorFiltration 𝒜 𝒜) (i + j)
      (tensorLift (gradedLeft 𝒜) (gradedRight 𝒜) (x ⊗ₜ y)) =
        component 𝒜 i x ⊗ₜ component 𝒜 j y := by
  refine (component_add_mul_of_mem_degreeGE (gradedLeft_mem i hx) (gradedRight_mem j hy)).trans ?_
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, component_gradedLeft,
    component_gradedRight, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end Square

section Decomposition

variable (𝒜) [GradedAlgebra 𝒜]

/-- The term of degree `i` of an element of a graded algebra, in the completion. -/
def gradedTerm (i : ℕ) : A →ₗ[k] GradedCompletion 𝒜 :=
  ofHomogeneous 𝒜 i ∘ₗ DirectSum.component k ℕ (fun i => 𝒜 i) i ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

variable {𝒜}

/-- The term of degree `i` of a homogeneous element. -/
theorem gradedTerm_of_mem {i j : ℕ} {a : A} (ha : a ∈ 𝒜 j) :
    gradedTerm 𝒜 i a = if i = j then ofHomogeneous 𝒜 j ⟨a, ha⟩ else 0 := by
  change ofHomogeneous 𝒜 i (DirectSum.decompose 𝒜 a i) = _
  rw [DirectSum.decompose_of_mem 𝒜 ha]
  split_ifs with h
  · subst h
    rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ h, map_zero]

variable (𝒜) in
/-- The terms of total degree `m` of a tensor, as a tensor over the completion. -/
def gradedSection (m : ℕ) : A ⊗[k] A →ₗ[k] GradedCompletion 𝒜 ⊗[k] GradedCompletion 𝒜 :=
  ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
    TensorProduct.map (gradedTerm 𝒜 q.1) (gradedTerm 𝒜 q.2)

/-- The terms of a tensor of homogeneous elements. -/
theorem gradedSection_tmul {i j : ℕ} {a b : A} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) :
    gradedSection 𝒜 (i + j) (a ⊗ₜ b) = ofHomogeneous 𝒜 i ⟨a, ha⟩ ⊗ₜ ofHomogeneous 𝒜 j ⟨b, hb⟩ := by
  rw [gradedSection, LinearMap.sum_apply, Finset.sum_eq_single_of_mem (i, j)
    (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)]
  · rw [TensorProduct.map_tmul, gradedTerm_of_mem ha, gradedTerm_of_mem hb, if_pos rfl, if_pos rfl]
  · intro q hq hne
    rw [TensorProduct.map_tmul, gradedTerm_of_mem ha, gradedTerm_of_mem hb]
    split_ifs with h1 h2
    · exact absurd (Prod.ext h1 h2) hne
    · rw [TensorProduct.tmul_zero]
    all_goals rw [TensorProduct.zero_tmul]

/-- The homogeneous element of the completed tensor square with a given term. -/
theorem component_tensorLift_gradedSection {m : ℕ} (d : ℕ) {w : A ⊗[k] A}
    (hw : w ∈ tensorFiltration 𝒜 𝒜 m) :
    component (tensorFiltration 𝒜 𝒜) d (tensorLift (gradedLeft 𝒜) (gradedRight 𝒜)
      (gradedSection 𝒜 m w)) = if d = m then w else 0 := by
  refine (tensorFiltration_le (S := LinearMap.eqLocus (component (tensorFiltration 𝒜 𝒜) d ∘ₗ
    tensorLift (gradedLeft 𝒜) (gradedRight 𝒜) ∘ₗ gradedSection 𝒜 m)
      (if d = m then LinearMap.id else 0))).2 (fun i j hij a ha b hb => ?_) hw |>.trans ?_
  · subst hij
    have hl : gradedLeft 𝒜 (ofHomogeneous 𝒜 i ⟨a, ha⟩) = ofHomogeneous (tensorFiltration 𝒜 𝒜) i
        ⟨a ⊗ₜ 1, tmul_mem_tensorFiltration (add_zero i) ha SetLike.GradedOne.one_mem⟩ :=
      GradedCompletion.ext fun e => by
        rw [component_gradedLeft, component_ofHomogeneous, component_ofHomogeneous]
        split_ifs
        · rfl
        · rw [TensorProduct.zero_tmul]
    have hr : gradedRight 𝒜 (ofHomogeneous 𝒜 j ⟨b, hb⟩) = ofHomogeneous (tensorFiltration 𝒜 𝒜) j
        ⟨1 ⊗ₜ b, tmul_mem_tensorFiltration (zero_add j) SetLike.GradedOne.one_mem hb⟩ :=
      GradedCompletion.ext fun e => by
        rw [component_gradedRight, component_ofHomogeneous, component_ofHomogeneous]
        split_ifs
        · rfl
        · rw [TensorProduct.tmul_zero]
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply, gradedSection_tmul ha hb]
    refine (congrArg (component (tensorFiltration 𝒜 𝒜) d) ((congrArg₂ (· * ·) hl hr).trans
      (ofHomogeneous_mul _ _))).trans ((component_ofHomogeneous _ _ _).trans ?_)
    split_ifs
    · rw [LinearMap.id_apply]
      exact (Algebra.TensorProduct.tmul_mul_tmul a 1 1 b).trans (by rw [mul_one, one_mul])
    · rfl
  · split_ifs <;> rfl

/-- A tensor without terms of lower total degree is, to the next order, the sum of its terms of
total degree `m`. -/
theorem sub_gradedSection_mem {m : ℕ} {t : GradedCompletion 𝒜 ⊗[k] GradedCompletion 𝒜}
    (ht : t ∈ tensorFiltration (degreeGE 𝒜) (degreeGE 𝒜) m) :
    t - gradedSection 𝒜 m (component (tensorFiltration 𝒜 𝒜) m
      (tensorLift (gradedLeft 𝒜) (gradedRight 𝒜) t)) ∈
        tensorFiltration (degreeGE 𝒜) (degreeGE 𝒜) (m + 1) := by
  refine (tensorFiltration_le (S := (tensorFiltration (degreeGE 𝒜) (degreeGE 𝒜) (m + 1)).comap
    (LinearMap.id - gradedSection 𝒜 m ∘ₗ component (tensorFiltration 𝒜 𝒜) m ∘ₗ
      tensorLift (gradedLeft 𝒜) (gradedRight 𝒜)))).2 (fun i j hij x hx y hy => ?_) ht
  subst hij
  have hterm : ∀ {i : ℕ} {x : GradedCompletion 𝒜}, x ∈ degreeGE 𝒜 i →
      x - ofHomogeneous 𝒜 i ⟨component 𝒜 i x, component_mem i x⟩ ∈ degreeGE 𝒜 (i + 1) :=
    fun {i x} hx => mem_degreeGE.2 fun d hd => by
      rw [map_sub, component_ofHomogeneous]
      split_ifs with h
      · rw [h, sub_self]
      · rw [mem_degreeGE.1 hx d (by omega), sub_zero]
  rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    component_tensorLift_tmul hx hy, gradedSection_tmul (component_mem i x) (component_mem j y),
    LinearMap.id_apply]
  have h := add_mem (tmul_mem_tensorFiltration (m := i + j + 1) (by omega) (hterm hx) hy)
    (tmul_mem_tensorFiltration (m := i + j + 1) (by omega)
      (ofHomogeneous_mem_degreeGE i ⟨component 𝒜 i x, component_mem i x⟩) (hterm hy))
  rwa [TensorProduct.sub_tmul, TensorProduct.tmul_sub, sub_add_sub_cancel] at h

/-- **The completed tensor square** of the completion of a graded algebra is the completion of the
tensor square by the total degree. -/
theorem isCompletion_gradedSquare :
    IsCompletion (tensorFiltration (degreeGE 𝒜) (degreeGE 𝒜)) (degreeGE (tensorFiltration 𝒜 𝒜))
      (tensorLift (gradedLeft 𝒜) (gradedRight 𝒜)) := by
  have h := isCompletion_degreeGE (𝒜 := tensorFiltration 𝒜 𝒜)
  have hT := antitone_tensorFiltration (degreeGE_antitone 𝒜) (degreeGE_antitone 𝒜)
  have h1 : ∀ m, tensorFiltration (degreeGE 𝒜) (degreeGE 𝒜) m ≤
      (degreeGE (tensorFiltration 𝒜 𝒜) m).comap (tensorLift (gradedLeft 𝒜) (gradedRight 𝒜)) :=
    fun m => tensorFiltration_le.2 fun i j hij x hx y hy => by
      subst hij
      exact mul_mem_degreeGE (gradedLeft_mem i hx) (gradedRight_mem j hy)
  refine isCompletion_of_forall hT (degreeGE_antitone _)
    (fun m t => ⟨fun ht => ?_, fun ht => h1 m ht⟩) (fun m z => ?_) (fun z hz => h.eq_zero hz)
    fun a ha => h.exists_limit
      (a := fun m => tensorLift (gradedLeft 𝒜) (gradedRight 𝒜) (a m)) fun m m' hm => by
        rw [← map_sub]
        exact h1 m (ha m m' hm)
  · induction m with
    | zero =>
      rw [tensorFiltration_zero (degreeGE_zero 𝒜) (degreeGE_zero 𝒜)]
      exact Submodule.mem_top
    | succ m ih =>
      have h2 := sub_gradedSection_mem (ih (degreeGE_antitone _ (Nat.le_succ m) ht))
      rw [mem_degreeGE.1 ht m (Nat.lt_succ_self m), map_zero] at h2
      exact (sub_zero t).symm ▸ h2
  · induction m with
    | zero => exact ⟨0, by rw [degreeGE_zero]; exact Submodule.mem_top⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + gradedSection 𝒜 m (component (tensorFiltration 𝒜 𝒜) m
        (z - tensorLift (gradedLeft 𝒜) (gradedRight 𝒜) t)), mem_degreeGE.2 fun d hd => ?_⟩
      rw [map_add, ← sub_sub, map_sub,
        component_tensorLift_gradedSection d (component_mem m _)]
      split_ifs with hdm
      · rw [hdm, sub_self]
      · rw [mem_degreeGE.1 ht d (by omega), sub_zero]

end Decomposition

end StatementNotions
