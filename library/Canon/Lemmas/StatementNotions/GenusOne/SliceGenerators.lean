/-
Generators of the cokernel of a matrix of operators, from those on a slice.
-/
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Generators of a cokernel from those on a slice

Let a `D`-linear map `ε : Q → Z` present a module `Z` over a ring `O` near a prime `I` of `O` that
kills `Z`: the members of `O ⊗ Q` that go to zero in `Z` are in `I • (O ⊗ Q)` up to a factor outside
`I`. For a matrix `X` with entries in `D` and a scalar `χ`, the cokernels of `X - χ` on vectors over
`Q` and on vectors over `Z` then agree modulo `I`, up to such factors: free generators of the latter
lift to free generators of the former, and a matrix that vanishes on the latter vanishes on the
former.

## Main results

* `StatementNotions.GenusOne.exists_generators_on_slice`
* `StatementNotions.GenusOne.exists_smul_baseChange_mem_of_slice`
-/

open Module TensorProduct

namespace StatementNotions.GenusOne

section Vectors

variable {O H D Q Z ι : Type*} [CommRing O] [CommRing H] [Algebra H O] [Ring D] [Algebra H D]
  [AddCommGroup Q] [Module H Q] [Module D Q] [IsScalarTower H D Q] [AddCommGroup Z] [Module O Z]
  [Module H Z] [IsScalarTower H O Z] [Module D Z] [IsScalarTower H D Z] [Fintype ι]

/-- The map `X - χ` on vectors. -/
private def shift (Q : Type*) [AddCommGroup Q] [Module H Q] [Module D Q] [IsScalarTower H D Q]
    (X : Matrix ι ι D) (χ : H) : (ι → Q) →ₗ[H] ι → Q :=
  LinearMap.pi fun i => ∑ j, Algebra.lsmul H H Q (X i j) ∘ₗ LinearMap.proj j - χ • LinearMap.proj i

private theorem shift_apply (X : Matrix ι ι D) (χ : H) (u : ι → Q) (i : ι) :
    shift Q X χ u i = ∑ j, X i j • u j - χ • u i := by
  simp [shift]

variable (O H) in
/-- The vectors over `Q` as vectors over `Z`. -/
private def evalVec (ε : Q →ₗ[D] Z) : O ⊗[H] (ι → Q) →ₗ[O] ι → Z :=
  LinearMap.pi fun i => AlgebraTensorModule.lift ((LinearMap.lsmul O (Q →ₗ[H] Z)).flip
    (ε.restrictScalars H)) ∘ₗ (LinearMap.proj (R := H) (φ := fun _ => Q) i).baseChange O

private theorem evalVec_surjective [DecidableEq ι] {ε : Q →ₗ[D] Z}
    (hε : Submodule.span O (Set.range ε) = ⊤) :
    Function.Surjective (evalVec O H ε : O ⊗[H] (ι → Q) →ₗ[O] ι → Z) := by
  have h (i : ι) : Submodule.span O (Set.range ε) ≤
      (LinearMap.range (evalVec O H ε)).comap (LinearMap.single O (fun _ => Z) i) := by
    rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    refine ⟨1 ⊗ₜ Pi.single i q, funext fun j => ?_⟩
    exact (one_smul O _).trans (Pi.apply_single (fun _ => ε) (fun _ => map_zero ε) i q j)
  intro z
  rw [← LinearMap.mem_range, ← Finset.univ_sum_single z]
  exact sum_mem fun i _ => h i (hε.ge trivial)

private theorem evalVec_shift [SMulCommClass O D Z] (ε : Q →ₗ[D] Z) (X : Matrix ι ι D) (χ : H)
    (t : O ⊗[H] (ι → Q)) :
    evalVec O H ε ((shift Q X χ).baseChange O t) = shift Z X χ (evalVec O H ε t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a u =>
    refine funext fun i => ?_
    change a • ε (shift Q X χ u i) = _
    rw [shift_apply, shift_apply, map_sub, map_sum, smul_sub, Finset.smul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) ?_
    · rw [map_smul, smul_comm]
      rfl
    · rw [← algebraMap_smul D χ, map_smul, algebraMap_smul, smul_comm]
      rfl

end Vectors

variable {O H D Q Z M₀ ι : Type*} [CommRing O] [CommRing H] [Algebra H O] [Ring D] [Algebra H D]
  [AddCommGroup Q] [Module H Q] [Module D Q] [IsScalarTower H D Q] [AddCommGroup Z] [Module O Z]
  [Module H Z] [IsScalarTower H O Z] [Module D Z] [IsScalarTower H D Z] [SMulCommClass O D Z]
  [AddCommGroup M₀] [Module H M₀] [Fintype ι] [DecidableEq ι] {I : Ideal O} [I.IsPrime]
  {ε : Q →ₗ[D] Z} (hε : Submodule.span O (Set.range ε) = ⊤)
  (hK : ∀ m : O ⊗[H] Q,
    AlgebraTensorModule.lift ((LinearMap.lsmul O (Q →ₗ[H] Z)).flip (ε.restrictScalars H)) m = 0 →
      ∃ s ∉ I, s • m ∈ I • (⊤ : Submodule O (O ⊗[H] Q))) {X : Matrix ι ι D} {χ : H}
  {p : (ι → Q) →ₗ[H] M₀} (hp0 : ∀ w, p w = 0 ↔ ∃ u : ι → Q, ∀ i, w i = ∑ j, X i j • u j - χ • u i)

include hε hK hp0

/-- Vectors that vanish in the cokernel over `Z` vanish in that over `Q` on the slice. -/
private theorem exists_smul_mem_of_evalVec {t : O ⊗[H] (ι → Q)} {s : O} (hs : s ∉ I) {z : ι → Z}
    (h : s • evalVec O H ε t = shift Z X χ z) :
    ∃ s ∉ I, s • p.baseChange O t ∈ I • (⊤ : Submodule O (O ⊗[H] M₀)) := by
  obtain ⟨U, rfl⟩ := evalVec_surjective (H := H) hε z
  let V := s • t - (shift Q X χ).baseChange O U
  have hV : evalVec O H ε V = 0 := by rw [map_sub, map_smul, evalVec_shift, h, sub_self]
  choose r hrI hr using fun i => hK ((LinearMap.proj i).baseChange O V) (congrFun hV i)
  refine ⟨(∏ i, r i) * s, Ideal.IsPrime.mul_notMem ‹_› (I.primeCompl.prod_mem fun i _ => hrI i) hs,
    ?_⟩
  have h1 : p ∘ₗ shift Q X χ = 0 := LinearMap.ext fun u =>
    (hp0 _).2 ⟨u, fun i => shift_apply X χ u i⟩
  have h2 : s • p.baseChange O t = p.baseChange O V := by
    rw [map_sub, map_smul, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h1,
      LinearMap.baseChange_zero, LinearMap.zero_apply, sub_zero]
  have h3 : V = ∑ i, (LinearMap.single H (fun _ => Q) i).baseChange O
      ((LinearMap.proj i).baseChange O V) := by
    clear_value V
    clear hV hr h2
    induction V using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, ← hx, ← hy]
    | tmul a u =>
      refine (congrArg (a ⊗ₜ[H] ·) (Finset.univ_sum_single u).symm).trans ?_
      exact tmul_sum ..
  rw [mul_smul, h2, ← map_smul, h3, Finset.smul_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← map_smul, ← LinearMap.comp_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul,
    map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_top_le_comap_smul_top I _ (hr i))

/-- **A matrix that vanishes on a slice**: let `T` be the endomorphism of the cokernel `M₀` of
`X - χ` on vectors over `Q` that belongs to the matrix `Y - a`. If `Y - a` vanishes on the cokernel
of `X - χ` on vectors over `Z`, then `T` vanishes modulo `I`, up to factors outside `I`. -/
theorem exists_smul_baseChange_mem_of_slice (hp : Function.Surjective p) {Y : Matrix ι ι D} {a : H}
    {T : M₀ →ₗ[H] M₀} (hT : ∀ w, T (p w) = p fun i => ∑ j, Y i j • w j - a • w i)
    (h : ∀ w : ι → Z, ∃ s ∉ I, ∃ z : ι → Z, ∀ i,
      s • (∑ j, Y i j • w j - a • w i) = ∑ j, X i j • z j - χ • z i) (m : O ⊗[H] M₀) :
    ∃ s ∉ I, s • T.baseChange O m ∈ I • (⊤ : Submodule O (O ⊗[H] M₀)) := by
  obtain ⟨t, rfl⟩ := LinearMap.lTensor_surjective O hp m
  obtain ⟨s, hs, z, hz⟩ := h (evalVec O H ε t)
  have h1 : T ∘ₗ p = p ∘ₗ shift Q Y a := LinearMap.ext fun w =>
    (hT w).trans (congrArg p (funext fun i => (shift_apply Y a w i).symm))
  obtain ⟨r, hr, h2⟩ := exists_smul_mem_of_evalVec hε hK hp0 (t := (shift Q Y a).baseChange O t) hs
    (z := z) (funext fun i => by
      rw [evalVec_shift, Pi.smul_apply, shift_apply, shift_apply, hz])
  refine ⟨r, hr, ?_⟩
  rwa [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← h1, LinearMap.baseChange_comp] at h2

/-- **Free generators of a cokernel lift from a slice.** Let `M₀` be the cokernel of `X - χ` on
vectors over `Q`. If vectors with one nonzero entry `b j`, in the slot `i₀`, freely generate the
cokernel of `X - χ` on vectors over `Z`, then as many members of `O ⊗ M₀` freely generate it. Both
are meant modulo `I` and up to factors outside `I`. -/
theorem exists_generators_on_slice {J : Type*} [Fintype J] (hI : ∀ a ∈ I, ∀ z : Z, a • z = 0)
    (hp : Function.Surjective p) {b : J → Z} {i₀ : ι} (h₁ : ∀ (a : J → O) (z : ι → Z),
      (∀ i, (if i = i₀ then ∑ j, a j • b j else 0) = ∑ j, X i j • z j - χ • z i) → ∀ j, a j ∈ I)
    (h₂ : ∀ w : ι → Z, ∃ a : J → O, ∃ s ∉ I, ∃ z : ι → Z, ∀ i,
      s • (w i - if i = i₀ then ∑ j, a j • b j else 0) = ∑ j, X i j • z j - χ • z i) :
    ∃ e : J → O ⊗[H] M₀,
      (∀ m, ∃ s ∉ I, ∃ a : J → O,
        s • (m - ∑ j, a j • e j) ∈ I • (⊤ : Submodule O (O ⊗[H] M₀))) ∧
      ∀ s ∉ I, ∀ a : J → O, s • ∑ j, a j • e j ∈ I • (⊤ : Submodule O (O ⊗[H] M₀)) →
        ∀ j, a j ∈ I := by
  -- the generators: lifts of the `b j`, in the slot `i₀`
  choose β hβ using fun j => evalVec_surjective (H := H) hε (Pi.single i₀ (b j))
  have hβ' (a : J → O) (i) : evalVec O H ε (∑ j, a j • β j) i =
      if i = i₀ then ∑ j, a j • b j else 0 := by
    simp only [map_sum, map_smul, hβ, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
      smul_zero]
    split_ifs <;> simp
  have hp' : Function.Surjective (p.baseChange O) := LinearMap.lTensor_surjective O hp
  refine ⟨fun j => p.baseChange O (β j), fun m => ?_, fun s hs a ha => ?_⟩
  · obtain ⟨t, rfl⟩ := hp' m
    obtain ⟨a, s, hs, z, hz⟩ := h₂ (evalVec O H ε t)
    obtain ⟨r, hr, h⟩ := exists_smul_mem_of_evalVec hε hK hp0 (t := t - ∑ j, a j • β j) hs (z := z)
      (funext fun i => by
        rw [map_sub, Pi.smul_apply, Pi.sub_apply, hβ', shift_apply, hz])
    exact ⟨r, hr, a, by simpa only [map_sub, map_sum, map_smul] using h⟩
  · simp only [← map_smul, ← map_sum] at ha
    rw [← LinearMap.range_eq_top.2 hp', ← Submodule.map_top, ← Submodule.map_smul''] at ha
    obtain ⟨Y, hY, hPY⟩ := ha
    have hfp : Function.Exact (shift Q X χ) p := fun w => by
      rw [hp0]
      exact ⟨fun ⟨u, hu⟩ => ⟨u, funext fun i => by rw [shift_apply, hu]⟩,
        fun ⟨u, hu⟩ => ⟨u, fun i => by rw [← hu, shift_apply]⟩⟩
    obtain ⟨U, hU⟩ := (lTensor_exact O hfp hp (s • ∑ j, a j • β j - Y)).1
      ((map_sub (p.baseChange O) _ _).trans (sub_eq_zero.2 hPY.symm))
    have hY0 : evalVec O H ε Y = 0 := (Submodule.mem_bot O).1 <| Submodule.smul_le.2
      (fun r hr n _ => funext fun i => hI r hr (n i))
      (Submodule.smul_top_le_comap_smul_top I (evalVec O H ε) hY)
    have h := h₁ (fun j => s * a j) (evalVec O H ε U) fun i => by
      rw [← shift_apply, ← evalVec_shift]
      refine Eq.trans ?_ (congrFun (congrArg (evalVec O H ε) hU.symm) i)
      rw [map_sub, hY0, sub_zero, map_smul, Pi.smul_apply, hβ', smul_ite, smul_zero,
        Finset.smul_sum]
      simp only [mul_smul]
    exact fun j => (Ideal.IsPrime.mem_or_mem ‹_› (h j)).resolve_left hs

end StatementNotions.GenusOne
