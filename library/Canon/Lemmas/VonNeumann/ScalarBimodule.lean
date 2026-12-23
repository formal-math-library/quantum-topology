/-
The scalars as a von Neumann algebra, their standard form, and Hilbert spaces as their bimodules.
-/
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hilbert spaces as bimodules over the scalars

The operators on the Hilbert space `ℂ` form the algebra of scalars, in standard form on `ℂ`
itself, and every Hilbert space is a bimodule over it. Over such algebras every bounded map out
of the standard space is a bounded vector and Connes fusion is the tensor product of Hilbert
spaces.

## Main definitions

* `VonNeumannAlgebra.ScalarBimodule.scalar`: the algebra.
* `VonNeumannAlgebra.ScalarBimodule.standard`: its standard form.
* `VonNeumannAlgebra.ScalarBimodule.ofSpace`: a Hilbert space as a bimodule.

## Main results

* `VonNeumannAlgebra.IsScalar.inner_tmul`: inner products in a fusion over scalars.
-/

universe u

open CategoryTheory Filter
open scoped InnerProductSpace ComplexOrder ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- All elements of the algebra are multiples of the unit. -/
def IsScalar (M : VonNeumannAlgebra H) : Prop :=
  ∀ x : M.toStarSubalgebra, ∃ c : ℂ, x = c • 1

namespace IsScalar

variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- Scalars commute with every operator under a right action. -/
theorem commute_right (hN : IsScalar N) (X : Bimodule M N) {G : Type u} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] {a : N.toStarSubalgebra →⋆ₐ[ℂ] (G →L[ℂ] G)ᵐᵒᵖ}
    (f : G →L[ℂ] X.space) (y : N.toStarSubalgebra) :
    f ∘L (a y).unop = (X.right y).unop ∘L f := by
  obtain ⟨c, rfl⟩ := hN y
  ext v
  simp

/-- Every bounded map out of the standard space is a bounded vector. -/
theorem mem_boundedVectors (hN : IsScalar N) (T : StandardForm N) (X : Bimodule M N)
    (f : T.space →L[ℂ] X.space) : f ∈ T.boundedVectors X :=
  StandardForm.mem_boundedVectors.2 fun y => hN.commute_right X f y

/-- The bounded vector that sends `v` to `x` and kills the complement of `v`. -/
def vector (hN : IsScalar N) (T : StandardForm N) (X : Bimodule M N) (v : T.space) (x : X.space) :
    T.boundedVectors X :=
  ⟨InnerProductSpace.rankOne ℂ x v, hN.mem_boundedVectors T X _⟩

/-- Its values. -/
@[simp] theorem vector_apply (hN : IsScalar N) (T : StandardForm N) (X : Bimodule M N)
    (v w : T.space) (x : X.space) :
    (hN.vector T X v x : T.space →L[ℂ] X.space) w = ⟪v, w⟫_ℂ • x := rfl

/-- The standard space of scalars is a line through each of its unit vectors. -/
theorem eq_inner_smul (hN : IsScalar N) (T : StandardForm N) {v : T.space} (hv : ‖v‖ = 1)
    (w : T.space) : w = ⟪v, w⟫_ℂ • v := by
  have hz : InnerProductSpace.rankOne ℂ v v ∈ Set.centralizer (Set.range T.rep) := by
    refine Set.mem_centralizer_iff.2 fun g hg => ?_
    obtain ⟨y, rfl⟩ := hg
    obtain ⟨c, rfl⟩ := hN y
    ext u
    simp
  obtain ⟨y, hy⟩ := (T.mem_commutant _).1 hz
  obtain ⟨c, rfl⟩ := hN y
  have hc : c = 1 := by
    have h := congrArg (fun A : T.space →L[ℂ] T.space => ⟪v, A v⟫_ℂ) hy
    have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
    simpa [hv, hv0] using h
  have h := congrArg (fun A : T.space →L[ℂ] T.space => A w) hy
  simpa [hc] using h

/-- A standard form of a nonzero algebra has a unit vector. -/
theorem exists_norm_eq_one [Nontrivial H] (S : StandardForm M) : ∃ v : S.space, ‖v‖ = 1 := by
  by_contra h
  push Not at h
  have h0 : ∀ v : S.space, v = 0 := fun v => by
    by_contra hv
    exact h ((‖v‖⁻¹ : ℂ) • v) (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)])
  have h1 : (1 : M.toStarSubalgebra) = 0 := S.rep_injective <|
    ContinuousLinearMap.ext fun v => by rw [h0 (S.rep 1 v), h0 (S.rep 0 v)]
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  have h2 := congrArg (fun z : M.toStarSubalgebra => (z : H →L[ℂ] H) (x - y)) h1
  exact hxy (sub_eq_zero.1 (by simpa using h2))

/-- The inner product of elementary tensors in a fusion over scalars. -/
theorem inner_tmul (hN : IsScalar N) {T : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
    (F : RelativeTensorProduct T X Y) {v : T.space} (hv : ‖v‖ = 1) (ξ ξ' : T.boundedVectors X)
    (η η' : Y.space) :
    ⟪F.tmul ξ η, F.tmul ξ' η'⟫_ℂ =
      ⟪(ξ : T.space →L[ℂ] X.space) v, (ξ' : T.space →L[ℂ] X.space) v⟫_ℂ * ⟪η, η'⟫_ℂ := by
  obtain ⟨c, hc⟩ := hN (StandardForm.innerN ξ ξ')
  have h : ⟪(ξ : T.space →L[ℂ] X.space) v, (ξ' : T.space →L[ℂ] X.space) v⟫_ℂ = c := by
    have h' := congrArg (fun A : T.space →L[ℂ] T.space => ⟪v, A v⟫_ℂ)
      (StandardForm.rep_innerN ξ ξ')
    simp only [hc, map_smul, map_one, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right] at h'
    rw [← h']
    simp [hv]
  rw [F.inner_tmul, hc, h, map_smul, map_one]
  simp

end IsScalar

namespace ScalarBimodule

/-- The scalars, as all operators on `ℂ`. -/
def scalar : VonNeumannAlgebra ℂ where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    refine Set.Subset.antisymm (fun x _ => Set.mem_univ x) fun x hx => ?_
    exact Set.mem_centralizer_iff.2 fun y hy => (hy x hx).symm

/-- The value at `1` determines a scalar. -/
theorem eq_smul_one (x : scalar.toStarSubalgebra) : x = (x : ℂ →L[ℂ] ℂ) 1 • 1 :=
  Subtype.ext <| ContinuousLinearMap.ext_ring <| by simp

/-- All elements of `scalar` are multiples of the unit. -/
theorem isScalar : IsScalar scalar := fun x => ⟨_, eq_smul_one x⟩

/-- The scalars commute. -/
theorem mul_comm' (x y : scalar.toStarSubalgebra) : x * y = y * x := by
  rw [eq_smul_one x, eq_smul_one y, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((x : ℂ →L[ℂ] ℂ) 1)]

/-- The value at `1` of a product. -/
theorem mul_apply_one (x y : scalar.toStarSubalgebra) :
    ((x * y : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 =
      (x : ℂ →L[ℂ] ℂ) 1 * (y : ℂ →L[ℂ] ℂ) 1 := by
  conv_lhs => rw [eq_smul_one x, eq_smul_one y]
  simp [mul_comm]

/-- The value at `1` of an adjoint. -/
theorem star_apply_one (x : scalar.toStarSubalgebra) :
    ((star x : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 = conj ((x : ℂ →L[ℂ] ℂ) 1) := by
  conv_lhs => rw [eq_smul_one x]
  simp

/-- The value at `1` of an adjoint operator. -/
theorem star_coe_apply_one (x : scalar.toStarSubalgebra) :
    (star (x : ℂ →L[ℂ] ℂ)) 1 = conj ((x : ℂ →L[ℂ] ℂ) 1) :=
  star_apply_one x

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The scalars acting on a Hilbert space. -/
def act : scalar.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E) where
  toFun y := (y : ℂ →L[ℂ] ℂ) 1 • (1 : E →L[ℂ] E)
  map_one' := by simp
  map_mul' x y := by rw [mul_apply_one, smul_mul_smul_comm, mul_one]
  map_zero' := by simp
  map_add' x y := by simp [add_smul]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' x := by rw [star_apply_one, star_smul, star_one]; rfl

/-- The same action from the right. -/
def actOp : scalar.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E)ᵐᵒᵖ where
  toFun y := MulOpposite.op (act E y)
  map_one' := by rw [map_one, MulOpposite.op_one]
  map_mul' x y := by rw [← MulOpposite.op_mul, ← map_mul, mul_comm' x y]
  map_zero' := by rw [map_zero, MulOpposite.op_zero]
  map_add' x y := by rw [map_add, MulOpposite.op_add]
  commutes' c := by rw [AlgHomClass.commutes]; rfl
  map_star' x := by rw [map_star, MulOpposite.op_star]

/-- The action is normal. -/
theorem isNormalMap_act : IsNormalMap fun y => act E y := by
  refine ⟨fun y => ?_, fun x _ => ?_⟩
  · refine (norm_smul_le ((y : ℂ →L[ℂ] ℂ) 1) (1 : E →L[ℂ] E)).trans ?_
    calc ‖(y : ℂ →L[ℂ] ℂ) 1‖ * ‖(1 : E →L[ℂ] E)‖ ≤ ‖(y : ℂ →L[ℂ] ℂ) 1‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (norm_nonneg _)
      _ ≤ ‖(y : ℂ →L[ℂ] ℂ)‖ := by
          simpa only [mul_one, norm_one] using (y : ℂ →L[ℂ] ℂ).le_opNorm 1
  · rw [ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto]
    intro v φ
    show Tendsto (fun y : scalar.toStarSubalgebra => φ ((y : ℂ →L[ℂ] ℂ) 1 • v)) _
      (nhds (φ ((x : ℂ →L[ℂ] ℂ) 1 • v)))
    simp only [map_smul, smul_eq_mul]
    refine Tendsto.mul_const _ ?_
    exact (((ContinuousLinearMapWOT.continuous_dual_apply (σ := RingHom.id ℂ) (1 : ℂ)
      (ContinuousLinearMap.id ℂ ℂ)).tendsto (toWOT x)).comp
      (tendsto_comap (f := (toWOT : scalar.toStarSubalgebra → ℂ →WOT[ℂ] ℂ)))).mono_left inf_le_left

/-- A Hilbert space as a bimodule over the scalars. -/
def ofSpace : Bimodule scalar scalar where
  space := E
  left := act E
  right := actOp E
  left_normal := isNormalMap_act E
  right_normal := isNormalMap_act E
  left_right_comm x y := by
    show act E x * act E y = act E y * act E x
    rw [← map_mul, ← map_mul, mul_comm']

/-- The standard form of the scalars on `ℂ`. -/
def standard : StandardForm scalar where
  space := ℂ
  rep := act ℂ
  rep_injective x y h := by
    rw [eq_smul_one x, eq_smul_one y]
    have h' := congrArg (fun A : ℂ →L[ℂ] ℂ => A 1) h
    simp [act] at h'
    rw [h']
  rep_normal := isNormalMap_act ℂ
  mem_range_rep z _ :=
    ⟨⟨z, StarSubalgebra.mem_top⟩, ContinuousLinearMap.ext_ring (by simp [act])⟩
  J := starₗᵢ ℂ
  J_J := star_star
  cone := {z | 0 ≤ z}
  cone_eq := by
    ext ξ
    simp only [Set.mem_ofPred_eq, RCLike.inner_apply']
    refine ⟨fun hξ η hη => mul_nonneg (star_nonneg_iff.2 hξ) hη, fun h => ?_⟩
    have h1 := h 1 zero_le_one
    rw [mul_one] at h1
    exact star_nonneg_iff.1 h1
  right := actOp ℂ
  right_apply y ξ := by
    show act ℂ y ξ = star (act ℂ (star y) (star ξ))
    simp [act, star_coe_apply_one]
  right_normal := isNormalMap_act ℂ
  mem_commutant z := by
    refine ⟨fun _ => ⟨⟨z, StarSubalgebra.mem_top⟩, ContinuousLinearMap.ext_ring ?_⟩, ?_⟩
    · show act ℂ _ 1 = z 1
      simp [act]
    · rintro ⟨y, rfl⟩
      refine Set.mem_centralizer_iff.2 fun g hg => ?_
      obtain ⟨x, rfl⟩ := hg
      exact (ofSpace ℂ).left_right_comm x y
  right_of_mem_center _ _ := rfl
  J_of_mem_cone ξ hξ := Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 hξ).2.symm
  mul_right_mem_cone a ξ hξ := by
    show 0 ≤ act ℂ a (act ℂ (star a) ξ)
    simp only [act]
    simp [star_coe_apply_one, ← mul_assoc, Complex.mul_conj']
    exact mul_nonneg (pow_nonneg (Complex.zero_le_real.2 (norm_nonneg _)) 2) hξ

end ScalarBimodule

end VonNeumannAlgebra

end
