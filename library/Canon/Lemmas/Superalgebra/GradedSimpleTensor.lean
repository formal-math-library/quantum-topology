/-
Graded-simple superalgebras: the graded tensor product and the super-opposite algebra.
-/
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.TensorCoherence
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Maps

/-!
# The graded tensor product of graded-simple superalgebras

A two-sided ideal of a superalgebra is homogeneous when it contains the even and the odd part
of each of its elements.  Let `A` and `B` be superalgebras over a field whose only homogeneous
two-sided ideals are `0` and the whole algebra, and let the supercentre of `A` be the field.
Then the only homogeneous two-sided ideals of the graded tensor product `A ⊗̂ B` are `0` and
`A ⊗̂ B` (`GradedTensorProduct.eq_bot_or_eq_top_of_isHomogeneous`), and the same holds for the
super-opposite algebra of `A` (`Algebra.SuperOpposite.eq_bot_or_eq_top_of_isHomogeneous`).

The proof for `A ⊗̂ B` takes a nonzero homogeneous element of the ideal with the least number of
nonzero coefficients over a homogeneous basis of `B`, makes one coefficient `1`, and finds that
all the coefficients are then supercentral in `A`, so that the element is `1 ⊗ b`.
-/

universe u v w

open scoped TensorProduct

namespace GradedTensorProduct

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Type w} [Ring B] [Algebra k B]
  (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- An element of `A ⊗̂ B` is zero when all its coefficients over the homogeneous basis of `B`
are zero. -/
theorem eq_zero_of_forall_coeff_eq_zero {z : 𝒜 ᵍ⊗[k] ℬ} (h : ∀ β, coeff 𝒜 ℬ β z = 0) : z = 0 := by
  classical
  have h1 : TensorProduct.equivFinsuppOfBasisRight (homBasis ℬ)
      ((GradedTensorProduct.of k 𝒜 ℬ).symm z) = 0 := Finsupp.ext fun β => h β
  simpa using h1

/-- The set of the basis vectors of `B` at which an element of `A ⊗̂ B` has a nonzero
coefficient is finite. -/
theorem finite_setOf_coeff_ne_zero (z : 𝒜 ᵍ⊗[k] ℬ) : {β | coeff 𝒜 ℬ β z ≠ 0}.Finite := by
  classical
  refine Set.Finite.subset (TensorProduct.equivFinsuppOfBasisRight (homBasis ℬ)
    ((GradedTensorProduct.of k 𝒜 ℬ).symm z)).support.finite_toSet fun β hβ => ?_
  exact Finsupp.mem_support_iff.mpr hβ

/-- The coefficients of the homogeneous components of an element of `A ⊗̂ B`: the coefficient at
`β` of the component of degree `i` is the component of degree `i - |β|` of the coefficient at
`β`. -/
theorem coeff_proj (β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) (i : ZMod 2)
    (z : 𝒜 ᵍ⊗[k] ℬ) :
    coeff 𝒜 ℬ β (GradedAlgebra.proj (TenfoldWay.tensorGrading 𝒜 ℬ) i z) =
      GradedAlgebra.proj 𝒜 (i - β.1) (coeff 𝒜 ℬ β z) := by
  have key : ∀ (j : ZMod 2) (w : 𝒜 ᵍ⊗[k] ℬ), w ∈ TenfoldWay.tensorGrading 𝒜 ℬ j →
      coeff 𝒜 ℬ β (GradedAlgebra.proj (TenfoldWay.tensorGrading 𝒜 ℬ) i w) =
        GradedAlgebra.proj 𝒜 (i - β.1) (coeff 𝒜 ℬ β w) := by
    intro j w hw
    rw [Algebra.SuperOpposite.proj_of_mem _ hw,
      Algebra.SuperOpposite.proj_of_mem 𝒜 (coeff_mem 𝒜 ℬ hw β)]
    by_cases h : i = j
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun h' => h (sub_left_injective h')), map_zero]
  have hz := Algebra.SuperOpposite.proj_zero_add_proj_one (TenfoldWay.tensorGrading 𝒜 ℬ) z
  conv_lhs => rw [← hz]
  conv_rhs => rw [← hz]
  have h0 : GradedAlgebra.proj (TenfoldWay.tensorGrading 𝒜 ℬ) 0 z ∈
      TenfoldWay.tensorGrading 𝒜 ℬ 0 := SetLike.coe_mem _
  have h1 : GradedAlgebra.proj (TenfoldWay.tensorGrading 𝒜 ℬ) 1 z ∈
      TenfoldWay.tensorGrading 𝒜 ℬ 1 := SetLike.coe_mem _
  rw [map_add, map_add, map_add, map_add, key 0 _ h0, key 1 _ h1]

/-- The coefficients at `β₀` of the elements of a left ideal `I` of `A ⊗̂ B` whose coefficients
vanish wherever those of `z` vanish form a left ideal of `A`. -/
def coeffIdeal (I : Ideal (𝒜 ᵍ⊗[k] ℬ)) (z : 𝒜 ᵍ⊗[k] ℬ)
    (β₀ : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) : Ideal A where
  carrier := {a | ∃ w ∈ I, (∀ β, coeff 𝒜 ℬ β z = 0 → coeff 𝒜 ℬ β w = 0) ∧ coeff 𝒜 ℬ β₀ w = a}
  add_mem' := by
    rintro a a' ⟨w, hw, hs, rfl⟩ ⟨w', hw', hs', rfl⟩
    exact ⟨w + w', I.add_mem hw hw', fun β hβ => by rw [map_add, hs β hβ, hs' β hβ, add_zero],
      map_add _ _ _⟩
  zero_mem' := ⟨0, I.zero_mem, fun _ _ => map_zero _, map_zero _⟩
  smul_mem' := by
    rintro c a ⟨w, hw, hs, rfl⟩
    exact ⟨(c ᵍ⊗ₜ[k] (1 : B)) * w, I.mul_mem_left _ hw,
      fun β hβ => by rw [coeff_left_mul, hs β hβ, mul_zero], coeff_left_mul 𝒜 ℬ β₀ c w⟩

variable {𝒜 ℬ}

/-- The coefficient of `z` at `β₀` lies in the ideal of the coefficients. -/
theorem coeff_mem_coeffIdeal {I : Ideal (𝒜 ᵍ⊗[k] ℬ)} {z : 𝒜 ᵍ⊗[k] ℬ} (hz : z ∈ I)
    (β₀ : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) :
    coeff 𝒜 ℬ β₀ z ∈ coeffIdeal 𝒜 ℬ I z β₀ :=
  ⟨z, hz, fun _ h => h, rfl⟩

/-- For a two-sided ideal `I` the ideal of the coefficients is two-sided. -/
theorem coeffIdeal_isTwoSided {I : Ideal (𝒜 ᵍ⊗[k] ℬ)} (hI : I.IsTwoSided) (z : 𝒜 ᵍ⊗[k] ℬ)
    (β₀ : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) :
    (coeffIdeal 𝒜 ℬ I z β₀).IsTwoSided := by
  have key : ∀ (j : ZMod 2) (b : A), b ∈ 𝒜 j → ∀ a ∈ coeffIdeal 𝒜 ℬ I z β₀,
      a * b ∈ coeffIdeal 𝒜 ℬ I z β₀ := by
    rintro j b hb a ⟨w, hw, hs, rfl⟩
    refine ⟨((-1 : k) ^ (j.val * β₀.1.val)) • (w * (b ᵍ⊗ₜ[k] (1 : B))),
      Submodule.smul_of_tower_mem I _ (I.mul_mem_right _ hw), fun β hβ => ?_, ?_⟩
    · rw [map_smul, coeff_mul_left 𝒜 ℬ β hb, hs β hβ, zero_mul, smul_zero, smul_zero]
    · rw [map_smul, coeff_mul_left 𝒜 ℬ β₀ hb, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_smul]
  refine ⟨fun {a} b ha => ?_⟩
  rw [← Algebra.SuperOpposite.proj_zero_add_proj_one 𝒜 b, mul_add]
  have h0 : GradedAlgebra.proj 𝒜 0 b ∈ 𝒜 0 := SetLike.coe_mem _
  have h1 : GradedAlgebra.proj 𝒜 1 b ∈ 𝒜 1 := SetLike.coe_mem _
  exact (coeffIdeal 𝒜 ℬ I z β₀).add_mem (key 0 _ h0 a ha) (key 1 _ h1 a ha)

/-- For a homogeneous ideal `I` the ideal of the coefficients is homogeneous. -/
theorem coeffIdeal_isHomogeneous {I : Ideal (𝒜 ᵍ⊗[k] ℬ)}
    (hI : I.IsHomogeneous (TenfoldWay.tensorGrading 𝒜 ℬ)) (z : 𝒜 ᵍ⊗[k] ℬ)
    (β₀ : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) :
    (coeffIdeal 𝒜 ℬ I z β₀).IsHomogeneous 𝒜 := by
  rintro i a ⟨w, hw, hs, rfl⟩
  refine ⟨GradedAlgebra.proj (TenfoldWay.tensorGrading 𝒜 ℬ) (i + β₀.1) w, hI _ hw,
    fun β hβ => ?_, ?_⟩
  · rw [coeff_proj, hs β hβ, map_zero]
  · rw [coeff_proj, add_sub_cancel_right]
    rfl

variable (𝒜 ℬ)

/-- The component of degree `i` of `1 ⊗ b` is `1 ⊗ bᵢ`, for `bᵢ` the component of degree `i` of
`b`. -/
theorem proj_one_tmul (i : ZMod 2) (b : B) :
    GradedAlgebra.proj (TenfoldWay.tensorGrading 𝒜 ℬ) i ((1 : A) ᵍ⊗ₜ[k] b) =
      (1 : A) ᵍ⊗ₜ[k] (GradedAlgebra.proj ℬ i b) := by
  have key : ∀ (j : ZMod 2) (c : B), c ∈ ℬ j →
      GradedAlgebra.proj (TenfoldWay.tensorGrading 𝒜 ℬ) i ((1 : A) ᵍ⊗ₜ[k] c) =
        (1 : A) ᵍ⊗ₜ[k] (GradedAlgebra.proj ℬ i c) := by
    intro j c hc
    rw [Algebra.SuperOpposite.proj_of_mem _ (one_tmul_mem_tensorGrading 𝒜 ℬ hc),
      Algebra.SuperOpposite.proj_of_mem ℬ hc]
    split_ifs
    · rfl
    · exact (map_zero (includeRight 𝒜 ℬ)).symm
  have hadd : ∀ x y : B, ((1 : A) ᵍ⊗ₜ[k] (x + y) : 𝒜 ᵍ⊗[k] ℬ) =
      (1 : A) ᵍ⊗ₜ[k] x + (1 : A) ᵍ⊗ₜ[k] y := fun x y => map_add (includeRight 𝒜 ℬ) x y
  have hb := Algebra.SuperOpposite.proj_zero_add_proj_one ℬ b
  have h0 : GradedAlgebra.proj ℬ 0 b ∈ ℬ 0 := SetLike.coe_mem _
  have h1 : GradedAlgebra.proj ℬ 1 b ∈ ℬ 1 := SetLike.coe_mem _
  conv_lhs => rw [← hb]
  conv_rhs => rw [← hb]
  rw [hadd, map_add, map_add, hadd, key 0 _ h0, key 1 _ h1]

variable {𝒜 ℬ}

/-- Let the homogeneous two-sided ideals of `A` be `0` and `A`, and let the supercentre of `A`
be the field.  Then a non-zero homogeneous two-sided ideal of `A ⊗̂ B` contains an element
`1 ⊗ b` with `b ≠ 0`. -/
theorem exists_one_tmul_mem
    (hA : ∀ I : Ideal A, I.IsTwoSided → I.IsHomogeneous 𝒜 → I = ⊥ ∨ I = ⊤)
    (hAc : Algebra.HasTrivialSupercenter 𝒜) {I : Ideal (𝒜 ᵍ⊗[k] ℬ)} (hI : I.IsTwoSided)
    (hIh : I.IsHomogeneous (TenfoldWay.tensorGrading 𝒜 ℬ)) (hbot : I ≠ ⊥) :
    ∃ b : B, b ≠ 0 ∧ ((1 : A) ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) ∈ I := by
  classical
  have hA1 : (1 : A) ≠ 0 := fun h =>
    one_ne_zero (hAc.1 ((map_one _).trans (h.trans (map_zero _).symm)))
  -- a non-zero homogeneous element of `I` with the least number of non-zero coefficients
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hex : ∃ n : ℕ, ∃ d, ∃ z ∈ I, z ≠ 0 ∧ z ∈ TenfoldWay.tensorGrading 𝒜 ℬ d ∧
      {β | coeff 𝒜 ℬ β z ≠ 0}.ncard = n := by
    by_cases h0 : GradedAlgebra.proj (TenfoldWay.tensorGrading 𝒜 ℬ) 0 x = 0
    · by_cases h1 : GradedAlgebra.proj (TenfoldWay.tensorGrading 𝒜 ℬ) 1 x = 0
      · refine absurd ?_ hx0
        rw [← Algebra.SuperOpposite.proj_zero_add_proj_one (TenfoldWay.tensorGrading 𝒜 ℬ) x, h0,
          h1, add_zero]
      · exact ⟨_, 1, _, hIh 1 hxI, h1, SetLike.coe_mem _, rfl⟩
    · exact ⟨_, 0, _, hIh 0 hxI, h0, SetLike.coe_mem _, rfl⟩
  obtain ⟨d, z, hzI, hz0, -, hn⟩ := Nat.find_spec hex
  have hmin : ∀ (d' : ZMod 2) (c : 𝒜 ᵍ⊗[k] ℬ), c ∈ I → c ∈ TenfoldWay.tensorGrading 𝒜 ℬ d' →
      {β | coeff 𝒜 ℬ β c ≠ 0}.ncard < {β | coeff 𝒜 ℬ β z ≠ 0}.ncard → c = 0 := by
    intro d' c hcI hcd hlt
    by_contra hc0
    exact absurd (Nat.find_min' hex ⟨d', c, hcI, hc0, hcd, rfl⟩)
      (by rw [← hn]; exact not_le.mpr hlt)
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, coeff 𝒜 ℬ β₀ z ≠ 0 := by
    by_contra h
    push Not at h
    exact hz0 (eq_zero_of_forall_coeff_eq_zero 𝒜 ℬ h)
  -- an element `w` of `I` whose coefficient at `β₀` is `1`
  have hJ : coeffIdeal 𝒜 ℬ I z β₀ = ⊤ :=
    (hA _ (coeffIdeal_isTwoSided hI z β₀) (coeffIdeal_isHomogeneous hIh z β₀)).resolve_left
      fun h => hβ₀ ((Submodule.mem_bot _).mp (h ▸ coeff_mem_coeffIdeal hzI β₀))
  obtain ⟨w₀, hw₀I, hw₀s, hw₀1⟩ : (1 : A) ∈ coeffIdeal 𝒜 ℬ I z β₀ := hJ ▸ Submodule.mem_top
  obtain ⟨w, hw⟩ : ∃ w, w = GradedAlgebra.proj (TenfoldWay.tensorGrading 𝒜 ℬ) β₀.1 w₀ :=
    ⟨_, rfl⟩
  have hwI : w ∈ I := hw ▸ hIh _ hw₀I
  have hwd : w ∈ TenfoldWay.tensorGrading 𝒜 ℬ β₀.1 := hw ▸ SetLike.coe_mem _
  have hws : ∀ β, coeff 𝒜 ℬ β z = 0 → coeff 𝒜 ℬ β w = 0 := fun β hβ => by
    rw [hw, coeff_proj, hw₀s β hβ, map_zero]
  have hw1 : coeff 𝒜 ℬ β₀ w = 1 := by
    rw [hw, coeff_proj, hw₀1, sub_self,
      Algebra.SuperOpposite.proj_of_mem 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜)), if_pos rfl]
  -- the coefficients of `w` are supercentral
  have hsc : ∀ β, Algebra.IsSupercentral 𝒜 (β₀.1 - β.1) (coeff 𝒜 ℬ β w) := fun β => by
    refine ⟨coeff_mem 𝒜 ℬ hwd β, fun j a ha => ?_⟩
    obtain ⟨c, hc⟩ : ∃ c, c = w * (a ᵍ⊗ₜ[k] (1 : B)) -
        ((-1 : k) ^ (j.val * β₀.1.val)) • ((a ᵍ⊗ₜ[k] (1 : B)) * w) := ⟨_, rfl⟩
    have hcI : c ∈ I := hc ▸ I.sub_mem (I.mul_mem_right _ hwI)
      (Submodule.smul_of_tower_mem I _ (I.mul_mem_left _ hwI))
    have hcd : c ∈ TenfoldWay.tensorGrading 𝒜 ℬ (β₀.1 + j) := by
      rw [hc]
      refine Submodule.sub_mem _
        (SetLike.GradedMul.mul_mem hwd (tmul_one_mem_tensorGrading 𝒜 ℬ ha))
        (Submodule.smul_mem _ _ ?_)
      rw [add_comm]
      exact SetLike.GradedMul.mul_mem (tmul_one_mem_tensorGrading 𝒜 ℬ ha) hwd
    have hcoeff : ∀ β', coeff 𝒜 ℬ β' c =
        ((-1 : k) ^ (j.val * β'.1.val)) • (coeff 𝒜 ℬ β' w * a) -
          ((-1 : k) ^ (j.val * β₀.1.val)) • (a * coeff 𝒜 ℬ β' w) := fun β' => by
      rw [hc, map_sub, map_smul, coeff_mul_left 𝒜 ℬ β' ha, coeff_left_mul]
    have hc0 : c = 0 := by
      refine hmin _ c hcI hcd (Set.ncard_lt_ncard ⟨fun β' hβ' hz' => hβ' ?_, fun hsub => ?_⟩
        (finite_setOf_coeff_ne_zero 𝒜 ℬ z))
      · rw [hcoeff, hws β' hz', zero_mul, mul_zero, smul_zero, smul_zero, sub_zero]
      · refine hsub hβ₀ ?_
        rw [hcoeff, hw1, one_mul, mul_one, sub_self]
    have h := hcoeff β
    rw [hc0, map_zero, eq_comm, sub_eq_zero] at h
    have h' := congrArg (fun y => ((-1 : k) ^ (j.val * β.1.val)) • y) h
    simp only [smul_smul] at h'
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h'
    rw [h', ← neg_one_pow_sign β₀.1 β.1 j, mul_comm β₀.1.val, mul_comm]
  have hscal : ∀ β, ∃ r : k, algebraMap k A r = coeff 𝒜 ℬ β w := fun β => hAc.2 _ _ (hsc β)
  choose r hr using hscal
  -- so `w = 1 ⊗ b`
  obtain ⟨F, hF⟩ : ∃ F, F = TensorProduct.equivFinsuppOfBasisRight (homBasis ℬ)
      ((GradedTensorProduct.of k 𝒜 ℬ).symm w) := ⟨_, rfl⟩
  have hFcoeff : ∀ β, F β = coeff 𝒜 ℬ β w := fun β => by rw [hF]; rfl
  have hw_eq : w = GradedTensorProduct.of k 𝒜 ℬ (F.sum fun β m => m ⊗ₜ[k] homBasis ℬ β) := by
    rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply, hF, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply]
  have hwb : w = ((1 : A) ᵍ⊗ₜ[k] (F.sum fun β _ => r β • homBasis ℬ β) : 𝒜 ᵍ⊗[k] ℬ) := by
    rw [hw_eq, Finsupp.sum, Finsupp.sum, GradedTensorProduct.tmul, TensorProduct.tmul_sum]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hFcoeff, ← hr β, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  refine ⟨_, fun hb0 => hA1 ?_, hwb ▸ hwI⟩
  rw [← hw1, hwb, hb0]
  exact (congrArg (coeff 𝒜 ℬ β₀) (map_zero (includeRight 𝒜 ℬ))).trans (map_zero _)

variable (𝒜 ℬ)

/-- The graded tensor product of graded-simple superalgebras, the first with the field as its
supercentre: let the only homogeneous two-sided ideals of the superalgebras `A` and `B` over a
field be `0` and the whole algebra, and let the supercentre of `A` be the field.  Then the only
homogeneous two-sided ideals of `A ⊗̂ B` are `0` and `A ⊗̂ B`. -/
theorem eq_bot_or_eq_top_of_isHomogeneous
    (hA : ∀ I : Ideal A, I.IsTwoSided → I.IsHomogeneous 𝒜 → I = ⊥ ∨ I = ⊤)
    (hAc : Algebra.HasTrivialSupercenter 𝒜)
    (hB : ∀ I : Ideal B, I.IsTwoSided → I.IsHomogeneous ℬ → I = ⊥ ∨ I = ⊤)
    (I : Ideal (𝒜 ᵍ⊗[k] ℬ)) (hI : I.IsTwoSided)
    (hIh : I.IsHomogeneous (TenfoldWay.tensorGrading 𝒜 ℬ)) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  refine Or.inr ?_
  obtain ⟨b, hb0, hbI⟩ := exists_one_tmul_mem hA hAc hI hIh hbot
  have hK : (I.comap (includeRight 𝒜 ℬ)).IsHomogeneous ℬ := fun i c hc => by
    have h := hIh i (Ideal.mem_comap.mp hc)
    change (1 : A) ᵍ⊗ₜ[k] (GradedAlgebra.proj ℬ i c) ∈ I
    rw [← proj_one_tmul]
    exact h
  rcases hB _ inferInstance hK with h | h
  · exact absurd ((Submodule.mem_bot _).mp (h ▸ (Ideal.mem_comap.mpr hbI :
      b ∈ I.comap (includeRight 𝒜 ℬ)))) hb0
  · have h1 : (1 : B) ∈ I.comap (includeRight 𝒜 ℬ) := h ▸ Submodule.mem_top
    rw [Ideal.mem_comap, map_one] at h1
    exact (Ideal.eq_top_iff_one I).mpr h1

end GradedTensorProduct

namespace Algebra.SuperOpposite

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- The homogeneous components of an element of the super-opposite algebra are those of the
element of `A`. -/
theorem proj_grading (i : ZMod 2) (a : A) :
    GradedAlgebra.proj (grading 𝒜) i (toSuperOpposite 𝒜 a) =
      toSuperOpposite 𝒜 (GradedAlgebra.proj 𝒜 i a) := by
  have key : ∀ (j : ZMod 2) (c : A), c ∈ 𝒜 j →
      GradedAlgebra.proj (grading 𝒜) i (toSuperOpposite 𝒜 c) =
        toSuperOpposite 𝒜 (GradedAlgebra.proj 𝒜 i c) := by
    intro j c hc
    have hc' : toSuperOpposite 𝒜 c ∈ grading 𝒜 j := hc
    rw [proj_of_mem (grading 𝒜) hc', proj_of_mem 𝒜 hc]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  have ha := proj_zero_add_proj_one 𝒜 a
  have h0 : GradedAlgebra.proj 𝒜 0 a ∈ 𝒜 0 := SetLike.coe_mem _
  have h1 : GradedAlgebra.proj 𝒜 1 a ∈ 𝒜 1 := SetLike.coe_mem _
  conv_lhs => rw [← ha]
  conv_rhs => rw [← ha]
  rw [map_add, map_add, map_add, map_add, key 0 _ h0, key 1 _ h1]

variable {𝒜}

/-- A homogeneous two-sided ideal of the super-opposite algebra is stable under the products
of `A` with the elements of `A`, on both sides. -/
theorem toSuperOpposite_mul_mem {I : Ideal (SuperOpposite 𝒜)} (hI : I.IsTwoSided)
    (hIh : I.IsHomogeneous (grading 𝒜)) {a : A} (ha : toSuperOpposite 𝒜 a ∈ I) (c : A) :
    toSuperOpposite 𝒜 (c * a) ∈ I ∧ toSuperOpposite 𝒜 (a * c) ∈ I := by
  have key : ∀ (i j : ZMod 2) (a' c' : A), a' ∈ 𝒜 i → c' ∈ 𝒜 j → toSuperOpposite 𝒜 a' ∈ I →
      toSuperOpposite 𝒜 (c' * a') ∈ I ∧ toSuperOpposite 𝒜 (a' * c') ∈ I := by
    intro i j a' c' ha' hc' haI
    have hs : ((-1 : k) ^ (i.val * j.val)) * (-1) ^ (i.val * j.val) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    constructor
    · have h : toSuperOpposite 𝒜 (c' * a') = ((-1 : k) ^ (i.val * j.val)) •
          (toSuperOpposite 𝒜 a' * toSuperOpposite 𝒜 c') := by
        rw [toSuperOpposite_mul, superMul_of_mem 𝒜 ha' hc', map_smul, smul_smul, hs, one_smul]
      rw [h]
      exact Submodule.smul_of_tower_mem I _ (I.mul_mem_right _ haI)
    · have h : toSuperOpposite 𝒜 (a' * c') = ((-1 : k) ^ (i.val * j.val)) •
          (toSuperOpposite 𝒜 c' * toSuperOpposite 𝒜 a') := by
        rw [toSuperOpposite_mul, superMul_of_mem 𝒜 hc' ha', map_smul, smul_smul,
          mul_comm j.val, hs, one_smul]
      rw [h]
      exact Submodule.smul_of_tower_mem I _ (I.mul_mem_left _ haI)
  obtain ⟨a₀, a₁, ha₀, ha₁, ha₀I, ha₁I, rfl⟩ : ∃ a₀ a₁ : A, a₀ ∈ 𝒜 0 ∧ a₁ ∈ 𝒜 1 ∧
      toSuperOpposite 𝒜 a₀ ∈ I ∧ toSuperOpposite 𝒜 a₁ ∈ I ∧ a = a₀ + a₁ :=
    ⟨GradedAlgebra.proj 𝒜 0 a, GradedAlgebra.proj 𝒜 1 a, SetLike.coe_mem _, SetLike.coe_mem _,
      by rw [← proj_grading]; exact hIh 0 ha, by rw [← proj_grading]; exact hIh 1 ha,
      (proj_zero_add_proj_one 𝒜 a).symm⟩
  obtain ⟨c₀, c₁, hc₀, hc₁, rfl⟩ : ∃ c₀ c₁ : A, c₀ ∈ 𝒜 0 ∧ c₁ ∈ 𝒜 1 ∧ c = c₀ + c₁ :=
    ⟨GradedAlgebra.proj 𝒜 0 c, GradedAlgebra.proj 𝒜 1 c, SetLike.coe_mem _, SetLike.coe_mem _,
      (proj_zero_add_proj_one 𝒜 c).symm⟩
  constructor
  · rw [add_mul, mul_add, mul_add, map_add, map_add, map_add]
    exact I.add_mem
      (I.add_mem (key 0 0 _ _ ha₀ hc₀ ha₀I).1 (key 1 0 _ _ ha₁ hc₀ ha₁I).1)
      (I.add_mem (key 0 1 _ _ ha₀ hc₁ ha₀I).1 (key 1 1 _ _ ha₁ hc₁ ha₁I).1)
  · rw [add_mul, mul_add, mul_add, map_add, map_add, map_add]
    exact I.add_mem
      (I.add_mem (key 0 0 _ _ ha₀ hc₀ ha₀I).2 (key 0 1 _ _ ha₀ hc₁ ha₀I).2)
      (I.add_mem (key 1 0 _ _ ha₁ hc₀ ha₁I).2 (key 1 1 _ _ ha₁ hc₁ ha₁I).2)

variable (𝒜)

/-- The super-opposite of a graded-simple superalgebra is graded-simple: if the only
homogeneous two-sided ideals of a superalgebra `A` over a field are `0` and `A`, then the only
homogeneous two-sided ideals of its super-opposite algebra are `0` and the whole algebra. -/
theorem eq_bot_or_eq_top_of_isHomogeneous
    (hA : ∀ I : Ideal A, I.IsTwoSided → I.IsHomogeneous 𝒜 → I = ⊥ ∨ I = ⊤)
    (I : Ideal (SuperOpposite 𝒜)) (hI : I.IsTwoSided)
    (hIh : I.IsHomogeneous (grading 𝒜)) : I = ⊥ ∨ I = ⊤ := by
  let J : Ideal A :=
    { carrier := {a | toSuperOpposite 𝒜 a ∈ I}
      add_mem' := fun {a b} ha hb => by
        change toSuperOpposite 𝒜 (a + b) ∈ I
        rw [map_add]
        exact I.add_mem ha hb
      zero_mem' := by
        change toSuperOpposite 𝒜 0 ∈ I
        rw [map_zero]
        exact I.zero_mem
      smul_mem' := fun c _ ha => (toSuperOpposite_mul_mem hI hIh ha c).1 }
  have hJ : J.IsTwoSided := ⟨fun c ha => (toSuperOpposite_mul_mem hI hIh ha c).2⟩
  have hJh : J.IsHomogeneous 𝒜 := fun i a ha => by
    change toSuperOpposite 𝒜 (GradedAlgebra.proj 𝒜 i a) ∈ I
    rw [← proj_grading]
    exact hIh i ha
  rcases hA J hJ hJh with h | h
  · refine Or.inl ((Submodule.eq_bot_iff I).mpr fun x hx => ?_)
    have hx' : (toSuperOpposite 𝒜).symm x ∈ J := by
      change toSuperOpposite 𝒜 ((toSuperOpposite 𝒜).symm x) ∈ I
      rwa [LinearEquiv.apply_symm_apply]
    rw [h, Submodule.mem_bot] at hx'
    rw [← LinearEquiv.apply_symm_apply (toSuperOpposite 𝒜) x, hx', map_zero]
  · have h1 : (1 : A) ∈ J := h ▸ Submodule.mem_top
    exact Or.inr ((Ideal.eq_top_iff_one I).mpr h1)

end Algebra.SuperOpposite
