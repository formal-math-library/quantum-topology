/-
The endomorphism superalgebra of a super vector space is central simple.
-/
import Canon.Algebra.Superalgebra.BrauerWall
import Mathlib.Algebra.Central.End
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# The endomorphism superalgebra of a super vector space

Let `V` be a nonzero finite-dimensional super vector space over a field `k`.  The algebra
`End_k(V)`, graded by parity, is a central simple superalgebra: it is a simple ring, so its only
two-sided ideals are `0` and the whole algebra, and its supercentre is `k`: an even supercentral
endomorphism is central, hence a scalar, and an odd one commutes with the projection onto the
even part of `V`, hence is zero.
-/

universe u v

namespace Module.End

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-- The endomorphism algebra of a nonzero finite-dimensional vector space is a simple ring. -/
theorem isSimpleRing [FiniteDimensional k V] [Nontrivial V] : IsSimpleRing (Module.End k V) := by
  classical
  have : Nonempty (Fin (Module.finrank k V)) := ⟨⟨0, Module.finrank_pos⟩⟩
  exact IsSimpleRing.of_ringEquiv
    (LinearMap.toMatrixAlgEquiv (Module.finBasis k V)).symm.toRingEquiv inferInstance

/-- The two-sided ideals of the endomorphism algebra of a nonzero finite-dimensional vector
space are `0` and the whole algebra. -/
theorem eq_bot_or_eq_top_of_isTwoSided [FiniteDimensional k V] [Nontrivial V]
    (I : Ideal (Module.End k V)) (hI : I.IsTwoSided) : I = ⊥ ∨ I = ⊤ :=
  (isSimpleRing_iff_isTwoSided_imp.mp (isSimpleRing (k := k) (V := V))).2 I hI

/-- The endomorphism superalgebra of a nonzero super vector space has the field as its
supercentre.  Here `V` is the sum of its even part `𝒱 0` and its odd part `𝒱 1`, and the grading
`E` of the endomorphism algebra is by parity: `E i` holds the endomorphisms that carry `𝒱 j`
into `𝒱 (i + j)`. -/
theorem hasTrivialSupercenter_of_mem_iff [Nontrivial V] (𝒱 : ZMod 2 → Submodule k V)
    [DirectSum.Decomposition 𝒱] (E : ZMod 2 → Submodule k (Module.End k V)) [GradedAlgebra E]
    (hE : ∀ (i : ZMod 2) (f : Module.End k V), f ∈ E i ↔ ∀ j, ∀ v ∈ 𝒱 j, f v ∈ 𝒱 (i + j)) :
    Algebra.HasTrivialSupercenter E := by
  refine ⟨(algebraMap k (Module.End k V)).injective, fun i z hz => ?_⟩
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
  · -- an even supercentral element is central
    have hcomm : ∀ a : Module.End k V, z * a = a * z := by
      intro a
      have key : ∀ (j : ZMod 2) (b : Module.End k V), b ∈ E j → z * b = b * z := by
        intro j b hb
        have h := hz.2 j b hb
        rwa [show ((0 : ZMod 2).val * j.val) = 0 by simp, pow_zero, one_smul] at h
      have h0 : GradedAlgebra.proj E 0 a ∈ E 0 := SetLike.coe_mem _
      have h1 : GradedAlgebra.proj E 1 a ∈ E 1 := SetLike.coe_mem _
      rw [← Algebra.SuperOpposite.proj_zero_add_proj_one E a, mul_add, add_mul, key 0 _ h0,
        key 1 _ h1]
    have hc : z ∈ Subalgebra.center k (Module.End k V) :=
      Subalgebra.mem_center_iff.mpr fun a => (hcomm a).symm
    rw [Algebra.IsCentral.center_eq_bot] at hc
    exact Algebra.mem_bot.mp hc
  · -- an odd supercentral element is zero: it commutes with the projection onto the even part
    classical
    let p : Module.End k V := (𝒱 0).subtype ∘ₗ DirectSum.component k (ZMod 2) (fun i => 𝒱 i) 0 ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap
    have hp0 : ∀ v ∈ 𝒱 0, p v = v := fun v hv => DirectSum.decompose_of_mem_same 𝒱 hv
    have hp1 : ∀ v ∈ 𝒱 1, p v = 0 := fun v hv =>
      DirectSum.decompose_of_mem_ne 𝒱 hv (by decide)
    have hpE : p ∈ E 0 := by
      refine (hE 0 p).mpr fun j v hv => ?_
      obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
      · rw [hp0 v hv]
        exact hv
      · rw [hp1 v hv]
        exact Submodule.zero_mem _
    have hzp : z * p = p * z := by
      have h := hz.2 0 p hpE
      rwa [show ((1 : ZMod 2).val * (0 : ZMod 2).val) = 0 by simp, pow_zero, one_smul] at h
    have hzE := (hE 1 z).mp hz.1
    have hz0 : ∀ v, z v = 0 := by
      intro v
      have hv : v ∈ ⨆ i, 𝒱 i := by
        rw [(DirectSum.Decomposition.isInternal 𝒱).submodule_iSup_eq_top]
        exact Submodule.mem_top
      refine Submodule.iSup_induction 𝒱 (motive := fun v => z v = 0) hv (fun j w hw => ?_)
        (map_zero z) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
      have h := congrArg (fun f : Module.End k V => f w) hzp
      simp only [Module.End.mul_apply] at h
      obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
      · rw [hp0 w hw, hp1 _ (hzE 0 w hw)] at h
        exact h
      · rw [hp1 w hw, map_zero, hp0 _ (hzE 1 w hw)] at h
        exact h.symm
    exact ⟨0, by rw [map_zero]; exact (LinearMap.ext hz0).symm⟩

end Module.End

namespace BrauerWall

variable {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
  (𝒱 : ZMod 2 → Submodule k V) [DirectSum.Decomposition 𝒱] [Module.Finite k V] [Nontrivial V]

/-- The endomorphism superalgebra of a nonzero finite-dimensional super vector space is a
central simple superalgebra. -/
theorem isCentralSimple_endGrading : IsCentralSimple (endGrading 𝒱) :=
  ⟨inferInstance, inferInstance, fun I hI _ => Module.End.eq_bot_or_eq_top_of_isTwoSided I hI,
    fun i z h1 h2 => (Module.End.hasTrivialSupercenter_of_mem_iff 𝒱 (endGrading 𝒱)
      fun _ _ => Iff.rfl).2 i z ⟨h1, h2⟩⟩

/-- The endomorphism algebra of a nonzero finite-dimensional super vector space, as a central
simple superalgebra. -/
noncomputable def endAlgebra : CentralSimpleSuperalgebra k where
  carrier := Module.End k V
  grading := endGrading 𝒱
  isCentralSimple := isCentralSimple_endGrading 𝒱

end BrauerWall
