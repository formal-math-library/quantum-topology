/-
Functionals on the enveloping algebra that the quantum Frobenius and central vectors see as zero.
-/
import Canon.Lemmas.QuantumGroup.ClassicalWeights
import Canon.Lemmas.QuantumGroup.FrobeniusPullback
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence
import Canon.Lemmas.RootSystem.FiniteType

/-!
# The image of the quantum Frobenius and the centre of the Lie algebra

The image of the quantum Frobenius contains the Chevalley generators `e_i`, `f_i`, hence the
`h_μ` of the simple coroots; every `h_μ` is a combination of these and a central element.  So the
image and the left ideal of the central elements span `U(𝔤)`.

* `StatementNotions.QuantumReduction.exists_central_sub`: the decomposition of `h_μ`.
* `StatementNotions.QuantumReduction.eq_zero_of_apply_quantumFrobenius`: a functional on `U(𝔤)` that
  vanishes on both is zero.
-/

noncomputable section

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra

namespace StatementNotions.QuantumReduction

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

variable (G) in
/-- Every `h_μ` is a combination of those of the simple coroots up to a central element. -/
theorem exists_central_sub (μ : Λ →+ ℤ) : ∃ c : I → ℂ, ∀ x : G.lieAlgebra ℂ,
    ⁅x, lieAlgebra.h G ℂ μ - ∑ i, c i • lieAlgebra.h G ℂ (G.coroot i)⁆ = 0 := by
  classical
  let A := G.cartan.cartan.map (Int.cast : ℤ → ℂ)
  have hdet : IsUnit A.det := by
    refine isUnit_iff_ne_zero.2 ?_
    rw [show A.det = ((G.cartan.cartan.det : ℤ) : ℂ) from
      (RingHom.map_det (Int.castRingHom ℂ) G.cartan.cartan).symm]
    refine Int.cast_ne_zero.2 ?_
    rw [← Matrix.det_transpose]
    exact Matrix.nondegenerate_iff_det_ne_zero.mp G.isFiniteType.nondegenerate_transpose
  let b : I → ℂ := fun j => μ (G.root j)
  let c := Matrix.vecMul b A⁻¹
  have hc (j : I) : ∑ i, c i * (G.coroot i (G.root j) : ℂ) = μ (G.root j) := by
    have h : Matrix.vecMul c A = b := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A hdet, Matrix.vecMul_one]
    have h' := congrFun h j
    rw [Matrix.vecMul, dotProduct] at h'
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
    rw [G.coroot_root]
    rfl
  refine ⟨c, fun x => ?_⟩
  let z := lieAlgebra.h G ℂ μ - ∑ i, c i • lieAlgebra.h G ℂ (G.coroot i)
  let S : LieSubalgebra ℂ (G.lieAlgebra ℂ) :=
    { carrier := {x | ⁅x, z⁆ = 0}
      add_mem' := fun {x y} hx hy => by
        rw [Set.mem_ofPred_eq] at hx hy ⊢
        rw [add_lie, hx, hy, add_zero]
      zero_mem' := zero_lie z
      smul_mem' := fun a x hx => by
        rw [Set.mem_ofPred_eq] at hx ⊢
        rw [smul_lie, hx, smul_zero]
      lie_mem' := fun {x y} hx hy => by
        change ⁅⁅x, y⁆, z⁆ = 0
        rw [lie_lie, show ⁅y, z⁆ = 0 from hy, show ⁅x, z⁆ = 0 from hx, lie_zero, lie_zero,
          sub_zero] }
  refine lieAlgebra.mem_of_generators G ℂ S (fun ν => ?_) (fun j => ?_) (fun j => ?_) x
  · change ⁅_, z⁆ = 0
    simp [z, lie_sub, lie_sum, lieAlgebra.lie_h_h]
  · change ⁅_, z⁆ = 0
    rw [← lie_skew, neg_eq_zero, sub_lie, sum_lie, lieAlgebra.lie_h_e]
    simp_rw [smul_lie, lieAlgebra.lie_h_e, smul_smul]
    rw [← Finset.sum_smul, hc, sub_self]
  · change ⁅_, z⁆ = 0
    rw [← lie_skew, neg_eq_zero, sub_lie, sum_lie, lieAlgebra.lie_h_f]
    simp_rw [smul_lie, lieAlgebra.lie_h_f, smul_neg, smul_smul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_smul, hc, sub_self]

/-- A central element of `𝔤` is central in `U(𝔤)`. -/
theorem ι_mul_comm {z : G.lieAlgebra ℂ} (hz : ∀ x : G.lieAlgebra ℂ, ⁅x, z⁆ = 0)
    (a : G.envelopingAlgebra ℂ) : ι G ℂ z * a = a * ι G ℂ z := by
  have h : Algebra.adjoin ℂ (LinearMap.range (ιLinear G ℂ) : Set (G.envelopingAlgebra ℂ)) ≤
      Subalgebra.centralizer ℂ {ι G ℂ z} := Algebra.adjoin_le <| by
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    have h := ι_lie G ℂ x z
    rw [hz] at h
    exact (sub_eq_zero.1 (h.symm.trans (map_zero (ιLinear G ℂ)))).symm
  rw [adjoin_range_ιLinear] at h
  exact (Subalgebra.mem_centralizer_iff ℂ).1 (h Algebra.mem_top) _ rfl

-- the module structures of `U(𝔤)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false in
/-- **A functional on `U(𝔤)` that vanishes on the image of the quantum Frobenius and on the left
ideal of the central elements of `𝔤` is zero.** -/
theorem eq_zero_of_apply_quantumFrobenius (hq : G.IsFrobeniusOrder q)
    {φ : Module.Dual ℂ (G.envelopingAlgebra ℂ)} (h₁ : ∀ u, φ (G.quantumFrobenius q u) = 0)
    (h₂ : ∀ z, (∀ x : G.lieAlgebra ℂ, ⁅x, z⁆ = 0) → ∀ a, φ (a * ι G ℂ z) = 0) : φ = 0 := by
  let Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ := G.quantumFrobenius q
  have hFr := isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  let s : Set (G.envelopingAlgebra ℂ) :=
    {b | ∃ z, (∀ x : G.lieAlgebra ℂ, ⁅x, z⁆ = 0) ∧ ∃ a, a * ι G ℂ z = b}
  let W : Submodule ℂ (G.envelopingAlgebra ℂ) :=
    Subalgebra.toSubmodule Fr.range ⊔ Submodule.span ℂ s
  have hW : W ≤ LinearMap.ker φ := by
    refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨u, rfl⟩
      exact h₁ u
    · rintro _ ⟨z, hz, a, rfl⟩
      exact h₂ z hz a
  -- left multiplication by the image and by anything on the ideal
  have hs : ∀ a, ∀ w ∈ Submodule.span ℂ s, a * w ∈ W := fun a w hw => by
    refine Submodule.mem_sup_right ?_
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨z, hz, b, rfl⟩ := hw
      exact Submodule.subset_span ⟨z, hz, a * b, mul_assoc a b _⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [mul_add]; exact add_mem hv hw
    | smul r w _ hw => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hw
  have hr : ∀ a ∈ Fr.range, ∀ w ∈ W, a * w ∈ W := fun a ha w hw => by
    obtain ⟨b, hb, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
    rw [mul_add]
    exact add_mem (Submodule.mem_sup_left (mul_mem ha hb : a * b ∈ Fr.range)) (hs a v hv)
  have he (i : I) : ι G ℂ (lieAlgebra.e G ℂ i) ∈ Fr.range :=
    ⟨_, (hFr.map_E_mul hq i 1).trans (envelopingAlgebra.E_one ..)⟩
  have hf (i : I) : ι G ℂ (lieAlgebra.f G ℂ i) ∈ Fr.range :=
    ⟨_, (hFr.map_F_mul hq i 1).trans (envelopingAlgebra.F_one ..)⟩
  have hh (i : I) : ι G ℂ (lieAlgebra.h G ℂ (G.coroot i)) ∈ Fr.range :=
    ⟨_, hFr.map_kBinomial_order hq i⟩
  refine LinearMap.ext fun a => hW ?_
  rw [← mul_one a]
  refine map_mem_of_generators (Algebra.lmul ℂ _) W (fun μ w hw => ?_) (fun i => hr _ (he i))
    (fun i => hr _ (hf i)) a (Submodule.mem_sup_left (one_mem Fr.range))
  obtain ⟨c, hc⟩ := exists_central_sub G μ
  set z := lieAlgebra.h G ℂ μ - ∑ i, c i • lieAlgebra.h G ℂ (G.coroot i) with hz
  have hμ : ι G ℂ (lieAlgebra.h G ℂ μ) =
      ι G ℂ z + ∑ i, c i • ι G ℂ (lieAlgebra.h G ℂ (G.coroot i)) := by
    change ιLinear G ℂ _ = ιLinear G ℂ _ + ∑ i, c i • ιLinear G ℂ _
    simp_rw [← map_smul]
    rw [← map_sum, ← map_add, hz, sub_add_cancel]
  change _ * w ∈ W
  rw [hμ, add_mul]
  refine add_mem ?_ (hr _ (Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.smul_mem _ (hh i) (c i)) w hw)
  rw [ι_mul_comm hc]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨z, hc, w, rfl⟩)

end StatementNotions.QuantumReduction

end
