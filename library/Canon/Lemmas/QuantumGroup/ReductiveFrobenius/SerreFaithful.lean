/-
Representations of Serre's complex Lie algebra of finite type in which no raising generator
acts by zero.
-/
import Canon.Lemmas.QuantumGroup.SerreEnvelopingChevalley
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius.Pairs
import Canon.Lemmas.Lie.Split.Weight
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Faithful representations of Serre's complex Lie algebra

For a Cartan datum of finite type the elements `h_i` of Serre's Lie algebra are independent as
soon as some homomorphism keeps every `e_i` away from `0`; they are then Chevalley generators,
the centre lies in their span and the image in the enveloping algebra is finite-dimensional, so
the homomorphism is injective.

* `QuantumGroup.CartanDatum.Enveloping.exists_lift_of_isChevalleyFamily`: a Chevalley family in
  an algebra is the image of the generators of `U(𝔤)`.
* `QuantumGroup.CartanDatum.injective_of_serreE_ne_zero`: injectivity.
* `QuantumGroup.CartanDatum.exists_leftInverse_apply_one_eq_zero`: a faithful finite-dimensional
  action has a linear left inverse killing the identity.
-/

noncomputable section

namespace QuantumGroup.CartanDatum

attribute [local instance 100] LieRing.ofAssociativeRing

open CartanMatrix

variable {I : Type*} [DecidableEq I] {C : CartanDatum I}

/-- A Chevalley family in an algebra gives a homomorphism of algebras out of `U(𝔤)`. -/
theorem Enveloping.exists_lift_of_isChevalleyFamily {R : Type*} [Ring R] [Algebra ℂ R]
    {E F H : I → R} (fam : Classical.IsChevalleyFamily ℂ C E F H) :
    ∃ φ : C.Enveloping →ₐ[ℂ] R, (∀ i, φ (Enveloping.h C i) = H i) ∧
      (∀ i, φ (Enveloping.e C i) = E i) ∧ ∀ i, φ (Enveloping.f C i) = F i := by
  refine Enveloping.exists_lift C H E F (fun i j => sub_eq_zero.2 (fam.h_mul_h i j))
    (fun i j => ?_) fam.h_mul_e fam.h_mul_f (fun i j => ?_) (fun i j => ?_)
  · by_cases hij : i = j
    · subst hij; rw [if_pos rfl, fam.e_mul_f]
    · rw [if_neg hij, fam.e_mul_f_of_ne i j hij, sub_self]
  · by_cases hij : i = j
    · subst hij
      rw [sub_self]
      exact Function.iterate_fixed (by simp only [mul_zero, zero_mul, sub_self]) _
    · rw [Enveloping.iterate_commutator_eq_qSerre C hij]; exact fam.serre_e i j hij
  · by_cases hij : i = j
    · subst hij
      rw [sub_self]
      exact Function.iterate_fixed (by simp only [mul_zero, zero_mul, sub_self]) _
    · rw [Enveloping.iterate_commutator_eq_qSerre C hij]; exact fam.serre_f i j hij

variable [Fintype I]

/-- A homomorphism out of Serre's Lie algebra that keeps every `e_i` nonzero is injective on the
span of the `h_i`. -/
theorem eq_zero_of_map_sum_serreH_eq_zero (hC : C.IsFiniteType) {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] (σ : C.SerreLie →ₗ⁅ℂ⁆ L) (he : ∀ i, σ (serreE C.cartan i) ≠ 0) (c : I → ℂ)
    (h : σ (∑ i, c i • serreH C.cartan i) = 0) : c = 0 := by
  have hdet : ((C.cartan.transpose).map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    rw [show ((C.cartan.transpose).map (Int.cast : ℤ → ℂ)).det =
        ((C.cartan.transpose.det : ℤ) : ℂ) from
      (RingHom.map_det (Int.castRingHom ℂ) C.cartan.transpose).symm]
    exact Int.cast_ne_zero.mpr
      (Matrix.nondegenerate_iff_det_ne_zero.mp hC.nondegenerate_transpose)
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun j => ?_)
  have h1 : σ ⁅∑ i, c i • serreH C.cartan i, serreE C.cartan j⁆ = 0 := by
    rw [LieHom.map_lie, h, zero_lie]
  rw [sum_lie, Finset.sum_congr rfl fun i _ => show ⁅c i • serreH C.cartan i, serreE C.cartan j⁆ =
      ((C.cartan i j : ℂ) * c i) • serreE C.cartan j by
    rw [smul_lie, serre_lie_H_E, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, mul_comm],
    ← Finset.sum_smul, map_smul] at h1
  simpa [Matrix.mulVec, dotProduct] using (smul_eq_zero.1 h1).resolve_right (he j)

/-- A homomorphism out of Serre's Lie algebra of finite type that sends no `e_i` to zero is
injective. -/
theorem injective_of_serreE_ne_zero (hC : C.IsFiniteType) {R : Type*} [Ring R] [Algebra ℂ R]
    (σ : C.SerreLie →ₗ⁅ℂ⁆ R) (he : ∀ i, σ (serreE C.cartan i) ≠ 0) : Function.Injective σ := by
  have hli : LinearIndependent ℂ (serreH C.cartan) :=
    Fintype.linearIndependent_iff.2 fun c hc i =>
      congrFun (eq_zero_of_map_sum_serreH_eq_zero hC σ he c (by rw [hc, map_zero])) i
  let H : LieSubalgebra ℂ C.SerreLie :=
    LieSubalgebra.lieSpan ℂ C.SerreLie (Set.range (serreH C.cartan))
  let b : LieAlgebra.Basis I H :=
    { A := C.cartan.transpose
      h := serreH C.cartan
      e := serreE C.cartan
      f := serreF C.cartan
      cartan_eq_lieSpan := rfl
      span_ef := by
        set S := LieSubalgebra.lieSpan ℂ C.SerreLie
          (Set.range (serreE C.cartan) ∪ Set.range (serreF C.cartan))
        have hE : ∀ i, serreE C.cartan i ∈ S := fun i =>
          LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)
        have hF : ∀ i, serreF C.cartan i ∈ S := fun i =>
          LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
        have hS : S.toSubmodule = ⊤ := serre_eq_top C.cartan _ (fun i => by
            have := S.lie_mem (hE i) (hF i)
            rwa [serre_lie_E_F, if_pos rfl] at this)
          hE hF fun x hx y hy => S.lie_mem hx hy
        exact LieSubalgebra.toSubmodule_injective hS
      linInd := hli
      nondegen := hC.nondegenerate_transpose
      sl2 := fun i =>
        { h_ne_zero := hli.ne_zero i
          lie_e_f := by rw [serre_lie_E_F, if_pos rfl]
          lie_h_e_nsmul := by
            rw [serre_lie_H_E, C.cartan_diag, ← natCast_zsmul]; rfl
          lie_h_f_nsmul := by
            rw [serre_lie_H_F, C.cartan_diag, ← natCast_zsmul]; rfl }
      lie_h_h := serre_lie_H_H C.cartan
      lie_h_e := fun i j => serre_lie_H_E C.cartan j i
      lie_h_f := fun i j => by rw [serre_lie_H_F, neg_smul]; rfl
      lie_e_f_ne := fun i j hij => by rw [serre_lie_E_F, if_neg hij] }
  have hker : ∀ x, x ∈ H → σ x = 0 → x = 0 := fun x hx hσ => by
    rw [← LieSubalgebra.mem_toSubmodule, b.coe_cartan_eq_span,
      Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    change σ (∑ i, c i • serreH C.cartan i) = 0 at hσ
    rw [eq_zero_of_map_sum_serreH_eq_zero hC σ he c hσ]
    simp
  have hι : Function.Injective (Enveloping.ι C) :=
    (injective_iff_map_eq_zero _).2 fun x hx => by
      have had : LieAlgebra.ad ℂ C.SerreLie x = 0 :=
        (UniversalEnvelopingAlgebra.lift_ι_apply ℂ (LieAlgebra.ad ℂ C.SerreLie) x).symm.trans
          ((congrArg _ hx).trans (map_zero _))
      have hσ : σ x = 0 :=
        (UniversalEnvelopingAlgebra.lift_ι_apply ℂ σ x).symm.trans
          ((congrArg _ hx).trans (map_zero _))
      have h0 : x ∈ b.weightSpace 0 := by
        rw [b.mem_weightSpace_iff]
        intro j
        have hz : ⁅x, b.h j⁆ = 0 := LinearMap.congr_fun had _
        rw [← lie_skew, hz]
        simp
      rw [b.weightSpace_zero] at h0
      exact hker x h0 hσ
  have hrep := Enveloping.isChevalleyFamily C
  obtain ⟨w, hw⟩ := C.exists_isLongestWord_iff.2 hC
  have : FiniteDimensional ℂ C.SerreLie := by
    have := hrep.finiteDimensional_chevalleySpan (Enveloping.adjoin_generators C) w hw
    have hmem : (Classical.chevalleySpan ℂ (Enveloping.e C) (Enveloping.f C)
        (Enveloping.h C)).comap (Enveloping.ι C) = ⊤ :=
      serre_eq_top C.cartan _ (fun i => Classical.h_mem_chevalleySpan i)
        (fun i => Classical.rbracket_e_mem_chevalleySpan [i])
        (fun i => Classical.rbracket_f_mem_chevalleySpan [i]) fun x hx y hy => by
          rw [Submodule.mem_comap, Enveloping.ι_lie, ← Ring.lie_def]
          exact hrep.lie_mem_chevalleySpan hx hy
    have hle : LinearMap.range (Enveloping.ι C) ≤
        Classical.chevalleySpan ℂ (Enveloping.e C) (Enveloping.f C) (Enveloping.h C) := by
      rintro _ ⟨x, rfl⟩
      exact (hmem ▸ Submodule.mem_top : x ∈ (Classical.chevalleySpan ℂ (Enveloping.e C)
        (Enveloping.f C) (Enveloping.h C)).comap (Enveloping.ι C))
    have := Submodule.finiteDimensional_of_le hle
    exact Module.Finite.equiv (LinearEquiv.ofInjective (Enveloping.ι C) hι).symm
  rw [← LieHom.ker_eq_bot]
  exact b.eq_bot_of_forall_mem_cartan C (fun i j => rfl) hC σ.ker
    fun x hx hxH => hker x hxH (LieHom.mem_ker.1 hx)

omit [Fintype I] in
/-- A faithful action of Serre's Lie algebra on `ℂ^m`, `m ≠ 0`, is by traceless operators, so
it has a linear left inverse killing the identity. -/
theorem exists_leftInverse_apply_one_eq_zero {m : ℕ}
    (σ : C.SerreLie →ₗ⁅ℂ⁆ Module.End ℂ (Fin m → ℂ)) (hinj : Function.Injective σ) (hm0 : m ≠ 0) :
    ∃ π : Module.End ℂ (Fin m → ℂ) →ₗ[ℂ] C.SerreLie, π 1 = 0 ∧ ∀ y, π (σ y) = y := by
  let tr := LinearMap.trace ℂ (Fin m → ℂ)
  have htr' : ∀ a b, tr (σ ⁅a, b⁆) = 0 := fun a b => by
    rw [LieHom.map_lie, Ring.lie_def, map_sub, LinearMap.trace_mul_comm, sub_self]
  have htr : ∀ y, tr (σ y) = 0 := by
    have hW : LinearMap.ker (tr ∘ₗ σ.toLinearMap) = ⊤ := by
      refine serre_eq_top C.cartan _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
        fun x _ y _ => htr' x y
      · have h := htr' (serreE C.cartan i) (serreF C.cartan i)
        rwa [serre_lie_E_F, if_pos rfl] at h
      · have h := htr' (serreH C.cartan i) (serreE C.cartan i)
        rw [serre_lie_H_E, C.cartan_diag, map_zsmul, map_zsmul, zsmul_eq_mul] at h
        exact (mul_eq_zero.1 h).resolve_left (by norm_num)
      · have h := htr' (serreH C.cartan i) (serreF C.cartan i)
        rw [serre_lie_H_F, C.cartan_diag, map_neg, map_neg, map_zsmul, map_zsmul, zsmul_eq_mul,
          neg_eq_zero] at h
        exact (mul_eq_zero.1 h).resolve_left (by norm_num)
    intro y
    exact LinearMap.mem_ker.1 (hW ▸ Submodule.mem_top : y ∈ LinearMap.ker (tr ∘ₗ σ.toLinearMap))
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm0
  let f : C.SerreLie × ℂ →ₗ[ℂ] Module.End ℂ (Fin m → ℂ) :=
    σ.toLinearMap.coprod (LinearMap.toSpanSingleton ℂ _ 1)
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 <| by
    rintro ⟨y, c⟩ h
    simp only [f, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
      LieHom.coe_toLinearMap] at h
    have hc : c = 0 := by
      have h' := congrArg tr h
      rw [map_add, htr, zero_add, map_smul, LinearMap.trace_one, Module.finrank_fin_fun,
        map_zero, smul_eq_mul] at h'
      exact (mul_eq_zero.1 h').resolve_right hm
    rw [hc, zero_smul, add_zero] at h
    rw [hc, (injective_iff_map_eq_zero _).1 hinj y h]
    rfl
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  refine ⟨LinearMap.fst ℂ _ _ ∘ₗ g, ?_, fun y => ?_⟩
  · have h := LinearMap.congr_fun hg (0, 1)
    simp only [f, LinearMap.comp_apply, LinearMap.coprod_apply, map_zero, zero_add,
      LinearMap.toSpanSingleton_apply, one_smul, LinearMap.id_apply] at h
    simp [h]
  · have h := LinearMap.congr_fun hg (y, 0)
    simp only [f, LinearMap.comp_apply, LinearMap.coprod_apply, map_zero, add_zero,
      LieHom.coe_toLinearMap, LinearMap.id_apply] at h
    simp [h]

end QuantumGroup.CartanDatum

end
