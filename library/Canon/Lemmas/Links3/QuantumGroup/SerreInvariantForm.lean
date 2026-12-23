/-
Invariant forms on Serre's Lie algebra of a Cartan datum of finite type.
-/
import Canon.Lemmas.Lie.BlockForm
import Canon.Lemmas.Lie.Split.KillingCoroot
import Canon.Lemmas.Links3.QuantumGroup.ReductiveLieAlgebraWeights

/-!
# Invariant forms on Serre's Lie algebra

Serre's Lie algebra of a Cartan datum of finite type has an invariant symmetric form with any given
values, not zero, on the pairs `(e i, f i)`, if these values have the symmetry of the Cartan matrix.
It is the Killing form, multiplied by a scalar on each connected component.

## Main results

* `Published3.ReductiveLie.exists_serreBasis`: the Chevalley generators.
* `Published3.ReductiveLie.exists_serreForm`: the invariant forms.
-/

open QuantumGroup QuantumGroup.ReductiveDatum.lieAlgebra Module

namespace Published3.ReductiveLie

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  (k : Type*) [Field k] [CharZero k]

include hC in
/-- The `e i`, `f i` and `h i` are Chevalley generators of Serre's Lie algebra of a Cartan datum of
finite type. -/
theorem exists_serreBasis : ∃ (H : LieSubalgebra k (Matrix.ToLieAlgebra k C.cartan))
    (b : LieAlgebra.Basis I H), (∀ i j, b.A i j = C.cartan j i) ∧ b.e = serreE k C.cartan ∧
      b.f = serreF k C.cartan ∧ b.h = serreH k C.cartan := by
  have hh := serreH_ne_zero C k
  have he (i : I) : serreE k C.cartan i ≠ 0 := fun h0 => hh i <| by
    rw [← serre_lie_E_F_self, h0, zero_lie]
  have hdet : (C.cartan.transpose.map (Int.cast : ℤ → k)).det ≠ 0 := by
    rw [show (C.cartan.transpose.map (Int.cast : ℤ → k)).det = ((C.cartan.transpose.det : ℤ) : k)
      from (RingHom.map_det (Int.castRingHom k) C.cartan.transpose).symm]
    exact Int.cast_ne_zero.mpr
      (Matrix.nondegenerate_iff_det_ne_zero.mp hC.nondegenerate_transpose)
  refine ⟨LieSubalgebra.lieSpan k _ (Set.range (serreH k C.cartan)),
    { A := C.cartan.transpose
      h := serreH k C.cartan
      e := serreE k C.cartan
      f := serreF k C.cartan
      cartan_eq_lieSpan := rfl
      span_ef := eq_top_iff.2 fun x _ => by
        have hE (i : I) : serreE k C.cartan i ∈ LieSubalgebra.lieSpan k _
            (Set.range (serreE k C.cartan) ∪ Set.range (serreF k C.cartan)) :=
          LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)
        have hF (i : I) : serreF k C.cartan i ∈ LieSubalgebra.lieSpan k _
            (Set.range (serreE k C.cartan) ∪ Set.range (serreF k C.cartan)) :=
          LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
        exact Published2.KacMoody.mem_of_generators k C.cartan (fun i => by
          rw [← serre_lie_E_F_self]; exact LieSubalgebra.lie_mem _ (hE i) (hF i)) hE hF x
      linInd := Fintype.linearIndependent_iff.2 fun c hc i => by
        refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun j => ?_)) i
        have h1 := congrArg (fun x => ⁅x, serreE k C.cartan j⁆) hc
        simp only [sum_lie, smul_lie, zero_lie, serre_lie_H_E, smul_smul, ← Finset.sum_smul,
          smul_eq_zero, he, or_false] at h1
        rw [Pi.zero_apply, ← h1]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      nondegen := hC.nondegenerate_transpose
      sl2 := fun i =>
        { h_ne_zero := hh i
          lie_e_f := serre_lie_E_F_self k _ i
          lie_h_e_nsmul := by rw [serre_lie_H_E, C.cartan_diag, Int.cast_ofNat, ofNat_smul_eq_nsmul]
          lie_h_f_nsmul := by
            rw [serre_lie_H_F, C.cartan_diag, Int.cast_ofNat, ofNat_smul_eq_nsmul] }
      lie_h_h := serre_lie_H_H k _
      lie_h_e := fun i j => by rw [serre_lie_H_E, Int.cast_smul_eq_zsmul]; rfl
      lie_h_f := fun i j => by rw [serre_lie_H_F, Int.cast_smul_eq_zsmul, neg_smul]; rfl
      lie_e_f_ne := fun i j => serre_lie_E_F_of_ne k _ }, fun _ _ => rfl, rfl, rfl, rfl⟩

variable {k}

include hC in
/-- **Invariant forms on Serre's Lie algebra**: for values `w i`, not zero, with the symmetry of the
Cartan matrix there is a nondegenerate invariant symmetric form with these values on the pairs
`(e i, f i)`. -/
theorem exists_serreForm [FiniteDimensional k (Matrix.ToLieAlgebra k C.cartan)] {w : I → k}
    (hw0 : ∀ i, w i ≠ 0) (hw : ∀ i j, (C.cartan i j : k) * w j = (C.cartan j i : k) * w i) :
    ∃ κ : LinearMap.BilinForm k (Matrix.ToLieAlgebra k C.cartan), κ.IsSymm ∧
      κ.lieInvariant (Matrix.ToLieAlgebra k C.cartan) ∧ Function.Injective κ ∧
        ∀ i, κ (serreE k C.cartan i) (serreF k C.cartan i) = w i := by
  classical
  obtain ⟨H, b, hb, hbe, hbf, hbh⟩ := exists_serreBasis hC k
  have := b.isKilling C hb hC
  let K := killingForm k (Matrix.ToLieAlgebra k C.cartan)
  have hKi : K.lieInvariant (Matrix.ToLieAlgebra k C.cartan) :=
    LieModule.traceForm_lieInvariant k _ _
  have hKs : K.IsSymm := ⟨LieModule.traceForm_comm k _ _⟩
  have h1 (i j : I) : K (b.h i) (b.h j) = (C.cartan j i : k) * K (b.e i) (b.f i) := by
    rw [← (b.sl2 i).lie_e_f, hKi, ← lie_skew, map_neg, neg_neg, b.lie_h_e, hb,
      ← Int.cast_smul_eq_zsmul k, map_smul, smul_eq_mul, hKs.eq]
  have hc (i : I) : K (b.e i) (b.f i) ≠ 0 := fun h0 => b.killingForm_h_h_ne_zero i <| by
    change K _ _ = 0
    rw [h1, h0, mul_zero]
  let r (i : I) : k := w i / K (b.e i) (b.f i)
  have hr (i j : I) (hij : b.A i j ≠ 0) : r i = r j := by
    have h2 : (C.cartan j i : k) ≠ 0 := Int.cast_ne_zero.2 (hb i j ▸ hij)
    have h3 := h1 i j
    rw [hKs.eq, h1 j i] at h3
    refine (div_eq_div_iff (hc i) (hc j)).2 (mul_left_cancel₀ h2 ?_)
    linear_combination (-K (b.e j) (b.f j)) * hw i j + w j * h3
  obtain ⟨π, hπ, hπe, hπf, -⟩ := b.exists_isBlockFamily_of_field C hb hC
    (fun i => (⟨r i, i, rfl⟩ : Set.range r)) fun i j hij => Subtype.ext (hr i j hij)
  have hu (a : Set.range r) : a.1 ≠ 0 := by
    obtain ⟨_, i, rfl⟩ := a
    exact div_ne_zero (hw0 i) (hc i)
  refine ⟨LieAlgebra.blockForm π K fun a => (Units.mk0 a.1 (hu a) : kˣ),
    LieAlgebra.blockForm_isSymm π hKs _, LieAlgebra.blockForm_lieInvariant π hKi _,
    (hπ.blockForm_bijective b.mem_span_range_lie
      (K.toDual (LieAlgebra.IsKilling.killingForm_nondegenerate _ _)).bijective hKi _).1,
    fun i => ?_⟩
  rw [← hbe, ← hbf, LieAlgebra.blockForm_apply, Finset.sum_eq_single ⟨r i, i, rfl⟩
    (fun a _ ha => by rw [hπe, if_neg ha.symm, map_zero, LinearMap.zero_apply, mul_zero])
    fun h => absurd (Finset.mem_univ _) h, hπe, hπf, if_pos rfl, if_pos rfl]
  exact div_mul_cancel₀ _ (hc i)

end Published3.ReductiveLie
