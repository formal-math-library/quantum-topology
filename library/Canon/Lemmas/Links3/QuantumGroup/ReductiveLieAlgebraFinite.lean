/-
The Lie algebra of a root datum is finite-dimensional.
-/
import Canon.Lemmas.Links3.QuantumGroup.ReductiveLieAlgebraGrading
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The Lie algebra of a root datum is finite-dimensional

The adjoint action of the Lie algebra `𝔤` of a root datum has a finite-dimensional image, since the
brackets of a Chevalley family of finite type span a finite-dimensional space, and its kernel lies
in the Cartan subalgebra.

## Main results

* `Published3.ReductiveLie.finiteDimensional_chevalleySpan`: the brackets of a Chevalley family of
  finite type.
* `Published3.ReductiveLie.finiteDimensional_lieAlgebra`: `𝔤` is finite-dimensional.
-/

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.lieAlgebra Module

namespace Published3.ReductiveLie

attribute [local instance 100] LieRing.ofAssociativeRing

section Chevalley

variable {I k : Type*} [Field k]

/-- The brackets of a family in a subalgebra. -/
theorem coe_rbracket {A : Type*} [Ring A] [Algebra k A] (S : Subalgebra k A) (g : I → S) :
    ∀ u : List I, (Classical.rbracket g u).val = Classical.rbracket (fun i => (g i : A)) u
  | [] => rfl
  | [_] => rfl
  | i :: j :: u => congrArg (fun x => (g i : A) * x - x * (g i : A)) (coe_rbracket S g (j :: u))

/-- The Lie algebra of a Chevalley family is finite-dimensional if the datum has a longest reduced
word, whether or not the family generates the algebra. -/
theorem finiteDimensional_chevalleySpan [CharZero k] {A : Type*} [Ring A] [Algebra k A]
    {C : CartanDatum I}
    {e f h : I → A} (hrep : Classical.IsChevalleyFamily k C e f h) {w : List I}
    (hw : C.IsLongestWord w) : FiniteDimensional k (Classical.chevalleySpan k e f h) := by
  classical
  set s := Set.range e ∪ Set.range f ∪ Set.range h with hs
  let S := Algebra.adjoin k s
  let e' (i : I) : S := ⟨e i, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))⟩
  let f' (i : I) : S := ⟨f i, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  let h' (i : I) : S := ⟨h i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  have hS : Classical.IsChevalleyFamily k C e' f' h' :=
    { h_mul_h := fun i j => Subtype.ext (hrep.h_mul_h i j)
      h_mul_e := fun i j => Subtype.ext (hrep.h_mul_e i j)
      h_mul_f := fun i j => Subtype.ext (hrep.h_mul_f i j)
      e_mul_f := fun i => Subtype.ext (hrep.e_mul_f i)
      e_mul_f_of_ne := fun i j hij => Subtype.ext (hrep.e_mul_f_of_ne i j hij)
      serre_e := fun i j hij => Subtype.ext <|
        (map_qSerre S.val (1 : kˣ) _ (e' i) (e' j)).trans (hrep.serre_e i j hij)
      serre_f := fun i j hij => Subtype.ext <|
        (map_qSerre S.val (1 : kˣ) _ (f' i) (f' j)).trans (hrep.serre_f i j hij) }
  have hgen : Algebra.adjoin k (Set.range e' ∪ Set.range f' ∪ Set.range h') = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := k) (s := s)]
    congr 1
    ext ⟨x, hx⟩
    simp [hs, e', f', h', Subtype.ext_iff]
  have := hS.finiteDimensional_chevalleySpan hgen w hw
  refine Submodule.finiteDimensional_of_le (S₂ := (Classical.chevalleySpan k e' f' h').map
    S.val.toLinearMap) (Submodule.span_le.2 ?_)
  rintro x ((⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩)
  · exact ⟨h' i, Classical.h_mem_chevalleySpan i, rfl⟩
  · exact ⟨_, Classical.rbracket_e_mem_chevalleySpan u, coe_rbracket S e' u⟩
  · exact ⟨_, Classical.rbracket_f_mem_chevalleySpan u, coe_rbracket S f' u⟩

end Chevalley

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [Field k] [CharZero k]

/-- The images of the Chevalley generators under a homomorphism to an associative algebra are a
Chevalley family. -/
theorem isChevalleyFamily_map {A : Type*} [Ring A] [Algebra k A] (j : G.lieAlgebra k →ₗ⁅k⁆ A) :
    Classical.IsChevalleyFamily k G.cartan (fun i => j (e G k i)) (fun i => j (f G k i))
      fun i => j (h G k (G.coroot i)) := by
  have hj : ∀ a b, j ⁅a, b⁆ = j a * j b - j b * j a := fun a b => j.map_lie a b
  refine ⟨fun i l => ?_, fun i l => ?_, fun i l => ?_, fun i => ?_, fun i l hil => ?_,
    fun i l hil => ?_, fun i l hil => ?_⟩
  · rw [← sub_eq_zero, ← hj, lie_h_h, map_zero]
  · rw [← hj, lie_h_e, G.coroot_root, Int.cast_smul_eq_zsmul, map_zsmul]
  · rw [← hj, lie_h_f, G.coroot_root, Int.cast_smul_eq_zsmul, map_neg, map_zsmul]
  · rw [← hj, lie_e_f]
  · rw [← sub_eq_zero, ← hj, lie_e_f_of_ne G k hil, map_zero]
  · have h := congrArg j (serre_e G k hil)
    rw [map_ad_pow, map_zero, LieAlgebra.ad_eq_lmul_left_sub_lmul_right] at h
    rw [Classical.qSerre_one_eq_ad_pow]
    exact h
  · have h := congrArg j (serre_f G k hil)
    rw [map_ad_pow, map_zero, LieAlgebra.ad_eq_lmul_left_sub_lmul_right] at h
    rw [Classical.qSerre_one_eq_ad_pow]
    exact h

variable (G k)

/-- The Cartan subalgebra is finite-dimensional. -/
theorem finiteDimensional_span_h :
    FiniteDimensional k (Submodule.span k (Set.range (h G k))) := by
  have : Module.Finite ℤ (Λ →+ ℤ) := Module.Finite.equiv (addMonoidHomLequivInt ℤ).symm
  obtain ⟨m, μ, hμ⟩ := Module.Finite.exists_fin (R := ℤ) (M := Λ →+ ℤ)
  have := FiniteDimensional.span_of_finite k (Set.finite_range fun j => h G k (μ j))
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
    _ ≤ Submodule.span k (Set.range fun j => h G k (μ j)))
  rintro _ ⟨ν, rfl⟩
  have hν : ν ∈ Submodule.span ℤ (Set.range μ) := hμ ▸ Submodule.mem_top
  induction hν using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero => rw [h_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [h_add]; exact add_mem ha hb
  | smul c a _ ha => rw [h_zsmul]; exact Submodule.smul_mem _ _ ha

/-- **Finite dimension.** The Lie algebra of a root datum is finite-dimensional. -/
instance finiteDimensional_lieAlgebra : FiniteDimensional k (G.lieAlgebra k) := by
  obtain ⟨w, hw⟩ := G.cartan.exists_isLongestWord_iff.2 G.isFiniteType
  let j := LieAlgebra.ad k (G.lieAlgebra k)
  have hrep := isChevalleyFamily_map j
  have := finiteDimensional_chevalleySpan hrep hw
  have h1 : FiniteDimensional k (LinearMap.range j.toLinearMap) := by
    refine Submodule.finiteDimensional_of_le (S₂ := Classical.chevalleySpan k
      (fun i => j (e G k i)) (fun i => j (f G k i)) fun i => j (h G k (G.coroot i))) ?_
    rintro _ ⟨x, rfl⟩
    refine mem_of_generators G k (hrep.lieSubalgebra.comap j) (fun μ => ?_)
      (fun i => Classical.rbracket_e_mem_chevalleySpan [i])
      (fun i => Classical.rbracket_f_mem_chevalleySpan [i]) x
    obtain ⟨c, hc⟩ := exists_central_split (Submodule.subset_span (R := k) (Set.mem_range_self (f :=
      h G k) μ))
    have h2 : j (h G k μ - ∑ i, c i • h G k (G.coroot i)) = 0 := LinearMap.ext hc
    rw [map_sub, map_sum, sub_eq_zero] at h2
    change j (h G k μ) ∈ Classical.chevalleySpan k _ _ _
    rw [h2]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Classical.h_mem_chevalleySpan i)
  obtain ⟨d, hd, hde, hdf⟩ := exists_gradingElement G k
  have h0 : LinearMap.ker j.toLinearMap ≤ Submodule.span k (Set.range (h G k)) := fun x hx => by
    rw [← degreePart_zero (g := e G k) (g' := f G k), ← eigenspace_gradingElement hd hde hdf,
      End.mem_eigenspace_iff, LieAlgebra.ad_apply, Int.cast_zero, zero_smul, ← lie_skew,
      show ⁅x, d⁆ = 0 from LinearMap.congr_fun hx d, neg_zero]
  have := finiteDimensional_span_h G k
  have := Submodule.finiteDimensional_of_le h0
  have : FiniteDimensional k (G.lieAlgebra k ⧸ LinearMap.ker j.toLinearMap) :=
    Module.Finite.equiv j.toLinearMap.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker j.toLinearMap)

end Published3.ReductiveLie
