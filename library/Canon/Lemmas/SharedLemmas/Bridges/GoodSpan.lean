import Canon.Lemmas.SharedLemmas.CStarAlgebra.Restriction
import Canon.Lemmas.QuantumGroup.Haar.Cancellation
import Canon.Lemmas.QuantumGroup.Haar.Irreducible
import Canon.QuantumGroup.Woronowicz

/-!
# Coefficients of good matrices and matrix coefficients

The proofs on the Haar state use `QuantumHaar.goodSpan Δ`, the span of the entries of the unitary
corepresentations with an invertible conjugate. The official notion is
`CompactMatrixQuantumGroup.matrixCoefficients Δ`, the span of the entries of the irreducible
unitary corepresentations. The first lies in the second for every `Δ`. The two are equal exactly
when every irreducible unitary corepresentation has an invertible conjugate, as in every compact
matrix quantum group.

## Main results

* `SharedLemmas.goodSpan_eq_matrixCoefficients`: equality for a compact matrix quantum group.
* `SharedLemmas.goodSpan_eq_matrixCoefficients_iff`: when the two spans are equal.
-/

open CStarAlgebra CStarMinTensor QuantumHaar CompactMatrixQuantumGroup

universe u

namespace SharedLemmas

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- The entries of the unitary corepresentations with an invertible conjugate are matrix
coefficients. -/
theorem goodSpan_le_matrixCoefficients : goodSpan Δ ≤ matrixCoefficients Δ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, v, hv, i, j, rfl⟩
  refine Submodule.span_mono ?_ (mem_irredSpan hv.comul hv.mem_unitary i j)
  rintro _ ⟨l, w, hw, hwu, hi, i, j, rfl⟩
  exact ⟨l, w, ⟨hwu, hw⟩, ⟨Fin.pos_iff_nonempty.2 hi.nonempty, hi.eq_smul_one⟩, i, j, rfl⟩

/-- In a compact matrix quantum group the entries of the unitary corepresentations with an
invertible conjugate span the matrix coefficients. -/
theorem goodSpan_eq_matrixCoefficients {n : ℕ} {u : Matrix (Fin n) (Fin n) A}
    (hu : IsCompactMatrixQuantumGroup Δ u) : goodSpan Δ = matrixCoefficients Δ := by
  refine le_antisymm goodSpan_le_matrixCoefficients (Submodule.span_le.2 ?_)
  have := hu.nontrivial
  have hbar : IsUnit (u.map star) := isUnit_map_star_of_transpose hu.isUnit_transpose
  obtain ⟨h, hh, -, hl⟩ := exists_haar (dense_coeffSpan hu.comul_apply hu.dense_adjoin)
    (dense_span_inl_mul_comul hu.comul_apply hu.isUnit hbar hu.dense_adjoin)
    (dense_span_inr_mul_comul hu.comul_apply hu.isUnit hbar hu.dense_adjoin)
  have hd := dense_goodSpan hh hl hu.comul_apply hu.isUnit hbar hu.dense_adjoin
  rintro _ ⟨m, v, hv, hi, i, j, rfl⟩
  exact (IsIrred.isGood hh hl ⟨Fin.pos_iff_nonempty.1 hi.1, hi.2⟩ hd hv.comul_apply
    hv.mem_unitary).mem_goodSpan i j

/-- If the entries of the unitary corepresentations with an invertible conjugate generate a dense
`*`-subalgebra, they span a dense subspace and some state is left invariant. -/
theorem exists_invariant_and_dense_goodSpan [Nontrivial A]
    (hd : Dense (StarAlgebra.adjoin ℂ {a | ∃ (m : ℕ) (v : Matrix (Fin m) (Fin m) A),
      IsGood Δ v ∧ ∃ i j, v i j = a} : Set A)) :
    ∃ h : StrongDual ℂ A, IsState h.toLinearMap ∧ (∀ a, leftConv Δ h a = h a • 1) ∧
      Dense (goodSpan Δ : Set A) := by
  have hu : ∀ {m : ℕ} {v : Matrix (Fin m) (Fin m) A}, IsGood Δ v → IsUnit v := fun hv =>
    Unitary.isUnit_coe (U := ⟨_, hv.mem_unitary⟩)
  have hc : Dense (coeffSpan Δ : Set A) := hd.mono fun a ha =>
    StarAlgebra.adjoin_induction (R := ℂ) (p := fun x _ => x ∈ coeffSpan Δ)
      (by rintro _ ⟨m, v, hv, i, j, rfl⟩; exact hv.comul.mem_coeffSpan i j)
      (fun r => by rw [Algebra.algebraMap_eq_smul_one]
                   exact Submodule.smul_mem _ r one_mem_coeffSpan)
      (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem_coeffSpan hx hy)
      (fun x _ hx => star_mem_coeffSpan hx) ha
  have hL := dense_span_of_generators (Δ := Δ) (inr A A) (inl A A)
    (fun a b => (commute_inl_inr A A b a).symm)
    (by simpa only [inl_mul_inr] using dense_span_tmul (A := A)) hd
    (by rintro _ ⟨m, v, hv, i, j, rfl⟩; exact inr_mem_span hv.comul (hu hv) i j)
    (by rintro _ ⟨m, v, hv, i, j, rfl⟩
        exact inr_mem_span hv.comul.map_star hv.isUnit_map_star i j)
  have hR := dense_span_of_generators (Δ := Δ) (inl A A) (inr A A)
    (fun a b => commute_inl_inr A A a b)
    ((dense_span_tmul (A := A)).mono (Submodule.span_mono (by
      rintro _ ⟨⟨a, b⟩, rfl⟩
      exact ⟨(b, a), (commute_inl_inr A A a b).eq.symm.trans (inl_mul_inr A A a b)⟩))) hd
    (by rintro _ ⟨m, v, hv, i, j, rfl⟩
        simpa using inl_star_mem_span hv.comul.map_star hv.isUnit_map_star i j)
    (by rintro _ ⟨m, v, hv, i, j, rfl⟩; exact inl_star_mem_span hv.comul (hu hv) i j)
  obtain ⟨h, hh, -, hl⟩ := exists_haar hc hL hR
  refine ⟨h, hh, hl, hd.mono fun a ha => ?_⟩
  exact StarAlgebra.adjoin_induction (R := ℂ) (p := fun x _ => x ∈ goodSpan Δ)
    (fun x hx => Submodule.subset_span hx)
    (fun r => by rw [Algebra.algebraMap_eq_smul_one]
                 exact Submodule.smul_mem _ r one_mem_goodSpan)
    (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem_goodSpan hx hy)
    (fun x _ hx => star_mem_goodSpan hh hl hx) ha

/-- An irreducible unitary corepresentation has an invertible conjugate when its entries lie in the
span of the entries of unitary corepresentations with this property. -/
theorem isUnit_map_star_of_mem_goodSpan {m : ℕ} {v : Matrix (Fin m) (Fin m) A}
    (hv : IsUnitaryCorepMatrix Δ v) (hi : IsIrreducibleMatrix v)
    (hmem : ∀ i j, v i j ∈ goodSpan Δ) : IsUnit (v.map star) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact isUnit_of_subsingleton _
  -- the C*-subalgebra generated by the entries in question, and the comultiplication on it
  set s : Set A := {a | ∃ (m : ℕ) (v : Matrix (Fin m) (Fin m) A), IsGood Δ v ∧ ∃ i j, v i j = a}
  set S := (StarAlgebra.adjoin ℂ s).topologicalClosure
  have hS : IsClosed (S : Set A) := StarSubalgebra.isClosed_topologicalClosure _
  have hsS : s ⊆ S := (StarAlgebra.subset_adjoin ℂ s).trans (StarSubalgebra.le_topologicalClosure _)
  have hgS : ∀ a ∈ goodSpan Δ, a ∈ S := fun a ha =>
    (Submodule.span_le (p := S.toSubalgebra.toSubmodule)).2 hsS ha
  obtain ⟨Δ', hΔ'⟩ := exists_comul_restrict Δ S le_rfl (s := s) (by
    rintro _ ⟨k, w, hw, i, j, rfl⟩
    refine ⟨∑ l, tmul ⟨w i l, hsS ⟨k, w, hw, i, l, rfl⟩⟩ ⟨w l j, hsS ⟨k, w, hw, l, j, rfl⟩⟩, ?_⟩
    exact (map_sum _ _ _).trans ((Finset.sum_congr rfl fun l _ => mapSquare_tmul _ _ _).trans
      (hw.comul i j).symm))
  have hcom : ∀ {k : ℕ} {w : Matrix (Fin k) (Fin k) S}, IsComulMat Δ (w.map S.subtype) →
      IsComulMat Δ' w := fun hw i j => mapSquare_injective (ι := S.subtype) (fun _ => rfl) (by
    rw [hΔ', map_sum]
    simp only [mapSquare_tmul]
    exact hw i j)
  have huni : ∀ {k : ℕ} {w : Matrix (Fin k) (Fin k) S},
      w.map S.subtype ∈ unitary (Matrix (Fin k) (Fin k) A) →
      w ∈ unitary (Matrix (Fin k) (Fin k) S) := fun {k w} hw => by
    have h : Function.Injective fun x : Matrix (Fin k) (Fin k) S => x.map S.subtype :=
      Matrix.map_injective Subtype.val_injective
    have h1 : (1 : Matrix (Fin k) (Fin k) S).map S.subtype = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    exact Unitary.mem_iff.2 ⟨h ((Matrix.map_mul.trans hw.1).trans h1.symm),
      h ((Matrix.map_mul.trans hw.2).trans h1.symm)⟩
  have : Nontrivial S := S.subtype.toRingHom.domain_nontrivial
  obtain ⟨h, hh, hl, hd⟩ := exists_invariant_and_dense_goodSpan (Δ := Δ') (by
    refine Subtype.dense_iff.2 fun a ha => closure_mono ?_ ha
    refine StarAlgebra.adjoin_le (S := (StarAlgebra.adjoin ℂ _).map S.subtype) ?_
    rintro _ ⟨k, w, hw, i, j, rfl⟩
    let w' : Matrix (Fin k) (Fin k) S := Matrix.of fun i j => ⟨w i j, hsS ⟨k, w, hw, i, j, rfl⟩⟩
    exact ⟨w' i j, StarAlgebra.subset_adjoin ℂ _ ⟨k, w', ⟨hcom hw.comul, huni hw.mem_unitary,
      isUnit_of_map_subtype S hw.isUnit_map_star⟩, i, j, rfl⟩, rfl⟩)
  let w : Matrix (Fin m) (Fin m) S := Matrix.of fun i j => ⟨v i j, hgS _ (hmem i j)⟩
  have hg := IsIrred.isGood (w := w) hh hl ⟨Fin.pos_iff_nonempty.1 hi.1, fun T hT =>
    hi.2 T (map_mem_intertwiners S.subtype.toAlgHom hT)⟩ hd (hcom hv.comul_apply)
    (huni hv.mem_unitary)
  exact hg.isUnit_map_star.map S.subtype.toAlgHom.mapMatrix

/-- The entries of the unitary corepresentations with an invertible conjugate span the matrix
coefficients exactly when every irreducible unitary corepresentation has an invertible
conjugate. -/
theorem goodSpan_eq_matrixCoefficients_iff :
    goodSpan Δ = matrixCoefficients Δ ↔ ∀ (m : ℕ) (v : Matrix (Fin m) (Fin m) A),
      IsUnitaryCorepMatrix Δ v → IsIrreducibleMatrix v → IsUnit (v.map star) := by
  refine ⟨fun h m v hv hi => isUnit_map_star_of_mem_goodSpan hv hi fun i j =>
    h ▸ Submodule.subset_span ⟨m, v, hv, hi, i, j, rfl⟩, fun h =>
    le_antisymm goodSpan_le_matrixCoefficients (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨m, v, hv, hi, i, j, rfl⟩
  exact Submodule.subset_span ⟨m, v, ⟨hv.comul_apply, hv.mem_unitary, h m v hv hi⟩, i, j, rfl⟩

end SharedLemmas
