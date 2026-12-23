import Canon.Lemmas.Soergel.YifiedGrading

/-!
# The degrees of the adjoined variables

The deformed homology of a link is a module over a polynomial ring whose variables have the
tridegree `(-2, 0, 2)`.  For a triply graded module `V` there is one grading of `k[y] ⊗ V` with this
property that extends that of `V`, and `Soergel.extensionPiece` gives its pieces.

## Main results

* `Soergel.forall_eq_extensionPiece_iff`: the characterisation.
-/

open TensorProduct

namespace Soergel

variable {k : Type} [CommRing k] {ι : Type} {V : Type} [AddCommGroup V] [Module k V]

/-- **The pieces of `k[y] ⊗ V` are those of the only grading that extends the grading of `V` and in
which every variable has the tridegree `(-2, 0, 2)`.** -/
theorem forall_eq_extensionPiece_iff {P : ℤ × ℤ × ℤ → Submodule k V} (hP : DirectSum.IsInternal P)
    {Q : ℤ × ℤ × ℤ → Submodule k (MvPolynomial ι k ⊗[k] V)} (hQ : iSupIndep Q) :
    (∀ d, Q d = extensionPiece (fun a b => P (a, d.2.1, b)) d.1 d.2.2) ↔
      (∀ d, ∀ v ∈ P d, 1 ⊗ₜ[k] v ∈ Q d) ∧
        ∀ i d, ∀ t ∈ Q d, (MvPolynomial.X i : MvPolynomial ι k) • t ∈ Q (d + (-2, 0, 2)) := by
  refine ⟨fun h => ⟨fun d v hv => ?_, fun i d t ht => ?_⟩, fun ⟨h1, hX⟩ d => ?_⟩
  · rw [h]
    exact Submodule.subset_span ⟨0, v, by simpa using hv, rfl⟩
  · rw [h] at ht ⊢
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨m, v, hv, rfl⟩ := ht
      refine Submodule.subset_span ⟨Finsupp.single i 1 + m, v, ?_, ?_⟩
      · have h1 : d.1 + -2 + 2 * ((1 + m.degree : ℕ) : ℤ) = d.1 + 2 * m.degree := by
          push_cast; ring
        have h2 : d.2.2 + 2 - 2 * ((1 + m.degree : ℕ) : ℤ) = d.2.2 - 2 * m.degree := by
          push_cast; ring
        simpa only [map_add, Finsupp.degree_single, Prod.fst_add, Prod.snd_add, add_zero, h1, h2]
          using hv
      · rw [TensorProduct.smul_tmul', smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul,
          one_mul]
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx
  · have hm (m : ι →₀ ℕ) : ∀ d, ∀ t ∈ Q d, MvPolynomial.monomial m (1 : k) • t ∈
        Q (d + m.degree • (-2, 0, 2)) := by
      induction m using Finsupp.induction_linear with
      | zero => intro d t ht; simpa using ht
      | add f g hf hg =>
        intro d t ht
        have := hf _ _ (hg d t ht)
        rwa [← mul_smul, MvPolynomial.monomial_mul, one_mul, add_assoc, ← add_nsmul,
          add_comm g.degree, ← map_add] at this
      | single i n =>
        induction n with
        | zero => intro d t ht; simpa using ht
        | succ n hn =>
          intro d t ht
          have := hX i _ _ (hn d t ht)
          rw [← mul_smul, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add,
            add_assoc, Finsupp.degree_single, ← succ_nsmul, add_comm 1 n] at this
          rwa [Finsupp.degree_single]
    have hle (d) : extensionPiece (fun a b => P (a, d.2.1, b)) d.1 d.2.2 ≤ Q d := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, v, hv, rfl⟩
      have := hm m _ _ (h1 _ v hv)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at this
      have hd : d = (d.1 + 2 * m.degree, d.2.1, d.2.2 - 2 * m.degree) + m.degree • (-2, 0, 2) := by
        ext <;> simp [mul_comm]
      rwa [← hd] at this
    have htop := (isInternal_extensionPiece (ι := ι) P hP).submodule_iSup_eq_top
    refine le_antisymm ?_ (hle d)
    rw [iSup_split_single _ d] at htop
    rw [← inf_top_eq (Q d), ← htop, inf_comm, sup_inf_assoc_of_le _ (hle d)]
    refine sup_le le_rfl ?_
    refine le_trans (le_trans ?_ (hQ d).symm.le_bot) bot_le
    exact inf_le_inf_right _ (iSup₂_mono fun e _ => hle e)

end Soergel
