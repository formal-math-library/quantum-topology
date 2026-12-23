import Mathlib.RingTheory.FiniteType

/-!
# Two closed embeddings of an affine scheme

If an affine scheme lies in two affine schemes of finite type as a closed subscheme, then these two
lie in one affine space, so that the scheme is the same closed subscheme of the space.

* `RefinedNotions.exists_common_embedding`: such an affine space.
-/

namespace RefinedNotions

/-- **Two closed embeddings in one affine space.** -/
theorem exists_common_embedding {k A B C : Type*} [CommRing k] [CommRing A] [CommRing B]
    [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra.FiniteType k B]
    [Algebra.FiniteType k C] {f : B →ₐ[k] A} {g : C →ₐ[k] A} (hf : Function.Surjective f)
    (hg : Function.Surjective g) : ∃ (m n : ℕ) (p : MvPolynomial (Fin m ⊕ Fin n) k →ₐ[k] B)
      (q : MvPolynomial (Fin m ⊕ Fin n) k →ₐ[k] C), Function.Surjective p ∧ Function.Surjective q ∧
        f.comp p = g.comp q := by
  obtain ⟨m, p, hp⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := k) (S := B)).1
    inferInstance
  obtain ⟨n, q, hq⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := k) (S := C)).1
    inferInstance
  choose a ha using fun i => hf (g (q (.X i)))
  choose b hb using fun i => hg (f (p (.X i)))
  refine ⟨m, n, MvPolynomial.aeval (Sum.elim (fun i => p (.X i)) a),
    MvPolynomial.aeval (Sum.elim b fun i => q (.X i)), fun y => ?_, fun y => ?_,
    MvPolynomial.algHom_ext fun i => by cases i <;> simp [ha, hb]⟩
  · obtain ⟨P, rfl⟩ := hp y
    refine ⟨P.rename Sum.inl, (MvPolynomial.aeval_rename _ _ _).trans ?_⟩
    exact (DFunLike.congr_fun (MvPolynomial.aeval_unique p) P).symm
  · obtain ⟨P, rfl⟩ := hq y
    refine ⟨P.rename Sum.inr, (MvPolynomial.aeval_rename _ _ _).trans ?_⟩
    exact (DFunLike.congr_fun (MvPolynomial.aeval_unique q) P).symm

end RefinedNotions
