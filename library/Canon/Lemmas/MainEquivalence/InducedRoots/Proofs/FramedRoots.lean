import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChangedBases
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DeepBases
import Canon.Lemmas.MainEquivalence.RootRatio.RunScalars

/-!
# Products of canonical roots in a frame

In a frame of the bundle of the unipotent radical along a step, the canonical root of a chain of
`M`-bundles is that of the induced chain, and the ratio of the determinant line is a function.  The
product of the two does not depend on the frame.

## Main results

* `SatakeTheory.IsBasisModulo.exists_matrix`: two bases differ by an invertible matrix.
* `MainEquivalence.scalar_smul_eq`: two frames give the same product.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
open LanglandsStatement.FactorisationOperation (colour Label)

set_option linter.unusedSectionVars false -- slow on relative determinants

/-- **Two bases modulo a submodule** differ by an invertible matrix. -/
theorem SatakeTheory.IsBasisModulo.exists_matrix {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {K E : Submodule R V} {p q : ℕ} {v : Fin p → V} {v' : Fin q → V}
    (h : IsBasisModulo K E v) (h' : IsBasisModulo K E v') :
    ∃ (P : Matrix (Fin q) (Fin p) R) (P' : Matrix (Fin p) (Fin q) R),
      (∀ i, v' i - ∑ j, P i j • v j ∈ K) ∧ P * P' = 1 ∧ P' * P = 1 := by
  have key {p q r : ℕ} {v : Fin p → V} {v' : Fin q → V} {w : Fin r → V}
      {P : Matrix (Fin p) (Fin q) R} {P' : Matrix (Fin q) (Fin r) R}
      (hP : ∀ i, v i - ∑ j, P i j • v' j ∈ K) (hP' : ∀ i, v' i - ∑ j, P' i j • w j ∈ K)
      (i : Fin p) : v i - ∑ j, (P * P') i j • w j ∈ K := by
    have := add_mem (hP i) (sum_mem (t := Finset.univ) fun j _ => K.smul_mem (P i j) (hP' j))
    simp only [smul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel, Finset.smul_sum,
      smul_smul] at this
    rw [Finset.sum_comm] at this
    simpa only [Matrix.mul_apply, Finset.sum_smul] using this
  have one {p : ℕ} {v : Fin p → V} (h : IsBasisModulo K E v) {P : Matrix (Fin p) (Fin p) R}
      (hP : ∀ i, v i - ∑ j, P i j • v j ∈ K) : P = 1 := by
    funext i
    refine (h.existsUnique (v i) (h.mem i)).unique (hP i) ?_
    simp [Matrix.one_apply]
  choose P hP using fun i => (h.existsUnique (v' i) (h'.mem i)).exists
  choose P' hP' using fun i => (h'.existsUnique (v i) (h.mem i)).exists
  exact ⟨P, P', hP, one h' (key hP hP'), one h (key hP' hP)⟩

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH : IsReductive k H)
  (hH' : IsReductive k H') {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {F' : AdjointForm k H'} (S : LieSplitting π F' F)
  {R : StackLine (bunStack X (hopfGroup k H'))}

section Frames

variable {A : GlobalChain.{u, w} X (hopfGroup k H')} {B : ColourChain.{u, w} X (hopfGroup k H')}
  (M : StepScalars.{u, w} 𝒜 S.pos R) (f : CrossChain A B) (T : InducedBundles π B.chain)
  {i j : 𝒜.Chart} [Subsingleton (Label B.chain.operation)]
  (hA : IsSpinorChart 𝒜 F' B.chain i) (hT : IsSpinorChart 𝒜 F T.chain j)
  {D : RootSet B.chain.operation}
  {e e' p p' q q' : ℕ} {v : Fin p → OuterBundle B.chain S.pos hA.isHecke}
  {v' : Fin p' → OuterBundle B.chain S.pos hA.isHecke}
  {u : Fin q → OuterBundle B.chain S.pos hA.isHecke}
  {u' : Fin q' → OuterBundle B.chain S.pos hA.isHecke}
  {s : (hA.toSpinorSpace hH').line D} {t t' : (hT.toSpinorSpace hH).line D}

theorem scalar_smul_eq_of_exponent (h : IsStepFrame D e v u) (h' : IsStepFrame D e v' u')
    (ht : S.IsMatchedRoot hH' hH T hA hT (deepRange S.pos hA.isHecke D.before e) v u s t)
    (ht' : S.IsMatchedRoot hH' hH T hA hT (deepRange S.pos hA.isHecke D.before e) v' u' s t')
    (c : f.LineRatio R D.before D.after rfl rfl) :
    M.scalar f hA.mem h c • t = M.scalar f hA.mem h' c • t' := by
  cases subsingleton_or_nontrivial B.chain.algebra
  · have := Module.subsingleton B.chain.algebra ((hT.toSpinorSpace hH).line D)
    exact Subsingleton.elim _ _
  obtain ⟨P, P₁, hP, hPP, hPP'⟩ := h.before.exists_matrix h'.before
  obtain ⟨Q, Q₁, hQ, hQQ, hQQ'⟩ := h.after.exists_matrix h'.after
  obtain rfl : p' = p := by simpa using Matrix.square_of_invertible _ _ hPP hPP'
  obtain rfl : q' = q := by simpa using Matrix.square_of_invertible _ _ hQQ hQQ'
  obtain ⟨ψ, hψ⟩ := S.exists_matchedRoot hH' hH T hA hT h'.before h'.after le_rfl
  have h₁ : Q.det • t = P.det • t' := by
    rw [ht'.right_unique S hH' hH T hA hT h'.before le_rfl (hψ s), ← map_smul]
    exact (ht.det_smul S hH' hH T hA hT P hP Q hQ).right_unique S hH' hH T hA hT h'.before le_rfl
      (hψ _)
  have hu : IsUnit Q.det := .of_mul_eq_one Q₁.det (by rw [← Matrix.det_mul, hQQ, Matrix.det_one])
  refine hu.smul_left_cancel.1 ?_
  rw [smul_comm, h₁, smul_smul, mul_comm, ← M.det_mul f hA.mem h h' hP hQ c, mul_smul]

/-- **Two frames** give the same product. -/
theorem scalar_smul_eq (h : IsStepFrame D e v u) (h' : IsStepFrame D e' v' u')
    (ht : S.IsMatchedRoot hH' hH T hA hT (deepRange S.pos hA.isHecke D.before e) v u s t)
    (ht' : S.IsMatchedRoot hH' hH T hA hT (deepRange S.pos hA.isHecke D.before e') v' u' s t')
    (c : f.LineRatio R D.before D.after rfl rfl) :
    M.scalar f hA.mem h c • t = M.scalar f hA.mem h' c • t' := by
  obtain ⟨r, w, hw⟩ := exists_isBasisModulo_deepRange hA S.pos D.before (le_max_left e e')
  obtain ⟨r', w', hw'⟩ := exists_isBasisModulo_deepRange hA S.pos D.before (le_max_right e e')
  have H : IsStepFrame D (max e e') (Fin.append w v) (Fin.append w u) :=
    ⟨hw.append h.before, hw.append h.after⟩
  have H' : IsStepFrame D (max e e') (Fin.append w' v') (Fin.append w' u') :=
    ⟨hw'.append h'.before, hw'.append h'.after⟩
  rw [← M.append f hA.mem (le_max_left e e') hw.mem h H,
    ← M.append f hA.mem (le_max_right e e') hw'.mem h' H']
  exact scalar_smul_eq_of_exponent hH hH' S M f T hA hT H H'
    ((S.isMatchedRoot_append_iff hH' hH T hA hT hw h.before le_rfl).2 ht)
    ((S.isMatchedRoot_append_iff hH' hH T hA hT hw' h'.before le_rfl).2 ht') c

end Frames

end MainEquivalence
