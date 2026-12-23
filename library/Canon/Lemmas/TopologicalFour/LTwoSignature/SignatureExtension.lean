/-
The L²-signature of a form is that of a spanning part of it.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.KernelVanishing
import Canon.Lemmas.TopologicalFour.LTwoSignature.SignatureInvariance

/-!
# The L²-signature of a spanning part

Over a group with Følner sets a congruence by a matrix over `ℂ[Γ]` that kills no nonzero row keeps
the `L²`-signature.  So if every further row of a hermitian matrix is, up to a left non-zero
divisor, a combination of the first rows, then its signature is that of the first block: adding
classes to a spanning family of classes does not change the signature of an intersection form.
-/

open GroupVonNeumann

noncomputable section

namespace TopologicalFour.LTwo

variable {Γ : Type} [Group Γ] {n k l : ℕ}

/-- Over a group with Følner sets a matrix that kills no nonzero row has an injective operator. -/
theorem regularOperator_injective (hΓ : HasFolnerSets Γ)
    (D : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ))
    (hD : ∀ x : Fin n → MonoidAlgebra ℂ Γ, Matrix.vecMul x D = 0 → x = 0) :
    Function.Injective (regularOperator D) :=
  (injective_iff_map_eq_zero _).2 fun _ hv =>
    eq_zero_of_regularOperator_eq_zero hΓ D Set.univ (fun x _ h => hD x h)
      (fun p hp => absurd (Set.mem_univ p.2) hp) hv

/-- If every further row of the hermitian matrix `G` is, up to a left non-zero divisor, a
combination of the first `k` rows, then `G` has the `L²`-signature of its first block. -/
theorem isL2Signature_of_spanning (hΓ : HasFolnerSets Γ)
    {G : Matrix (Fin (k + l)) (Fin (k + l)) (MonoidAlgebra ℂ Γ)}
    (hG : ∀ i j, G i j = GroupRing.adjointElement (G j i))
    (r : Fin l → MonoidAlgebra ℂ Γ) (hr : ∀ j, ∀ y, y * r j = 0 → y = 0)
    (c : Fin l → Fin k → MonoidAlgebra ℂ Γ)
    (hspan : ∀ j m, r j * G (Fin.natAdd k j) m = ∑ i, c j i * G (Fin.castAdd l i) m)
    {s : ℝ}
    (h : GroupRing.IsL2Signature (fun i j => G (Fin.castAdd l i) (Fin.castAdd l j)) s) :
    GroupRing.IsL2Signature G s := by
  classical
  set e := finSumFinEquiv (m := k) (n := l)
  set D : Matrix (Fin (k + l)) (Fin (k + l)) (MonoidAlgebra ℂ Γ) :=
    (Matrix.fromBlocks 1 0 (Matrix.of fun j i => -c j i) (Matrix.diagonal r)).reindex e e
  have hD : ∀ x, Matrix.vecMul x D = 0 → x = 0 := fun x hx => by
    have hbot : ∀ j : Fin l, x (e (.inr j)) = 0 := fun j => hr j _ <| by
      have h := congrFun hx (e (.inr j))
      simpa [Matrix.vecMul, dotProduct, D, e, ← finSumFinEquiv.sum_comp, Matrix.diagonal] using h
    funext i
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · have h := congrFun hx (e (.inl i))
      simpa [Matrix.vecMul, dotProduct, D, e, ← finSumFinEquiv.sum_comp, Matrix.one_apply,
        fun j => show x (Fin.natAdd k j) = 0 from hbot j] using h
    · exact hbot i
  have hDG : ∀ j m, (D * G) (e (.inr j)) m = 0 := fun j m => by
    simp [Matrix.mul_apply, D, e, ← finSumFinEquiv.sum_comp, Matrix.diagonal, hspan]
  have hDG' : ∀ i m, (D * G) (e (.inl i)) m = G (e (.inl i)) m := fun i m => by
    simp [Matrix.mul_apply, D, e, ← finSumFinEquiv.sum_comp, Matrix.one_apply]
  set E : Matrix (Fin (k + l)) (Fin (k + l)) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i j => GroupRing.adjointElement (D j i)
  have hE : ∀ i (j : Fin k), E i (e (.inl j)) = if i = e (.inl j) then 1 else 0 := fun i j => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · rcases eq_or_ne j i with rfl | hne
      · simp [E, D, e, GroupRing.adjointElement, MonoidAlgebra.one_def]
      · simp [E, D, e, GroupRing.adjointElement, hne, hne.symm]
    · rw [if_neg (e.injective.ne Sum.inr_ne_inl)]
      simp [E, D, e, GroupRing.adjointElement]
  have hH := congr_hermitian hG D
  have hblock : D * G * E = (Matrix.fromBlocks
      (Matrix.of fun i j => G (Fin.castAdd l i) (Fin.castAdd l j)) 0 0
      (0 : Matrix (Fin l) (Fin l) (MonoidAlgebra ℂ Γ))).reindex e e := by
    have hbot : ∀ j m, (D * G * E) (e (.inr j)) m = 0 := fun j m => by
      simp [Matrix.mul_apply (M := D * G), hDG]
    refine Matrix.ext fun i j => ?_
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
    · rw [Matrix.mul_apply (M := D * G)]
      simp only [hDG', hE, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [e]
    · refine (hH _ _).trans ?_
      rw [hbot]
      simp [GroupRing.adjointElement, e]
    · rw [hbot]; simp [e]
    · rw [hbot]; simp [e]
  obtain ⟨t, ht⟩ := exists_isL2Signature hG
  have h1 := isL2Signature_congr ht D (regularOperator_injective hΓ D hD)
  have h2 := isL2Signature_fromBlocks_zero h l
  rw [show D * G * E = _ from hblock] at h1
  exact isL2Signature_unique h2 h1 ▸ ht

end TopologicalFour.LTwo

end
