import Canon.Other.Proofs.Category.GradedProjective.Tensor
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Horizontal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.PathRing
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Rings of 2-arrows between juxtaposed paths

The 2-arrows between paths `π₁ s` from `mu` on and those between paths `π₂ u` from `lam` to `mu`
act side by side on the paths `π₁ s ++ π₂ u`. By the interchange relation the two actions commute,
so they give an algebra map from the tensor product, which adds degrees.

## Main definitions

* `Canon.TwoPresentation.PathRing.juxtapose`: the algebra map.
-/

noncomputable section

namespace Canon

universe w

variable {k L X : Type*} [CommRing k] [AddCommGroup X] {S : TwoPresentation.{w} k L X ℤ}
  {lam mu : X} {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {π₁ : ι₁ → List L} {π₂ : ι₂ → List L}

namespace TwoPresentation

open GradedTwoQuiver TensorProduct

/-- The juxtapositions of the paths of two families. -/
abbrev juxtaposedPaths (π₁ : ι₁ → List L) (π₂ : ι₂ → List L) : ι₁ × ι₂ → List L :=
  fun p => π₁ p.1 ++ π₂ p.2

/-- The matrix of the diagrams of `M` with the paths `π₂ u` to their right, `u` by `u`. -/
def leftMatrix (π₂ : ι₂ → List L) (M : Matrix ι₁ ι₁ (S.quiver.DiagramAlgebra k)) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) (S.quiver.DiagramAlgebra k) :=
  Matrix.blockDiagonal fun u => M.map (S.quiver.whisker k [] (π₂ u))

/-- The matrix of the diagrams of `N` with the paths `π₁ s` to their left, `s` by `s`. -/
def rightMatrix (π₁ : ι₁ → List L) (N : Matrix ι₂ ι₂ (S.quiver.DiagramAlgebra k)) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) (S.quiver.DiagramAlgebra k) :=
  (Matrix.blockDiagonal fun s => N.map (S.quiver.whisker k (π₁ s) [])).submatrix Prod.swap
    Prod.swap

omit [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] in
lemma leftMatrix_apply (M : Matrix ι₁ ι₁ (S.quiver.DiagramAlgebra k)) (p q : ι₁ × ι₂) :
    leftMatrix π₂ M p q =
      if p.2 = q.2 then S.quiver.whisker k [] (π₂ p.2) (M p.1 q.1) else 0 := rfl

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] in
lemma rightMatrix_apply (N : Matrix ι₂ ι₂ (S.quiver.DiagramAlgebra k)) (p q : ι₁ × ι₂) :
    rightMatrix π₁ N p q =
      if p.1 = q.1 then S.quiver.whisker k (π₁ p.1) [] (N p.2 q.2) else 0 := rfl

lemma leftMatrix_mem {M : Matrix ι₁ ι₁ (S.quiver.DiagramAlgebra k)} (hM : M ∈ S.pathMatrices π₁) :
    leftMatrix π₂ M ∈ S.pathMatrices (juxtaposedPaths π₁ π₂) := fun p q => by
  rw [leftMatrix_apply]
  split_ifs with h
  · simpa [juxtaposedPaths, h] using whisker_mem_diagrams [] (π₂ p.2) (hM p.1 q.1)
  · exact Submodule.zero_mem _

lemma rightMatrix_mem {N : Matrix ι₂ ι₂ (S.quiver.DiagramAlgebra k)}
    (hN : N ∈ S.pathMatrices π₂) :
    rightMatrix π₁ N ∈ S.pathMatrices (juxtaposedPaths π₁ π₂) := fun p q => by
  rw [rightMatrix_apply]
  split_ifs with h
  · simpa [juxtaposedPaths, h] using whisker_mem_diagrams (π₁ p.1) [] (hN p.2 q.2)
  · exact Submodule.zero_mem _

/-- Whiskering on the right, on matrices of diagrams. -/
def leftMatrices (π₁ : ι₁ → List L) (π₂ : ι₂ → List L) :
    S.pathMatrices π₁ →ₐ[k] S.pathMatrices (juxtaposedPaths π₁ π₂) :=
  AlgHom.ofLinearMap
    { toFun := fun M => ⟨leftMatrix π₂ M.1, leftMatrix_mem M.2⟩
      map_add' := fun M N => Subtype.ext (Matrix.ext fun p q => by
        simp only [leftMatrix_apply, AddMemClass.coe_add, Matrix.add_apply]
        split <;> simp)
      map_smul' := fun c M => Subtype.ext (Matrix.ext fun p q => by
        simp only [leftMatrix_apply, SetLike.val_smul, Matrix.smul_apply, RingHom.id_apply]
        split <;> simp) }
    (Subtype.ext (by
      show leftMatrix π₂ (1 : Matrix ι₁ ι₁ (S.quiver.DiagramAlgebra k)) = 1
      simp only [leftMatrix, Matrix.map_one _ (map_zero _) (map_one _)]
      exact Matrix.blockDiagonal_one))
    fun M N => Subtype.ext (by
      show leftMatrix π₂ (M.1 * N.1) = leftMatrix π₂ M.1 * leftMatrix π₂ N.1
      simp only [leftMatrix, ← Matrix.blockDiagonal_mul, Matrix.map_mul])

/-- Whiskering on the left, on matrices of diagrams. -/
def rightMatrices (π₁ : ι₁ → List L) (π₂ : ι₂ → List L) :
    S.pathMatrices π₂ →ₐ[k] S.pathMatrices (juxtaposedPaths π₁ π₂) :=
  AlgHom.ofLinearMap
    { toFun := fun N => ⟨rightMatrix π₁ N.1, rightMatrix_mem N.2⟩
      map_add' := fun M N => Subtype.ext (Matrix.ext fun p q => by
        simp only [rightMatrix_apply, AddMemClass.coe_add, Matrix.add_apply]
        split <;> simp)
      map_smul' := fun c M => Subtype.ext (Matrix.ext fun p q => by
        simp only [rightMatrix_apply, SetLike.val_smul, Matrix.smul_apply, RingHom.id_apply]
        split <;> simp) }
    (Subtype.ext (by
      show rightMatrix π₁ (1 : Matrix ι₂ ι₂ (S.quiver.DiagramAlgebra k)) = 1
      simp only [rightMatrix, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [show (Matrix.blockDiagonal fun _ : ι₁ =>
        (1 : Matrix ι₂ ι₂ (S.quiver.DiagramAlgebra k))) = 1 from Matrix.blockDiagonal_one]
      exact Matrix.submatrix_one_equiv (Equiv.prodComm ι₁ ι₂)))
    fun M N => Subtype.ext (by
      show rightMatrix π₁ (M.1 * N.1) = rightMatrix π₁ M.1 * rightMatrix π₁ N.1
      simp only [rightMatrix, Matrix.map_mul, Matrix.blockDiagonal_mul]
      exact (Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm ι₁ ι₂) _).symm)

lemma leftMatrix_mul_rightMatrix_apply (M : Matrix ι₁ ι₁ (S.quiver.DiagramAlgebra k))
    (N : Matrix ι₂ ι₂ (S.quiver.DiagramAlgebra k)) (p q : ι₁ × ι₂) :
    (leftMatrix π₂ M * rightMatrix π₁ N) p q =
      S.quiver.whisker k [] (π₂ p.2) (M p.1 q.1) * S.quiver.whisker k (π₁ q.1) [] (N p.2 q.2) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (q.1, p.2)]
  · simp [leftMatrix_apply, rightMatrix_apply]
  · intro r _ hr
    simp only [leftMatrix_apply, rightMatrix_apply]
    split_ifs with h h'
    · exact (hr (Prod.ext h' h.symm)).elim
    all_goals simp
  · simp

lemma rightMatrix_mul_leftMatrix_apply (M : Matrix ι₁ ι₁ (S.quiver.DiagramAlgebra k))
    (N : Matrix ι₂ ι₂ (S.quiver.DiagramAlgebra k)) (p q : ι₁ × ι₂) :
    (rightMatrix π₁ N * leftMatrix π₂ M) p q =
      S.quiver.whisker k (π₁ p.1) [] (N p.2 q.2) * S.quiver.whisker k [] (π₂ q.2) (M p.1 q.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.1, q.2)]
  · simp [leftMatrix_apply, rightMatrix_apply]
  · intro r _ hr
    simp only [leftMatrix_apply, rightMatrix_apply]
    split_ifs with h h'
    · exact (hr (Prod.ext h.symm h')).elim
    all_goals simp
  · simp

variable (hw : ∀ u, lam + S.quiver.pathWeight (π₂ u) = mu)

namespace PathRing

/-- The 2-arrows of the left factor act on the juxtaposed paths. -/
def leftFactor : S.PathRing mu π₁ →ₐ[k] S.PathRing lam (juxtaposedPaths π₁ π₂) :=
  Ideal.Quotient.liftₐ _ ((mk (lam := lam)).comp (leftMatrices π₁ π₂)) fun M hM => by
    show mk (leftMatrices π₁ π₂ M) = 0
    rw [← map_zero mk, mk_eq_iff]
    intro p q
    show (leftMatrix π₂ M.1 p q) - 0 ∈ _
    rw [sub_zero, leftMatrix_apply]
    split_ifs with h
    · simpa [juxtaposedPaths, h] using whisker_mem_relations [] (π₂ p.2) (hw _) (hM p.1 q.1)
    · exact Submodule.zero_mem _

/-- The 2-arrows of the right factor act on the juxtaposed paths. -/
def rightFactor (lam : X) (π₁ : ι₁ → List L) :
    S.PathRing lam π₂ →ₐ[k] S.PathRing lam (juxtaposedPaths π₁ π₂) :=
  Ideal.Quotient.liftₐ _ ((mk (lam := lam)).comp (rightMatrices π₁ π₂)) fun N hN => by
    show mk (rightMatrices π₁ π₂ N) = 0
    rw [← map_zero mk, mk_eq_iff]
    intro p q
    show (rightMatrix π₁ N.1 p q) - 0 ∈ _
    rw [sub_zero, rightMatrix_apply]
    split_ifs with h
    · simpa [juxtaposedPaths, h] using
        whisker_mem_relations (lam := lam) (π₁ p.1) [] (by simp) (hN p.2 q.2)
    · exact Submodule.zero_mem _

/-- The interchange relation makes the two actions commute. -/
lemma commute_leftFactor_rightFactor (a : S.PathRing mu π₁) (b : S.PathRing lam π₂) :
    Commute (leftFactor hw a) (rightFactor lam π₁ b) := by
  obtain ⟨M, rfl⟩ := mk_surjective a
  obtain ⟨N, rfl⟩ := mk_surjective b
  show mk (leftMatrices π₁ π₂ M) * mk (rightMatrices π₁ π₂ N) =
    mk (rightMatrices π₁ π₂ N) * mk (leftMatrices π₁ π₂ M)
  rw [← map_mul, ← map_mul, mk_eq_iff]
  intro p q
  show (leftMatrix π₂ M.1 * rightMatrix π₁ N.1) p q -
    (rightMatrix π₁ N.1 * leftMatrix π₂ M.1) p q ∈ _
  rw [leftMatrix_mul_rightMatrix_apply, rightMatrix_mul_leftMatrix_apply]
  exact interchange lam (M.2 p.1 q.1) (N.2 p.2 q.2)

/-- The algebra map from the tensor product of two rings of 2-arrows to the ring of 2-arrows
between juxtaposed paths. -/
def juxtapose :
    S.PathRing mu π₁ ⊗[k] S.PathRing lam π₂ →ₐ[k]
      S.PathRing lam (juxtaposedPaths π₁ π₂) :=
  Algebra.TensorProduct.lift (leftFactor hw) (rightFactor lam π₁)
    (commute_leftFactor_rightFactor hw)

lemma juxtapose_mk (M : S.pathMatrices π₁) (N : S.pathMatrices π₂) :
    juxtapose hw (mk M ⊗ₜ mk N) = mk (leftMatrices π₁ π₂ M * rightMatrices π₁ π₂ N) := by
  rw [map_mul]
  rfl

/-- Single diagrams side by side. -/
lemma juxtapose_single {s s' : ι₁} {u u' : ι₂} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k (π₁ s) (π₁ s')) (hb : b ∈ S.quiver.diagrams k (π₂ u) (π₂ u')) :
    juxtapose hw (mk (single s s' a ha) ⊗ₜ mk (single u u' b hb)) =
      mk (single (s, u) (s', u')
        (S.quiver.whisker k [] (π₂ u) a * S.quiver.whisker k (π₁ s') [] b)
        (mul_mem_diagrams (y := π₁ s' ++ π₂ u) (by simpa using whisker_mem_diagrams [] (π₂ u) ha)
          (by simpa using whisker_mem_diagrams (π₁ s') [] hb))) := by
  rw [juxtapose_mk]
  refine congrArg _ (Subtype.ext (Matrix.ext fun p q => ?_))
  show (leftMatrix π₂ (Matrix.single s s' a) * rightMatrix π₁ (Matrix.single u u' b)) p q =
    Matrix.single (s, u) (s', u') _ p q
  rw [leftMatrix_mul_rightMatrix_apply]
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  by_cases h₁ : s = p₁ ∧ s' = q₁
  · by_cases h₂ : u = p₂ ∧ u' = q₂
    · obtain ⟨rfl, rfl⟩ := h₁
      obtain ⟨rfl, rfl⟩ := h₂
      simp
    · rw [Matrix.single_apply (i := u), if_neg h₂, map_zero, mul_zero, Matrix.single_apply,
        if_neg fun h => h₂ ⟨congrArg Prod.snd h.1, congrArg Prod.snd h.2⟩]
  · rw [Matrix.single_apply (i := s), if_neg h₁, map_zero, zero_mul, Matrix.single_apply,
      if_neg fun h => h₁ ⟨congrArg Prod.fst h.1, congrArg Prod.fst h.2⟩]

/-- Side by side units are the units of the juxtaposed paths. -/
lemma juxtapose_unit (s : ι₁) (u : ι₂) :
    juxtapose hw ((unit s : S.PathRing mu π₁) ⊗ₜ (unit u : S.PathRing lam π₂)) = unit (s, u) := by
  refine (juxtapose_single hw (one_mem_diagrams _) (one_mem_diagrams _)).trans ?_
  exact congrArg _ (Subtype.ext (by simp [single]))

/-- The map adds degrees. -/
lemma juxtapose_mem_homogeneous {m n : ℤ} {a : S.PathRing mu π₁} {b : S.PathRing lam π₂}
    (ha : a ∈ homogeneous m) (hb : b ∈ homogeneous n) :
    juxtapose hw (a ⊗ₜ b) ∈ homogeneous (m + n) := by
  obtain ⟨M, hM, rfl⟩ : a ∈ homogeneous m := ha
  obtain ⟨N, hN, rfl⟩ := hb
  rw [juxtapose_mk]
  refine ⟨_, fun p q => ?_, rfl⟩
  show (leftMatrix π₂ M.1 * rightMatrix π₁ N.1) p q ∈ _
  rw [leftMatrix_mul_rightMatrix_apply]
  exact horizontal_mem (hw _) rfl (hM p.1 q.1) (hN p.2 q.2)

variable {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} (φ : A →ₐ[k] S.PathRing mu π₁)
  (ψ : B →ₐ[k] S.PathRing lam π₂)

/-- Two algebra maps to rings of 2-arrows, side by side. -/
def juxtaposeHom : A ⊗[k] B →ₐ[k] S.PathRing lam (juxtaposedPaths π₁ π₂) :=
  (juxtapose hw).comp (Algebra.TensorProduct.map φ ψ)

/-- Side by side, degree preserving maps preserve degrees. -/
lemma juxtaposeHom_mem_homogeneous (hφ : ∀ {n a}, a ∈ 𝒜 n → φ a ∈ homogeneous n)
    (hψ : ∀ {n b}, b ∈ ℬ n → ψ b ∈ homogeneous n) {n : ℤ} {c : A ⊗[k] B}
    (hc : c ∈ tensorPiece 𝒜 ℬ n) : juxtaposeHom hw φ ψ c ∈ homogeneous n :=
  tensorPiece_le (S := (homogeneous (S := S) (lam := lam) (π := juxtaposedPaths π₁ π₂) n).comap
      (juxtaposeHom hw φ ψ).toLinearMap)
    (fun i a b ha hb => by
      show juxtapose hw (φ a ⊗ₜ ψ b) ∈ homogeneous (π := juxtaposedPaths π₁ π₂) n
      simpa using juxtapose_mem_homogeneous hw (hφ ha) (hψ hb)) hc

end PathRing

end TwoPresentation

end Canon

end
