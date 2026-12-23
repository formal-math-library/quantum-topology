/-
The walks of the cable model: fusion coefficients and the braid representation.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.Lemmas.JonesRep.Cable.Coarse
import Canon.Lemmas.JonesRep.Cable.Local
import Canon.Skein.Braid.Representation

/-!
# Walks between two vertices

The admissible steps of the cable model are the pairs of simple objects with a nonzero fusion
coefficient with the colour of the cable. The braid matrices of the walks between two vertices are
the images of the braid generators under the representation by the Temperley–Lieb algebra, which
acts on these walks.

* `Published3.Links.CableWalks.adm_iff`: the admissible steps.
* `Published3.Links.CableWalks.exists_algHom`: the braid matrices.
-/

open JonesRep JonesRep.Cable Matrix

namespace Published3.Links.CableWalks

/-- **Admissible steps.**  With the vertex `i + 1` for the simple object `V i`, a step from `V i` to
`V j` is admissible for cables of `m` strands exactly when `V j` occurs in `V i ⊗ V m`. -/
theorem adm_iff (l m i j : ℕ) :
    Adm (l + 2) m (i + 1) (j + 1) ↔ AffineSl2.fusionCoeff l i m j = 1 := by
  unfold Adm AffineSl2.fusionCoeff
  rw [ite_eq_left_iff]
  omega

/-- All admissible steps are of this form. -/
theorem exists_of_adm {r m a d : ℕ} (h : Adm r m a d) :
    ∃ l i j, r = l + 2 ∧ a = i + 1 ∧ d = j + 1 := by
  unfold Adm at h
  exact ⟨r - 2, a - 1, d - 1, by omega, by omega, by omega⟩

variable {r a k d : ℕ}

/-- A matrix on the walks between two vertices is determined by its values on the walks from `1`
that begin with a given walk. -/
theorem glueRight_mul_injective {N M : ℕ} (π : Path r N a) (h : N + k = M)
    {X Y : Matrix (Seg r a k d) (Seg r a k d) ℂ} (e : glueRight π h * X = glueRight π h * Y) :
    X = Y := by
  have key : ∀ (Z : Matrix (Seg r a k d) (Seg r a k d) ℂ) t s,
      (glueRight π h * Z : Matrix (Path r M d) (Seg r a k d) ℂ) (π.glue t h) s = Z t s :=
    fun Z t s => by
      rw [Matrix.mul_apply, Finset.sum_eq_single t]
      · rw [glueRight, if_pos rfl, one_mul]
      · intro t' _ ht'
        rw [glueRight, if_neg fun q => ht' (Path.glue_injective q).2.symm, zero_mul]
      · exact fun ht => absurd (Finset.mem_univ _) ht
  ext t s
  rw [← key X, ← key Y, e]

/-- The walks from a vertex embed into the walks from `1`, with the Temperley–Lieb matrices. -/
theorem exists_embedding (t : Seg r a k d) :
    ∃ (N M : ℕ) (P : Matrix (Path r M d) (Seg r a k d) ℂ), N + k = M ∧
      (∀ X Y : Matrix (Seg r a k d) (Seg r a k d) ℂ, P * X = P * Y → X = Y) ∧
      ∀ i, fineTL r M d (N + i) * P = P * segTL r a k d i := by
  have ha := t.vertex_ne_zero (j := 0) (by omega)
  have hr := t.vertex_lt (j := 0) (by omega)
  rw [t.vertex_zero] at ha hr
  obtain ⟨π⟩ : Nonempty (Path r (a - 1) a) :=
    Seg.nonempty_of_le (a := 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨a - 1, _, glueRight π rfl, rfl, fun _ _ => glueRight_mul_injective π rfl,
    fineTL_mul_glueRight π rfl⟩

/-- The Temperley–Lieb matrices of the walks between two vertices satisfy the relations of the
Temperley–Lieb algebra. -/
theorem segTL_relations (r a k d : ℕ) :
    (∀ i : Fin (k - 1), segTL r a k d i * segTL r a k d i =
        ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) • segTL r a k d i) ∧
      (∀ i j : Fin (k - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
        segTL r a k d i * segTL r a k d j * segTL r a k d i = segTL r a k d i) ∧
      ∀ i j : Fin (k - 1), (i : ℕ) + 2 ≤ j →
        segTL r a k d i * segTL r a k d j = segTL r a k d j * segTL r a k d i := by
  rcases isEmpty_or_nonempty (Seg r a k d) with h | ⟨⟨t⟩⟩
  · exact ⟨fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨N, M, P, rfl, hP, hTL⟩ := exists_embedding t
  have hlt : ∀ i : Fin (k - 1), N + i < N + k - 1 := fun i => by omega
  have hL : ∀ i X, P * (segTL r a k d i * X) = fineTL r (N + k) d (N + i) * (P * X) :=
    fun i X => by rw [← Matrix.mul_assoc, ← hTL, Matrix.mul_assoc]
  refine ⟨fun i => hP _ _ ?_, fun i j hij => hP _ _ ?_, fun i j hij => hP _ _ ?_⟩
  · rw [hL, ← hTL, ← Matrix.mul_assoc, fineTL_of_lt (hlt i), tl_map_mul_self, Matrix.mul_smul,
      ← hTL, fineTL_of_lt (hlt i), Matrix.smul_mul]
  · rw [Matrix.mul_assoc, hL, hL, ← hTL, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      fineTL_of_lt (hlt i), fineTL_of_lt (hlt j)]
    refine congrArg (· * P) ?_
    rcases hij with hij | hij
    · exact tl_map_mul_mul_self (i := ⟨N + i, hlt i⟩) (j := ⟨N + j, hlt j⟩) (by simp; omega)
    · exact tl_map_mul_mul_self' (i := ⟨N + j, hlt j⟩) (j := ⟨N + i, hlt i⟩) (by simp; omega)
  · rw [hL, hL, ← hTL, ← hTL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fineTL_of_lt (hlt i),
      fineTL_of_lt (hlt j), tl_map_comm_of_add_two_le (by simp; omega)]

/-- The number `A⁻¹`, the coefficient of the identity in the braid matrices, as a unit. -/
noncomputable def coefficient (r : ℕ) : ℂˣ :=
  (Units.mk0 (kauffmanA r) (kauffmanA_ne_zero r))⁻¹

/-- The loop value of this unit is `2 cos(π / r)`. -/
theorem loopValue_eq (r : ℕ) :
    -(coefficient r : ℂ) ^ 2 - (((coefficient r)⁻¹ : ℂˣ) : ℂ) ^ 2 =
      ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) := by
  have h := kauffmanA_sq_add_inv_sq r
  rw [coefficient, inv_inv, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_mk0]
  linear_combination -h

/-- **The braid matrices.**  The Temperley–Lieb algebra acts on the walks of `k` steps between two
vertices through the Temperley–Lieb matrices, and the braid matrices are the matrices by which the
braid generators act through the representation by this algebra. -/
theorem exists_algHom (r a k d : ℕ) :
    ∃ φ : TemperleyLieb ℂ (-(coefficient r : ℂ) ^ 2 - (((coefficient r)⁻¹ : ℂˣ) : ℂ) ^ 2) k →ₐ[ℂ]
        Matrix (Seg r a k d) (Seg r a k d) ℂ,
      (∀ i, φ (TemperleyLieb.e _ _ _ i) = segTL r a k d i) ∧
        ∀ i, φ (TemperleyLieb.braidRep k (coefficient r) (BraidGroup.sigma i)) =
          segGen r a k d i := by
  obtain ⟨h₁, h₂, h₃⟩ := segTL_relations r a k d
  have hrel : ∀ ⦃x y⦄, TemperleyLieb.Rel ℂ
      (-(coefficient r : ℂ) ^ 2 - (((coefficient r)⁻¹ : ℂˣ) : ℂ) ^ 2) k x y →
      FreeAlgebra.lift ℂ (fun i : Fin (k - 1) => segTL r a k d i) x =
        FreeAlgebra.lift ℂ (fun i : Fin (k - 1) => segTL r a k d i) y := by
    rintro _ _ (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, h₁, loopValue_eq]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, h₂ i j hij]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, h₃ i j hij]
  have he : ∀ i, RingQuot.liftAlgHom ℂ ⟨_, hrel⟩ (TemperleyLieb.e ℂ _ k i) = segTL r a k d i :=
    fun i => by
      rw [TemperleyLieb.e, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  refine ⟨RingQuot.liftAlgHom ℂ ⟨_, hrel⟩, he, fun i => ?_⟩
  have hσ : TemperleyLieb.braidRep k (coefficient r) (BraidGroup.sigma i) =
      TemperleyLieb.braidGenerator k (coefficient r) i := PresentedGroup.toGroup.of _
  rw [hσ, TemperleyLieb.braidGenerator, map_add, map_smul, map_smul, map_one, he, segGen, add_comm]
  simp [coefficient]

end Published3.Links.CableWalks
