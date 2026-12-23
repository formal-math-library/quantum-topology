import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence
import Mathlib.Algebra.GradedMonoid
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The ring of 2-arrows between finitely many paths

For finitely many paths the 2-arrows of all degrees between any two of them form one algebra, that
of matrices of combinations of diagrams modulo the relations.

## Main definitions

* `Canon.TwoPresentation.PathRing`: the algebra.
* `Canon.TwoPresentation.PathRing.homogeneous`: its elements of one degree.
* `Canon.TwoPresentation.PathRing.corner`: an entry on the diagonal, as a map to an endomorphism
  ring.
-/

noncomputable section

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  (S : TwoPresentation.{w} k L X Γ) {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TwoPresentation

open GradedTwoQuiver

/-- The matrices with a combination of diagrams from `π s` to `π t` at `(s, t)`. -/
def pathMatrices (π : ι → List L) : Subalgebra k (Matrix ι ι (S.quiver.DiagramAlgebra k)) where
  carrier := {M | ∀ s t, M s t ∈ S.quiver.diagrams k (π s) (π t)}
  mul_mem' {M N} hM hN s t := by
    rw [Matrix.mul_apply]
    exact sum_mem fun r _ => mul_mem_diagrams (hM s r) (hN r t)
  one_mem' s t := by
    rw [Matrix.one_apply]
    split_ifs with h
    · subst h; exact one_mem_diagrams _
    · exact Submodule.zero_mem _
  add_mem' hM hN s t := add_mem (hM s t) (hN s t)
  zero_mem' _ _ := Submodule.zero_mem _
  algebraMap_mem' c s t := by
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs with h
    · subst h
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (one_mem_diagrams _)
    · exact Submodule.zero_mem _

/-- The matrices all of whose entries vanish in the presented 2-category, as an ideal. -/
def pathRelations (lam : X) (π : ι → List L) : Ideal (S.pathMatrices π) where
  carrier := {M | ∀ s t, (M : Matrix ι ι (S.quiver.DiagramAlgebra k)) s t ∈
    S.relations lam (π s) (π t)}
  add_mem' hM hN s t := add_mem (hM s t) (hN s t)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' M N hN s t := by
    show ((M : Matrix ι ι (S.quiver.DiagramAlgebra k)) * N.1) s t ∈ _
    rw [Matrix.mul_apply]
    exact sum_mem fun r _ => mul_mem_relations_left (M.2 s r) (hN r t)

instance (lam : X) (π : ι → List L) : (S.pathRelations lam π).IsTwoSided :=
  ⟨fun {M} N hM s t => by
    show ((M : Matrix ι ι (S.quiver.DiagramAlgebra k)) * N.1) s t ∈ _
    rw [Matrix.mul_apply]
    exact sum_mem fun r _ => mul_mem_relations_right (hM s r) (N.2 r t)⟩

/-- The algebra of 2-arrows of all degrees between the paths `π s`. -/
def PathRing (lam : X) (π : ι → List L) := S.pathMatrices π ⧸ S.pathRelations lam π

instance (lam : X) (π : ι → List L) : Ring (S.PathRing lam π) :=
  inferInstanceAs (Ring (S.pathMatrices π ⧸ S.pathRelations lam π))

instance (lam : X) (π : ι → List L) : Algebra k (S.PathRing lam π) :=
  inferInstanceAs (Algebra k (S.pathMatrices π ⧸ S.pathRelations lam π))

namespace PathRing

variable {S} {lam : X} {π : ι → List L}

/-- The class of a matrix of combinations of diagrams. -/
def mk : S.pathMatrices π →ₐ[k] S.PathRing lam π := Ideal.Quotient.mkₐ k _

lemma mk_surjective : Function.Surjective (mk (S := S) (lam := lam) (π := π)) :=
  Ideal.Quotient.mk_surjective

lemma mk_eq_iff {M N : S.pathMatrices π} : mk (lam := lam) M = mk N ↔
    ∀ s t, S.Congr lam (π s) (π t) ((M : Matrix ι ι (S.quiver.DiagramAlgebra k)) s t)
      ((N : Matrix ι ι (S.quiver.DiagramAlgebra k)) s t) :=
  Ideal.Quotient.eq

/-- The matrix with one entry, from `π s` to `π t`. -/
def single (s t : ι) (a : S.quiver.DiagramAlgebra k) (ha : a ∈ S.quiver.diagrams k (π s) (π t)) :
    S.pathMatrices π :=
  ⟨Matrix.single s t a, fun s' t' => by
    rw [Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact ha
    · exact Submodule.zero_mem _⟩

lemma single_mul_single {s t u : ι} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k (π s) (π t)) (hb : b ∈ S.quiver.diagrams k (π t) (π u)) :
    single s t a ha * single t u b hb = single s u (a * b) (mul_mem_diagrams ha hb) :=
  Subtype.ext (Matrix.single_mul_single_same _ _ _ _ _)

lemma single_mul_single_of_ne {s t t' u : ι} (h : t ≠ t') {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k (π s) (π t)) (hb : b ∈ S.quiver.diagrams k (π t') (π u)) :
    single s t a ha * single t' u b hb = 0 :=
  Subtype.ext (Matrix.single_mul_single_of_ne _ _ _ _ h _)

lemma mk_single_eq_iff {s t : ι} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k (π s) (π t)) (hb : b ∈ S.quiver.diagrams k (π s) (π t)) :
    mk (lam := lam) (single s t a ha) = mk (single s t b hb) ↔
      S.Congr lam (π s) (π t) a b := by
  refine mk_eq_iff.trans ⟨fun h => ?_, fun h s' t' => ?_⟩
  · simpa [single] using h s t
  · by_cases hst : s = s' ∧ t = t'
    · obtain ⟨rfl, rfl⟩ := hst
      simpa [single] using h
    · simp [single, hst, Congr.refl]

/-- The idempotent of the path `π s`. -/
def unit (s : ι) : S.PathRing lam π := mk (single s s 1 (one_mem_diagrams _))

lemma sum_unit : ∑ s, (unit s : S.PathRing lam π) = 1 := by
  rw [← map_one (mk (S := S) (lam := lam) (π := π))]
  simp only [unit, ← map_sum]
  refine congrArg mk (Subtype.ext ?_)
  simp only [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one]
  ext a b
  simp only [single, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a (fun r _ hr => if_neg fun h => hr h.1) (by simp)]
  by_cases h : a = b <;> simp [h]

lemma unit_mul_mk_mul_unit (s t : ι) (M : S.pathMatrices π) :
    unit s * mk M * unit t =
      (mk (single s t ((M : Matrix ι ι (S.quiver.DiagramAlgebra k)) s t) (M.2 s t)) :
        S.PathRing lam π) := by
  rw [unit, unit, ← map_mul, ← map_mul]
  refine congrArg mk (Subtype.ext ?_)
  show Matrix.single s s (1 : S.quiver.DiagramAlgebra k) * M.1 * Matrix.single t t 1 = _
  rw [Matrix.single_mul_mul_single, one_mul, mul_one]
  rfl

/-- The classes of the matrices with homogeneous entries of degree `n`. -/
def homogeneous (n : Γ) : Submodule k (S.PathRing lam π) where
  carrier := {q | ∃ M : S.pathMatrices π, (∀ s t, (M : Matrix ι ι (S.quiver.DiagramAlgebra k)) s t ∈
    S.quiver.homogeneousDiagrams k lam (π s) (π t) n) ∧ mk M = q}
  add_mem' := by
    rintro _ _ ⟨M, hM, rfl⟩ ⟨N, hN, rfl⟩
    exact ⟨M + N, fun s t => add_mem (hM s t) (hN s t), map_add _ _ _⟩
  zero_mem' := ⟨0, fun _ _ => Submodule.zero_mem _, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨M, hM, rfl⟩
    exact ⟨c • M, fun s t => Submodule.smul_mem _ c (hM s t), map_smul _ _ _⟩

lemma mk_single_mem_homogeneous {s t : ι} {n : Γ} {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.homogeneousDiagrams k lam (π s) (π t) n) :
    mk (single s t a (homogeneousDiagrams_le _ _ _ _ ha)) ∈ homogeneous (lam := lam) n := by
  refine ⟨_, fun s' t' => ?_, rfl⟩
  simp only [single, Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; exact ha
  · exact Submodule.zero_mem _

instance : SetLike.GradedMonoid (homogeneous (S := S) (lam := lam) (π := π)) where
  one_mem := by
    refine ⟨1, fun s t => ?_, map_one _⟩
    simp only [OneMemClass.coe_one, Matrix.one_apply]
    split_ifs with h
    · subst h; exact one_mem_homogeneousDiagrams lam _
    · exact Submodule.zero_mem _
  mul_mem := by
    rintro m n _ _ ⟨M, hM, rfl⟩ ⟨N, hN, rfl⟩
    refine ⟨M * N, fun s t => ?_, map_mul _ _ _⟩
    show ((M : Matrix ι ι (S.quiver.DiagramAlgebra k)) * N.1) s t ∈ _
    rw [Matrix.mul_apply]
    exact sum_mem fun r _ => mul_mem_homogeneousDiagrams (hM s r) (hN r t) rfl

/-- A homogeneous element between two paths is given by a homogeneous combination of diagrams. -/
lemma exists_single_of_mem_homogeneous {n : Γ} {q : S.PathRing lam π}
    (hq : q ∈ homogeneous n) (s t : ι) :
    ∃ (a : S.quiver.DiagramAlgebra k)
      (ha : a ∈ S.quiver.homogeneousDiagrams k lam (π s) (π t) n),
      unit s * q * unit t = mk (single s t a (homogeneousDiagrams_le _ _ _ _ ha)) := by
  obtain ⟨M, hM, rfl⟩ := hq
  exact ⟨_, hM s t, unit_mul_mk_mul_unit s t M⟩

/-- The entry at `(s, s)`, as an endomorphism of the path `π s`. -/
def corner (s : ι) : S.PathRing lam π →+ S.EndRing lam (π s) :=
  (mk (S := S) (lam := lam) (π := π)).toRingHom.toAddMonoidHom.liftOfSurjective mk_surjective
    ⟨{ toFun := fun M => S.toEndRing lam (π s)
          ⟨(M : Matrix ι ι (S.quiver.DiagramAlgebra k)) s s, M.2 s s⟩
       map_zero' := map_zero _
       map_add' := fun M N => by
         rw [← map_add]
         exact congrArg _ (Subtype.ext rfl) },
      fun M hM => by
        rw [AddMonoidHom.mem_ker] at hM ⊢
        have h := mk_eq_iff.1
          ((show mk (lam := lam) M = 0 from hM).trans (map_zero _).symm) s s
        exact ((toEndRing_eq_iff (S := S) (b := 0)).2 (by simpa using h)).trans (map_zero _)⟩

lemma corner_mk (s : ι) (M : S.pathMatrices π) : corner s (mk (lam := lam) M) =
    S.toEndRing lam (π s) ⟨(M : Matrix ι ι (S.quiver.DiagramAlgebra k)) s s, M.2 s s⟩ := by
  unfold corner AddMonoidHom.liftOfSurjective
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

lemma corner_mk_single (s : ι) {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k (π s) (π s)) :
    corner s (mk (lam := lam) (single s s a ha)) = S.toEndRing lam (π s) ⟨a, ha⟩ := by
  rw [corner_mk]
  exact congrArg _ (Subtype.ext (by simp [single]))

lemma corner_unit (s : ι) : corner s (unit s : S.PathRing lam π) = 1 :=
  (corner_mk_single s _).trans (map_one _)

/-- The entry is multiplicative when the left factor commutes with the idempotent. -/
lemma corner_mul_left (s : ι) {p q : S.PathRing lam π} (hp : Commute (unit s) p) :
    corner s (p * q) = corner s p * corner s q := by
  obtain ⟨M, rfl⟩ := mk_surjective p
  obtain ⟨N, rfl⟩ := mk_surjective q
  rw [← map_mul, corner_mk, corner_mk, corner_mk, ← map_mul]
  refine (toEndRing_eq_iff (S := S)).2 ?_
  show S.Congr lam (π s) (π s) (((M : Matrix ι ι (S.quiver.DiagramAlgebra k)) * N.1) s s)
    ((M : Matrix ι ι (S.quiver.DiagramAlgebra k)) s s *
      (N : Matrix ι ι (S.quiver.DiagramAlgebra k)) s s)
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  show _ - _ ∈ _
  rw [add_sub_cancel_left]
  refine sum_mem fun r hr => mul_mem_relations_right ?_ (N.2 r s)
  have h := congrArg (· * unit r) hp.eq
  beta_reduce at h
  have h0 : (unit s * unit r : S.PathRing lam π) = 0 := by
    rw [unit, unit, ← map_mul, single_mul_single_of_ne (Finset.ne_of_mem_erase hr).symm, map_zero]
  rw [mul_assoc (mk M), h0, mul_zero, unit_mul_mk_mul_unit,
    ← map_zero (mk (S := S) (lam := lam) (π := π))] at h
  have := mk_eq_iff.1 h s r
  simpa [single, Congr] using this

end PathRing

end TwoPresentation

end Canon
