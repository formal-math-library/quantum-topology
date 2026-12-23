import Canon.TensorCat.DualCoend
import Canon.Lemmas.TensorCat.VecG.Rigid

/-!
# The coend of `X ⊗ X∨` in graded vector spaces

For a finite group `G` and a 3-cocycle `ω`, the coend `∫^X X ⊗ X∨` of the category
`VecG k ω` of finite-dimensional `G`-graded vector spaces, in the matrix model, lies in the
category itself: it has one basis vector `e_g` of degree `1` for every `g ∈ G`, and
`i_L : L ⊗ L∨ ⟶ F` sends the basis vector `a ⊗ a*` to `e_{deg a}` and the basis vectors
`a ⊗ b*` with `a ≠ b` to zero.

* `TensorCat.VecG.mat_leftAdjointMate`: the transpose of a morphism has the transposed matrix.
* `TensorCat.VecG.mat_eq_of_basisIncl_whiskerRight_comp`: the entries of a morphism out of
  `L ⊗ L∨` that is compatible with the inclusion of a basis vector.
* `TensorCat.VecG.coendObj`, `TensorCat.VecG.coendι`: the object and the morphisms `i_L`.
* `TensorCat.VecG.isDualCoend_coendObj`: they are the coend.
-/

universe u

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The transpose of a morphism, for the left duals, has the transposed matrix. -/
theorem mat_leftAdjointMate {X Y : VecG k ω} (f : X ⟶ Y) (b : Y.ι) (a : X.ι) :
    mat (X := dual Y) (Y := dual X) (ᘁf) b a = mat f a b := by
  set t : dual Y ⟶ dual X := ᘁf with ht
  by_cases hd : X.deg a = Y.deg b
  · have h : X ◁ t ≫ evL X = f ▷ dual Y ≫ evL Y := leftAdjointMate_comp_evaluation f
    have h' : mat (X ◁ t ≫ evL X) (a, b) PUnit.unit =
        mat (f ▷ dual Y ≫ evL Y) (a, b) PUnit.unit := by rw [h]
    rw [mat_comp_apply, mat_comp_apply] at h'
    have hL : ∑ q : X.ι × X.ι, mat (X ◁ t) (a, b) q * mat (evL X) q PUnit.unit =
        mat t b a * (evLScalar ω (X.deg a) : k) := by
      rw [Finset.sum_eq_single (a, a)]
      · rw [mat_whiskerLeft, mat_evL, if_pos rfl, if_pos rfl]
      · rintro ⟨q1, q2⟩ _ hq
        rw [mat_whiskerLeft, mat_evL]
        by_cases h1 : a = q1
        · by_cases h2 : q1 = q2
          · exact absurd (by rw [← h2, ← h1]) hq
          · simp [h2]
        · simp [h1]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hR : ∑ q : Y.ι × Y.ι, mat (f ▷ dual Y) (a, b) q * mat (evL Y) q PUnit.unit =
        mat f a b * (evLScalar ω (Y.deg b) : k) := by
      rw [Finset.sum_eq_single (b, b)]
      · rw [mat_whiskerRight, mat_evL, if_pos rfl, if_pos rfl]
      · rintro ⟨q1, q2⟩ _ hq
        rw [mat_whiskerRight, mat_evL]
        by_cases h1 : b = q2
        · by_cases h2 : q1 = q2
          · exact absurd (by rw [h2, ← h1]) hq
          · simp [h2]
        · simp [h1]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h'' := hL.symm.trans (h'.trans hR)
    rw [hd] at h''
    exact (Units.isUnit (evLScalar ω (Y.deg b))).mul_left_injective h''
  · rw [mat_eq_zero f hd]
    refine mat_eq_zero t fun h => hd ?_
    exact (inv_injective h).symm

/-- The inclusion of the basis vector `a` of `L`, as a morphism from the one-dimensional object
of its degree. -/
def basisIncl (L : VecG k ω) (a : L.ι) : single k ω (L.deg a) ⟶ L :=
  ofMat (Matrix.of fun (_ : PUnit) (a' : L.ι) => if a' = a then 1 else 0) (by
    intro u a' h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h rfl)

theorem mat_basisIncl (L : VecG k ω) (a : L.ι) (u : PUnit) (a' : L.ι) :
    mat (basisIncl L a) u a' = if a' = a then 1 else 0 := rfl

/-- If `g_L ∘ (j ⊗ L∨) = g_S ∘ (S ⊗ j^t)` for the inclusion `j : S ⟶ L` of the basis vector
`a` of `L`, where `S` is the one-dimensional object of its degree, then the entries of `g_L`
at `a ⊗ b*` are those of `g_S` when `b = a` and zero otherwise. -/
theorem mat_eq_of_basisIncl_whiskerRight_comp {Z : VecG k ω} (L : VecG k ω) (a : L.ι)
    (gL : L ⊗ dual L ⟶ Z)
    (gS : single k ω (L.deg a) ⊗ dual (single k ω (L.deg a)) ⟶ Z)
    (h : basisIncl L a ▷ dual L ≫ gL =
      single k ω (L.deg a) ◁ (ᘁ(basisIncl L a) : dual L ⟶ dual (single k ω (L.deg a))) ≫ gS)
    (b : L.ι) (z : Z.ι) :
    mat gL (a, b) z = if b = a then mat gS (PUnit.unit, PUnit.unit) z else 0 := by
  set t : dual L ⟶ dual (single k ω (L.deg a)) := ᘁ(basisIncl L a) with ht
  have h' : mat (basisIncl L a ▷ dual L ≫ gL) ((PUnit.unit, b) : PUnit × L.ι) z =
      mat (single k ω (L.deg a) ◁ t ≫ gS) ((PUnit.unit, b) : PUnit × L.ι) z := by
    rw [h]
  rw [mat_comp_apply, mat_comp_apply] at h'
  have hL : ∑ q : L.ι × L.ι, mat (basisIncl L a ▷ dual L) ((PUnit.unit, b) : PUnit × L.ι) q *
      mat gL q z = mat gL (a, b) z := by
    rw [Finset.sum_eq_single (a, b)]
    · rw [mat_whiskerRight, mat_basisIncl, if_pos rfl, if_pos rfl, one_mul]
    · rintro ⟨q1, q2⟩ _ hq
      rw [mat_whiskerRight, mat_basisIncl]
      by_cases h1 : b = q2
      · by_cases h2 : q1 = a
        · exact absurd (by rw [h2, h1]) hq
        · simp [h2]
      · simp [h1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : ∑ q : PUnit × PUnit,
      mat (single k ω (L.deg a) ◁ t) ((PUnit.unit, b) : PUnit × L.ι) q * mat gS q z =
        (if b = a then 1 else 0) * mat gS (PUnit.unit, PUnit.unit) z := by
    rw [Finset.sum_eq_single (PUnit.unit, PUnit.unit)]
    · rw [mat_whiskerLeft, if_pos rfl, ht, mat_leftAdjointMate, mat_basisIncl]
    · rintro ⟨⟨⟩, ⟨⟩⟩ _ hq
      exact absurd rfl hq
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine hL.symm.trans ((h'.trans hR).trans ?_)
  split_ifs
  · rw [one_mul]
  · rw [zero_mul]

/-- A family `g_L : L ⊗ L∨ ⟶ Z` that does not see whether a morphism acts on the first factor
or, transposed, on the second is determined by its values on the one-dimensional objects. -/
theorem mat_eq_of_isDinaturalDual {Z : VecG k ω}
    {g : ∀ L : VecG k ω, (𝟭 (VecG k ω)).obj (L ⊗ (ᘁL : VecG k ω)) ⟶ Z}
    (hg : IsDinaturalDual (𝟭 (VecG k ω)) g) (L : VecG k ω) (a b : L.ι) (z : Z.ι) :
    mat (X := L ⊗ dual L) (g L) (a, b) z =
      if b = a then mat (X := single k ω (L.deg a) ⊗ dual (single k ω (L.deg a)))
        (g (single k ω (L.deg a))) (PUnit.unit, PUnit.unit) z else 0 :=
  mat_eq_of_basisIncl_whiskerRight_comp L a (g L) (g (single k ω (L.deg a)))
    (hg (basisIncl L a)) b z

variable [Fintype G] [DecidableEq G]

variable (k ω) in
/-- The coend of `X ⊗ X∨` in graded vector spaces: one basis vector of degree `1` for every
element of `G`. -/
abbrev coendObj : VecG k ω := Obj.of k ω G fun _ => 1

/-- The morphism `i_L : L ⊗ L∨ ⟶ F`: the basis vector `a ⊗ a*` goes to the basis vector of
the degree of `a`, and `a ⊗ b*` with `a ≠ b` goes to zero. -/
def coendι (L : VecG k ω) : L ⊗ (ᘁL : VecG k ω) ⟶ coendObj k ω :=
  ofMat (Matrix.of fun (p : L.ι × L.ι) (g : G) => if p.1 = p.2 ∧ L.deg p.1 = g then 1 else 0)
    (by
      intro p g h
      simp only [Matrix.of_apply]
      rw [if_neg]
      rintro ⟨hp, -⟩
      apply h
      change L.deg p.1 * (L.deg p.2)⁻¹ = 1
      rw [hp, mul_inv_cancel])

theorem mat_coendι (L : VecG k ω) (p : L.ι × L.ι) (g : G) :
    mat (coendι L) p g = if p.1 = p.2 ∧ L.deg p.1 = g then 1 else 0 := rfl

/-- The coend of `X ⊗ X∨` in the graded vector spaces of a finite group lies in the category:
it has one basis vector of degree `1` for every element of the group, and `i_L` sends `a ⊗ a*`
to the basis vector of the degree of `a`. -/
theorem isDualCoend_coendObj : IsDualCoend (𝟭 (VecG k ω)) (coendObj k ω) coendι := by
  have hι : IsDinaturalDual (𝟭 (VecG k ω)) (coendι (k := k) (ω := ω)) := by
    intro A B f
    set t : dual B ⟶ dual A := ᘁf with ht
    change f ▷ dual B ≫ coendι B = A ◁ t ≫ coendι A
    apply hom_ext
    rintro ⟨a, b⟩ g
    rw [mat_comp_apply, mat_comp_apply]
    have hL : ∑ q : B.ι × B.ι, mat (f ▷ dual B) ((a, b) : A.ι × B.ι) q * mat (coendι B) q g =
        mat f a b * if B.deg b = g then 1 else 0 := by
      rw [Finset.sum_eq_single (b, b)]
      · rw [mat_whiskerRight, mat_coendι, if_pos rfl]
        simp
      · rintro ⟨q1, q2⟩ _ hq
        rw [mat_whiskerRight, mat_coendι]
        by_cases h1 : b = q2
        · by_cases h2 : q1 = q2
          · exact absurd (by rw [h2, ← h1]) hq
          · simp [h2]
        · simp [h1]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hR : ∑ q : A.ι × A.ι, mat (A ◁ t) ((a, b) : A.ι × B.ι) q * mat (coendι A) q g =
        mat f a b * if A.deg a = g then 1 else 0 := by
      rw [Finset.sum_eq_single (a, a)]
      · rw [mat_whiskerLeft, mat_coendι, if_pos rfl, ht, mat_leftAdjointMate]
        simp
      · rintro ⟨q1, q2⟩ _ hq
        rw [mat_whiskerLeft, mat_coendι]
        by_cases h1 : a = q1
        · by_cases h2 : q1 = q2
          · exact absurd (by rw [← h2, ← h1]) hq
          · simp [h2]
        · simp [h1]
      · intro h
        exact absurd (Finset.mem_univ _) h
    refine hL.trans (Eq.trans ?_ hR.symm)
    by_cases hd : A.deg a = B.deg b
    · rw [hd]
    · rw [mat_eq_zero f hd, zero_mul, zero_mul]
  refine ⟨hι, fun Z g hg => ?_⟩
  have hcomp : ∀ (h : coendObj k ω ⟶ Z) (L : VecG k ω) (a b : L.ι) (z : Z.ι),
      mat (coendι L ≫ h) ((a, b) : L.ι × L.ι) z =
        if b = a then mat h (L.deg a) z else 0 := by
    intro h L a b z
    rw [mat_comp_apply]
    change ∑ g' : G, _ = _
    rw [Finset.sum_eq_single (L.deg a)]
    · rw [mat_coendι]
      by_cases hab : b = a
      · subst hab
        simp
      · rw [if_neg hab, if_neg fun h' => hab h'.1.symm, zero_mul]
    · intro g' _ hg'
      rw [mat_coendι, if_neg fun h' => hg' h'.2.symm, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  let h₀ : coendObj k ω ⟶ Z :=
    ofMat (Matrix.of fun (g' : G) (z : Z.ι) =>
      mat (X := single k ω g' ⊗ dual (single k ω g')) (g (single k ω g'))
        (PUnit.unit, PUnit.unit) z) (by
      intro g' z hz
      simp only [Matrix.of_apply]
      refine mat_eq_zero (X := single k ω g' ⊗ dual (single k ω g')) (g (single k ω g')) ?_
      intro h'
      apply hz
      rw [← h']
      change (1 : G) = g' * g'⁻¹
      rw [mul_inv_cancel])
  refine ⟨h₀, fun L => ?_, fun h' hh' => ?_⟩
  · apply hom_ext
    rintro ⟨a, b⟩ z
    rw [hcomp, mat_eq_of_isDinaturalDual hg]
    rfl
  · apply hom_ext
    intro g' z
    have h1 := congrArg (fun φ : single k ω g' ⊗ dual (single k ω g') ⟶ Z =>
      mat φ (PUnit.unit, PUnit.unit) z) (hh' (single k ω g'))
    have h2 := hcomp h' (single k ω g') PUnit.unit PUnit.unit z
    rw [if_pos rfl] at h2
    exact h2.symm.trans h1

end VecG

end TensorCat
