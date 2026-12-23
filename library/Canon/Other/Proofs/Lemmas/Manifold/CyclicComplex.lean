import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Five 4-simplices in a cycle

The back triangle of each 4-simplex is the front triangle of the next one, so that the cup form is
`∑ i, x i * x (i + 1)` in the values on these five triangles, a form of signature one.
-/

noncomputable section

namespace Canon.Test.Signature

open Module QuadraticForm

/-- The position `j` in the `i`-th simplex, counted round a cycle of ten vertices. -/
def cyclicVertex (i j : Fin 5) : Fin 10 := ⟨(2 * (i : ℕ) + (j : ℕ)) % 10, Nat.mod_lt _ (by simp)⟩

/-- Two vertices in a common simplex, the second after the first. -/
def CyclicRel (v w : Fin 10) : Prop :=
  (∃ i, (∃ a, cyclicVertex i a = v) ∧ ∃ b, cyclicVertex i b = w) ∧
    1 ≤ (w - v).val ∧ (w - v).val ≤ 4

theorem cyclicVertex_sub (i : Fin 5) : ∀ a b : Fin 5, a < b ↔
    1 ≤ (cyclicVertex i b - cyclicVertex i a).val ∧
      (cyclicVertex i b - cyclicVertex i a).val ≤ 4 := by
  revert i
  decide

theorem cyclicRel_iff (i a b : Fin 5) :
    CyclicRel (cyclicVertex i a) (cyclicVertex i b) ↔ a < b :=
  ⟨fun h => (cyclicVertex_sub i a b).2 h.2,
    fun h => ⟨⟨i, ⟨a, rfl⟩, b, rfl⟩, (cyclicVertex_sub i a b).1 h⟩⟩

/-- The complex of the five 4-simplices. -/
def cyclicComplex : OrderedSimplicialComplex (Fin 10) where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ Finset.univ.image (cyclicVertex i)}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.elim fun i hi => ⟨i, hts.trans hi⟩⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    revert v
    decide
  rel := CyclicRel
  mem_of_rel := by
    rintro v w ⟨⟨i, ⟨a, rfl⟩, b, rfl⟩, -⟩
    exact ⟨Finset.insert_nonempty _ _, i, by simp [Finset.insert_subset_iff]⟩
  rel_irrefl v h := by simpa using h.2
  rel_trans := by
    rintro s ⟨-, i, hi⟩ u hu v hv w hw huv hvw
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (hi hu)
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (hi hv)
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (hi hw)
    rw [cyclicRel_iff] at huv hvw ⊢
    exact huv.trans hvw
  rel_or_rel := by
    rintro s ⟨-, i, hi⟩ v hv w hw hne
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (hi hv)
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (hi hw)
    rw [cyclicRel_iff, cyclicRel_iff]
    exact lt_or_gt_of_ne fun e => hne (by rw [e])

/-- The `i`-th simplex. -/
def cyclicSimplex (i : Fin 5) : cyclicComplex.Simplex 4 :=
  ⟨cyclicVertex i, fun a b h => (cyclicRel_iff i a b).2 h,
    Finset.univ_nonempty.image _, i, subset_rfl⟩

theorem cyclicSimplex_bijective : Function.Bijective cyclicSimplex := by
  refine ⟨fun i j h => ?_, fun t => ?_⟩
  · have h0 := congrFun (congrArg Subtype.val h) 0
    revert h0
    change cyclicVertex i 0 = cyclicVertex j 0 → i = j
    clear h
    revert i j
    decide
  · obtain ⟨-, i, hi⟩ := t.2.2
    have hmem : ∀ j, ∃ a, cyclicVertex i a = t.1 j := fun j => by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hi (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      exact ⟨a, ha⟩
    choose g hg using hmem
    have hmono : StrictMono g := fun a b hab => by
      have := t.2.1 a b hab
      rw [← hg a, ← hg b] at this
      exact (cyclicRel_iff i _ _).1 this
    refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
    have : g = id := hmono.range_inj strictMono_id |>.1 (by
      rw [Set.range_id, (Finite.injective_iff_surjective.1 hmono.injective).range_eq])
    rw [← hg j, this]
    rfl

/-- The front triangle of the `i`-th simplex. -/
def frontTriangle (i : Fin 5) : cyclicComplex.Simplex 2 :=
  (cyclicSimplex i).triangle 0 1 2 (by decide)

theorem backTriangle_eq (i : Fin 5) :
    (cyclicSimplex i).triangle 2 3 4 (by decide) = frontTriangle (i + 1) :=
  Subtype.ext (funext fun x => by fin_cases i <;> fin_cases x <;> rfl)

/-- Pulling back along a linear surjection keeps the positive part. -/
theorem sigPos_comp_surjective {M N : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N] (Q : QuadraticForm ℝ N)
    (f : M →ₗ[ℝ] N) (hf : Function.Surjective f) : sigPos (Q.comp f) = sigPos Q := by
  apply le_antisymm
  · obtain ⟨W, hW, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
    have hinj : ∀ w ∈ W, f w = 0 → w = 0 := fun w hw h => by
      by_contra hne
      have := hpos ⟨w, hw⟩ (by simpa using hne)
      simp [h] at this
    have heq : finrank ℝ (W.map f) = finrank ℝ W := by
      rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
      intro a b hab
      exact Subtype.ext
        (sub_eq_zero.1 (hinj _ (W.sub_mem a.2 b.2) (by simpa [sub_eq_zero] using hab)))
    rw [← hW, ← heq]
    refine le_sigPos_of_posDef Q fun x hx => ?_
    obtain ⟨w, hw, hwx⟩ := Submodule.mem_map.1 x.2
    have := hpos ⟨w, hw⟩ (fun h => hx (Subtype.ext (by
      rw [← hwx, show w = 0 from congrArg Subtype.val h, map_zero]; rfl)))
    simpa [hwx] using this
  · obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
    have hfg : ∀ x, f (g x) = x := fun x => LinearMap.congr_fun hg x
    obtain ⟨W, hW, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    rw [← hW, (Submodule.equivMapOfInjective g
      (Function.LeftInverse.injective hfg) W).finrank_eq]
    refine le_sigPos_of_posDef _ fun x hx => ?_
    obtain ⟨w, hw, hwx⟩ := Submodule.mem_map.1 x.2
    have := hpos ⟨w, hw⟩ (fun h => hx (Subtype.ext (by
      rw [← hwx, show w = 0 from congrArg Subtype.val h, map_zero]; rfl)))
    simpa [← hwx, hfg] using this

/-- The form `∑ i, x i * x (i + 1)` on five variables. -/
def cyclicForm : QuadraticForm ℝ (Fin 5 → ℝ) :=
  ∑ i : Fin 5, QuadraticMap.proj i (i + 1)

theorem sigPos_cyclicForm : sigPos cyclicForm = 3 ∧ sigNeg cyclicForm = 2 := by
  have hQ : ∀ x : Fin 5 → ℝ, cyclicForm x =
      x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0 := fun x => by
    simp [cyclicForm, Fin.sum_univ_five]
  let P : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun y => ![y 0, y 1, y 2, y 0 - 2 * y 1 + 2 * y 2, 2 * y 0 - 3 * y 1 + 2 * y 2]
      map_add' := fun a b => funext fun i => by fin_cases i <;> simp <;> ring
      map_smul' := fun c a => funext fun i => by fin_cases i <;> simp <;> ring }
  let N : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun y => ![y 0, y 1 - y 0, y 0 - y 1, y 1 - y 0, -y 1]
      map_add' := fun a b => funext fun i => by fin_cases i <;> simp <;> ring
      map_smul' := fun c a => funext fun i => by fin_cases i <;> simp <;> ring }
  have hP : Function.Injective P := fun a b h => funext fun i => by
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
  have hN : Function.Injective N := fun a b h => funext fun i => by
    fin_cases i
    · exact congrFun h 0
    · exact neg_injective (congrFun h 4)
  have h3 : 3 ≤ sigPos cyclicForm := by
    have := le_sigPos_of_posDef cyclicForm (V := P.range) fun x hx => ?_
    · simpa [LinearMap.finrank_range_of_inj hP] using this
    obtain ⟨y, hy⟩ := x.2
    have hne : y ≠ 0 := fun h => hx (Subtype.ext (by simp [← hy, h]))
    have h2 : 0 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      by_contra hc
      apply hne
      funext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    simp only [QuadraticMap.restrict_apply, ← hy, hQ]
    change 0 < y 0 * y 1 + y 1 * y 2 + y 2 * (y 0 - 2 * y 1 + 2 * y 2) +
      (y 0 - 2 * y 1 + 2 * y 2) * (2 * y 0 - 3 * y 1 + 2 * y 2) +
      (2 * y 0 - 3 * y 1 + 2 * y 2) * y 0
    nlinarith [sq_nonneg (8 * y 0 - 9 * y 1 + 9 * y 2), sq_nonneg (15 * y 1 - 7 * y 2),
      sq_nonneg (y 1 - y 2), sq_nonneg (y 1 + y 2)]
  have h2 : 2 ≤ sigNeg cyclicForm := by
    have := le_sigNeg_of_negDef cyclicForm (V := N.range) fun x hx => ?_
    · simpa [LinearMap.finrank_range_of_inj hN] using this
    obtain ⟨y, hy⟩ := x.2
    have hne : y ≠ 0 := fun h => hx (Subtype.ext (by simp [← hy, h]))
    have h2 : 0 < y 0 ^ 2 + y 1 ^ 2 := by
      by_contra hc
      apply hne
      funext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    simp only [QuadraticMap.restrict_apply, _root_.neg_apply, ← hy, hQ]
    change 0 < -(y 0 * (y 1 - y 0) + (y 1 - y 0) * (y 0 - y 1) + (y 0 - y 1) * (y 1 - y 0) +
      (y 1 - y 0) * -y 1 + -y 1 * y 0)
    nlinarith [sq_nonneg (y 0 - y 1)]
  have := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := cyclicForm)
  simp at this
  omega

end Canon.Test.Signature

end
