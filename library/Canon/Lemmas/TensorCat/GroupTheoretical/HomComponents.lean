/-
Morphisms out of m ⊙ X in a right module category over Vec_G^ω, by the components of X.
-/
import Canon.CategoryTheory.Monoidal.Action.Linear
import Canon.Lemmas.TensorCat.GroupTheoretical.RightInternalHom
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Universal evaluations over `Vec_G^ω`

Let `Vec_G^ω` act bilinearly on the right on a `k`-linear category `D` and let `m` be an
object of `D`. A morphism out of `m ⊙ᵣ X` is given by its components on the lines of `X`, so
an evaluation is universal as soon as it is on the objects `δ_g`
(`TensorCat.VecG.isUniversalEvaluation_of_single`). For finite `G` and finite-dimensional
morphism spaces, bases of the spaces `Hom(m ⊙ᵣ δ_g, n)` give universal evaluations out of `m`
(`TensorCat.VecG.nonempty_evaluations`).
-/

universe u w w'

open CategoryTheory MonoidalCategory MonoidalRightAction

namespace TensorCat

namespace VecG

open RightAction

variable {k : Type u} [Field k] {G : Type} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}
  {D : Type w} [Category.{w'} D] [Preadditive D] [Linear k D]
  [MonoidalRightAction (VecG k ω) D] [IsLinearRightAction k (VecG k ω) D]

/-- Whiskering an object of `D` by morphisms of `Vec_G^ω`, as a linear map. -/
def whiskerLinear (m : D) (X Y : VecG k ω) : (X ⟶ Y) →ₗ[k] (m ⊙ᵣ X ⟶ m ⊙ᵣ Y) where
  toFun f := m ⊴ᵣ f
  map_add' f g := IsLinearRightAction.actionHomRight_add k m f g
  map_smul' c f := IsLinearRightAction.actionHomRight_smul c m f

/-- Composing with an evaluation, as a linear map. -/
def evalLinear {m n : D} {h : VecG k ω} (ev : m ⊙ᵣ h ⟶ n) (X : VecG k ω) :
    (X ⟶ h) →ₗ[k] (m ⊙ᵣ X ⟶ n) :=
  (Linear.rightComp k (m ⊙ᵣ X) ev).comp (whiskerLinear m X h)

/-- The value of `evalLinear`. -/
theorem evalLinear_apply {m n : D} {h : VecG k ω} (ev : m ⊙ᵣ h ⟶ n) {X : VecG k ω}
    (f : X ⟶ h) : evalLinear (k := k) ev X f = m ⊴ᵣ f ≫ ev := rfl

/-- A morphism out of `m ⊙ᵣ X` is the sum of its components on the lines of `X`. -/
theorem sum_components {m n : D} {X : VecG k ω} (x : m ⊙ᵣ X ⟶ n) :
    ∑ i, m ⊴ᵣ proj X i ≫ m ⊴ᵣ incl X i ≫ x = x := by
  have h := map_sum (evalLinear (k := k) x X) (fun i => proj X i ≫ incl X i) Finset.univ
  rw [proj_incl_total, evalLinear_apply, actionHomRight_id, Category.id_comp] at h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h.symm
  rw [evalLinear_apply, actionHomRight_comp, Category.assoc]

/-- Two morphisms out of `m ⊙ᵣ X` agree when their components do. -/
theorem hom_ext_components {m n : D} {X : VecG k ω} {x y : m ⊙ᵣ X ⟶ n}
    (h : ∀ i, m ⊴ᵣ incl X i ≫ x = m ⊴ᵣ incl X i ≫ y) : x = y := by
  rw [← sum_components x, ← sum_components y]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-- An evaluation is universal when it is universal on the objects `δ_g`. -/
theorem isUniversalEvaluation_of_single {m n : D} {h : VecG k ω} (ev : m ⊙ᵣ h ⟶ n)
    (H : ∀ g : G, Function.Bijective fun f : single k ω g ⟶ h => m ⊴ᵣ f ≫ ev) :
    IsUniversalEvaluation ev := by
  refine fun X => ⟨fun f f' he => ?_, fun x => ?_⟩
  · have hi : ∀ i, incl X i ≫ f = incl X i ≫ f' := fun i => (H _).injective (by
      simp only [actionHomRight_comp, Category.assoc]
      exact congrArg (m ⊴ᵣ incl X i ≫ ·) he)
    rw [← Category.id_comp f, ← Category.id_comp f', ← proj_incl_total X, Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, Category.assoc, hi i]
  · choose f hf using fun i => (H (X.deg i)).surjective (m ⊴ᵣ incl X i ≫ x)
    refine ⟨∑ i, proj X i ≫ f i, ?_⟩
    change evalLinear (k := k) ev X (∑ i, proj X i ≫ f i) = x
    rw [map_sum]
    conv_rhs => rw [← sum_components x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalLinear_apply, actionHomRight_comp, Category.assoc]
    exact congrArg (m ⊴ᵣ proj X i ≫ ·) (hf i)

/-- The evaluation with given components on the lines of `h`. -/
def sumEval {m n : D} {h : VecG k ω} (e : ∀ j, m ⊙ᵣ single k ω (h.deg j) ⟶ n) : m ⊙ᵣ h ⟶ n :=
  ∑ j, m ⊴ᵣ proj h j ≫ e j

/-- The components of `sumEval e` are the given ones. -/
@[reassoc]
theorem incl_sumEval {m n : D} {h : VecG k ω} (e : ∀ j, m ⊙ᵣ single k ω (h.deg j) ⟶ n)
    (i : h.ι) : m ⊴ᵣ incl h i ≫ sumEval e = e i := by
  rw [sumEval, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← Category.assoc, ← actionHomRight_comp, incl_proj, actionHomRight_id, Category.id_comp]
  · intro j _ hj
    rw [← Category.assoc, ← actionHomRight_comp, incl_proj_of_ne h (Ne.symm hj)]
    have h0 : m ⊴ᵣ (0 : single k ω (h.deg i) ⟶ single k ω (h.deg j)) = 0 :=
      map_zero (whiskerLinear (k := k) m (single k ω (h.deg i)) (single k ω (h.deg j)))
    rw [h0, Limits.zero_comp]
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- Internal Homs out of `m` exist for a finite group and finite-dimensional morphism
spaces. -/
theorem nonempty_evaluations [Finite G] [∀ x y : D, Module.Finite k (x ⟶ y)] (m : D) :
    Nonempty (Evaluations (VecG k ω) m) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let d : D → G → ℕ := fun n g => Module.finrank k (m ⊙ᵣ single k ω g ⟶ n)
  let b : ∀ (n : D) (g : G), Module.Basis (Fin (d n g)) k (m ⊙ᵣ single k ω g ⟶ n) :=
    fun n g => Module.finBasis k _
  let h : D → VecG k ω := fun n => Obj.of k ω (Σ g : G, Fin (d n g)) Sigma.fst
  let e : ∀ n, ∀ p : (h n).ι, m ⊙ᵣ single k ω ((h n).deg p) ⟶ n := fun n p => b n p.1 p.2
  refine ⟨⟨h, fun n => sumEval (e n), fun n => isUniversalEvaluation_of_single _ fun g => ?_⟩⟩
  have hval : ∀ c : Fin (d n g) → k,
      evalLinear (k := k) (sumEval (e n)) (single k ω g)
        (∑ j, c j • incl (h n) (⟨g, j⟩ : Σ g : G, Fin (d n g))) = ∑ j, c j • b n g j := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, evalLinear_apply]
    exact congrArg (c j • ·) (incl_sumEval (e n) (⟨g, j⟩ : Σ g : G, Fin (d n g)))
  refine ⟨fun f f' hf => ?_, fun x => ?_⟩
  · have hf' : evalLinear (k := k) (sumEval (e n)) (single k ω g) (f - f') = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 hf
    have hs : f - f' = ∑ j, mat (f - f') PUnit.unit (⟨g, j⟩ : Σ g : G, Fin (d n g)) •
        incl (h n) (⟨g, j⟩ : Σ g : G, Fin (d n g)) := by
      apply hom_ext
      rintro u ⟨g', j'⟩
      rw [mat_sum_apply]
      simp only [mat_smul_apply, mat_incl]
      by_cases hg : g' = g
      · subst hg
        rw [Finset.sum_eq_single j']
        · rw [if_pos rfl, mul_one]
        · intro j _ hj
          rw [if_neg fun (he : (⟨g', j⟩ : Σ g : G, Fin (d n g)) = ⟨g', j'⟩) =>
            hj (eq_of_heq (Sigma.mk.inj_iff.1 he).2), mul_zero]
        · exact fun hj => absurd (Finset.mem_univ j') hj
      · rw [mat_eq_zero (X := single k ω g) (Y := h n) (f - f') (Ne.symm hg)]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        rw [if_neg fun h => hg (congrArg Sigma.fst h).symm, mul_zero]
    rw [hs, hval] at hf'
    have hc := Fintype.linearIndependent_iff.1 (b n g).linearIndependent _ hf'
    rw [← sub_eq_zero, hs]
    exact Finset.sum_eq_zero fun j _ => by rw [hc j, zero_smul]
  · refine ⟨∑ j, (b n g).repr x j • incl (h n) (⟨g, j⟩ : Σ g : G, Fin (d n g)), ?_⟩
    exact (hval _).trans ((b n g).sum_repr x)

end VecG

end TensorCat
