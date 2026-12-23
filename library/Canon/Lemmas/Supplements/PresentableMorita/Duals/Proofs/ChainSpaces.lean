import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityTwo.CompleteRows
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.CartesianSquares
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily

/-!
# The spaces of chains of a simplicial infinity-category

For a simplicial infinity-category with the Segal condition the spaces of chains of 2-morphisms form
a 2-fold simplicial space with complete Segal spaces as rows and Segal spaces as columns.

## Main results

* `Supplements.isCompleteSegalSpace_chains_row`: the rows.
* `Supplements.IsSegalFamily.isCartesianSquare_subinterval`: simplices are made of two parts.
* `Supplements.IsSegalFamily.isSegalSpace_chains_column`: the columns.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat InfinityCat

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- **The rows**: the chains of each level form a complete Segal space. -/
theorem isCompleteSegalSpace_chains_row (k : SimplexCategoryᵒᵖ) [SSet.Quasicategory (Φ.obj k)] :
    IsCompleteSegalSpace ((chains Φ).obj k) :=
  AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram (Φ.obj k)

namespace IsSegalFamily

variable (hΦ : IsSegalFamily Φ)
include hΦ

/-- The arrows move along equivalences of their last ends. -/
theorem isIsofibration_last [SSet.Quasicategory (Φ _⦋0⦌)] : IsIsofibration (Φ.δ (0 : Fin 2)) := by
  have e : segalFamilyEnds Φ ≫ snd _ _ = Φ.δ 0 := lift_snd _ _
  exact e ▸ hΦ.isIsofibration_ends.trans (isIsofibration_snd _ _)

/-- The simplices of each dimension form an infinity-category. -/
theorem quasicategory_obj (k : SimplexCategoryᵒᵖ) : SSet.Quasicategory (Φ.obj k) := by
  have h₀ : SSet.Quasicategory (Φ _⦋0⦌) := ⟨fun n i σ h₀ hn => by
    have := hΦ.isIsofibration_ends.2.1
    obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h₀ hn (σ ≫ lift (𝟙 _) (𝟙 _))
    exact ⟨τ ≫ fst _ _, by rw [← Category.assoc, ← hτ, Category.assoc, lift_fst, Category.comp_id]⟩⟩
  suffices h : ∀ n : ℕ, SSet.Quasicategory (Φ _⦋n⦌) from h k.unop.len
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h₀
    | 1 => exact hΦ.isIsofibration_ends.1
    | k + 2 =>
      have := ih (k + 1) (by omega)
      have := (hΦ.isIsofibration_last.of_isPullback (IsPullback.of_hasPullback (Φ.δ (0 : Fin 2))
        (Φ.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op))).1
      have : SSet.InnerFibration (pullback.lift _ _ (firstEdge_lastFace Φ k)) :=
        ⟨fun _ _ i hi => hΦ.rlp_lift k i (SSet.innerHornInclusions_le_monomorphisms _ hi)⟩
      exact SSet.quasicategory_of_innerFibration (pullback.lift _ _ (firstEdge_lastFace Φ k))

/-- The simplices are made of their first edge and their last face. -/
theorem isCartesianSquare_firstEdge (k : ℕ) :
    IsCartesianSquare (Φ.map (SimplexCategory.subinterval (n := k + 1) 0 1 (by omega)).op)
      (Φ.δ (0 : Fin (k + 2))) (Φ.δ (0 : Fin 2)) (Φ.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op) := by
  have := hΦ.quasicategory_obj
  cases k with
  | zero =>
    have e : SimplexCategory.subinterval (n := 0 + 1) 0 1 (by omega) = 𝟙 _ := by
      ext i : 3
      fin_cases i <;> rfl
    have e' : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [e, e', op_id, op_id, Φ.map_id, Φ.map_id]
    exact .of_isEquivalence (by rw [Category.id_comp, Category.comp_id])
      (isEquivalence_of_isIso (𝟙 _)) (isEquivalence_of_isIso (𝟙 _))
  | succ k =>
    have e : SimplexCategory.subinterval (n := k + 2) 0 1 (by omega) =
        SimplexCategory.mkOfLe (n := k + 2) 0 1 (Fin.zero_le _) := by
      ext i : 3
      fin_cases i <;> rfl
    have hp := IsPullback.of_hasPullback (Φ.δ (0 : Fin 2))
      (Φ.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op)
    have := (hΦ.isIsofibration_last.of_isPullback hp).1
    have h := (IsCartesianSquare.of_isPullback hp hΦ.isIsofibration_last).comp_isEquivalence
      (isEquivalence_of_trivialFibration _ fun n => hΦ.rlp_lift k _
        (MorphismProperty.monomorphisms.infer_property _))
    rwa [pullback.lift_fst, pullback.lift_snd, ← e] at h

/-- **The simplices are made of two parts**, before and after a vertex. -/
theorem isCartesianSquare_subinterval {m n N : ℕ} (h : m + n = N) :
    IsCartesianSquare (Φ.map (SimplexCategory.subinterval (n := N) 0 m (by omega)).op)
      (Φ.map (SimplexCategory.subinterval (n := N) m n h.le).op)
      (Φ.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (Φ.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := by
  have := hΦ.quasicategory_obj
  induction m generalizing N with
  | zero =>
    obtain rfl : n = N := by omega
    have e : SimplexCategory.subinterval (n := n) 0 n h.le = 𝟙 _ := by
      ext i : 3
      rfl
    have e₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 _ := Subsingleton.elim _ _
    have e' : SimplexCategory.subinterval (n := n) 0 0 (by omega) =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by
      ext i : 3
      fin_cases i
      rfl
    rw [e, e₀, e', op_id, op_id, Φ.map_id, Φ.map_id]
    exact (IsCartesianSquare.of_isEquivalence (by rw [Category.id_comp, Category.comp_id])
      (isEquivalence_of_isIso (𝟙 _)) (isEquivalence_of_isIso (𝟙 _))).flip
  | succ m ih =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨m + n, by omega⟩
    have h' : m + n = N := by omega
    have e {a b c : ℕ} {f : ⦋a⦌ ⟶ ⦋b⦌} {g : ⦋b⦌ ⟶ ⦋c⦌} {t : ⦋a⦌ ⟶ ⦋c⦌} (h : f ≫ g = t) :
        Φ.map g.op ≫ Φ.map f.op = Φ.map t.op := by
      rw [← h, op_comp, Φ.map_comp]
    have w : Φ.map (SimplexCategory.subinterval (n := N + 1) 0 (m + 1) (by omega)).op ≫
        Φ.δ (0 : Fin (m + 2)) =
          Φ.δ 0 ≫ Φ.map (SimplexCategory.subinterval (n := N) 0 m (by omega)).op :=
      (e (by ext i : 3; rfl)).trans (e (g := SimplexCategory.δ 0) rfl).symm
    have h₁ := ((hΦ.isCartesianSquare_firstEdge m).paste_iff w).2 (by
      rw [e (t := SimplexCategory.subinterval 0 1 (by omega)) (by ext i : 3; rfl),
        e (t := SimplexCategory.const ⦋0⦌ ⦋N⦌ 0) (by ext i : 3; rfl)]
      exact hΦ.isCartesianSquare_firstEdge N)
    have h₂ := (((ih h').flip.paste_iff w.symm).1 h₁.flip).flip
    have e₁ : Φ.δ (0 : Fin (N + 2)) ≫ Φ.map (SimplexCategory.subinterval (n := N) m n h'.le).op =
        Φ.map (SimplexCategory.subinterval (n := N + 1) (m + 1) n h.le).op :=
      e (by ext i : 3; rfl)
    have e₂ : Φ.δ (0 : Fin (m + 2)) ≫ Φ.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
        Φ.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op :=
      e (by ext i : 3; rfl)
    rwa [e₁, e₂] at h₂

/-- **The columns**: the chains of a fixed length form a Segal space. -/
theorem isSegalSpace_chains_column (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (chains Φ ⋙ (evaluation _ _).obj b) :=
  have := hΦ.quasicategory_obj
  ⟨fun n => (isCompleteSegalSpace_chains_row (op ⦋n⦌)).1.1 b.unop.len, fun m n =>
    (hΦ.isCartesianSquare_subinterval (m := m) (n := n) rfl).isHomotopyPullback
      (SSet.stdSimplex.obj b.unop)⟩

end IsSegalFamily

end Supplements

end
