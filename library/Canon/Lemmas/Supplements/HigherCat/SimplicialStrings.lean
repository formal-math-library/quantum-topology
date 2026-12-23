import Canon.Lemmas.AdditionalLemmas.SegalCompletion.ArrowRows

/-!
# Strings of arrows of a simplicial category

The strings of arrows of a simplicial category form a bisimplicial set, whose columns are nerves.
If the target of an arrow is a trivial fibration, the spaces of strings of all lengths are
equivalent.

## Main results

* `Supplements.rlp_flip_map_δ`: forgetting the first arrow of a string is a trivial fibration.
* `Supplements.isWeakEquivalence_flip_map`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open AdditionalLemmas.SegalCompletion (toDiag)

namespace Supplements

/-- A string of arrows is an arrow and a string from its target. -/
def nerveConcat (C : Type*) [Category* C] (n : ℕ) : (nerve C).StrictSegalCore n where
  concat f s h := s.precomp (f.hom ≫ eqToHom (Functor.congr_obj h 0))
  map_mkOfSucc_zero_concat _ _ h :=
    ComposableArrows.ext₁ rfl (Functor.congr_obj h 0).symm (Category.id_comp _).symm
  δ₀_concat _ _ _ := rfl
  injective h h₀ := ComposableArrows.ext_succ (Functor.congr_obj h 0) h₀
    ((Arrow.mk_eq_mk_iff _ _).1 (DFunLike.congr_arg ComposableArrows.arrowEquiv h)).2.2

variable {V : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- The vertices of the first column are vertices of the diagonal. -/
theorem toDiag_app_zero (x : (V.obj (op ⦋0⦌)) _⦋0⦌) :
    (toDiag.app V).app (op ⦋0⦌) x = x := by
  refine Eq.trans ?_ (congrArg (fun f => f.app (op ⦋0⦌) x) (V.map_id (op ⦋0⦌)))
  exact congrArg (fun θ => (V.map θ).app (op ⦋0⦌) x)
    ((Limits.initialOpOfTerminal SimplexCategory.isTerminalZero).hom_ext _ _)

variable (c : ∀ p n, (V.obj p).StrictSegalCore n)
  (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (X := V.flip.obj (op ⦋1⦌))
    (Y := V.flip.obj (op ⦋0⦌)) (V.flip.map (SimplexCategory.δ 0).op))

include c h

/-- Forgetting the first arrow of a string is a trivial fibration if the target of an arrow is. -/
theorem rlp_flip_map_δ (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (X := V.flip.obj (op ⦋n + 1⦌))
      (Y := V.flip.obj (op ⦋n⦌)) (V.flip.map (SimplexCategory.δ 0).op) := by
  intro A L i hi
  refine ⟨fun {a b} sq => ?_⟩
  have := h i hi
  have sq' : CommSq (X := V.flip.obj (op ⦋1⦌)) (Z := V.flip.obj (op ⦋0⦌))
      (a ≫ V.flip.map (SimplexCategory.mkOfSucc 0).op) i (V.flip.map (SimplexCategory.δ 0).op)
        (b ≫ V.flip.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := ⟨by
    rw [Category.assoc, ← V.flip.map_comp, ← sq.w_assoc, ← V.flip.map_comp, ← op_comp, ← op_comp]
    congr 3
    ext i
    fin_cases i
    rfl⟩
  have hl (p : SimplexCategoryᵒᵖ) (x : L.obj p) : (V.obj p).δ 0 (sq'.lift.app p x) =
      (V.obj p).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (b.app p x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right p) x
  refine ⟨⟨{ app p := ↾fun x => (c p n).concat (sq'.lift.app p x) (b.app p x) (hl p x)
             naturality p q θ := ?_ }, ?_, ?_⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => (c q n).injective ?_ ?_
    · refine ((c q n).map_mkOfSucc_zero_concat _ _ _).trans ?_
      refine (NatTrans.naturality_apply sq'.lift θ x).trans ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply (V.map θ) _ _)
      exact congrArg ((V.map θ).app _) ((c p n).map_mkOfSucc_zero_concat _ _ _).symm
    · refine ((c q n).δ₀_concat _ _ _).trans ((NatTrans.naturality_apply b θ x).trans ?_)
      refine Eq.trans ?_ (NatTrans.naturality_apply (V.map θ) _ _)
      exact congrArg ((V.map θ).app _) ((c p n).δ₀_concat _ _ _).symm
  · refine SSet.hom_ext fun p => ConcreteCategory.hom_ext _ _ fun x => (c p n).injective ?_ ?_
    · refine ((c p n).map_mkOfSucc_zero_concat _ _ _).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_left p) x
    · refine ((c p n).δ₀_concat _ _ _).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w p) x).symm
  · exact SSet.hom_ext fun p => ConcreteCategory.hom_ext _ _ fun x => (c p n).δ₀_concat _ _ _

/-- The spaces of strings of all lengths are equivalent if the target of an arrow is a trivial
fibration. -/
theorem isWeakEquivalence_flip_map (n : ℕ) : IsWeakEquivalence (X := V.flip.obj (op ⦋n⦌))
    (Y := V.flip.obj (op ⦋0⦌)) (V.flip.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := by
  have h₁ (n : ℕ) : ∃ i : Fin (n + 1), IsWeakEquivalence (X := V.flip.obj (op ⦋n⦌))
      (Y := V.flip.obj (op ⦋0⦌)) (V.flip.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) := by
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, V.flip.map_id]
      exact isWeakEquivalence_id _
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      refine ⟨i.succ, ?_⟩
      have e : SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i.succ =
          SimplexCategory.const ⦋0⦌ ⦋n⦌ i ≫ SimplexCategory.δ 0 := rfl
      rw [e, op_comp, V.flip.map_comp]
      exact (isWeakEquivalence_of_rlp_monomorphisms (rlp_flip_map_δ c h n)).comp hi
  have h₂ (i : Fin (n + 1)) : V.flip.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op ≫
      V.flip.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op = 𝟙 (V.flip.obj (op ⦋0⦌)) := by
    rw [← V.flip.map_comp, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id, V.flip.map_id]
  obtain ⟨i, hi⟩ := h₁ n
  have h₃ := hi.of_comp_right (h₂ i ▸ isWeakEquivalence_id _)
  exact h₃.of_comp_left (h₂ 0 ▸ isWeakEquivalence_id _)

end Supplements
