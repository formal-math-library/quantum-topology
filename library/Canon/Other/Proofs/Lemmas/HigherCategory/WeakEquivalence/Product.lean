import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance

/-!
# Weak equivalences and products

Finite products of weak equivalences are weak equivalences, and over a contractible base the fibre
product along a Kan fibration is the product.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

universe u

namespace Canon

/-- A product over `n + 1` indices is the last factor times the product of the others. -/
theorem isIso_piSucc {n : ℕ} (K : Fin (n + 1) → SSet.{u}) :
    IsIso (lift (Pi.π K (Fin.last n)) (Pi.lift fun i : Fin n ↦ Pi.π K i.castSucc)) := by
  refine ⟨Pi.lift (Fin.lastCases (fst _ _)
    fun i ↦ snd _ _ ≫ Pi.π (fun i : Fin n ↦ K i.castSucc) i), Pi.hom_ext _ _ fun i ↦ ?_,
    CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, Pi.lift_π, Category.id_comp]
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last, CartesianMonoidalCategory.lift_fst]
    | cast i => rw [Fin.lastCases_castSucc, CartesianMonoidalCategory.lift_snd_assoc, Pi.lift_π]
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Pi.lift_π, Fin.lastCases_last,
      Category.id_comp]
  · refine Pi.hom_ext _ _ fun i ↦ ?_
    simp

/-- A finite product of weak equivalences is a weak equivalence. -/
theorem isWeakEquivalence_piMap {J : Type} [Finite J] {K L : J → SSet.{u}} (f : ∀ j, K j ⟶ L j)
    (h : ∀ j, IsWeakEquivalence (f j)) : IsWeakEquivalence (Limits.Pi.map f) := by
  suffices ∀ (n : ℕ) (K L : Fin n → SSet.{u}) (f : ∀ j, K j ⟶ L j),
      (∀ j, IsWeakEquivalence (f j)) → IsWeakEquivalence (Limits.Pi.map f) by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
    have e' : (Pi.reindex e.symm K).hom ≫ Limits.Pi.map f =
        Limits.Pi.map (fun i ↦ f (e.symm i)) ≫ (Pi.reindex e.symm L).hom :=
      Pi.hom_ext _ _ fun j ↦ by
        obtain ⟨i, rfl⟩ := e.symm.surjective j
        simp only [Category.assoc, Limits.Pi.map_π, Pi.reindex_hom_π, Pi.reindex_hom_π_assoc]
        exact (Limits.Pi.map_π (fun i ↦ f (e.symm i)) i).symm
    refine (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso
      (Pi.reindex e.symm K).hom)).1 (e' ▸ ?_)
    exact (this n _ _ _ fun i ↦ h _).comp (IsWeakEquivalence.of_isIso _)
  intro n
  induction n with
  | zero =>
    intro K L f _
    have : IsIso (Limits.Pi.map f) :=
      ⟨Pi.lift fun i : Fin 0 ↦ i.elim0, Pi.hom_ext _ _ fun i ↦ i.elim0,
        Pi.hom_ext _ _ fun i ↦ i.elim0⟩
    exact IsWeakEquivalence.of_isIso _
  | succ n ih =>
    intro K L f hf
    have := isIso_piSucc K
    have := isIso_piSucc L
    let a := lift (Pi.π L (Fin.last n)) (Pi.lift fun i : Fin n ↦ Pi.π L i.castSucc)
    refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso a)).1 ?_
    have e : Limits.Pi.map f ≫ a =
        lift (Pi.π K (Fin.last n)) (Pi.lift fun i : Fin n ↦ Pi.π K i.castSucc) ≫
          (f (Fin.last n) ⊗ₘ Limits.Pi.map fun i : Fin n ↦ f i.castSucc) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [a]
      · refine Pi.hom_ext _ _ fun i ↦ ?_
        simp [a]
    rw [e]
    exact (IsWeakEquivalence.of_isIso _).comp ((hf _).tensorHom (ih _ _ _ fun i ↦ hf _))

variable {X Y Z : SSet.{u}}

/-- Over a contractible base the fibre product along a Kan fibration is the product. -/
theorem isWeakEquivalence_pullback_toProd [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] (f : X ⟶ Z) [Fibration f] (g : Y ⟶ Z)
    (hZ : IsWeakEquivalence (terminal.from Z)) :
    IsWeakEquivalence (lift (pullback.fst f g) (pullback.snd f g)) := by
  let T : SSet.{u} := ⊤_ SSet.{u}
  have : IsIso (terminal.from T) := isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  have : SSet.KanComplex T := inferInstance
  have : Fibration (terminal.from X) := inferInstance
  let m : pullback f g ⟶ pullback (terminal.from X) (terminal.from Y) :=
    pullback.map f g _ _ (𝟙 X) (𝟙 Y) (terminal.from Z) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  let a := lift (pullback.fst (terminal.from X) (terminal.from Y))
    (pullback.snd (terminal.from X) (terminal.from Y))
  have : IsIso a := ⟨pullback.lift (fst X Y) (snd X Y) (terminal.hom_ext _ _),
    pullback.hom_ext (by simp [a]) (by simp [a]),
    CartesianMonoidalCategory.hom_ext _ _ (by simp [a]) (by simp [a])⟩
  have hm : IsWeakEquivalence m :=
    IsWeakEquivalence.pullback_map _ _ (IsWeakEquivalence.of_isIso _)
      (IsWeakEquivalence.of_isIso _) hZ
  have e : m ≫ a = lift (pullback.fst f g) (pullback.snd f g) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [m, a, pullback.map])
      (by simp [m, a, pullback.map])
  exact e ▸ hm.comp (IsWeakEquivalence.of_isIso a)

end Canon
