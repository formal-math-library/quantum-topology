import Canon.AlgebraicTopology.Spectrum.Excisive

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

namespace BoundaryOneDiscrete

/-- The discrete simplicial set on a type `T`: `T` in every degree, identities as faces and
degeneracies.
See more: Lurie, Higher Algebra, Notation 1.4.2.20, pdf p. 146 (the `0`-sphere tested against it).
-/
abbrev discreteSSet (T : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj T

/-- A map into a discrete simplicial set is constant along the simplicial operators.
See more: Lurie, Higher Algebra, Notation 1.4.2.20, pdf p. 146 (the `0`-sphere tested against it).
-/
theorem app_map_discrete {Y : SSet.{u}} {T : Type u} (φ : Y ⟶ discreteSSet T)
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (y : Y.obj m) : φ.app n (Y.map θ y) = φ.app m y :=
  NatTrans.naturality_apply φ θ y

/-- A map `Δ[m] ⟶ discreteSSet T` takes the value of its top simplex on every simplex.
See more: Lurie, Higher Algebra, Notation 1.4.2.20, pdf p. 146 (the `0`-sphere tested against it).
-/
theorem app_stdSimplex_discrete {m : ℕ} {T : Type u} (φ : Δ[m] ⟶ discreteSSet T)
    {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k) : φ.app k y = yonedaEquiv φ := by
  have hy : y = Δ[m].map (stdSimplex.objEquiv y).op (yonedaEquiv (𝟙 Δ[m])) := by
    rw [stdSimplex.map_objEquiv_op_apply, Equiv.symm_apply_apply]; rfl
  rw [hy, app_map_discrete, ← yonedaEquiv_comp, Category.id_comp]

/-- The discrete simplicial set on a type is a Kan complex.
See more: Lurie, Higher Algebra, Notation 1.4.2.20, pdf p. 146 (the `0`-sphere tested against it).
-/
theorem kanComplex_discrete (T : Type u) : KanComplex (discreteSSet T) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨j, hj⟩ := exists_ne i
  have key : ∀ k (hk : k ≠ i), yonedaEquiv (f k hk) = yonedaEquiv (f j hj) := by
    intro k hk
    cases n with
    | zero => obtain rfl : k = j := by omega
              rfl
    | succ n =>
      have hδ : ∀ (a : Fin (n + 2)) (g : Δ[n + 1] ⟶ discreteSSet T),
          yonedaEquiv (stdSimplex.δ a ≫ g) = yonedaEquiv g := fun a g => by
        rw [yonedaEquiv_comp, app_stdSimplex_discrete]
      rcases lt_trichotomy k j with h | rfl | h
      · rw [← hδ (j.pred (Fin.ne_zero_of_lt h)) (f k hk),
          ← hδ (k.castPred (Fin.ne_last_of_lt h)) (f j hj), hf k j hk hj h]
      · rfl
      · rw [← hδ (j.castPred (Fin.ne_last_of_lt h)) (f k hk),
          ← hδ (k.pred (Fin.ne_zero_of_lt h)) (f j hj), hf j k hj hk h]
  refine ⟨yonedaEquiv.symm (show T from yonedaEquiv (f j hj)), fun k hk => ?_⟩
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, app_stdSimplex_discrete, Equiv.apply_symm_apply, key k hk]

/-- `Δ[1]`-homotopic maps into a discrete simplicial set are equal.
See more: Lurie, Higher Algebra, Notation 1.4.2.20, pdf p. 146 (the `0`-sphere tested against it).
-/
theorem eq_of_homotopy_discrete {A : SSet.{u}} {T : Type u} {f g : A ⟶ discreteSSet T}
    (H : Homotopy f g) : f = g := by
  have h0 : ∀ a : A _⦋0⦌, f.app _ a = g.app _ a := by
    intro a
    let z : (A ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
      (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, yonedaEquiv (𝟙 Δ[1]))
    have e0 : ι₀.app _ a = (A ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ 1).op z := by
      refine Prod.ext ?_ ?_
      · change a = A.map _ (A.map _ a)
        rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
          Functor.map_id_apply]
      · ext j; fin_cases j; rfl
    have e1 : ι₁.app _ a = (A ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ 0).op z := by
      refine Prod.ext ?_ ?_
      · change a = A.map _ (A.map _ a)
        rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
          Functor.map_id_apply]
      · ext j; fin_cases j; rfl
    have hf := congrArg (fun φ : A ⟶ discreteSSet T => φ.app (op ⦋0⦌) a) H.h₀
    have hg := congrArg (fun φ : A ⟶ discreteSSet T => φ.app (op ⦋0⦌) a) H.h₁
    refine hf.symm.trans (Eq.trans ?_ hg)
    change H.h.app _ (ι₀.app _ a) = H.h.app _ (ι₁.app _ a)
    rw [e0, e1, app_map_discrete, app_map_discrete]
  ext n a
  exact (app_map_discrete f (SimplexCategory.const ⦋0⦌ n.unop 0).op a).symm.trans
    ((h0 _).trans (app_map_discrete g _ a))

/-- Maps into a discrete simplicial set related by a chain of `Δ[1]`-homotopies are equal.
See more: Lurie, Higher Algebra, Notation 1.4.2.20, pdf p. 146 (the `0`-sphere tested against it).
-/
theorem eq_of_eqvGen_discrete {A : SSet.{u}} {T : Type u} {f g : A ⟶ discreteSSet T}
    (h : Relation.EqvGen (fun a b : A ⟶ discreteSSet T ↦ Nonempty (Homotopy a b)) f g) :
    f = g := by
  induction h with
  | rel _ _ H => exact eq_of_homotopy_discrete H.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The vertex `i` of `∂Δ[n + 1]`.
See more: Lurie, Higher Algebra, Notation 1.4.2.20, pdf p. 146 (the `0`-sphere tested against it).
-/
def boundaryVertex (n : ℕ) (i : Fin (n + 2)) : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩

/-- A simplex of `∂Δ[1]` is constant: all its vertices agree.
See more: Lurie, Higher Algebra, Notation 1.4.2.20, pdf p. 146 (the `0`-sphere tested against it).
-/
theorem boundary_one_apply_eq {d : ℕ} (s : (∂Δ[1] : SSet.{u}) _⦋d⦌) (a b : Fin (d + 1)) :
    s.1 a = s.1 b := by
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range s.1).1 s.2
  have h : ∀ c : Fin (d + 1), s.1 c ≠ j := fun c hc ↦ hj ⟨c, hc⟩
  have ha := h a
  have hb := h b
  revert ha hb
  generalize s.1 a = x
  generalize s.1 b = y
  fin_cases j <;> fin_cases x <;> fin_cases y <;> decide

/-- A simplex of `∂Δ[1]`, in any degree, is constant.
See more: Lurie, Higher Algebra, Notation 1.4.2.20, pdf p. 146 (the `0`-sphere tested against it).
-/
theorem boundary_one_asOrderHom_eq {m : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj m)
    (a b : Fin (m.unop.len + 1)) : stdSimplex.asOrderHom s.1 a = stdSimplex.asOrderHom s.1 b := by
  induction m using Opposite.rec with | op m =>
  induction m using SimplexCategory.rec with | _ d =>
  exact boundary_one_apply_eq s a b

/-- The map `∂Δ[1] ⟶ {0, 1}` telling the two vertices of `∂Δ[1]` apart.
See more: Lurie, Higher Algebra, Notation 1.4.2.20, pdf p. 146 (the `0`-sphere tested against it).
-/
def boundaryOneSplit : (∂Δ[1] : SSet.{u}) ⟶ discreteSSet (ULift.{u} (Fin 2)) where
  app _ := ↾fun s ↦ ⟨stdSimplex.asOrderHom s.1 0⟩
  naturality _ _ θ := by
    ext s
    exact congrArg ULift.up (boundary_one_asOrderHom_eq s _ _)

/-- A simplicial set `Y` receiving a weak equivalence from `∂Δ[1]` is not weakly contractible:
`Y ⟶ Δ[0]` is not a weak equivalence.
See more: Lurie, Higher Algebra, Notation 1.4.2.20, pdf p. 146 (the `0`-sphere tested against it).
-/
theorem not_isWeakEquivalence_toPoint_of_boundaryOne {Y : SSet.{u}}
    (f : (∂Δ[1] : SSet.{u}) ⟶ Y) (hf : IsWeakEquivalence f) :
    ¬ IsWeakEquivalence (stdSimplex.isTerminalObj₀.from Y) := by
  intro hc
  have := kanComplex_discrete (ULift.{u} (Fin 2))
  obtain ⟨h, hh⟩ := (hf _).1 boundaryOneSplit
  obtain ⟨h₀, hh₀⟩ := (hc _).1 h
  have e₁ := eq_of_eqvGen_discrete hh
  have e₀ := eq_of_eqvGen_discrete hh₀
  have key : ∀ i : Fin 2, (boundaryOneSplit.{u}.app _ (boundaryVertex 0 i)).down = i :=
    fun i ↦ rfl
  have hv : ∀ i : Fin 2, boundaryOneSplit.{u}.app _ (boundaryVertex 0 i) =
      h₀.app _ (stdSimplex.obj₀Equiv.symm 0) := fun i ↦ by
    rw [← e₁, ← e₀]
    exact congrArg (h₀.app _)
      (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  have := (key 0).symm.trans ((congrArg ULift.down ((hv 0).trans (hv 1).symm)).trans (key 1))
  exact absurd this (by decide)

end BoundaryOneDiscrete
