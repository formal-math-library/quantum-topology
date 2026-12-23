/-
The 2-cells between strings of arrows over a string.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.EndCells
import Canon.Lemmas.StatementNotions.SegalNerve.Maps
import Canon.Lemmas.StatementNotions.SegalTricategory.Pairing

/-!
# The 2-cells between strings of arrows over a string

A 2-cell between strings over a string is given by its 3-morphisms on the arrows from each vertex to
the next.

* `StatementNotions.SegalTricategory.ArrowString.Over.existsUnique_cell`: the statement.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory.ArrowString.Over

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
  {associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d)}
  {leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))}
  {rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))}
  {n : ℕ} {v : Fin (n + 1) → Obj} {S S' : ArrowString associator leftUnitor rightUnitor v}
  (M N : Over S S') {i j k l : Fin (n + 1)}

/-- 3-morphisms on two arrows and on their composite respect the comparison of composites. -/
def CompositeComm (ij : i ≤ j) (jk : j ≤ k) (α : M.app ij ⟶ N.app ij) (β : M.app jk ⟶ N.app jk)
    (γ : M.app (ij.trans jk) ⟶ N.app (ij.trans jk)) : Prop :=
  EndComm (M.χ ij jk) (N.χ ij jk) γ ((comp (v i) (v j) (v k)).map₂ (α ×ₘ β) ▷ S'.χ ij jk)

variable {M N}

/-- The 3-morphism on a composite with an identity. -/
theorem CompositeComm.of_unit {α : M.app (le_refl i) ⟶ N.app (le_refl i)}
    (hα : EndComm (M.ι i) (N.ι i) α (𝟙 _)) (ij : i ≤ j) (β : M.app ij ⟶ N.app ij) :
    CompositeComm M N le_rfl ij α β β :=
  EndComm.of_comp (isEquivalence_compHom comp (S.isEquivalence_ι i) (IsEquivalence.id _))
    (tensorTri_endComm _ hα (leftUnitor_endComm β))
    (EndComm.of_triangleComm (M.γ ij) (N.γ ij) (leftTri_endComm leftUnitor (S'.γ ij) β))

/-- The 3-morphism on a composite with an identity. -/
theorem CompositeComm.of_unit_right {α : M.app (le_refl j) ⟶ N.app (le_refl j)}
    (hα : EndComm (M.ι j) (N.ι j) α (𝟙 _)) (ij : i ≤ j) (β : M.app ij ⟶ N.app ij) :
    CompositeComm M N ij le_rfl β α β :=
  EndComm.of_comp (isEquivalence_compHom comp (IsEquivalence.id _) (S.isEquivalence_ι j))
    (tensorTri_endComm _ (leftUnitor_endComm β) hα)
    (EndComm.of_triangleComm (M.δ ij) (N.δ ij) (rightTri_endComm rightUnitor (S'.δ ij) β))

/-- The 3-morphism on a composite of three arrows. -/
theorem CompositeComm.of_assoc (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) {a₀₁ : M.app ij ⟶ N.app ij}
    {a₁₂ : M.app jk ⟶ N.app jk} {a₂₃ : M.app kl ⟶ N.app kl}
    {a₀₂ : M.app (ij.trans jk) ⟶ N.app (ij.trans jk)}
    {a₁₃ : M.app (jk.trans kl) ⟶ N.app (jk.trans kl)}
    {a₀₃ : M.app (ij.trans (jk.trans kl)) ⟶ N.app (ij.trans (jk.trans kl))}
    (h₀₁₂ : CompositeComm M N ij jk a₀₁ a₁₂ a₀₂) (h₁₂₃ : CompositeComm M N jk kl a₁₂ a₂₃ a₁₃)
    (h₀₁₃ : CompositeComm M N ij (jk.trans kl) a₀₁ a₁₃ a₀₃) :
    CompositeComm M N (ij.trans jk) kl a₀₂ a₂₃ a₀₃ :=
  EndComm.of_comp (isEquivalence_compHom comp (S.isEquivalence_χ ij jk) (IsEquivalence.id _))
    (tensorTri_endComm _ h₀₁₂ (leftUnitor_endComm a₂₃))
    (EndComm.of_triangleComm (M.ω ij jk kl).inv (N.ω ij jk kl).inv
      ((assocTri_endComm associator (S'.ω ij jk kl) a₀₁ a₁₂ a₂₃).comp
        ((tensorTri_endComm _ (leftUnitor_endComm a₀₁) h₁₂₃).comp h₀₁₃)))

variable (M N) in
theorem existsUnique_unit (i : Fin (n + 1)) :
    ∃! α : M.app (le_refl i) ⟶ N.app (le_refl i), EndComm (M.ι i) (N.ι i) α (𝟙 _) :=
  EndComm.existsUnique (S.isEquivalence_ι i) _ _ _

theorem existsUnique_composite (ij : i ≤ j) (jk : j ≤ k) (α : M.app ij ⟶ N.app ij)
    (β : M.app jk ⟶ N.app jk) : ∃! γ, CompositeComm M N ij jk α β γ :=
  EndComm.existsUnique (S.isEquivalence_χ ij jk) _ _ _

variable (φ : ∀ i : Fin n, M.app i.castSucc_le_succ ⟶ N.app i.castSucc_le_succ)

/-- The 3-morphisms on all arrows from those on the arrows from each vertex to the next. -/
def fill (j i : Fin (n + 1)) : ∀ ij : i ≤ j, M.app ij ⟶ N.app ij :=
  Fin.reverseInduction (motive := fun i => ∀ ij : i ≤ j, M.app ij ⟶ N.app ij)
    (fun h => by
      obtain rfl := le_antisymm (Fin.le_last j) h
      exact (existsUnique_unit M N _).choose)
    (fun i rec h => if hij : j = i.castSucc then by
        subst hij
        exact (existsUnique_unit M N _).choose else
      (existsUnique_composite i.castSucc_le_succ (Fin.castSucc_lt_iff_succ_le.1
        (lt_of_le_of_ne h (Ne.symm hij))) (φ i) (rec _)).choose) i

theorem fill_unit (j : Fin (n + 1)) : EndComm (M.ι j) (N.ι j) (fill φ j j le_rfl) (𝟙 _) := by
  unfold fill
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.reverseInduction_last]
    exact (existsUnique_unit M N _).choose_spec.1
  | cast j =>
    rw [Fin.reverseInduction_castSucc, dif_pos rfl]
    exact (existsUnique_unit M N _).choose_spec.1

theorem fill_succ (i : Fin n) (j : Fin (n + 1)) (ij : i.succ ≤ j) :
    CompositeComm M N i.castSucc_le_succ ij (φ i) (fill φ j i.succ ij) (fill φ j i.castSucc _) := by
  have h : j ≠ i.castSucc := (lt_of_lt_of_le i.castSucc_lt_succ ij).ne'
  have e : fill φ j i.castSucc (i.castSucc_le_succ.trans ij) = (existsUnique_composite
      i.castSucc_le_succ ij (φ i) (fill φ j i.succ ij)).choose := by
    unfold fill
    rw [Fin.reverseInduction_castSucc, dif_neg h]
  rw [e]
  exact (existsUnique_composite i.castSucc_le_succ ij (φ i) (fill φ j i.succ ij)).choose_spec.1

theorem fill_castSucc_succ (i : Fin n) : fill φ i.succ i.castSucc i.castSucc_le_succ = φ i :=
  (existsUnique_composite _ _ _ _).unique (fill_succ φ i i.succ le_rfl)
    (.of_unit_right (fill_unit φ i.succ) i.castSucc_le_succ (φ i))

theorem fill_composite (ij : i ≤ j) (jk : j ≤ k) :
    CompositeComm M N ij jk (fill φ j i ij) (fill φ k j jk) (fill φ k i _) := by
  induction i using Fin.reverseInduction with
  | last =>
    obtain rfl := le_antisymm (Fin.le_last j) ij
    exact .of_unit (fill_unit φ _) jk _
  | cast i ih =>
    by_cases h : j = i.castSucc
    · subst h
      exact .of_unit (fill_unit φ _) jk _
    · have ij' := Fin.castSucc_lt_iff_succ_le.1 (lt_of_le_of_ne ij (Ne.symm h))
      exact .of_assoc i.castSucc_le_succ ij' jk (fill_succ φ i j ij') (ih ij')
        (fill_succ φ i k (ij'.trans jk))

/-- A 2-cell is determined by its 3-morphisms on the arrows from each vertex to the next. -/
theorem app_eq_fill {ψ : Cell M N} (h : ∀ i : Fin n, ψ.app i.castSucc_le_succ = φ i) (ij : i ≤ j) :
    ψ.app ij = fill φ j i ij := by
  have hι : ψ.app (le_refl j) = fill φ j j le_rfl :=
    (existsUnique_unit M N j).unique ((ψ.ι j).trans (Category.comp_id _).symm) (fill_unit φ j)
  induction i using Fin.reverseInduction with
  | last =>
    obtain rfl := le_antisymm (Fin.le_last j) ij
    exact hι
  | cast i ih =>
    by_cases hij : j = i.castSucc
    · subst hij
      exact hι
    · have ij' := Fin.castSucc_lt_iff_succ_le.1 (lt_of_le_of_ne ij (Ne.symm hij))
      refine (existsUnique_composite i.castSucc_le_succ ij' (φ i) (fill φ j i.succ ij')).unique ?_
        (fill_succ φ i j ij')
      rw [← h i, ← ih ij']
      exact ψ.χ i.castSucc_le_succ ij'

variable (M N) in
/-- A 2-cell between strings over a string is given by its 3-morphisms on the arrows from each
vertex to the next. -/
theorem existsUnique_cell : ∃! ψ : Cell M N, ∀ i : Fin n, ψ.app i.castSucc_le_succ = φ i :=
  ⟨⟨fun {i j} ij => fill φ j i ij, fill_composite φ,
      fun i => (fill_unit φ i).trans (Category.comp_id _)⟩, fill_castSucc_succ φ,
    fun _ h => Cell.ext (by funext i j ij; exact app_eq_fill φ h ij)⟩

end StatementNotions.SegalTricategory.ArrowString.Over
