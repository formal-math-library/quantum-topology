/-
Algebras in Rep_q(G) as module algebras over Lusztig's quantum group with its whole torus.
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.AlgebraInRep
import Canon.Lemmas.QuantumGroup.FullForm.Shift
import Canon.QuantumGroup.QuantumQuiver.Action

/-!
# Algebras in `Rep_q(G)` and Lusztig's quantum group

A module algebra over Lusztig's quantum group of a simply laced group `G`, with the divided powers
of its whole torus, is an algebra in `Rep_q(G)` exactly when it is locally finite and spanned by
vectors of integral weight.

## Main results

* `QuantumGroup.LusztigUq.isAlgebraInRep_iff`: this statement.
* `QuantumGroup.QuantumGlModuleAlgebra.isAlgebraInRep_iff`: the same at every vertex of a quiver.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct
open FurtherNotions FurtherNotions.QuantumQuiver

noncomputable section

namespace QuantumGroup

namespace LusztigUq

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {A : Type} [Ring A] [Algebra ℂ A]

/-- The module algebra `A` is an algebra in `Rep_q(G)`: a linear isomorphism with an algebra of that
category respects the action, the weights, the unit and the product. -/
def IsAlgebraInRep (τ : Bialgebra.ModuleAlgebra ℂ (LusztigUq G.latticeDatum q) A) : Prop :=
  ∃ (V : LocallyFiniteLusztigRep G ℂ q) (_ : MonObj V) (e : V.obj.V ≃ₗ[ℂ] A),
    (∀ u x, e (V.obj.ρ u x) = τ.act (ofRestricted _ q u) (e x)) ∧
      (∀ y, (V.obj.weight y).map e.toLinearMap = weightSpace G q τ.act y) ∧
      e (η[V].hom.1 (1 : ℂ)) = 1 ∧ ∀ x y : V.obj.V, e (μ[V].hom.1 (x ⊗ₜ[ℂ] y)) = e x * e y

/-- The elements of the quantum group that map the subspace `W` to itself. -/
def stableElements (τ : Bialgebra.ModuleAlgebra ℂ (LusztigUq G.latticeDatum q) A)
    (W : Submodule ℂ A) : Subalgebra ℂ (LusztigUq G.latticeDatum q) where
  carrier := {h | ∀ b ∈ W, τ.act h b ∈ W}
  mul_mem' hg hh b hb := by
    rw [map_mul]
    exact hg _ (hh b hb)
  add_mem' hg hh b hb := by
    rw [map_add]
    exact add_mem (hg b hb) (hh b hb)
  algebraMap_mem' r b hb := by
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact W.smul_mem _ hb

/-- A subspace spanned by weight vectors that the restricted quantum group maps to itself is mapped
to itself by the divided powers of the torus. -/
theorem stableElements_eq_top {τ : Bialgebra.ModuleAlgebra ℂ (LusztigUq G.latticeDatum q) A}
    {W : Submodule ℂ A} (hW : ∀ u, ∀ b ∈ W, τ.act (ofRestricted _ q u) b ∈ W)
    (hW' : W ≤ ⨆ x, W ⊓ weightSpace G q τ.act x) : stableElements τ W = ⊤ := by
  rw [← top_le_iff, ← adjoin_range_ofRestricted_union, Algebra.adjoin_le_iff]
  rintro _ (⟨u, rfl⟩ | ⟨ν, n, rfl⟩)
  · exact hW u
  · intro b hb
    have : W ≤ W.comap (τ.act (binom G.latticeDatum q ν n)) :=
      hW'.trans (iSup_le fun x b hb => by
        rw [Submodule.mem_comap, (mem_weightSpace.1 hb.2 ν).2]
        exact W.smul_mem _ hb.1)
    exact this hb

/-- **Algebras in `Rep_q(G)`.** A module algebra over Lusztig's quantum group of a simply laced
group is an algebra in `Rep_q(G)` exactly when it is locally finite and spanned by vectors of
integral weight. -/
theorem isAlgebraInRep_iff (hd : ∀ i, G.cartan.d i = 1)
    (τ : Bialgebra.ModuleAlgebra ℂ (LusztigUq G.latticeDatum q) A) : IsAlgebraInRep τ ↔
      (∀ a, ∃ W : Submodule ℂ A, a ∈ W ∧ Module.Finite ℂ W ∧ ∀ h, ∀ b ∈ W, τ.act h b ∈ W) ∧
        ⨆ x, weightSpace G q τ.act x = ⊤ := by
  constructor
  · rintro ⟨V, _, e, he, hw, -, -⟩
    constructor
    · intro a
      obtain ⟨W, ha, _, hinv, hgr⟩ := V.property (e.symm a)
      refine ⟨W.map e.toLinearMap, ⟨_, ha, e.apply_symm_apply a⟩, Module.Finite.map W _,
        fun h => ?_⟩
      refine (stableElements_eq_top (τ := τ) ?_ ?_).ge (Algebra.mem_top (x := h))
      · rintro u _ ⟨b, hb, rfl⟩
        exact ⟨_, hinv u b hb, he u b⟩
      · refine (Submodule.map_mono hgr).trans ?_
        rw [Submodule.map_iSup]
        exact iSup_mono fun y => (Submodule.map_inf_le _).trans (inf_le_inf_left _ (hw y).le)
    · rw [← iSup_congr hw, ← Submodule.map_iSup, V.obj.iSup_weight, Submodule.map_top,
        LinearEquiv.range]
  · rintro ⟨hfin, htop⟩
    let M := τ.comap (ofRestricted G.latticeDatum q)
    have h := isWeightGrading_weightSpace (M := M) hd (fun _ => rfl) htop
    have hfin' : ∀ a, ∃ W : Submodule ℂ A, a ∈ W ∧ Module.Finite ℂ W ∧
        ∀ u, ∀ b ∈ W, M.act u b ∈ W := fun a =>
      (hfin a).imp fun W hW => ⟨hW.1, hW.2.1, fun u => hW.2.2 _⟩
    exact ⟨gradedRep h hfin', gradedMonObj h hfin', LinearEquiv.refl ℂ A, fun _ _ => rfl,
      fun _ => Submodule.map_id _, map_one (algebraMap ℂ A), fun _ _ => rfl⟩

end LusztigUq

open ReductiveDatum in
/-- **Algebras in `Rep_q(GL_d)`.** A `U_q^L(gl_d)`-module algebra is an algebra in `Rep_q(GL_(d v))`
at every vertex `v` exactly when its actions are locally finite and it is spanned by vectors of
integral weight at every vertex. -/
theorem QuantumGlModuleAlgebra.isAlgebraInRep_iff {Q : SourceTargetQuiver} {d : Q.I₀ → ℕ} {q : ℂˣ}
    {A : Type} [Ring A] [Algebra ℂ A] (ρ : QuantumGlModuleAlgebra q d A) :
    (∀ v, LusztigUq.IsAlgebraInRep (ρ.fullAtVertex v)) ↔ ∀ v,
      (∀ a, ∃ W : Submodule ℂ A, a ∈ W ∧ Module.Finite ℂ W ∧
        ∀ h, ∀ b ∈ W, (ρ.fullAtVertex v).act h b ∈ W) ∧
      ⨆ x, LusztigUq.weightSpace (gl (d v)) q (ρ.fullAtVertex v).act x = ⊤ :=
  forall_congr' fun v => LusztigUq.isAlgebraInRep_iff (fun _ => rfl) (ρ.fullAtVertex v)

end QuantumGroup

end
