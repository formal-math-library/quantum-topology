/-
Simplicial sets all of whose simplices are constant.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Nerve.GroupoidFibres

/-!
# Simplicial sets of constant simplices

If every simplex of a simplicial set is constant, then its vertices are its components, which are
contractible.

## Main results

* `Supplements.π₀_mk_injective`: the vertices are the components.
* `Supplements.isWeakEquivalence_component`: the components are contractible.
-/

universe u

open CategoryTheory Simplicial Opposite Canon

namespace Supplements

variable {S S' : SSet.{u}}

/-- A simplex is constant if its image under a monomorphism is. -/
theorem exists_eq_const_of_comp {p : ℕ} {σ : Δ[p] ⟶ S} {m : S ⟶ S'} (hm : Mono m)
    (h : ∃ v, σ ≫ m = SSet.const v) : ∃ v, σ = SSet.const v := by
  obtain ⟨v, hv⟩ := h
  let t : (Δ[p] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have h : (SSet.const t : Δ[p] ⟶ Δ[p]) ≫ σ = σ := by
    rw [← cancel_mono m, Category.assoc, hv]
    rfl
  exact ⟨_, h.symm.trans (SSet.const_comp _ _)⟩

/-- The vertices of a constant simplex. -/
theorem map_map_const {p : SimplexCategory} (f : ⦋0⦌ ⟶ p) (v : S _⦋0⦌) :
    S.map f.op (S.map (SimplexCategory.const p ⦋0⦌ 0).op v) = v := by
  rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (f ≫ _) (𝟙 ⦋0⦌)]
  simp

variable (hS : ∀ (p : ℕ) (σ : Δ[p] ⟶ S), ∃ v, σ = SSet.const v)

include hS

/-- Every simplex is the degenerate one at a vertex. -/
theorem exists_map_const_eq {p : SimplexCategoryᵒᵖ} (σ : S.obj p) :
    ∃ v : S _⦋0⦌, S.map (SimplexCategory.const p.unop ⦋0⦌ 0).op v = σ := by
  obtain ⟨v, hv⟩ := hS p.unop.len (SSet.yonedaEquiv.symm σ)
  exact ⟨v, (congrArg SSet.yonedaEquiv hv).symm.trans (Equiv.apply_symm_apply _ σ)⟩

/-- The vertices of a simplicial set of constant simplices are its components. -/
theorem π₀_mk_injective : Function.Injective (SSet.π₀.mk : S _⦋0⦌ → S.π₀) := fun x y h => by
  refine congrArg (SSet.π₀.lift (T := S _⦋0⦌) id fun a b e => ?_) h
  obtain ⟨v, hv⟩ := exists_map_const_eq hS e.edge
  have key (f : ⦋0⦌ ⟶ ⦋1⦌) : S.map f.op e.edge = v := hv ▸ map_map_const f v
  exact (e.src_eq.symm.trans (key _)).trans ((key _).symm.trans e.tgt_eq)

/-- The components of a simplicial set of constant simplices are contractible. -/
theorem isWeakEquivalence_component (x : S _⦋0⦌) : Canon.IsWeakEquivalence
    (Limits.terminal.from (Canon.componentsSubcomplex S {SSet.π₀.mk x} : SSet.{u})) := by
  have key {m : SimplexCategoryᵒᵖ} (σ : (Canon.componentsSubcomplex S {SSet.π₀.mk x}).obj m) :
      S.map (SimplexCategory.const m.unop ⦋0⦌ 0).op x = σ.1 := by
    obtain ⟨v, hv⟩ := exists_map_const_eq hS σ.1
    have h := σ.2 0
    rw [← hv, map_map_const] at h
    rw [← hv, π₀_mk_injective hS h]
  have hK (m : SimplexCategoryᵒᵖ) : IsIso ((Limits.terminal.from
      (Canon.componentsSubcomplex S {SSet.π₀.mk x} : SSet.{u})).app m) := by
    have : Unique ((⊤_ SSet.{u}).obj m) := Limits.Types.isTerminalEquivUnique _
      (Limits.terminalIsTerminal.isTerminalObj ((evaluation _ _).obj m) (⊤_ SSet.{u}))
    exact (isIso_iff_bijective _).2 ⟨fun σ τ _ => Subtype.ext ((key σ).symm.trans (key τ)), fun t =>
      ⟨⟨S.map (SimplexCategory.const m.unop ⦋0⦌ 0).op x, fun i => congrArg SSet.π₀.mk
        (map_map_const _ x)⟩, (this.uniq _).trans (this.uniq t).symm⟩⟩
  have := NatIso.isIso_of_isIso_app (Limits.terminal.from
    (Canon.componentsSubcomplex S {SSet.π₀.mk x} : SSet.{u}))
  exact IsWeakEquivalence.of_isIso _

end Supplements
