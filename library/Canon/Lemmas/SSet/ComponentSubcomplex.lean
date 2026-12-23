import Canon.InfinityCat.Cofinal
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Simplicial subsets that are unions of components

A simplicial subset is componentwise if it contains a simplex as soon as it contains one of its
vertices. Homotopies do not leave it, so a homotopy equivalence restricts to one over it. A
homotopy equivalence is a weak homotopy equivalence. A componentwise simplicial subset of a
Kan complex is a Kan complex, and between Kan complexes the converse of the last statement holds.

## Main results

* `InfinityCat.IsHomotopyEquivalence.restrict`
* `InfinityCat.IsHomotopyEquivalence.isWeakEquivalence`
* `SSet.Subcomplex.IsComponentwise.kanComplex`
* `InfinityCat.isHomotopyEquivalence_of_isWeakEquivalence`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet.Subcomplex

variable {X Y : SSet.{u}}

/-- A simplicial subset is componentwise if it contains every simplex with a vertex in it. -/
def IsComponentwise (C : Y.Subcomplex) : Prop :=
  ∀ ⦃d : SimplexCategoryᵒᵖ⦄ (σ : Y.obj d) (θ : d ⟶ op ⦋0⦌),
    Y.map θ σ ∈ C.obj (op ⦋0⦌) → σ ∈ C.obj d

/-- Preimages of componentwise simplicial subsets are componentwise. -/
theorem IsComponentwise.preimage {C : Y.Subcomplex} (hC : C.IsComponentwise) (f : X ⟶ Y) :
    (C.preimage f).IsComponentwise := fun d σ θ h => by
  refine hC (f.app d σ) θ ?_
  rw [← NatTrans.naturality_apply]
  exact h

/-- A homotopy that ends in a componentwise simplicial subset stays in it. -/
theorem IsComponentwise.homotopy_mem {C : Y.Subcomplex} (hC : C.IsComponentwise)
    (H : X ⊗ Δ[1] ⟶ Y) {d : SimplexCategoryᵒᵖ} (x : X.obj d) (t : (Δ[1] : SSet.{u}).obj d)
    (h : (ι₁ ≫ H).app d x ∈ C.obj d) : H.app d (x, t) ∈ C.obj d := by
  let θ : d ⟶ op ⦋0⦌ := (⦋0⦌.const d.unop 0).op
  refine hC _ θ ?_
  refine (congrArg (fun y : Y.obj (op ⦋0⦌) => y ∈ C.obj _)
    (NatTrans.naturality_apply H θ ((x, t) : (X ⊗ Δ[1] : SSet.{u}).obj d))).mp ?_
  let v := X.map θ x
  have h₁ : (ι₁ ≫ H).app (op ⦋0⦌) v ∈ C.obj _ := by
    rw [NatTrans.naturality_apply]
    exact C.map θ h
  let one : (Δ[1] : SSet.{u}).obj (op ⦋1⦌) := yonedaEquiv (𝟙 _)
  let e := H.app (op ⦋1⦌) (X.map (⦋1⦌.const ⦋0⦌ 0).op v, one)
  have hv : ∀ i : Fin 2, Y.map (⦋0⦌.const ⦋1⦌ i).op e =
      H.app (op ⦋0⦌) (v, stdSimplex.obj₀Equiv.symm i) := fun i => by
    refine (NatTrans.naturality_apply H (⦋0⦌.const ⦋1⦌ i).op _).symm.trans ?_
    refine congrArg (H.app _) (Prod.ext ?_ ?_)
    · show X.map _ (X.map _ v) = v
      rw [← Functor.map_comp_apply, ← op_comp,
        show ⦋0⦌.const ⦋1⦌ i ≫ ⦋1⦌.const ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id]
      exact ConcreteCategory.congr_hom (X.map_id _) v
    · exact stdSimplex.obj₀Equiv.injective (by fin_cases i <;> rfl)
  have he : e ∈ C.obj _ := hC e (⦋0⦌.const ⦋1⦌ 1).op (by rw [hv]; exact h₁)
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u}).map θ t)
  show H.app (op ⦋0⦌) (v, (Δ[1] : SSet.{u}).map θ t) ∈ C.obj _
  rw [← hi, ← hv]
  exact C.map _ he

/-- A componentwise simplicial subset of a Kan complex is a Kan complex. -/
theorem IsComponentwise.kanComplex [SSet.KanComplex Y] {C : Y.Subcomplex}
    (hC : C.IsComponentwise) : SSet.KanComplex (C : SSet.{u}) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have hf' : SSet.horn.IsCompatible (i := i) (fun j hj => f j hj ≫ C.ι) := by
    cases n with
    | zero => simp
    | succ n =>
      simp only [SSet.horn.isCompatible_iff] at hf ⊢
      intro j l hj hl hjl
      rw [← Category.assoc, ← Category.assoc, hf j l hj hl hjl]
  obtain ⟨φ, hφ⟩ := hf'.exists_lift_of_kanComplex
  obtain ⟨j, hj⟩ := exists_ne i
  have hmem : yonedaEquiv φ ∈ C.obj (op ⦋n + 1⦌) := by
    refine hC _ ((⦋0⦌.const ⦋n⦌ 0) ≫ SimplexCategory.δ j).op ?_
    have h : Y.map (SimplexCategory.δ j).op (yonedaEquiv φ) = (yonedaEquiv (f j hj)).1 :=
      (stdSimplex.yonedaEquiv_δ_comp φ j).symm.trans (congrArg yonedaEquiv (hφ j hj))
    rw [op_comp, Functor.map_comp_apply, h]
    exact C.map _ (yonedaEquiv (f j hj)).2
  refine ⟨yonedaEquiv.symm ⟨_, hmem⟩, fun l hl => ?_⟩
  rw [← cancel_mono C.ι, Category.assoc, ← hφ l hl]
  refine congrArg (stdSimplex.δ l ≫ ·) (yonedaEquiv.injective ?_)
  rw [yonedaEquiv_comp]
  exact congrArg (C.ι.app _) (Equiv.apply_symm_apply yonedaEquiv _)

end SSet.Subcomplex

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- A homotopy equivalence restricts over a componentwise simplicial subset. -/
theorem IsHomotopyEquivalence.restrict {f : X ⟶ Y} (hf : IsHomotopyEquivalence f)
    {C : Y.Subcomplex} (hC : C.IsComponentwise) :
    IsHomotopyEquivalence
      (SSet.Subcomplex.lift ((C.preimage f).ι ≫ f) (by rintro d _ ⟨x, rfl⟩; exact x.2) :
        (C.preimage f : SSet.{u}) ⟶ C) := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  have hg : ∀ {d} (y : Y.obj d), y ∈ C.obj d → f.app d (g.app d y) ∈ C.obj d := fun {d} y hy => by
    have h : (SSet.ι₀ ≫ K.h).app d y = f.app d (g.app d y) :=
      congrArg (fun φ : Y ⟶ Y => φ.app d y) K.h₀
    rw [← h]
    refine hC.homotopy_mem K.h y _ ?_
    rw [K.h₁]
    exact hy
  let g' : (C : SSet.{u}) ⟶ (C.preimage f : SSet.{u}) :=
    SSet.Subcomplex.lift (C.ι ≫ g) (by rintro d _ ⟨y, rfl⟩; exact hg y.1 y.2)
  refine ⟨g', ⟨?_⟩, ⟨?_⟩⟩
  · refine SSet.RelativeMorphism.Homotopy.mk
      (SSet.Subcomplex.lift ((C.preimage f).ι ▷ Δ[1] ≫ H.h) ?_) ?_ ?_
      (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim))
    · rintro d _ ⟨⟨x, t⟩, rfl⟩
      refine (hC.preimage f).homotopy_mem H.h x.1 t ?_
      rw [H.h₁]
      exact x.2
    · ext d x
      exact Subtype.ext (congrArg (fun φ : X ⟶ X => φ.app d x.1) H.h₀)
    · ext d x
      exact Subtype.ext (congrArg (fun φ : X ⟶ X => φ.app d x.1) H.h₁)
  · refine SSet.RelativeMorphism.Homotopy.mk
      (SSet.Subcomplex.lift (C.ι ▷ Δ[1] ≫ K.h) ?_) ?_ ?_
      (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim))
    · rintro d _ ⟨⟨y, t⟩, rfl⟩
      refine hC.homotopy_mem K.h y.1 t ?_
      rw [K.h₁]
      exact y.2
    · ext d y
      exact Subtype.ext (congrArg (fun φ : Y ⟶ Y => φ.app d y.1) K.h₀)
    · ext d y
      exact Subtype.ext (congrArg (fun φ : Y ⟶ Y => φ.app d y.1) K.h₁)

/-- A homotopy equivalence is a weak homotopy equivalence. -/
theorem IsHomotopyEquivalence.isWeakEquivalence {f : X ⟶ Y} (hf : IsHomotopyEquivalence f) :
    HigherCat.IsWeakEquivalence f := by
  obtain ⟨g, hH, hK⟩ := hf
  exact HigherCat.isWeakEquivalence_of_homotopyInverse f g (Quot.sound hH) (Quot.sound hK)

/-- A weak homotopy equivalence of Kan complexes is a homotopy equivalence. -/
theorem isHomotopyEquivalence_of_isWeakEquivalence [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} (hf : HigherCat.IsWeakEquivalence f) : IsHomotopyEquivalence f := by
  obtain ⟨g, h₁, h₂⟩ := hf.exists_homotopyInverse
  exact ⟨g, HigherCat.nonempty_homotopy_of_mk_eq h₁, HigherCat.nonempty_homotopy_of_mk_eq h₂⟩

end InfinityCat
