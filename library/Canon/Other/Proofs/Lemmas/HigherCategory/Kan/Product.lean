import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PathGroupoid
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Products of Kan complexes

A product of Kan complexes is a Kan complex and its path groupoid is the product of theirs.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace Canon

variable {I : Type} {K : I → SSet.{u}}

namespace PathGroupoid

/-- The simplex of a product with given components. -/
noncomputable def tuple {n : ℕ} (x : ∀ β, K β _⦋n⦌) : (∏ᶜ K) _⦋n⦌ :=
  SSet.yonedaEquiv (Pi.lift fun β ↦ SSet.yonedaEquiv.symm (x β))

theorem π_tuple {n : ℕ} (x : ∀ β, K β _⦋n⦌) (β : I) : (Pi.π K β).app _ (tuple x) = x β := by
  rw [tuple, ← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]

theorem tuple_ext {n : ℕ} {s t : (∏ᶜ K) _⦋n⦌}
    (h : ∀ β, (Pi.π K β).app _ s = (Pi.π K β).app _ t) : s = t := by
  refine SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun β ↦ ?_)
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h β]

/-- The edge of a product with given components. -/
noncomputable def tupleEdge {x y : (∏ᶜ K) _⦋0⦌}
    (e : ∀ β, SSet.Edge ((Pi.π K β).app _ x) ((Pi.π K β).app _ y)) : SSet.Edge x y :=
  SSet.Edge.mk (tuple fun β ↦ (e β).edge)
    (tuple_ext fun β ↦ by
      rw [SimplicialObject.δ_def, NatTrans.naturality_apply, π_tuple]; exact (e β).src_eq)
    (tuple_ext fun β ↦ by
      rw [SimplicialObject.δ_def, NatTrans.naturality_apply, π_tuple]; exact (e β).tgt_eq)

end PathGroupoid

open PathGroupoid

/-- A product of Kan complexes is a Kan complex. -/
theorem kanComplex_pi (hK : ∀ β, SSet.KanComplex (K β)) : SSet.KanComplex (∏ᶜ K) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have h : ∀ β, ∃ v : Δ[n + 1] ⟶ K β, ∀ j hj, SSet.stdSimplex.δ j ≫ v = f j hj ≫ Pi.π K β := by
    intro β
    have := hK β
    have hc : SSet.horn.IsCompatible fun j hj ↦ SSet.horn.ι i j hj ≫ hf.desc ≫ Pi.π K β :=
      SSet.horn.IsCompatible.of_hom _
    obtain ⟨v, hv⟩ := hc.exists_lift_of_kanComplex
    exact ⟨v, fun j hj ↦ by rw [hv j hj, ← Category.assoc, hf.ι_desc]⟩
  choose v hv using h
  exact ⟨Pi.lift v, fun j hj ↦ Pi.hom_ext _ _ fun β ↦ by rw [Category.assoc, Pi.lift_π, hv]⟩

namespace PathGroupoid

/-- The path groupoid of a product is the product of the path groupoids. -/
theorem isEquivalence_pi' [∀ β, SSet.KanComplex (K β)] [SSet.KanComplex (∏ᶜ K)] :
    (Functor.pi' fun β ↦ PathGroupoid.map (Pi.π K β)).IsEquivalence where
  full := ⟨fun {a b} u ↦ by
    choose e he using fun β ↦ cls_surjective (x := (Pi.π K β).app _ a.pt)
      (y := (Pi.π K β).app _ b.pt) (u β)
    refine ⟨cls (x := a.pt) (y := b.pt) (tupleEdge e), funext fun β ↦ ?_⟩
    refine Eq.trans ?_ (he β)
    exact congrArg cls (SSet.Edge.ext (π_tuple _ β))⟩
  faithful := ⟨fun {a b u v} h ↦ by
    obtain ⟨e, rfl⟩ := cls_surjective (x := a.pt) (y := b.pt) u
    obtain ⟨e', rfl⟩ := cls_surjective (x := a.pt) (y := b.pt) v
    have hc : ∀ β, Nonempty (SSet.Edge.CompStruct (e.map (Pi.π K β)) (SSet.Edge.id _)
        (e'.map (Pi.π K β))) := fun β ↦ nonempty_compStruct
      ((Category.comp_id _).trans (congrFun h β))
    refine (Category.comp_id _).symm.trans (cls_comp (SSet.Edge.CompStruct.mk
      (e₀₁ := e) (e₁₂ := SSet.Edge.id b.pt) (e₀₂ := e') (tuple fun β ↦ (hc β).some.simplex)
      ?_ ?_ ?_))
    · refine tuple_ext fun β ↦ ?_
      rw [SimplicialObject.δ_def, NatTrans.naturality_apply, π_tuple]
      exact (hc β).some.d₂
    · refine tuple_ext fun β ↦ ?_
      rw [SimplicialObject.δ_def, NatTrans.naturality_apply, π_tuple]
      refine (hc β).some.d₀.trans ?_
      exact (congrArg SSet.Edge.edge (SSet.Edge.map_id b.pt (Pi.π K β))).symm
    · refine tuple_ext fun β ↦ ?_
      rw [SimplicialObject.δ_def, NatTrans.naturality_apply, π_tuple]
      exact (hc β).some.d₁⟩
  essSurj := ⟨fun y ↦ ⟨vertex (tuple fun β ↦ (y β).pt),
    ⟨Pi.isoMk fun β ↦ eqToIso (congrArg vertex (π_tuple _ β))⟩⟩⟩

end PathGroupoid

end Canon
