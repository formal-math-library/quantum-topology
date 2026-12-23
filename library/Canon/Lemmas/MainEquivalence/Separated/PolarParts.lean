import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ConnectionPrestack

/-!
# Connections over subalgebras

A connection along part of the diagram of connections with poles is determined by its image under a
map of families over an injective map of parameters.  So a map of families that becomes compatible
with connections over a larger algebra is compatible with them.

## Main results

* `LanglandsSpectral.PoleChart.Connection.eq_of_isPushforward`: connections with one image.
* `LanglandsSpectral.PoleChart.ConnectionFamily.exists_map_under`: maps of families.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry
open scoped TensorProduct

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Displacements with the same image under an injective map agree. -/
theorem LocallyTrivialTorsor.Displacement.eq_of_isCarried {a b : LocallyTrivialTorsor k H}
    {E E' : CommAlgCat.{u} k} {σ σ' : a.base ⟶ E} {π : E ⟶ a.base} {hπ : σ ≫ π = 𝟙 a.base}
    {σ₂ σ₂' : b.base ⟶ E'} {π₂ : E' ⟶ b.base} {hπ₂ : σ₂ ≫ π₂ = 𝟙 b.base} {φ : a ⟶ b}
    {χ : E ⟶ E'} {h : σ ≫ χ = φ.base ≫ σ₂} (hχ : Function.Injective χ.hom)
    {m n : Displacement a σ σ' π hπ} {m' : Displacement b σ₂ σ₂' π₂ hπ₂}
    (i : m.IsCarried φ χ h m') (j : n.IsCarried φ χ h m') : m = n := by
  have e := i.symm.trans j
  refine Displacement.ext (DerivedGeometry.LocallyTrivialTorsor.Hom.ext
    (m.base_eq.trans n.base_eq.symm) (AlgHom.ext fun x => ?_))
  exact (pushCarry φ χ h).map.injective hχ
    (DFunLike.congr_fun (congrArg (fun g => g.map.toAlgHom) e) x)

variable [CharZero k] [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X}
  {J : Type (u + 1)} [Category.{u} J] {ι : J ⥤ PoleVertex.{u}}

namespace PoleChart

/-- **A connection is determined by its image** over a larger algebra of parameters. -/
theorem Connection.eq_of_isPushforward {a b : ChartFamily H P.C} {φ : a ⟶ b}
    (hφ : Function.Injective φ.base.hom) {A A' : P.Connection ι a} {B : P.Connection ι b}
    (i : IsPushforward φ A B) (i' : IsPushforward φ A' B) : A = A' := by
  refine ext_of_not_chart fun j h => LocallyTrivialTorsor.Displacement.eq_of_isCarried ?_ (i j h)
    (i' j h)
  let E := (P.poleDiagram ⋙ ReductionPoint.forget X).obj (ι.obj j)
  have e : ((vertexAlgebras H P).map ((φ, 𝟙 (ι.obj j)) : (a, ι.obj j) ⟶ (b, ι.obj j))) =
      CommAlgCat.ofHom (Algebra.TensorProduct.map φ.base.hom (AlgHom.id k E)) := by
    refine (congrArg (fun g : E ⟶ E => φ.base ⊗ₘ g)
      ((P.poleDiagram ⋙ ReductionPoint.forget X).map_id _)).trans ?_
    rfl
  rw [e]
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := E) φ.base.hom.toLinearMap hφ

/-- **Maps of families with connections over a subalgebra.** -/
theorem ConnectionFamily.exists_map_under {a : ChartFamily H P.C} {b b' c : ConnectionFamily H P ι}
    (t : a ⟶ b.family) (t' : a ⟶ b'.family) (m : b ⟶ c) (m' : b' ⟶ c)
    (β : b.family.base ⟶ b'.family.base) (h : t ≫ m.map = t' ≫ m'.map)
    (hβ : β ≫ m'.map.base = m.map.base) (hm' : Function.Injective m'.map.base.hom) :
    ∃ θ : b ⟶ b', θ.map.base = β ∧ θ ≫ m' = m ∧ t ≫ θ.map = t' := by
  have hb : (ChartFamily.algebra H P.C).map t' = (ChartFamily.algebra H P.C).map t ≫ β := by
    have h₁ : t.base ≫ m.map.base = t'.base ≫ m'.map.base := congrArg ChartFamily.Map.base h
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => hm' ?_)
    rw [← hβ] at h₁
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h₁) x).symm
  obtain ⟨χ, ⟨hχ, ht⟩, -⟩ := existsUnique_lift_comp t β t' hb
  have hm : χ ≫ m'.map = m.map := by
    refine (existsUnique_lift_comp t m.map.base (t ≫ m.map) rfl).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · exact (congrArg (· ≫ m'.map.base) hχ).trans hβ
    · rw [← Category.assoc, ht, h]
  obtain ⟨A, hA, -⟩ := Connection.existsUnique_isPushforward χ b.conn
  obtain ⟨B, hB, hB'⟩ := Connection.existsUnique_isPushforward m'.map A
  obtain rfl : B = c.conn := (Connection.existsUnique_isPushforward m.map b.conn).unique
    (hm ▸ hA.comp hB) m.isPushforward
  obtain rfl : A = b'.conn := Connection.eq_of_isPushforward hm' hB m'.isPushforward
  exact ⟨⟨χ, hA⟩, hχ, ConnectionFamily.hom_ext hm, ht⟩

end PoleChart

end LanglandsSpectral

end
