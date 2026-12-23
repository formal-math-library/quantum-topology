import Canon.AlgebraicTopology.Quasicategory.Joyal
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# The two ends of the interval `J = Δ¹[f⁻¹]` are disjoint

The interval `J` has a map to the nerve of the walking isomorphism, which carries its ends to the
two objects.  So the constant maps at the two ends agree only on the empty simplicial set.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet

/-- Maps `Δ[n] ⟶ coherentIso` with the same vertices are equal. -/
theorem coherentIso.hom_ext_stdSimplex {n : ℕ} {f g : Δ[n] ⟶ coherentIso.{u}}
    (h : ∀ k, ((yonedaEquiv f).obj k).as = ((yonedaEquiv g).obj k).as) : f = g :=
  yonedaEquiv.injective (Codiscrete.equivFun.injective (funext h))

/-- A face of the collapsed triangle followed by a map out of it. -/
theorem collapsedTriangle_σ_desc {X : SSet.{u}} (f : Δ[1] ⟶ Δ[2]) (a : Δ[2] ⟶ X)
    (b : Δ[0] ⟶ X) (w) : (f ≫ collapsedTriangle.σ) ≫ pushout.desc a b w = f ≫ a :=
  (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (pushout.inl_desc _ _ _))

/-- The map `J ⟶ coherentIso` that sends the edge `f` of `J` to the isomorphism `x₀ ≅ x₁`, the
triangle `G` to `(hom, inv)` and the triangle `H` to `(inv, hom)`. -/
noncomputable def freeInversionInterval.toCoherentIso :
    freeInversionInterval.{u} ⟶ coherentIso.{u} :=
  pushout.desc
    (pushout.desc (yonedaEquiv.symm coherentIso.homInvId.simplex) (yonedaEquiv.symm coherentIso.x₀)
      (coherentIso.hom_ext_stdSimplex fun k ↦ by fin_cases k <;> rfl))
    (pushout.desc (yonedaEquiv.symm coherentIso.invHomId.simplex) (yonedaEquiv.symm coherentIso.x₁)
      (coherentIso.hom_ext_stdSimplex fun k ↦ by fin_cases k <;> rfl))
    ((collapsedTriangle_σ_desc _ _ _ _).trans ((coherentIso.hom_ext_stdSimplex fun k ↦ by
      fin_cases k <;> rfl).trans (collapsedTriangle_σ_desc _ _ _ _).symm))

/-- The edge of `J` goes to the isomorphism `x₀ ≅ x₁`. -/
theorem freeInversionInterval.edge_toCoherentIso :
    freeInversionInterval.edge ≫ toCoherentIso.{u} = yonedaEquiv.symm coherentIso.hom.edge := by
  have e {X : SSet.{u}} (f : Δ[1] ⟶ Δ[2]) (g : freeInversionInterval.{u} ⟶ X) :
      f ≫ collapsedTriangle.σ ≫ pushout.inl _ _ ≫ g =
        (f ≫ collapsedTriangle.σ) ≫ pushout.inl _ _ ≫ g := (Category.assoc _ _ _).symm
  refine (e _ _).trans ((congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans
    ((collapsedTriangle_σ_desc _ _ _ _).trans ?_))
  exact coherentIso.hom_ext_stdSimplex fun k ↦ by fin_cases k <;> rfl

/-- The constant maps at the two ends of `J` agree only on the empty simplicial set. -/
theorem freeInversionInterval.isInitial_of_ends_eq {T : SSet.{u}} (p : T ⟶ Δ[0])
    (h : p ≫ stdSimplex.δ 1 ≫ edge = p ≫ stdSimplex.δ 0 ≫ edge) : Nonempty (IsInitial T) := by
  have hT (n) (t : T.obj n) : False := by
    have h' := h =≫ toCoherentIso
    simp only [Category.assoc, edge_toCoherentIso] at h'
    have h' := congrArg (fun f : T ⟶ coherentIso.{u} ↦ ((f.app n t).obj 0).as.down) h'
    have ht : p.app n t = stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0) :=
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    simp only [NatTrans.comp_app_apply, ht] at h'
    exact Bool.noConfusion (h' : false = true)
  exact ⟨IsInitial.ofUniqueHom
    (fun X ↦ { app := fun n ↦ TypeCat.ofHom fun t ↦ (hT n t).elim
               naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun t ↦ (hT _ t).elim })
    fun X f ↦ by ext n t; exact (hT _ t).elim⟩

end SSet
