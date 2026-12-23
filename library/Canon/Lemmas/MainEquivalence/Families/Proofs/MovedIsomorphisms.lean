import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedReadings

/-!
# Moved isomorphisms of functors

An isomorphism of functors is moved to another one along functors of their sources and targets if
its maps are carried to those of the other one.  Composites with such isomorphisms agree at objects
over moved bases.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsMovedIso`: one isomorphism is moved to another one.
* `SatakeTheory.MainEquivalence.IsMovedIso.comp_eq`: composites with them.
-/

open CategoryTheory
open CategoryTheory.Functor (BaseChange)

namespace SatakeTheory.MainEquivalence

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D'] {F K : C ⥤ D}
  {F' K' : C' ⥤ D'}

/-- An isomorphism of functors becomes another one along two functors. -/
def IsMovedIso (M : C' ⥤ C) (N : D ⥤ D') (θ : F ≅ K) (θ' : F' ≅ K') : Prop :=
  ∀ x, N.map (θ.hom.app (M.obj x)) ≍ θ'.hom.app x

/-- Equalities of functors may follow. -/
theorem IsMovedIso.trans_eq {M : C' ⥤ C} {N : D ⥤ D'} {θ : F ≅ K} {θ' : F' ≅ K'}
    (h : IsMovedIso M N θ θ') {L : C ⥤ D} {L' : C' ⥤ D'} (e : K = L) (e' : K' = L') :
    IsMovedIso M N (θ ≪≫ eqToIso e) (θ' ≪≫ eqToIso e') := by
  subst e e'
  intro x
  refine (heq_of_eq (congrArg N.map (Category.comp_id _))).trans ((h x).trans
    (heq_of_eq (Category.comp_id _).symm))

variable {S B E E' D P₁ P₂ : Type*} [Category* S] [Category* B] [Category* E] [Category* E']
  [Category* D] [Category* P₁] [Category* P₂] {q₁ : P₁ ⥤ S} {q₂ : P₂ ⥤ S} {κ : B ⥤ S}
  {s : E ⥤ B} {κs : E ⥤ S} {hs₁ hs₂ : s ⋙ κ = κs} {G : E' ⥤ E} {κs' : E' ⥤ S}
  {hs₁' hs₂' : (G ⋙ s) ⋙ κ = κs'} {hG : G ⋙ κs = κs'}
  {S₁ : BaseChange κ q₁ ⥤ D} {S₂ : BaseChange κ q₂ ⥤ D} {F : BaseChange κs q₂ ⥤ D}
  {F' : BaseChange κs' q₂ ⥤ D} {e : E'} {x₁ : P₁} {x₂ : P₂}
  {k₁ : q₁.obj x₁ = κs.obj (G.obj e)} {k₂ : q₂.obj x₂ = κs.obj (G.obj e)}
  {k₁' : q₁.obj x₁ = κs'.obj e} {k₂' : q₂.obj x₂ = κs'.obj e}
  {j₁ : q₁.obj x₁ = κ.obj (s.obj (G.obj e))} {j₂ : q₂.obj x₂ = κ.obj (s.obj (G.obj e))}
  {f : (moveBase q₁ s hs₁ ⋙ S₁).obj ⟨G.obj e, x₁, k₁⟩ ⟶ F.obj ⟨G.obj e, x₂, k₂⟩}
  {θ : F ≅ moveBase q₂ s hs₂ ⋙ S₂}
  {f' : (moveBase q₁ (G ⋙ s) hs₁' ⋙ S₁).obj ⟨e, x₁, k₁'⟩ ⟶ F'.obj ⟨e, x₂, k₂'⟩}
  {θ' : F' ≅ moveBase q₂ (G ⋙ s) hs₂' ⋙ S₂} {N : D ⥤ D}

/-- **Composites with moved isomorphisms** at objects over some of the bases. -/
theorem IsMovedIso.comp_eq (h : IsMovedIso (moveBase q₂ G hG) N θ θ') (hN : N = 𝟭 D)
    (hF : moveBase q₂ G hG ⋙ F = F') (hf : f ≍ f') :
    (f ≫ θ.hom.app ⟨G.obj e, x₂, k₂⟩ : S₁.obj ⟨s.obj (G.obj e), x₁, j₁⟩ ⟶
      S₂.obj ⟨s.obj (G.obj e), x₂, j₂⟩) = f' ≫ θ'.hom.app ⟨e, x₂, k₂'⟩ := by
  subst hN hF
  exact eq_of_heq (heq_comp rfl rfl rfl hf (h ⟨e, x₂, k₂'⟩))

end SatakeTheory.MainEquivalence
