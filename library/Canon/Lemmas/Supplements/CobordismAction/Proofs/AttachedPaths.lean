import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Loop
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedCells

/-!
# Attached cells along paths and equivalences

Whether a vertex of a diagram of spaces attaches a box does not change along an edge whose boundary
stays where the box is attached, nor under equivalences of the two diagrams.

## Main results

* `CobordismSingularities.areAttached_iff_of_edge`: the two ends of an edge.
* `CobordismSingularities.AreAttached.map`: equivalences of the diagrams.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local
open CobordismLow.Slices (elementMap)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {S S' T T' O D : Diagram N}
  {J : Type} {r : S ⟶ S'} {i : O ⟶ D} {a : J → (D ⟶ S')}

/-- **Equivalences of the diagrams** keep the attached cells. -/
theorem AreAttached.map (hC : IsTarget C) (h : AreAttached C r i a) {r' : T ⟶ T'} {e : S ⟶ T}
    {e' : S' ⟶ T'} (w : r ≫ e' = e ≫ r') (he : IsEquivFor C e) (he' : IsEquivFor C e') :
    AreAttached C r' i fun j => a j ≫ e' := by
  obtain ⟨s, hs, hc⟩ := h
  have hs' : ∀ j, (s j ≫ e) ≫ r' = i ≫ a j ≫ e' := fun j => by
    rw [Category.assoc, ← w, reassoc_of% hs j]
  have hid : ∀ X : Diagram N, IsEquivFor C (𝟙 X) := fun X => .of_isLocal (isLocal_of_isIso _) hC
  exact ⟨_, hs', (isCocartesianFor_iff_of_isEquivFor (hid _) he (hid _) he'
    (sigma_hom_ext fun _ => rfl) ((Category.comp_id _).trans (Category.id_comp _).symm) w
    (sigma_hom_ext fun _ => rfl) (sigma_hom_ext hs) (sigma_hom_ext hs')).1 hc⟩

/-- A map factors through a monomorphism when all its values do. -/
theorem exists_comp_eq_of_mono {X : Diagram N} (r : S ⟶ S') [Mono r] (f : X ⟶ S')
    (h : ∀ {d l} (x : (X.obj d).obj l), ∃ y, (r.app d).app l y = (f.app d).app l x) :
    ∃ g : X ⟶ S, g ≫ r = f := by
  have := Sub.isIso_lift r (Sub.range r) (fun y => ⟨y, rfl⟩)
    (fun {d l} => (mono_iff_injective ((r.app d).app l)).1 inferInstance) fun _ h => h
  refine ⟨Sub.lift f (Sub.range r) h ≫ inv (Sub.lift r (Sub.range r) fun y => ⟨y, rfl⟩), ?_⟩
  rw [Category.assoc, (IsIso.inv_comp_eq _).2 (Sub.lift_ι r (Sub.range r) fun y => ⟨y, rfl⟩).symm]
  exact Sub.lift_ι _ _ _

/-- **Along an edge** whose boundary stays in `S`, the vertices attach boxes at both ends or at
none. -/
theorem areAttached_iff_of_edge (hC : IsTarget C) [Mono r] {c : Fin N → SimplexCategory}
    {t : LowerSet (Face 1 c)} {p : J → (S'.obj (Index.mk 1 c)) _⦋1⦌}
    (hp : ∀ j {d} (f : Index.mk 1 c ⟶ d), face f ∈ t →
      ∃ y, (r.app d).app _ y = (S'.map f).app _ (p j)) (u v : ⦋0⦌ ⟶ ⦋1⦌) :
    AreAttached C r (part t).ι (fun j => elementMap ((S'.obj _).map u.op (p j))) ↔
      AreAttached C r (part t).ι fun j => elementMap ((S'.obj _).map v.op (p j)) := by
  let x j : corep (Index.mk 1 c) ⋙ tensorRight Δ[1] ⟶ S' :=
    (Canon.mapSpace.evalCorep (Index.mk 1 c) S').inv.app (op ⦋1⦌) (p j)
  have hx : ∀ u : ⦋0⦌ ⟶ ⦋1⦌, (fun j => insertParam (corep (Index.mk 1 c))
      (SSet.stdSimplex.objEquiv.symm u) ≫ x j) =
        fun j => elementMap ((S'.obj _).map u.op (p j)) := fun u => by
    funext j
    ext d l f
    refine congrArg ((S'.map f).app l) ?_
    refine Eq.trans ?_ (Functor.map_comp_apply (S'.obj _) _ _ (p j))
    rfl
  have hv : ∀ j, ∃ w : (part t).toDiagram ⋙ tensorRight Δ[1] ⟶ S,
      w ≫ r = Functor.whiskerRight (part t).ι (tensorRight Δ[1]) ≫ x j := fun j => by
    refine exists_comp_eq_of_mono r _ fun {d l} y => ?_
    obtain ⟨z, hz⟩ := hp j (d := d) y.1.1 y.1.2
    refine ⟨(S.obj d).map (SSet.stdSimplex.objEquiv y.2).op z, ?_⟩
    refine (NatTrans.naturality_apply (r.app d) _ z).trans ((congrArg _ hz).trans ?_)
    exact (NatTrans.naturality_apply (S'.map y.1.1) _ (p j)).symm
  choose w hw using hv
  rw [← hx u, ← hx v]
  exact areAttached_iff_of_path hC hw _ _

end CobordismSingularities

end
