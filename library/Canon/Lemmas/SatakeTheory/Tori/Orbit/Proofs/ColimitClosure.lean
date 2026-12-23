import Canon.Lemmas.CategoryTheory.Triangulated.DirectSummands
import Canon.Lemmas.CategoryTheory.Triangulated.GenerationByCofibres
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration

/-!
# Closure under small colimits in the homotopy category

A set of objects of a stable infinity-category that is closed under small colimits gives a
triangulated property of the homotopy category that is closed under coproducts: that all shifts lie
in the set.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.11.

## Main definitions and results

* `SatakeTheory.shiftsIn`, with `SatakeTheory.isTriangulated_shiftsIn`: the property of the shifts.
-/

universe w v u

open CategoryTheory Limits Pretriangulated Triangulated MonoidalCategory CartesianMonoidalCategory
  SSet Simplicial InfinityFoundations InfinityCat InfinityCat.Generation

namespace SatakeTheory

variable {C : SSet.{u}} [HasShift (hoFunctor.obj C) ℤ]

/-- The classes of the objects all of whose shifts lie in a set. -/
def shiftsIn (P : Set (C _⦋0⦌)) : ObjectProperty (hoFunctor.obj C) := fun X =>
  ∀ (n : ℤ) (y : C _⦋0⦌), Nonempty (X⟦n⟧ ≅ hoObj y) → y ∈ P

/-- **The shifts of the objects of a set closed under small colimits**, if the distinguished
triangles are those of cofibre sequences. -/
theorem isTriangulated_shiftsIn [UnivLE.{w, u}] [Preadditive (hoFunctor.obj C)]
    [HasZeroObject (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
    [Pretriangulated (hoFunctor.obj C)]
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    [Quasicategory C] (hc : SSet.IsCocomplete.{w} C) {P : Set (C _⦋0⦌)}
    (hP : IsClosedUnderSmallColimits.{w} C P) :
    (shiftsIn P).IsTriangulated ∧ (shiftsIn P).IsClosedUnderIsomorphisms ∧
      ∀ J : Type w, (shiftsIn P).IsClosedUnderColimitsOfShape (Discrete J) := by
  have hP' : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
      IsColimitCocone h x → (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ P) → x ∈ P := fun K hK h x hh hk => by
    obtain ⟨c, hc', hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    rw [← hc', ← hx] at hh
    exact hx ▸ hP K hK _ c hk hh.sset
  let Q : ObjectProperty (hoFunctor.obj C) := fun X => ∀ y : C _⦋0⦌, Nonempty (X ≅ hoObj y) → y ∈ P
  have mkQ : ∀ {X : hoFunctor.obj C} {y : C _⦋0⦌}, (X ≅ hoObj y) → y ∈ P → Q X :=
    fun e hy y' ⟨e'⟩ => StableGeneration.prop_of_iso hP' (e.symm ≪≫ e') hy
  have : Q.IsClosedUnderIsomorphisms := ⟨fun e hX y ⟨e'⟩ => hX y ⟨e ≪≫ e'⟩⟩
  have : HasCoproducts.{w} (hoFunctor.obj C) := DiscreteDiagram.hasCoproducts hc
  have hsum : ∀ (J : Type w) (X : J → hoFunctor.obj C), (∀ j, Q (X j)) → Q (∐ X) :=
    fun J X hX => by
      obtain ⟨h, y, c, hh, ⟨L⟩, hcy, hj⟩ := DiscreteDiagram.exists_isColimitCocone_cofan hc X
      refine mkQ ((colimit.isColimit _).coconePointUniqueUpToIso L ≪≫ eqToIso hcy) ?_
      refine hP' _ (fun n => small_map (equivShrink J).symm) h y hh fun k => ?_
      have := hX ((equivShrink J).symm k) _ ⟨eqToIso (hj _)⟩
      rwa [Equiv.apply_symm_apply] at this
  have h0 : ∀ Z, IsZero Z → Q Z := fun Z hZ => by
    have hI : IsInitial (∐ fun j : PEmpty.{w + 1} => (j.elim : hoFunctor.obj C)) :=
      IsInitial.ofUniqueHom (fun _ => Sigma.desc fun j => j.elim)
        fun _ _ => Sigma.hom_ext _ _ fun j => j.elim
    exact Q.prop_of_iso (hI.uniqueUpToIso hZ.isInitial) (hsum _ _ fun j => j.elim)
  have hcof : ∀ T ∈ distTriang (hoFunctor.obj C), Q T.obj₁ → Q T.obj₂ → Q T.obj₃ :=
    fun T hT h₁ h₂ => by
      obtain ⟨D, hD, ⟨T'⟩⟩ := (hdist T).1 hT
      have hs : ∀ a b, (cofiberShapeSquare D 2).app _ (unitSquareVertex a b) =
          D.app _ (cofiberShapeVertex a.castSucc b) := fun a b => by
        refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl)
        fin_cases a <;> rfl
      refine mkQ (Triangle.π₃.mapIso T' ≪≫ eqToIso (congrArg hoObj (hs 1 1)).symm) ?_
      refine StableGeneration.prop_of_isPushoutSquare hP' hD.isPushout_left ?_ ?_ ?_
      · exact h₁ _ ⟨Triangle.π₁.mapIso T' ≪≫ eqToIso (congrArg hoObj (hs 0 0)).symm⟩
      · exact h₂ _ ⟨Triangle.π₂.mapIso T' ≪≫ eqToIso (congrArg hoObj (hs 1 0)).symm⟩
      · have hz : IsZeroVertex C ((cofiberShapeSquare D 2).app _ (unitSquareVertex 0 1)) :=
          (hs 0 1).symm ▸ hD.isZero_lower
        exact h0 _ (isZero_hoObj_of_isZeroVertex hz) _ ⟨Iso.refl _⟩
  refine ⟨isTriangulated_shiftCore Q hcof h0, ⟨fun e hX n => Q.prop_of_iso
    ((shiftFunctor _ n).mapIso e) (hX n)⟩, fun J => ⟨fun Y ⟨p⟩ n => ?_⟩⟩
  have hc' := isColimitOfPreserves (shiftFunctor (hoFunctor.obj C) n) p.isColimit
  have e : ∐ (fun j => (p.diag.obj ⟨j⟩)⟦n⟧) ≅ Y⟦n⟧ :=
    (colimit.isColimit _).coconePointUniqueUpToIso
      ((IsColimit.precomposeInvEquiv Discrete.natIsoFunctor _).symm hc')
  exact Q.prop_of_iso e (hsum _ _ fun j => p.prop_diag_obj ⟨j⟩ n)

end SatakeTheory
