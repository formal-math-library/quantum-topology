import Canon.Lemmas.MainEquivalence.Push.PartArrows

/-!
# Sections over the base of their families

The section along which a type is pushed is a base change of a section over an affine scheme.  So it
is one after every base change over this scheme.

## Main result

* `MainEquivalence.TypePush.SectionMap.exists_mapOver`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {π : P ⟶ M} [IsMonHom π]
  {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}

private theorem comp_inv_comp {C : Type*} [Category* C] {V V₀ S A A₀ : C} {t : V₀ ⟶ V} {r : S ⟶ V}
    [IsIso t] [IsIso r] {e₀ : V₀ ⟶ A₀} {g : A₀ ⟶ S} (hg : e₀ ≫ g ≫ r = t) {e : V₀ ⟶ A} {n : A₀ ⟶ A}
    (he : e = e₀ ≫ n) {f : S ⟶ A} (hf : g ≫ f = n) : r ≫ inv t ≫ e = f := by
  subst he hf
  rw [← cancel_epi (inv r), IsIso.inv_hom_id_assoc, IsIso.inv_comp_eq, ← hg]
  simp

/-- **The section of a type after a base change** is a base change of the section over the base. -/
theorem TypePush.SectionMap.exists_mapOver (r : t.SectionMap s) [IsIso t.base] [IsIso r.base]
    {E₀ E : BundlesOfType X π V₀} {g : E₀.right.algebra ⟶ S}
    (hg : E₀.hom.map ≫ g ≫ r.base = t.base) (m : E₀ ⟶ E) {f : S ⟶ E.right.algebra}
    (hf : g ≫ f = m.right.map) :
    ∃ e : MapOver (X ◁ (algSpec (.of k)).map f.op)
      (t.line.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)) ℓ,
      e.hom ≫ s.toFun =
        (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).toFun := by
  obtain rfl := comp_inv_comp hg (congrArg BunPoint.Hom.map m.w.symm) hf
  exact ⟨(MapOver.ofPullback t.line _).compOver r.line (whiskerLeft_algSpec_comp X _ _),
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r.comp_toFun)⟩

end MainEquivalence
