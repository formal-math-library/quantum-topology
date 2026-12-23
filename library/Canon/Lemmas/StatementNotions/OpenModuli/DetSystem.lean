/-
The maps of the local system of determinant lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.DetLine
import Canon.StatementNotions.OpenModuli.DetSystem

/-!
# The maps of the local system of determinant lines

## Main results

* `StatementNotions.OpenModuli.bijective_detSystem_map`: the maps are isomorphisms.
* `StatementNotions.OpenModuli.ModuliSimplex.exists_map_proj`: the maps commute with the pullbacks
  along maps of simplices.
-/

open CategoryTheory ChainFactorization Function Opposite

universe u

namespace StatementNotions.OpenModuli

section Determinants

variable {L K : Type u} [CommRing K] {d : ℤ} {α β : OpenClosedBoundary L}
  {X Y : ModuliSimplex α β}

theorem bijective_detSystem_map (f : X ⟶ Y) (e : ℤ) :
    Bijective ((detSystem K d α β).map f.op e) := by
  have h := surfaceLine.bijective_pull (K := K) (d := d) (hf := ModuliSimplex.isLineIso_total f)
  refine ⟨fun s t hst => Subtype.ext (h.1 (congrArg Subtype.val hst)), fun s => ?_⟩
  obtain ⟨t, ht⟩ := h.2 (s : X.2.detSections K d e).1
  exact ⟨⟨t, fun he => h.1 (ht.trans (((s : X.2.detSections K d e).2
    (ModuliSimplex.degree_eq f ▸ he)).trans (map_zero _).symm))⟩, Subtype.ext ht⟩

/-- A map of simplices that keeps the vertices is an isomorphism of families. -/
theorem ModuliSimplex.isIso_of_eq_id {n : ℕ} {X Y : OpenClosedFamily α β n}
    (f : X.simplex ⟶ Y.simplex) (hf : f.1.1 = id) : X.IsIso Y f.1.2 := by
  obtain ⟨⟨θ, φ⟩, h⟩ := f
  obtain rfl : θ = id := hf
  exact h.trans (OpenClosedFamily.isIso_of_eq Y.comap_id)

end Determinants

section Functor

variable {L K : Type u} [CommRing K] {e : ℤ}

theorem map_map_apply {C : Type*} [Category C] (F : Cᵒᵖ ⥤ GradedObject ℤ (ModuleCat.{u} K))
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (s : F.obj (op Z) e) :
    F.map f.op e (F.map g.op e s) = F.map (f ≫ g).op e s := by
  rw [op_comp, F.map_comp]
  rfl

/-- A map of simplices induces one of their pullbacks along `θ`, and a functor respects it. -/
theorem ModuliSimplex.exists_map_proj {α β : OpenClosedBoundary L}
    (F : (ModuliSimplex α β)ᵒᵖ ⥤ GradedObject ℤ (ModuleCat.{u} K)) {k m n : ℕ}
    {X : OpenClosedFamily α β m} {Y : OpenClosedFamily α β n} (θ : Fin (k + 1) → Fin (m + 1))
    (f : X.simplex ⟶ Y.simplex) (t : F.obj (op Y.simplex) e) :
    ∃ g : (X.comap θ).simplex ⟶ (Y.comap (f.1.1 ∘ θ)).simplex, g.1.1 = id ∧
      F.map g.op e (F.map (proj (f.1.1 ∘ θ) Y).op e t) =
        F.map (proj θ X).op e (F.map f.op e t) := by
  let g : (X.comap θ).simplex ⟶ (Y.comap (f.1.1 ∘ θ)).simplex :=
    ⟨(id, (proj θ X ≫ f).1.2), (proj θ X ≫ f).2.trans
      (OpenClosedFamily.isIso_of_eq (Y.comap (f.1.1 ∘ θ)).comap_id.symm)⟩
  have hg : g ≫ proj (f.1.1 ∘ θ) Y = proj θ X ≫ f := Subtype.ext rfl
  refine ⟨g, rfl, (map_map_apply F g _ t).trans ?_⟩
  exact (congrArg (fun f : (X.comap θ).simplex ⟶ Y.simplex => F.map f.op e t) hg).trans
    (map_map_apply F (proj θ X) f t).symm

end Functor

end StatementNotions.OpenModuli
