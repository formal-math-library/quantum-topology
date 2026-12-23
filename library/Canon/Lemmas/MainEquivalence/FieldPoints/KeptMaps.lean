import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.RingTheory.Artinian.Module

/-!
# Objects whose maps are kept by an endofunctor

The objects `X` such that the maps from `X` to `M.obj N` are those to `N`, naturally in `N`.  If `M`
is the composite of a functor `e` with a right adjoint and the maps from `X` to `N` form an artinian
module, then `e` is bijective on them, whatever the natural isomorphism.

## Main results

* `CategoryTheory.Functor.keepsMapsFrom_obj`: a left adjoint of a functor that commutes with `M`
  keeps the property.
* `CategoryTheory.Functor.keepsMapsFrom_of_isUniversalArrowTo`: the target of a universal arrow.
* `CategoryTheory.Functor.bijective_map_of_keepsMapsFrom`: artinian modules of maps.
-/

universe v

open CategoryTheory Opposite

namespace CategoryTheory.Functor

variable {C C' D : Type*} [Category.{v} C] [Category.{v} C'] [Category.{v} D]

/-- The objects `X` such that the maps from `X` to `M.obj N` are those to `N`, naturally in `N`. -/
def keepsMapsFrom (M : C ⥤ C) : ObjectProperty C := fun X =>
  Nonempty (M ⋙ coyoneda.obj (op X) ≅ coyoneda.obj (op X))

variable {M : C ⥤ C} {M' : C' ⥤ C'}

instance : M.keepsMapsFrom.IsClosedUnderIsomorphisms where
  of_iso i := fun ⟨j⟩ => ⟨isoWhiskerLeft M (coyoneda.mapIso i.symm.op).symm ≪≫ j ≪≫
    coyoneda.mapIso i.symm.op⟩

/-- A left adjoint of a functor that commutes with `M` keeps the property. -/
theorem keepsMapsFrom_obj {S T : C ⥤ C} (adj : T ⊣ S) (i : S ⋙ M ≅ M ⋙ S) {X : C}
    (h : M.keepsMapsFrom X) : M.keepsMapsFrom (T.obj X) := by
  obtain ⟨j⟩ := h
  let a : S ⋙ coyoneda.obj (op X) ≅ coyoneda.obj (op (T.obj X)) :=
    NatIso.ofComponents (fun N => (adj.homEquiv X N).symm.toIso) fun f => by
      ext g
      exact adj.homEquiv_naturality_right_symm g f
  exact ⟨isoWhiskerLeft M a.symm ≪≫ isoWhiskerRight i.symm (coyoneda.obj (op X)) ≪≫
    isoWhiskerLeft S j ≪≫ a⟩

/-- The target of a universal arrow has the property if the source does. -/
theorem keepsMapsFrom_of_isUniversalArrowTo {p : C ⥤ C'} (i : p ⋙ M' ≅ M ⋙ p) {Y : C'} {X : C}
    {θ : Y ⟶ p.obj X} (hθ : p.IsUniversalArrowTo θ) (h : M'.keepsMapsFrom Y) :
    M.keepsMapsFrom X := by
  obtain ⟨j⟩ := h
  let a : coyoneda.obj (op X) ≅ p ⋙ coyoneda.obj (op Y) :=
    NatIso.ofComponents (fun N => (Equiv.ofBijective _ (hθ N)).toIso) fun f => by
      ext g
      exact (congrArg (θ ≫ ·) (p.map_comp g f)).trans (Category.assoc _ _ _).symm
  exact ⟨isoWhiskerLeft M a ≪≫ isoWhiskerRight i.symm (coyoneda.obj (op Y)) ≪≫
    isoWhiskerLeft p j ≪≫ a.symm⟩

variable {e : C ⥤ D} {c : D ⥤ C} (adj : e ⊣ c) {X : C}

include adj

/-- The property holds if a left adjoint is bijective on maps. -/
theorem keepsMapsFrom_of_bijective (h : ∀ N, Function.Bijective (e.map : (X ⟶ N) → _)) :
    (e ⋙ c).keepsMapsFrom X := by
  let a : coyoneda.obj (op X) ≅ (e ⋙ c) ⋙ coyoneda.obj (op X) :=
    NatIso.ofComponents (fun N => ((Equiv.ofBijective _ (h N)).trans
      (adj.homEquiv X (e.obj N))).toIso) fun f => by
        ext g
        exact (congrArg (adj.homEquiv X _) (e.map_comp g f)).trans
          (adj.homEquiv_naturality_right (e.map g) (e.map f))
  exact ⟨a.symm⟩

/-- **Finite maps**: a left adjoint `e` is bijective on the maps from `X` to `N` if the maps from
`X` to `c (e N)` are those to `N`, naturally in `N`, and the maps to `N` form an artinian module. -/
theorem bijective_map_of_keepsMapsFrom [Preadditive C] (h : (e ⋙ c).keepsMapsFrom X) {N : C}
    {R : Type*} [Ring R] [Module R (X ⟶ N)] [IsArtinian R (X ⟶ N)]
    (hR : ∀ (w : X ⟶ X) (r : R) (g : X ⟶ N), w ≫ (r • g) = r • (w ≫ g)) :
    Function.Bijective (e.map : (X ⟶ N) → _) := by
  obtain ⟨ψ⟩ := h
  -- by Yoneda the isomorphism is composition with `u`
  let t (N : C) : (X ⟶ N) ≃ (X ⟶ c.obj (e.obj N)) := (ψ.app N).toEquiv.symm
  let u := t X (𝟙 X)
  have ht {N : C} (g : X ⟶ N) : t N g = u ≫ c.map (e.map g) := by
    have h := ConcreteCategory.congr_hom (ψ.inv.naturality g) (𝟙 X)
    exact (congrArg (t N) (Category.id_comp g)).symm.trans h
  obtain ⟨w, hw⟩ := (t X).surjective (adj.unit.app X)
  have he {N : C} (g : X ⟶ N) : adj.homEquiv X (e.obj N) (e.map g) = t N (w ≫ g) := by
    rw [adj.homEquiv_unit, ← hw, ht, ht, e.map_comp, c.map_comp, Category.assoc]
  let f : (X ⟶ N) →ₗ[R] (X ⟶ N) :=
    { toFun := fun g => w ≫ g
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := hR w }
  have hf : Function.Injective f := fun g g' hg => (t N).injective (by
    rw [ht, ht, (adj.homEquiv X (e.obj N)).injective
      ((he g).trans ((congrArg (t N) hg).trans (he g').symm))])
  refine (Function.Bijective.of_comp_iff' (adj.homEquiv X (e.obj N)).bijective _).1 ?_
  rw [show adj.homEquiv X (e.obj N) ∘ e.map = t N ∘ f from funext he]
  exact (t N).bijective.comp ⟨hf, IsArtinian.surjective_of_injective_endomorphism f hf⟩

end CategoryTheory.Functor
