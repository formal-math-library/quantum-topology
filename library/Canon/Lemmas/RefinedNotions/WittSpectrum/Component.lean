import Canon.Lemmas.HigherCat.FullSubcomplexComparison
import Canon.Lemmas.InfinityCat.MeetAlgebra
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.MapSpace

/-!
# Maps of superspaces to a union of path components

The simplices of a superspace on chosen vertices form a superspace.  Homotopy classes of maps to a
superspace `V` that is equivalent to some path components of `W` are those of the maps to `W` that
take vertices to these components.

## Main definition

* `RefinedNotions.fullPart`: the part of a superspace on chosen vertices.

## Main results

* `RefinedNotions.injective_mapπ₀_of_liftFull`: maps to `V` are homotopic if they are so in `W`.
* `RefinedNotions.exists_mapπ₀_eq_of_liftFull`: the maps to `W` that are homotopic to one to `V`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion InfinityCat

universe u

namespace RefinedNotions

/-- The simplicial group `Bℤ/2` has one vertex. -/
theorem eq_oneApp (z : BZTwo.{u}.X _⦋0⦌) : z = oneApp BZTwo.{u}.X (op ⦋0⦌) :=
  ComposableArrows.ext₀ (Subsingleton.elim (α := PUnit) _ _)

/-- Fermion parity preserves the simplices on chosen vertices. -/
theorem smulApp_mem_fullSubcomplex (W : Superspace.{u}) (T : Set (W.X _⦋0⦌))
    {n : SimplexCategoryᵒᵖ} (z : BZTwo.{u}.X.obj n) {x : W.X.obj n}
    (hx : x ∈ (fullSubcomplex W.X T).obj n) :
    smulApp BZTwo.{u}.X W.X z x ∈ (fullSubcomplex W.X T).obj n := fun v => by
  have h : W.X.map v.op (smulApp BZTwo.X W.X z x) = W.X.map v.op x := by
    rw [map_smulApp, eq_oneApp (BZTwo.X.map v.op z), oneApp_smulApp]
  exact Set.mem_of_eq_of_mem h (hx v)

/-- The part of a superspace on chosen vertices. -/
noncomputable def fullPart (W : Superspace.{u}) (T : Set (W.X _⦋0⦌)) : Superspace.{u} where
  X := (fullSubcomplex W.X T).toSSet
  mod :=
    { smul :=
        { app := fun n => ↾fun p => ⟨smulApp BZTwo.{u}.X W.X p.1 p.2.1,
            smulApp_mem_fullSubcomplex W T p.1 p.2.2⟩
          naturality := fun n m θ => by
            ext p
            exact Subtype.ext (map_smulApp BZTwo.X W.X θ p.1 p.2.1).symm }
      one_smul := by
        ext n p
        exact Subtype.ext (oneApp_smulApp BZTwo.X W.X p.2.1)
      mul_smul := by
        ext n p
        exact Subtype.ext (mulApp_smulApp BZTwo.X W.X p.1.1 p.1.2 p.2.1) }

/-- The inclusion of the part on chosen vertices. -/
noncomputable def fullPartι (W : Superspace.{u}) (T : Set (W.X _⦋0⦌)) : fullPart W T ⟶ W :=
  { hom := (fullSubcomplex W.X T).ι
    isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => rfl }

section

variable {X W : Superspace.{u}} [SSet.KanComplex W.X] {T : Set (W.X _⦋0⦌)}

instance : SSet.KanComplex (fullPart W T).X := kanComplex_fullSubcomplex T

/-- An equivariant map, or a simplex of such maps, with values on chosen vertices. -/
noncomputable def codRestrict {n : SimplexCategoryᵒᵖ} (a : (Superspace.mapSpace X W).obj n)
    (h : ∀ c b p, a.1.app c b p ∈ (fullSubcomplex W.X T).obj c) :
    (Superspace.mapSpace X (fullPart W T)).obj n :=
  ⟨{ app := fun c b => ↾fun p => ⟨a.1.app c b p, h c b p⟩
     naturality := fun {c d} θ b => by
      ext p
      exact Subtype.ext (congrArg (fun f => f p) (a.1.naturality θ b)) },
    fun c b z p => Subtype.ext (a.2 c b z p)⟩

/-- The values lie on chosen vertices if those on vertices do. -/
theorem mem_of_vertices {n : SimplexCategoryᵒᵖ} {a : (Superspace.mapSpace X W).obj n}
    (h : ∀ (u : n ⟶ op ⦋0⦌) p, a.1.app (op ⦋0⦌) u p ∈ T) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (p) :
    a.1.app c b p ∈ (fullSubcomplex W.X T).obj c := fun v =>
  Set.mem_of_eq_of_mem (ihom_app_map a.1 b v.op p).symm (h _ _)

/-- The vertices of an edge are its two faces. -/
theorem eq_δ_or (u : op ⦋1⦌ ⟶ op ⦋0⦌) :
    u = (SimplexCategory.δ (1 : Fin 2)).op ≫ 𝟙 _ ∨
      u = (SimplexCategory.δ (0 : Fin 2)).op ≫ 𝟙 _ := by
  have h (i : Fin 2) (hi : u.unop.toOrderHom 0 = (SimplexCategory.δ i).toOrderHom 0) :
      u = (SimplexCategory.δ i).op ≫ 𝟙 _ := by
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_)))
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hi
  generalize u.unop.toOrderHom 0 = k at h
  match k with
  | 0 => exact .inl (h 1 rfl)
  | 1 => exact .inr (h 0 rfl)

/-- Maps to a part on chosen vertices are homotopic if they are so in the superspace. -/
theorem injective_mapπ₀_fullPartι :
    Function.Injective (SSet.mapπ₀ (Superspace.mapSpacePost X (fullPartι W T))) := by
  have := FurtherProofs.kanComplex_mapSpace X (Y := W)
  intro a b h
  induction a with | mk a
  induction b with | mk b
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  have he (u : op ⦋1⦌ ⟶ op ⦋0⦌) (p) : e.edge.1.app (op ⦋0⦌) u p ∈ T := by
    obtain rfl | rfl := eq_δ_or u
    · exact Set.mem_of_eq_of_mem (congrArg (fun f => f.1.app (op ⦋0⦌) (𝟙 _) p) e.src_eq)
        ((vertex_mem_fullSubcomplex_iff _).1 (a.1.app (op ⦋0⦌) (𝟙 _) p).2)
    · exact Set.mem_of_eq_of_mem (congrArg (fun f => f.1.app (op ⦋0⦌) (𝟙 _) p) e.tgt_eq)
        ((vertex_mem_fullSubcomplex_iff _).1 (b.1.app (op ⦋0⦌) (𝟙 _) p).2)
  have hinj : Function.Injective
      ((Superspace.mapSpacePost X (fullPartι W T)).app (op ⦋0⦌)) := fun f g hfg => by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact Subtype.ext (congrArg (fun f => f.1.app c b p) hfg)
  exact SSet.π₀.sound (SSet.Edge.mk (codRestrict e.edge (mem_of_vertices he))
    (hinj e.src_eq) (hinj e.tgt_eq))

end

/-! ### Maps to the components that a map reaches -/

section

variable {V W : Superspace.{u}} [SSet.KanComplex V.X] [SSet.KanComplex W.X] (j : V ⟶ W)

/-- A map of superspaces as one to the path components that it reaches. -/
noncomputable def toReached : V ⟶ fullPart W (reached j.hom) :=
  { hom := liftFull j.hom (app_mem_reached j.hom)
    isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun n z x =>
      Subtype.ext ((isModHom_iff_smulApp _ _ _ _).1 j.isModHom n z x) }

variable {j} (hj : IsWeakEquivalence (liftFull j.hom (app_mem_reached j.hom))) (X : Superspace.{u})

include hj

/-- Maps to `V` are homotopic if they are so in `W`. -/
theorem injective_mapπ₀_of_liftFull :
    Function.Injective (SSet.mapπ₀ (Superspace.mapSpacePost X j)) := by
  have h := (FurtherProofs.isWeakEquivalence_mapSpacePost X (toReached j) hj).bijective_mapπ₀.1
  intro a b hab
  refine h (injective_mapπ₀_fullPartι ?_)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply]
  exact hab

/-- A map to `W` whose vertices lie in components that `V` reaches is homotopic to one to `V`. -/
theorem exists_mapπ₀_eq_of_liftFull {a : (Superspace.mapSpace X W) _⦋0⦌}
    (ha : ∀ p, a.1.app (op ⦋0⦌) (𝟙 _) p ∈ reached j.hom) :
    ∃ b, SSet.mapπ₀ (Superspace.mapSpacePost X j) b = SSet.π₀.mk a := by
  have h (u : op ⦋0⦌ ⟶ op ⦋0⦌) (p) : a.1.app (op ⦋0⦌) u p ∈ reached j.hom := by
    obtain rfl : u = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    exact ha p
  obtain ⟨b, hb⟩ :=
    (FurtherProofs.isWeakEquivalence_mapSpacePost X (toReached j) hj).bijective_mapπ₀.2
      (SSet.π₀.mk (codRestrict a (mem_of_vertices h)))
  refine ⟨b, ?_⟩
  have h2 := congrArg (SSet.mapπ₀ (Superspace.mapSpacePost X (fullPartι W _))) hb
  rw [← SSet.mapπ₀_comp_apply] at h2
  exact h2

end

end RefinedNotions
