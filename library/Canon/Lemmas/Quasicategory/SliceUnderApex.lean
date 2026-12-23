import Canon.AlgebraicTopology.Quasicategory.JoinSlice
import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# The apex of a cocone in the slice `C_{p/}`

For a map `p : K ⟶ C` of simplicial sets, the slice `SSet.sliceUnder p` of cocones on `p` has a
forgetful map to `C`, which sends a cocone to its apex and an `n`-simplex `K ⋆ Δⁿ ⟶ C` to its
restriction to `Δⁿ`. This file defines that map, identifies the apex of a cocone with the common
target of its legs, and shows that over an empty diagram the map is an isomorphism, so that a
cocone on the empty diagram is an initial vertex of the slice exactly when its apex is an initial
vertex of `C`.

## Main results

* `SSet.sliceUnder.apexMap`, `SSet.sliceUnder.apex`: the forgetful map `C_{p/} ⟶ C` and the apex
  of a cocone.
* `SSet.sliceUnder.δ_zero_leg`: the legs of a cocone end at its apex.
* `SSet.sliceUnder.isIso_apexMap`: for `K` initial, the forgetful map is an isomorphism.
* `SSet.sliceUnder.isHomInitial_iff_apex`: for `K` initial, a cocone is an initial vertex of
  the slice exactly when its apex is an initial vertex of `C`.
-/

universe u

namespace SSet

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl inr)

/-- An edge from `x` to `y` gives a vertex of the mapping space `Map(x, y)`. -/
theorem nonempty_homSpace_of_edge {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    Nonempty ((homSpace X x y) _⦋0⦌) := by
  obtain ⟨k, -⟩ := exists_homSpaceCylinder_eq (Z := Δ[0]) (x := x) (y := y)
    (CartesianMonoidalCategory.fst _ _ ≫ yonedaEquiv.symm e.edge)
    (by rw [CartesianMonoidalCategory.lift_fst_assoc, const_comp,
      Edge.yonedaEquiv_symm_app_zero])
    (by rw [CartesianMonoidalCategory.lift_fst_assoc, const_comp,
      Edge.yonedaEquiv_symm_app_one])
  exact ⟨yonedaEquiv k⟩

/-- An initial vertex has an edge to every vertex. -/
theorem IsHomInitial.nonempty_edge {X : SSet.{u}} {x : X _⦋0⦌} (h : IsHomInitial X x)
    (y : X _⦋0⦌) : Nonempty (Edge x y) :=
  (nonempty_hom_of_trivialFibrations_toUnit (h y)).elim fun v ↦ nonempty_edge_of_homSpace _ _ _ v

/-- An edge of the simplex `Δ[n]` goes up: its source is at most its target. -/
theorem stdSimplex_edge_le {n : ℕ} {x y : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge x y) :
    x 0 ≤ y 0 := by
  have hx : e.edge 0 = x 0 :=
    (show e.edge 0 = ((Δ[n] : SSet.{u}).δ 1 e.edge) 0 from rfl).trans
      (congrArg (fun z : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ z 0) e.src_eq)
  have hy : e.edge 1 = y 0 :=
    (show e.edge 1 = ((Δ[n] : SSet.{u}).δ 0 e.edge) 0 from rfl).trans
      (congrArg (fun z : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ z 0) e.tgt_eq)
  exact hx ▸ hy ▸ stdSimplex.monotone_apply e.edge (Fin.zero_le 1)

namespace sliceUnder

variable {K C : SSet.{u}}

/-- The forgetful map `C_{p/} ⟶ C`: it sends a cocone on `p` to its apex, and an `n`-simplex
`K ⋆ Δⁿ ⟶ C` of the slice to its restriction to `Δⁿ` (the component of the family at the
augmentation). -/
noncomputable def apexMap (p : K ⟶ C) : sliceUnder p ⟶ C where
  app _ := ↾fun s ↦ s.1.app (op WithInitial.star) (Types.terminalIso.inv PUnit.unit)
  naturality _ _ _ := rfl

/-- The apex of a cocone on `p`: the vertex of `C` under the forgetful map `C_{p/} ⟶ C`. -/
noncomputable def apex {p : K ⟶ C} (c : (sliceUnder p) _⦋0⦌) : C _⦋0⦌ :=
  (apexMap p).app _ c

/-- The legs of a cocone end at its apex: the leg at a vertex `σ` of `K` is an edge of `C` whose
target is the apex. -/
theorem δ_zero_leg (p : K ⟶ C) (v : (sliceUnder p) _⦋0⦌) (σ : K _⦋0⦌) :
    C.δ 0 (v.1.app (op (WithInitial.of ⦋0⦌)) σ : C _⦋1⦌) = apex v := by
  change _ = v.1.app (op WithInitial.star) (Types.terminalIso.inv PUnit.unit)
  let g : op (WithInitial.of ⦋0⦌) ⟶ op (WithInitial.star : AugmentedSimplexCategory) :=
    (WithInitial.starInitial.to _).op
  have e : (WithInitial.starInitial.to (WithInitial.of ⦋0⦌) ▷ (WithInitial.of ⦋0⦌) :
      ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.δ 0 := SimplexCategory.Hom.ext_zero_left _ _ rfl
  simp only [SimplicialObject.δ_def]
  rw [← e]
  exact (NatTrans.naturality_apply v.1 g σ).symm.trans
    (congrArg (v.1.app (op WithInitial.star)) (Subsingleton.elim (α := ⊤_ (Type u)) _ _))

/-- The legs of a cocone start on the diagram: the leg at a vertex `σ` of `K` is an edge of `C`
whose source is `p σ`. -/
theorem δ_one_leg (p : K ⟶ C) (v : (sliceUnder p) _⦋0⦌) (σ : K _⦋0⦌) :
    C.δ 1 (v.1.app (op (WithInitial.of ⦋0⦌)) σ : C _⦋1⦌) = p.app _ σ := by
  have e : (inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.δ 1 :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  rw [SimplicialObject.δ_def, ← e]
  exact v.2 (op (WithInitial.of ⦋0⦌)) σ

/-- A simplex of the slice is determined by its apex component once `K` has no simplices. -/
theorem apexMap_app_bijective (hK : IsInitial K) (p : K ⟶ C) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((apexMap p).app n) := by
  have hE : ∀ {m : SimplexCategoryᵒᵖ}, K.obj m → False := fun x ↦
    PEmpty.elim ((hK.to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1})).app _ x)
  constructor
  · intro s t h
    refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
    ext σ
    rcases b with ⟨b | b⟩
    · exact (hE (show K.obj (op b) from σ)).elim
    · exact (congrArg (s.1.app (op WithInitial.star))
        (Subsingleton.elim (α := ⊤_ (Type u)) _ _)).trans
        (h.trans (congrArg (t.1.app (op WithInitial.star))
          (Subsingleton.elim (α := ⊤_ (Type u)) _ _)))
  · intro c
    refine ⟨⟨{ app b := ↾fun σ ↦ (match b, σ with
                   | ⟨.star⟩, _ => c
                   | ⟨.of b⟩, σ => (hE (show K.obj (op b) from σ)).elim)
               naturality := by
                 rintro ⟨b | b⟩ ⟨b' | b'⟩ f <;> ext σ
                 · exact (hE (show K.obj (op b) from σ)).elim
                 · exact (hE (show K.obj (op b) from σ)).elim
                 · exact (show PEmpty from f.unop).elim
                 · obtain rfl : f = 𝟙 _ := rfl
                   simp only [CategoryTheory.Functor.map_id]
                   rfl }, ?_⟩, rfl⟩
    rintro ⟨b | b⟩ σ
    · exact (hE (show K.obj (op b) from σ)).elim
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _

/-- Over an empty diagram the forgetful map `C_{p/} ⟶ C` is an isomorphism: a cocone on the
empty diagram is its apex. -/
theorem isIso_apexMap (hK : IsInitial K) (p : K ⟶ C) : IsIso (apexMap p) := by
  have : ∀ n, IsIso ((apexMap p).app n) := fun n ↦
    (isIso_iff_bijective _).2 (apexMap_app_bijective hK p n)
  exact NatIso.isIso_of_isIso_app _

/-- Over an empty diagram every vertex of `C` is the apex of a cocone. -/
theorem exists_apex_eq (hK : IsInitial K) (p : K ⟶ C) (x : C _⦋0⦌) :
    ∃ c : (sliceUnder p) _⦋0⦌, apex c = x :=
  (apexMap_app_bijective hK p _).2 x

/-- Over an empty diagram a cocone is an initial vertex of the slice exactly when its apex is an
initial vertex of `C`. -/
theorem isHomInitial_iff_apex (hK : IsInitial K) (p : K ⟶ C) (c : (sliceUnder p) _⦋0⦌) :
    IsHomInitial (sliceUnder p) c ↔ IsHomInitial C (apex c) :=
  have := isIso_apexMap hK p
  (isHomInitial_iff_of_iso (asIso (apexMap p)) c).symm

/-- The trivial augmentation of a terminal simplicial set has exactly one element at each object
of `Δ₊`. -/
theorem nonempty_unique_augmentedObj (hC : IsTerminal C) (y : AugmentedSimplexCategoryᵒᵖ) :
    Nonempty (Unique ((equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj C)).obj y)) :=
  match y with
  | op .star => ⟨Types.isTerminalEquivUnique (⊤_ (Type u)) terminalIsTerminal⟩
  | op (.of m) => ⟨Types.isTerminalEquivUnique (C.obj (op m))
      (hC.isTerminalObj ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op m)) C)⟩

/-- Over a terminal simplicial set `C`, the slice of cocones on any diagram has at most one
simplex in each dimension. -/
theorem subsingleton_obj (hC : IsTerminal C) (p : K ⟶ C) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((sliceUnder p).obj n) := by
  refine ⟨fun s t ↦ Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))⟩
  ext σ
  exact (nonempty_unique_augmentedObj hC _).some.instSubsingleton.elim _ _

/-- Over a terminal simplicial set `C`, every diagram has a cocone. -/
theorem nonempty_obj (hC : IsTerminal C) (p : K ⟶ C) : Nonempty ((sliceUnder p) _⦋0⦌) :=
  ⟨⟨{ app b := ↾fun _ ↦ (nonempty_unique_augmentedObj hC _).some.default
      naturality _ _ _ := by
        ext σ
        exact (nonempty_unique_augmentedObj hC _).some.instSubsingleton.elim _ _ },
    fun _ _ ↦ (nonempty_unique_augmentedObj hC _).some.instSubsingleton.elim _ _⟩⟩

/-- Over a terminal simplicial set `C`, every cocone on every diagram is an initial vertex of the
slice of cocones: the slice has one simplex in each dimension. -/
theorem isHomInitial_of_isTerminal (hC : IsTerminal C) (p : K ⟶ C) (c : (sliceUnder p) _⦋0⦌) :
    IsHomInitial (sliceUnder p) c := by
  intro d
  have := subsingleton_obj hC p
  obtain rfl : c = d := Subsingleton.elim _ _
  refine trivialFibrations_toUnit_of_isTerminal_obj (isTerminalHomSpaceOfVertexSeparated
    (fun F G _ ↦ ?_) (const c) (const_app_vertex c _) (const_app_vertex c _))
  ext n a
  exact Subsingleton.elim _ _

end sliceUnder

end SSet
