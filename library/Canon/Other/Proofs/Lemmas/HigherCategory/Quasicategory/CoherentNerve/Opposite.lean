import Canon.Other.Proofs.HigherCategory.Quasicategory.CoherentNerveMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SlicePart
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.CategoryTheory.Enriched.Opposite

/-!
# Coherent nerves of opposite categories

Reversing the vertices carries the paths of a simplex to those of the reversed one with the same
inclusions, so the coherent nerve of the opposite of a simplicial category is the opposite
simplicial set of its coherent nerve, without reversing the simplices of the spaces of maps.

## Main definitions

* `Canon.coherentNerve.opIso`
* `Canon.CoherentInclusion.op`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.coherentNerve

/-- An index counted from the other end. -/
def revIndex {k : ℕ} (t : ULift.{0} (Fin (k + 1))) : ULift.{0} (Fin (k + 1)) :=
  ⟨t.down.rev⟩

/-- A vertex with the vertices counted from the other end. -/
def revVertex {k : ℕ} (x : SimplicialThickening (ULift.{0} (Fin (k + 1)))) :
    SimplicialThickening (ULift.{0} (Fin (k + 1))) :=
  ⟨⟨x.as.down.rev⟩⟩

@[simp]
theorem revVertex_revVertex {k : ℕ} (x : SimplicialThickening (ULift.{0} (Fin (k + 1)))) :
    revVertex (revVertex x) = x := by
  obtain ⟨⟨x⟩⟩ := x
  simp [revVertex, Fin.rev_rev]

/-- Two chains of paths with the same sets are the same. -/
theorem chain_heq {J : Type} [LinearOrder J] {x y x' y' : SimplicialThickening J} (hx : x = x')
    (hy : y = y') {L : SimplexCategoryᵒᵖ} {p : (nerve (x ⟶ y)).obj L}
    {p' : (nerve (x' ⟶ y')).obj L} (h : ∀ j, (p.obj j).I = (p'.obj j).I) : p ≍ p' := by
  subst hx hy
  refine heq_of_eq (CategoryTheory.Functor.ext
    (fun j ↦ SimplicialThickening.hom_ext _ _ _ _ fun t ↦ by rw [h j]) fun _ _ _ ↦ ?_)
  exact (subsingleton_pathHom _ _).elim _ _

/-- The paths between reversed vertices. -/
def revPath {k : ℕ} (x y : SimplicialThickening (ULift.{0} (Fin (k + 1)))) :
    (x ⟶ y) ⥤ (revVertex y ⟶ revVertex x) where
  obj p :=
    { I := revIndex '' p.I
      left := Set.mem_image_of_mem _ p.right
      right := Set.mem_image_of_mem _ p.left
      left_le := by
        rintro _ ⟨t, ht, rfl⟩
        exact Fin.rev_le_rev.2 (p.le_right t ht)
      le_right := by
        rintro _ ⟨t, ht, rfl⟩
        exact Fin.rev_le_rev.2 (p.left_le t ht) }
  map f := ⟨⟨⟨Set.image_mono f.1.1.1⟩⟩⟩

variable {C : Type u} [EnrichedCategory SSet.{0} C] {m : SimplexCategoryᵒᵖ}

/-- A simplex of the coherent nerve, reversed, as one of that of the opposite category. -/
noncomputable def reverse (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} Cᵒᵖ)).obj m where
  obj x := ForgetEnrichment.of SSet.{0}
    (op (ForgetEnrichment.to SSet.{0} (σ.obj (revVertex x))))
  map x y := nerveMap (revPath x y) ≫ σ.map (revVertex y) (revVertex x)
  map_id x := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Eq.trans (congrArg ((σ.map (revVertex x) (revVertex x)).app L) ?_)
      (congr_arg (fun F ↦ F.app L z) (σ.map_id (revVertex x)))
    exact eq_of_heq (chain_heq rfl rfl fun j ↦ Set.image_singleton))
  map_comp x y z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Eq.trans (congrArg ((σ.map (revVertex z) (revVertex x)).app L) ?_)
      (congr_arg (fun F ↦ F.app L ((nerveMap (revPath y z)).app L p.2,
        (nerveMap (revPath x y)).app L p.1)) (σ.map_comp (revVertex z) (revVertex y) (revVertex x)))
    exact eq_of_heq (chain_heq rfl rfl fun j ↦ (Set.image_union _ _ _).trans (Set.union_comm _ _)))

/-- A simplex of the coherent nerve of the opposite category, reversed. -/
noncomputable def unreverse (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} Cᵒᵖ)).obj m) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m where
  obj x := ForgetEnrichment.of SSet.{0}
    (ForgetEnrichment.to SSet.{0} (σ.obj (revVertex x))).unop
  map x y := nerveMap (revPath x y) ≫ σ.map (revVertex y) (revVertex x)
  map_id x := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Eq.trans (congrArg ((σ.map (revVertex x) (revVertex x)).app L) ?_)
      (congr_arg (fun F ↦ F.app L z) (σ.map_id (revVertex x)))
    exact eq_of_heq (chain_heq rfl rfl fun j ↦ Set.image_singleton))
  map_comp x y z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Eq.trans (congrArg ((σ.map (revVertex z) (revVertex x)).app L) ?_)
      (congr_arg (fun F ↦ F.app L ((nerveMap (revPath y z)).app L p.2,
        (nerveMap (revPath x y)).app L p.1)) (σ.map_comp (revVertex z) (revVertex y) (revVertex x)))
    exact eq_of_heq (chain_heq rfl rfl fun j ↦ (Set.image_union _ _ _).trans (Set.union_comm _ _)))

/-- The maps of a simplex depend only on the ends and the sets of a chain of paths. -/
theorem map_heq (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    {x y x' y' : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))} (hx : x = x')
    (hy : y = y') {L : SimplexCategoryᵒᵖ} {p : (nerve (x ⟶ y)).obj L}
    {p' : (nerve (x' ⟶ y')).obj L} (h : ∀ j, (p.obj j).I = (p'.obj j).I) :
    (σ.map x y).app L p ≍ (σ.map x' y').app L p' := by
  subst hx hy
  rw [eq_of_heq (chain_heq rfl rfl h)]

theorem revImage_revImage {k : ℕ} (s : Set (ULift.{0} (Fin (k + 1)))) :
    revIndex '' (revIndex '' s) = s := by
  simp [Set.image_image, revIndex, Fin.rev_rev]

theorem unreverse_reverse (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m) :
    unreverse (reverse σ) = σ :=
  simplex_hext (fun x ↦ congrArg (objAt σ) (revVertex_revVertex x)) fun x y _ _ ↦
    map_heq σ (revVertex_revVertex x) (revVertex_revVertex y) fun _ ↦ revImage_revImage _

theorem reverse_unreverse (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} Cᵒᵖ)).obj m) :
    reverse (unreverse σ) = σ :=
  simplex_hext (fun x ↦ congrArg (objAt σ) (revVertex_revVertex x)) fun x y _ _ ↦
    map_heq σ (revVertex_revVertex x) (revVertex_revVertex y) fun _ ↦ revImage_revImage _

/-- Reversal carries faces and degeneracies to the reversed ones. -/
theorem unreverse_map {m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} Cᵒᵖ)).obj m) :
    unreverse ((SimplicialNerve (ForgetEnrichment SSet.{0} Cᵒᵖ)).map g σ) =
      (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
        (SimplexCategory.rev.map g.unop).op (unreverse σ) := by
  have hv : ∀ x : SimplicialThickening (ULift.{0} (Fin (m'.unop.len + 1))),
      (⟨g.unop.toOrderHom.uliftMap (revVertex x).as⟩ :
          SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))) =
        revVertex ⟨(SimplexCategory.rev.map g.unop).toOrderHom.uliftMap x.as⟩ := fun x ↦
    congrArg (fun t ↦ (⟨⟨t⟩⟩ : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))))
      (Fin.rev_rev _).symm
  refine simplex_hext (fun x ↦ congrArg (fun z ↦ (objAt σ z).unop) (hv x)) fun x y L p ↦ ?_
  refine map_heq σ (hv y) (hv x) fun j ↦ ?_
  show g.unop.toOrderHom.uliftMap '' (revIndex '' (p.obj j).I) =
    revIndex '' ((SimplexCategory.rev.map g.unop).toOrderHom.uliftMap '' (p.obj j).I)
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun t _ ↦ congrArg ULift.up (Fin.rev_rev _).symm

/-- The coherent nerve of the opposite category is the opposite simplicial set. -/
noncomputable def opIso (C : Type u) [EnrichedCategory SSet.{0} C] :
    SimplicialNerve (ForgetEnrichment SSet.{0} Cᵒᵖ) ≅
      (SimplicialNerve (ForgetEnrichment SSet.{0} C)).op where
  hom :=
    { app := fun m ↦ ↾fun σ ↦ SSet.opObjEquiv.symm (unreverse σ)
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ unreverse_map g σ }
  inv :=
    { app := fun m ↦ ↾fun σ ↦ reverse (SSet.opObjEquiv σ)
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        refine (reverse_unreverse _).symm.trans ?_ |>.symm
        exact congrArg reverse ((unreverse_map g _).trans (congrArg _ (unreverse_reverse _))) }
  hom_inv_id := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ reverse_unreverse σ
  inv_hom_id := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ unreverse_reverse σ

end Canon.coherentNerve

namespace Canon.CoherentInclusion

variable {C : Type} [EnrichedCategory SSet.{0} C] {D : Type} [Category.{0} D]

/-- The simplicial functor of opposite categories. -/
def op (G : CoherentInclusion C D) : CoherentInclusion Cᵒᵖ Dᵒᵖ where
  obj x := Opposite.op (G.obj x.unop)
  map f L := G.map f.unop L
  map_restrict f _ _ u := G.map_restrict f.unop u
  map_id x L := G.map_id x.unop L
  map_comp f g L := G.map_comp g.unop f.unop L

end Canon.CoherentInclusion
