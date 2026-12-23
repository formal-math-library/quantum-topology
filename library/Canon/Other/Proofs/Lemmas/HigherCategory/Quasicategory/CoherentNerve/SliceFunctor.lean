import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceFactor

/-!
# Simplicial functors fully faithful on some objects

A simplicial functor gives a map of coherent nerves and of slices over vertices. If it is
injective on some objects and on the mapping spaces between them, it is injective on the simplices
with these objects, and reaches those whose maps are images, so also on the corresponding parts of
slices; if it is bijective on these mapping spaces, it reaches all simplices with such objects.

## Main definitions

* `Canon.coherentNerve.ofFunctor`
* `Canon.coherentNerve.sliceMap`
* `Canon.coherentNerve.IsFaithfulOn`, `Canon.coherentNerve.IsFullyFaithfulOn`

## Main results

* `Canon.coherentNerve.IsFullyFaithfulOn.sliceMap_injOn`
* `Canon.coherentNerve.IsFullyFaithfulOn.exists_sliceMap_eq`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.coherentNerve

variable {C C' : Type} [EnrichedCategory SSet.{0} C] [EnrichedCategory SSet.{0} C']
  (G : EnrichedFunctor SSet.{0} (ForgetEnrichment SSet.{0} C) (ForgetEnrichment SSet.{0} C'))
  {m : SimplexCategoryᵒᵖ}

/-- The map of coherent nerves of a simplicial functor. -/
noncomputable def ofFunctor :
    SimplicialNerve (ForgetEnrichment SSet.{0} C) ⟶
      SimplicialNerve (ForgetEnrichment SSet.{0} C') where
  app _ := ↾fun σ ↦ σ.comp SSet.{0} G
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The object to which a simplicial functor sends an object. -/
abbrev objMap (X : C) : C' :=
  ForgetEnrichment.to SSet.{0} (G.obj (ForgetEnrichment.of SSet.{0} X))

/-- The simplex of maps to which a simplicial functor sends a simplex of maps. -/
abbrev homMap {X Y : C} {L : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{0}] Y).obj L) :
    (objMap G X ⟶[SSet.{0}] objMap G Y).obj L :=
  (G.map (ForgetEnrichment.of SSet.{0} X) (ForgetEnrichment.of SSet.{0} Y)).app L f

/-- The map of slices over a vertex of a simplicial functor. -/
noncomputable def sliceMap (v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)) :
    SSet.overVertex v ⟶ SSet.overVertex ((ofFunctor G).app _ v) where
  app _ := ↾fun σ ↦ ⟨(ofFunctor G).app _ σ.1,
    (NatTrans.naturality_apply (ofFunctor G) _ σ.1).symm.trans
      (congrArg ((ofFunctor G).app _) σ.2)⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- A simplicial functor injective on the objects with a property and on the simplices of maps
between them. -/
structure IsFaithfulOn (Q : C → Prop) : Prop where
  inj : ∀ {X Y : C}, Q X → Q Y → objMap G X = objMap G Y → X = Y
  injective : ∀ {X Y : C}, Q X → Q Y → ∀ L : SimplexCategoryᵒᵖ,
    Function.Injective (homMap G : (X ⟶[SSet.{0}] Y).obj L → _)

/-- A simplicial functor injective on the objects with a property and bijective on the simplices
of maps between them. -/
structure IsFullyFaithfulOn (Q : C → Prop) : Prop where
  inj : ∀ {X Y : C}, Q X → Q Y → objMap G X = objMap G Y → X = Y
  bijective : ∀ {X Y : C}, Q X → Q Y → ∀ L : SimplexCategoryᵒᵖ,
    Function.Bijective (homMap G : (X ⟶[SSet.{0}] Y).obj L → _)

namespace IsFaithfulOn

variable {G} {Q : C → Prop} (hG : IsFaithfulOn G Q)

include hG

/-- On simplices with such objects the map of coherent nerves is injective. -/
theorem ofFunctor_injOn {σ τ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m}
    (hσ : ∀ x, Q (objAt σ x)) (hτ : ∀ x, Q (objAt τ x))
    (h : (ofFunctor G).app m σ = (ofFunctor G).app m τ) : σ = τ := by
  obtain ⟨o, f, _, _⟩ := σ
  obtain ⟨o', f', _, _⟩ := τ
  obtain rfl : o = o' := funext fun x ↦
    hG.inj (hσ x) (hτ x) (congrArg (fun s ↦ objAt s x) h)
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ (Category.comp_id _).trans
    (NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  refine hG.injective (hσ x) (hσ y) L ?_
  have key : ∀ s s' : (SimplicialNerve (ForgetEnrichment SSet.{0} C')).obj m, s = s' →
      HEq ((s.map x y).app L p) ((s'.map x y).app L p) := by
    rintro s _ rfl
    exact HEq.rfl
  exact eq_of_heq (key _ _ h)

/-- Every simplex whose objects are images of such objects and whose maps are images of maps
between them comes from one with such objects. -/
theorem exists_ofFunctor_eq {τ : (SimplicialNerve (ForgetEnrichment SSet.{0} C')).obj m}
    (hτ : ∀ x, ∃ B, Q B ∧ objMap G B = objAt τ x)
    (hmap : ∀ {X Y : C} {x y} (L : SimplexCategoryᵒᵖ) (p : (nerve (x ⟶ y)).obj L), Q X → Q Y →
      objMap G X = objAt τ x → objMap G Y = objAt τ y →
        ∃ f : (X ⟶[SSet.{0}] Y).obj L, homMap G f ≍ (τ.map x y).app L p) :
    ∃ σ, (∀ x, Q (objAt σ x)) ∧ (ofFunctor G).app m σ = τ := by
  obtain ⟨o, f, hid, hcomp⟩ := τ
  choose a ha ha' using hτ
  obtain rfl : (fun x ↦ G.obj (ForgetEnrichment.of SSet.{0} (a x))) = o := funext fun x ↦ ha' x
  choose g hg using fun x y L p ↦
    hmap (x := x) (y := y) L p (ha x) (ha y) rfl rfl
  replace hg := fun x y L p ↦ eq_of_heq (hg x y L p)
  let σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m :=
    { obj := fun x ↦ ForgetEnrichment.of SSet.{0} (a x)
      map := fun x y ↦
        { app := fun L ↦ ↾fun p ↦ g x y L p
          naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
            refine hG.injective (ha x) (ha y) L' ((hg x y L' _).trans ?_)
            refine Eq.trans ?_ (NatTrans.naturality_apply (G.map _ _) u _).symm
            exact (NatTrans.naturality_apply (f x y) u p).trans
              (congrArg _ (hg x y L _).symm) }
      map_id := fun x ↦ NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        refine hG.injective (ha x) (ha x) L ((hg x x L _).trans ?_)
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hid x) L) p).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id _) L) p).symm)
      map_comp := fun x y z ↦ NatTrans.ext (funext fun L ↦
        ConcreteCategory.hom_ext _ _ fun p ↦ by
          refine hG.injective (ha x) (ha z) L ((hg x z L _).trans ?_)
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hcomp x y z) L) p).trans ?_
          let q : ((a x ⟶[SSet.{0}] a y) ⊗ (a y ⟶[SSet.{0}] a z)).obj L :=
            (g x y L p.1, g y z L p.2)
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp
            (ForgetEnrichment.of SSet.{0} (a x)) (ForgetEnrichment.of SSet.{0} (a y))
            (ForgetEnrichment.of SSet.{0} (a z))) L) q).symm
          exact congrArg₂ compAt (hg x y L _).symm (hg y z L _).symm) }
  exact ⟨σ, ha, EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ (Category.comp_id _).trans
    (NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ hg x y L _))⟩

variable {v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}

/-- On simplices of the slice with such objects the map of slices is injective. -/
theorem sliceMap_injOn {σ τ : (SSet.overVertex v).obj m}
    (hσ : ∀ x, Q (objAt σ.1 x)) (hτ : ∀ x, Q (objAt τ.1 x))
    (h : (sliceMap G v).app m σ = (sliceMap G v).app m τ) : σ = τ :=
  Subtype.ext (hG.ofFunctor_injOn hσ hτ (congrArg Subtype.val h))

/-- Every simplex of the slice over the image whose objects and maps are images comes from the
slice. -/
theorem exists_sliceMap_eq (hv : Q (point v)) {τ : (SSet.overVertex ((ofFunctor G).app _ v)).obj m}
    (hτ : ∀ x, ∃ B, Q B ∧ objMap G B = objAt τ.1 x)
    (hmap : ∀ {X Y : C} {x y} (L : SimplexCategoryᵒᵖ) (p : (nerve (x ⟶ y)).obj L), Q X → Q Y →
      objMap G X = objAt τ.1 x → objMap G Y = objAt τ.1 y →
        ∃ f : (X ⟶[SSet.{0}] Y).obj L, homMap G f ≍ (τ.1.map x y).app L p) :
    ∃ σ, (∀ x, Q (objAt σ.1 x)) ∧ (sliceMap G v).app m σ = τ := by
  obtain ⟨σ, hσ, e⟩ := hG.exists_ofFunctor_eq hτ hmap
  refine ⟨⟨σ, hG.ofFunctor_injOn (fun _ ↦ hσ _) (fun x ↦ ?_) ?_⟩, hσ, Subtype.ext e⟩
  · obtain ⟨⟨i⟩⟩ := x
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hv
  · exact (NatTrans.naturality_apply (ofFunctor G) _ σ).trans ((congrArg _ e).trans τ.2)

end IsFaithfulOn

namespace IsFullyFaithfulOn

variable {G} {Q : C → Prop} (hG : IsFullyFaithfulOn G Q)

include hG

theorem isFaithfulOn : IsFaithfulOn G Q :=
  ⟨hG.inj, fun hX hY L ↦ (hG.bijective hX hY L).1⟩

variable {v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}

/-- Every simplex of the slice over the image whose objects are images comes from the slice. -/
theorem exists_sliceMap_eq (hv : Q (point v)) {τ : (SSet.overVertex ((ofFunctor G).app _ v)).obj m}
    (hτ : ∀ x, ∃ B, Q B ∧ objMap G B = objAt τ.1 x) :
    ∃ σ, (∀ x, Q (objAt σ.1 x)) ∧ (sliceMap G v).app m σ = τ :=
  hG.isFaithfulOn.exists_sliceMap_eq hv hτ fun {X Y x y} L p hX hY eX eY ↦ by
    have key : ∀ {A B : C'} (_ : objMap G X = A) (_ : objMap G Y = B)
        (q : (A ⟶[SSet.{0}] B).obj L), ∃ f : (X ⟶[SSet.{0}] Y).obj L, homMap G f ≍ q := by
      rintro A B rfl rfl q
      obtain ⟨f, hf⟩ := (hG.bijective hX hY L).2 q
      exact ⟨f, heq_of_eq hf⟩
    exact key eX eY _

/-- On simplices of the slice with such objects the map of slices is injective. -/
theorem sliceMap_injOn {σ τ : (SSet.overVertex v).obj m}
    (hσ : ∀ x, Q (objAt σ.1 x)) (hτ : ∀ x, Q (objAt τ.1 x))
    (h : (sliceMap G v).app m σ = (sliceMap G v).app m τ) : σ = τ :=
  hG.isFaithfulOn.sliceMap_injOn hσ hτ h

end IsFullyFaithfulOn

end Canon.coherentNerve
