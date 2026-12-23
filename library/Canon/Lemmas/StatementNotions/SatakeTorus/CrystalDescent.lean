import Canon.LanglandsStatement.SatakeTorus.Crystals

/-!
# Descent along the maps of a crystal

The value of a crystal at the end of a map of points is the base change of the value at its start:
a map out of it is a semilinear map out of the value at the start.  Conversely a family of modules
with this property is a crystal.

## Main results

* `StatementNotions.SatakeTorus.Crystal.existsUnique_desc`: the property of a crystal.
* `StatementNotions.SatakeTorus.isCartesian_of_existsUnique`: the converse.
-/

noncomputable section

universe u w

open CategoryTheory Opposite

namespace StatementNotions.SatakeTorus

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type w}

/-- The reduced quotient of an algebra. -/
abbrev Red (R : CommAlgCat.{u} k) : CommAlgCat.{u} k := (CommAlgCat.nilradicalReduction k).obj R

/-- The map of reduced quotients. -/
abbrev redMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) : Red R ⟶ Red S :=
  (CommAlgCat.nilradicalReduction k).map f

/-- A map to a restriction of scalars becomes an isomorphism after extension of scalars exactly
when semilinear maps factor uniquely through it. -/
theorem isIso_homEquiv_symm_iff {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X : ModuleCat.{u} R} {Y : ModuleCat.{u} S}
    (t : X ⟶ (ModuleCat.restrictScalars φ).obj Y) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).symm t) ↔
      ∀ (P : Type u) [AddCommGroup P] [Module S P] (g : X →ₛₗ[φ] P),
        ∃! L : Y →ₗ[S] P, ∀ x, L (t.hom x) = g x := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ
  let h := (adj.homEquiv _ _).symm t
  have hh : ∀ {P : ModuleCat.{u} S} (L : Y ⟶ P),
      adj.homEquiv _ _ (h ≫ L) = t ≫ (ModuleCat.restrictScalars φ).map L := fun L => by
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  constructor
  · intro hiso P _ _ g
    let g' : X ⟶ (ModuleCat.restrictScalars φ).obj (ModuleCat.of S P) :=
      ModuleCat.ofHom (Y := (ModuleCat.restrictScalars φ).obj (ModuleCat.of S P))
        { toFun := g
          map_add' := map_add g
          map_smul' := fun r x => g.map_smulₛₗ r x }
    have : IsIso h := hiso
    refine ⟨(inv h ≫ (adj.homEquiv _ _).symm g').hom, fun x => ?_, fun L hL => ?_⟩
    · have e := hh (inv h ≫ (adj.homEquiv _ _).symm g')
      rw [IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply] at e
      exact (congrArg (fun u => u.hom x) e).symm
    · have e : ModuleCat.ofHom L = inv h ≫ (adj.homEquiv _ _).symm g' := by
        rw [← cancel_epi h, IsIso.hom_inv_id_assoc, Equiv.eq_symm_apply, hh]
        exact ModuleCat.hom_ext (LinearMap.ext hL)
      exact congrArg ModuleCat.Hom.hom e
  · intro H
    change IsIso h
    have hinj : ∀ {P : ModuleCat.{u} S} (L L' : Y ⟶ P), h ≫ L = h ≫ L' → L = L' := by
      intro P L L' e
      have e' := congrArg (adj.homEquiv _ _) e
      rw [hh, hh] at e'
      let g : X →ₛₗ[φ] P :=
        { toFun := fun x => L'.hom (t.hom x)
          map_add' := fun x x' => by rw [map_add]; exact L'.hom.map_add (t.hom x) (t.hom x')
          map_smul' := fun r x => by
            rw [map_smul]
            exact L'.hom.map_smul (φ r) (t.hom x) }
      exact ModuleCat.hom_ext ((H P g).unique (fun x => congrArg (fun u => u.hom x) e') fun _ => rfl)
    let η := adj.homEquiv _ _ (𝟙 ((ModuleCat.extendScalars φ).obj X))
    let E : ModuleCat.{u} S := (ModuleCat.extendScalars φ).obj X
    let g : X →ₛₗ[φ] E :=
      { toFun := η.hom
        map_add' := map_add η.hom
        map_smul' := fun r x => (η.hom.map_smul r x : _) }
    obtain ⟨L, hL, -⟩ := @H E.carrier E.isAddCommGroup E.isModule g
    let L' : Y ⟶ E := @ModuleCat.ofHom S _ Y E _ _ E.isAddCommGroup E.isModule L
    have hr : h ≫ L' = 𝟙 _ := by
      apply (adj.homEquiv _ _).injective
      rw [hh]
      exact ModuleCat.hom_ext (LinearMap.ext hL)
    exact ⟨L', hr, hinj _ _ (by rw [← Category.assoc, hr, Category.id_comp,
      Category.comp_id])⟩

/-- The map of de Rham points given by a map of algebras. -/
abbrev pointEdge {R S : CommAlgCat.{u} k} {y : F.obj (Red R)} {z : F.obj (Red S)} (f : R ⟶ S)
    (h : F.map (redMap f) y = z) :
    (op (op (Functor.elementsMk _ R y)) : ((DeRhamPoints F)ᵒᵖ)ᵒᵖ) ⟶
      op (op (Functor.elementsMk _ S z)) :=
  (CategoryOfElements.homMk (Functor.elementsMk (CommAlgCat.nilradicalReduction k ⋙ F) R y)
    (Functor.elementsMk _ S z) f h).op.op

namespace Crystal

variable (A : Crystal F) {R S T : CommAlgCat.{u} k} {y : F.obj (Red R)} {z : F.obj (Red S)}
  {z' : F.obj (Red T)}

/-- The map of a point to itself is the identity. -/
theorem transition_id (h : F.map (redMap (𝟙 R)) y = y) (x : A.value R y) :
    A.transition (𝟙 R) h x = x := by
  have := congrArg (fun φ => φ.hom x) (A.obj.map_id (op (op (⟨R, y⟩ : DeRhamPoints F))))
  exact this

/-- The maps between the values compose as the maps of points do. -/
theorem transition_comp (f : R ⟶ S) (g : S ⟶ T) (hf : F.map (redMap f) y = z)
    (hg : F.map (redMap g) z = z') (hfg : F.map (redMap (f ≫ g)) y = z') (x : A.value R y) :
    A.transition (f ≫ g) hfg x = A.transition g hg (A.transition f hf x) :=
  A.obj.map_comp_apply (pointEdge f hf) (pointEdge g hg) x

/-- The map between the values depends on the map of algebras alone. -/
theorem transition_congr {f f' : R ⟶ S} (e : f = f') (h : F.map (redMap f) y = z)
    (h' : F.map (redMap f') y = z) (x : A.value R y) :
    A.transition f h x = A.transition f' h' x := by
  subst e
  rfl

/-- The identification of the values at two equal points. -/
def congr {y z : F.obj (Red R)} (h : y = z) : A.value R y ≃ₗ[R] A.value R z :=
  (eqToIso (congrArg (A.value R) h)).toLinearEquiv

/-- The identification of equal values is the map along the identity. -/
theorem congr_apply {y z : F.obj (Red R)} (h : y = z) (h' : F.map (redMap (𝟙 R)) y = z)
    (x : A.value R y) : A.congr h x = A.transition (𝟙 R) h' x := by
  subst h
  exact (A.transition_id h' x).symm

/-- The identifications of equal values commute with the maps of points. -/
theorem congr_transition {y w : F.obj (Red R)} {z v : F.obj (Red S)} (f : R ⟶ S) (e : y = w)
    (e' : z = v) (h : F.map (redMap f) y = z) (h' : F.map (redMap f) w = v) (x : A.value R y) :
    A.congr e' (A.transition f h x) = A.transition f h' (A.congr e x) := by
  subst e e'
  rfl

/-- A map of crystals commutes with the maps between values. -/
theorem valueMap_transition {B : Crystal F} (φ : A ⟶ B) (f : R ⟶ S)
    (h : F.map (redMap f) y = z) (x : A.value R y) :
    (valueMap φ S z).hom (A.transition f h x) = B.transition f h ((valueMap φ R y).hom x) :=
  PresheafOfModules.naturality_apply φ.hom (pointEdge f h) x

/-- **The value at the end of a map is the base change of that at its start.** -/
theorem existsUnique_desc (f : R ⟶ S) (h : F.map (redMap f) y = z) (P : Type u) [AddCommGroup P]
    [Module S P] (g : A.value R y →ₛₗ[f.hom.toRingHom] P) :
    ∃! L : A.value S z →ₗ[S] P, ∀ x, L (A.transition f h x) = g x :=
  (isIso_homEquiv_symm_iff (R := R) (S := S) f.hom.toRingHom
    (A.obj.map (pointEdge f h))).1 (A.property (pointEdge f h)) P g

/-- The linear map out of the value at the end of a map given by a semilinear map at its start. -/
def desc (f : R ⟶ S) (h : F.map (redMap f) y = z) {P : Type u} [AddCommGroup P] [Module S P]
    (g : A.value R y →ₛₗ[f.hom.toRingHom] P) : A.value S z →ₗ[S] P :=
  (A.existsUnique_desc f h P g).choose

theorem desc_transition (f : R ⟶ S) (h : F.map (redMap f) y = z) {P : Type u} [AddCommGroup P]
    [Module S P] (g : A.value R y →ₛₗ[f.hom.toRingHom] P) (x : A.value R y) :
    A.desc f h g (A.transition f h x) = g x :=
  (A.existsUnique_desc f h P g).choose_spec.1 x

/-- Linear maps out of the value at the end of a map agree when they do on the images. -/
theorem ext_transition (f : R ⟶ S) (h : F.map (redMap f) y = z) {P : Type u} [AddCommGroup P]
    [Module S P] {L L' : A.value S z →ₗ[S] P}
    (hL : ∀ x, L (A.transition f h x) = L' (A.transition f h x)) : L = L' :=
  (A.existsUnique_desc f h P
    { toFun := fun x => L' (A.transition f h x)
      map_add' := fun x x' => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [LinearMap.map_smulₛₗ, map_smul] }).unique hL fun _ => rfl

end Crystal

/-- **A family of modules with the universal property of base change along each map is
cartesian.** -/
theorem isCartesian_of_existsUnique (A : PointModules F)
    (H : ∀ ⦃X Y : ((DeRhamPoints F)ᵒᵖ)ᵒᵖ⦄ (i : X ⟶ Y) (P : Type u) [AddCommGroup P]
      [Module ((pointAlgebra F).obj Y) P] (g : A.obj X →ₛₗ[((pointAlgebra F).map i).hom] P),
      ∃! L : A.obj Y →ₗ[(pointAlgebra F).obj Y] P, ∀ x, L (A.map i x) = g x) :
    IsCartesian F A := fun _ _ i =>
  (isIso_homEquiv_symm_iff ((pointAlgebra F).map i).hom (A.map i)).2 fun P _ _ g => H i P g

end StatementNotions.SatakeTorus

end
