import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.InertMaps
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleComplexesHeart
import Canon.Lemmas.SatakeTheory.ForgetfulFunctor.SemifreeComplex
import Canon.Lemmas.SatakeTheory.GroundLinear.ScalarOrbits
import Canon.Lemmas.SatakeTheory.GroundLinear.UnderlyingMap

/-!
# Homology of the vector spaces beneath a complex

Semifree modules are objects of an infinity-category of modules, where homology in degree zero is a
functor.  A complex of modules over an algebra over a field is a complex of vector spaces, so
isomorphic to a semifree one.  The scalars act on its homology by multiplication, and a cycle has
the class of another one only if they differ by a boundary.

## Main definitions and results

* `SatakeTheory.semifreeHomology R`, with `SatakeTheory.semifreeModule_moduleHomology`;
* `SatakeTheory.vectorComplex k A`: the complexes of vector spaces beneath complexes of `A`-modules.
-/

universe u

open CategoryTheory Opposite InfinityCat DerivedGeometry DerivedGeometry.DGModule Simplicial SSet

namespace SatakeTheory

section Semifree

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The homology in degree zero of semifree modules. -/
noncomputable def semifreeHomology : SemifreeModuleCat R.1.obj ⥤
    ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) where
  obj M := ModuleCat.of _ (M.toDGModule.homology 0)
  map f := ModuleCat.ofHom (homologyMap (R := R.1) f.hom)
  map_id _ := ModuleCat.hom_ext homologyMap_id
  map_comp _ _ := ModuleCat.hom_ext (homologyMap_comp _ _)

/-- Semifree modules, in the infinity-category of modules. -/
noncomputable def semifreeModule : nerve (SemifreeModuleCat R.1.obj) ⟶ moduleCategory R :=
  Subcomplex.lift (nerveMap (semifreeSingle R.1) ≫ constantForms R)
    (range_le_fibre _ (NFin.pt 1) _ (by
      rw [Category.assoc, constantForms_comp_toNFin]
      ext d F
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl))

/-- The homology in the infinity-category of modules is that of semifree modules. -/
theorem semifreeModule_moduleHomology [Algebra ℚ k] :
    semifreeModule R ≫ moduleHomology R = nerveMap (semifreeHomology R) := by
  have h₁ : ∀ e : (nerve (SemifreeModuleCat R.1.obj) : SSet.{u + 1}) _⦋1⦌,
      (semifreeModule R ≫ moduleHomology R).app _ e =
        (nerveMap (semifreeHomology R)).app _ e := fun e => by
    obtain ⟨M, N, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have key : (ComposableArrows.mk₁ f ⋙ semifreeSingle R.1 :
        ComposableArrows (SemifreeOperators R.1) 1) =
          ComposableArrows.mk₁ (chainMapHom (R := R) (homCycleOfHom f.hom)) :=
      ComposableArrows.ext₁ rfl rfl (Eq.trans (Subtype.ext (ModuleTuple.Hom.ext rfl rfl
        fun _ _ => rfl)) ((Category.id_comp _).trans (Category.comp_id _)).symm)
    have h : (semifreeModule R).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (chainMapEdge (R := R) (homCycleOfHom f.hom)).edge :=
      Subtype.ext (congrArg ((constantForms R).app (op ⦋1⦌)) key)
    refine (congrArg ((moduleHomology R).app (op ⦋1⦌)) h).trans
      ((moduleHomology_chainMapEdge (R := R) _).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact CategoryTheory.nerve.hom_ext_of_edges (app_zero_eq_of_app_one_eq _ _ h₁) h₁

end Semifree

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {K L M : ChainComplex (ModuleCat.{u} A) ℤ}

variable (k A) in
/-- The complexes of vector spaces beneath complexes of `A`-modules, as semifree modules. -/
noncomputable def vectorComplex :
    ChainComplex (ModuleCat.{u} A) ℤ ⥤ SemifreeModuleCat (groundSemifree k).1.obj where
  obj K := ActionEntry.underlying (k := k) (.inr K)
  map f := InducedCategory.homMk (underlyingMap f)
  map_id K := InducedCategory.hom_ext (underlyingMap_id K)
  map_comp f g := InducedCategory.hom_ext (underlyingMap_comp f g)

/-- Tuples of one complex of vector spaces. -/
theorem vectorComplex_semifreeSingle : vectorComplex k A ⋙ semifreeSingle (groundAlgebra k) =
    ActionTuple.single k A ⋙ ActionTuple.toComplexes k A := by
  let i : ∀ M : ChainComplex (ModuleCat.{u} A) ℤ, total k M ≅
    (ActionEntry.underlying (k := k) (.inr M)).toDGModule := fun M =>
      ActionEntry.underlyingIso (.inr M)
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun K L f => heq_of_eq (Subtype.ext ?_)
  exact (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl).trans ((familyHom_comp _ _).symm.trans
    (congrArg (familyHom (n := FinPtd.of.{u} 1) (fun _ => (i K).inv) ≫ ·)
      (familyHom_comp (n := FinPtd.of.{u} 1) (fun _ => totalHom f) fun _ => (i L).hom).symm))

/-- **The scalars act on the homology** of a complex of vector spaces by multiplication. -/
theorem semifreeHomology_groundScale (P : SemifreeModuleCat (groundSemifree k).1.obj) (c : k)
    (x : (semifreeHomology (groundSemifree k)).obj P) :
    (semifreeHomology (groundSemifree k)).map
      (InducedCategory.homMk (groundScale P.toDGModule c) : P ⟶ P) x =
        (groundScalars k c • x : (semifreeHomology (groundSemifree k)).obj P) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rfl

attribute [local instance] groundModule in
/-- The scalars on a complex of `A`-modules are those of its complex of vector spaces. -/
theorem vectorComplex_complexScalars (c : k) :
    (vectorComplex k A).map (ActionTuple.complexScalars M c) =
      InducedCategory.homMk (groundScale _ c) := by
  have key : ∀ {P Q : DGModule (groundAlgebra k).obj} (i : P ≅ Q) {f : P ⟶ P},
      (∀ x, f.toLinearMap x = c • x) → i.inv ≫ f ≫ i.hom = groundScale Q c := fun i f hf => by
    rw [Iso.inv_comp_eq]
    exact DGModule.hom_ext fun x => (congrArg i.hom.toLinearMap (hf x)).trans
      (i.hom.toLinearMap.map_smul (show (groundAlgebra k).obj.carrier from c) x)
  exact InducedCategory.hom_ext (key _ (ActionTuple.totalMap_complexScalars M c))

variable (k) in
/-- The class of a cycle in degree zero. -/
noncomputable def vectorClass (y : M.X 0) (hy : M.d 0 (-1) y = 0) :
    (vectorComplex k A ⋙ semifreeHomology (groundSemifree k)).obj M :=
  homologyMap (R := (groundSemifree k).1) (ActionEntry.underlyingIso (k := k) (.inr M)).hom
    (QuotientAddGroup.mk ⟨term M 0 y, ⟨y, rfl⟩, (totalDifferential_term' (by simp) y).trans
      ((congrArg (term M (-1)) hy).trans (map_zero _))⟩ : (total k M).homology 0)

/-- A chain map carries the class of a cycle to that of its value. -/
theorem map_vectorClass (f : L ⟶ M) (y : L.X 0) (hy : L.d 0 (-1) y = 0)
    (hy' : M.d 0 (-1) (f.f 0 y) = 0) :
    (vectorComplex k A ⋙ semifreeHomology (groundSemifree k)).map f (vectorClass k y hy) =
      vectorClass k (f.f 0 y) hy' := by
  have key : ∀ {P P' Q Q' : DGModule (groundAlgebra k).obj} (i : P ≅ P') (j : Q ≅ Q') (g : P ⟶ Q)
      (x : P.homology 0), homologyMap (R := (groundSemifree k).1) (i.inv ≫ g ≫ j.hom)
        (homologyMap (R := (groundSemifree k).1) i.hom x) =
          homologyMap (R := (groundSemifree k).1) j.hom
            (homologyMap (R := (groundSemifree k).1) g x) := fun i j g x => by
    rw [← LinearMap.comp_apply, ← homologyMap_comp, Iso.hom_inv_id_assoc, homologyMap_comp,
      LinearMap.comp_apply]
  exact (key _ _ (totalHom f) _).trans (congrArg (homologyMap (R := (groundSemifree k).1) _)
    (congrArg QuotientAddGroup.mk (Subtype.ext (totalMap_term f 0 y))))

/-- Cycles with the same class differ by a boundary. -/
theorem exists_d_of_vectorClass_eq {y y' : M.X 0} {hy : M.d 0 (-1) y = 0} {hy' : M.d 0 (-1) y' = 0}
    (h : vectorClass k y hy = vectorClass k y' hy') : ∃ w : M.X 1, M.d 1 0 w = y - y' := by
  have key : ∀ {P Q : DGModule (groundAlgebra k).obj} (i : P ≅ Q) {x x' : P.homology 0},
      homologyMap (R := (groundSemifree k).1) i.hom x =
        homologyMap (R := (groundSemifree k).1) i.hom x' → x = x' := fun i x x' h => by
    have := congrArg (homologyMap (R := (groundSemifree k).1) i.inv) h
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← homologyMap_comp, i.hom_inv_id,
      homologyMap_id] at this
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ :=
    (DGModule.mk_eq_zero_iff (M := total k M) _).1 (sub_eq_zero.2 (key _ h))
  exact ⟨w, DirectSum.of_injective (β := fun n => M.X n) 0
    ((totalDifferential_term' (by simp) w).symm.trans
      (hw.trans (map_sub (term M 0) y y').symm))⟩

end SatakeTheory
