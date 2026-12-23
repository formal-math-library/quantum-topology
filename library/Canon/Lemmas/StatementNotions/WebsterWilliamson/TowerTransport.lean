import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedEndomorphisms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulSequence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Resolution

/-!
# Images of Koszul towers

An exact functor takes a tower of triangles over the Koszul complex of a family of endomorphisms of
degree two to one over the Koszul complex of their images.
-/

open CategoryTheory Limits Pretriangulated

namespace StatementNotions.WebsterWilliamson

universe v v' u u'

theorem between_transport {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    (G : C ⥤ D) [G.CommShift ℤ] {E : C} {E' : D} (e : G.obj E ≅ E') {m : ℤ} (a : ShiftedHom E E m)
    {s s' : ℤ} (h : s + m = s') :
    e.hom⟦s⟧' ≫ between (transport G e a) h = between (a.map G) h ≫ e.hom⟦s'⟧' := by
  have h1 := (shiftFunctorAdd' D m s s' (by omega)).inv.naturality e.hom
  dsimp at h1
  simp only [between, transport, Functor.map_comp, Category.assoc, h1]
  rw [← Functor.map_comp_assoc, e.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] (G : C ⥤ D) [G.CommShift ℤ]

/-- The image of a tower under an exact functor. -/
noncomputable def TriangleTower.map [G.IsTriangulated] {P : ℕ → C} {d : ∀ j, P (j + 1) ⟶ P j}
    (T : TriangleTower d) {P' : ℕ → D} {d' : ∀ j, P' (j + 1) ⟶ P' j} (e : ∀ j, G.obj (P j) ≅ P' j)
    (h : ∀ j, G.map (d j) ≫ (e j).hom = (e (j + 1)).hom ≫ d' j) : TriangleTower d' where
  N j := G.obj (T.N j)
  incl j := G.map (T.incl j) ≫ (e j).hom
  proj j := (e j).inv ≫ G.map (T.proj j)
  bound j := G.map (T.bound j) ≫ (G.commShiftIso (1 : ℤ)).hom.app _
  distinguished j := isomorphic_distinguished _ (G.map_distinguished _ (T.distinguished j)) _
    (Triangle.isoMk _ _ (Iso.refl _) (e j).symm (Iso.refl _)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e j).hom_inv_id).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))) (Category.comp_id _)
      ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
  proj_incl j := by
    rw [Category.assoc, ← G.map_comp_assoc, T.proj_incl, h, Iso.inv_hom_id_assoc]

variable {E : C} {E' : D} (e : G.obj E ≅ E') (n : ℕ)

/-- The image of an object of the Koszul complex. -/
noncomputable def koszulIso [G.Additive] (j : ℕ) : G.obj (koszulObj E n j) ≅ koszulObj E' n j :=
  G.mapBiproduct _ ≪≫ biproduct.mapIso fun _ =>
    (G.commShiftIso _).app E ≪≫ (shiftFunctor D _).mapIso e

theorem koszulIso_hom_koszulπ [G.Additive] {j : ℕ} (J : Sets n j) :
    (koszulIso G e n j).hom ≫ koszulπ J = G.map (koszulπ J) ≫ (G.commShiftIso _).hom.app E ≫
      (shiftFunctor D _).map e.hom := by
  have h1 {f g : Sets n j → D} [HasBiproduct f] [HasBiproduct g] (i : ∀ J, f J ≅ g J) :
      (biproduct.mapIso i).hom ≫ biproduct.π g J = biproduct.π f J ≫ (i J).hom := by simp
  refine (Category.assoc _ _ _).trans ((congrArg ((G.mapBiproduct _).hom ≫ ·) (h1 _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (biproduct.lift_π _ J))

theorem map_koszulD [G.Additive] (z : Fin n → ShiftedHom E E (2 : ℤ)) (j : ℕ) :
    G.map (koszulD z j) ≫ (koszulIso G e n j).hom =
      (koszulIso G e n (j + 1)).hom ≫ koszulD (fun i => transport G e (z i)) j := by
  refine koszul_hom_ext fun J => ?_
  have h : (-2 : ℤ) * (j + 1 : ℕ) + 2 = -2 * j := by lia
  have h1 (i : Fin n) : G.map (between (z i) h) ≫ (G.commShiftIso _).hom.app E ≫
      (shiftFunctor D _).map e.hom = (G.commShiftIso _).hom.app E ≫ (shiftFunctor D _).map e.hom ≫
        between (transport G e (z i)) h := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (map_between G (z i) h)).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg (_ ≫ ·) (between_transport G e (z i) h).symm
  rw [Category.assoc, koszulIso_hom_koszulπ, ← G.map_comp_assoc, koszulD_koszulπ, Category.assoc,
    koszulD_koszulπ, G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, G.map_comp, Category.assoc,
    h1, ← Category.assoc (koszulIso G e n (j + 1)).hom, koszulIso_hom_koszulπ]
  simp only [Category.assoc]

end StatementNotions.WebsterWilliamson
