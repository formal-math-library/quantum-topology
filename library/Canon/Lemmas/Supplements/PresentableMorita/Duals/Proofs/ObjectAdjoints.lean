import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Delooping
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.DeloopingCells
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PlaneDuals

/-!
# Duals of objects of the bar construction in a closed set

An adjunction in the plane of duals of a functor from Segal's category gives one between 1-morphisms
of the bar construction, and the cells cut out of these, of its unit and of its counit lie in a
given set when those cut out in the plane do. Adjunctions are reflected along levelwise
equivalences, so the same holds for the underlying n-fold Segal spaces.

## Main definitions and results

* `Supplements.cubesWithin`: the morphisms with cells in a set, among all cubes.
* `StandardForms.AnySize.IsAdjointIn.of_mapCells`
* `Supplements.isAdjointIn_of_deloopingPlane`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismGeneral.Algebras (edgeClass_map exists_unitCounitCellOf_of_map
  exists_unitCounitCellOf_of_π₀_eq ReflectsArrows)

noncomputable section

namespace StandardForms.AnySize

/-- **Adjunctions are reflected** along a map that is a levelwise weak equivalence on the cells,
with their second edge, unit and counit. -/
theorem IsAdjointIn.of_mapCells {N k : ℕ} {Z Z' : NUpleSimplicialSpace.{u} N} (F : Z ⟶ Z')
    (hZ : ∀ κ, SSet.KanComplex (Z.obj κ)) (hZ' : ∀ κ, SSet.KanComplex (Z'.obj κ))
    (hF : ∀ a b, IsWeakEquivalence (((cellsMap k F).app a).app b))
    {G : ∀ k, Set (SSet.π₀ (((Z'.cells k) _⦋1⦌) _⦋0⦌))} {p q p' q' : Fin 5}
    {c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)} (h : IsAdjointIn G p q p' q' (mapCells F k c)) :
    IsAdjointIn (fun k => mapCells F k ⁻¹' G k) p q p' q' c := by
  obtain ⟨ω, η, ε, h, hpq, hω, hη, hε⟩ := h
  have rows : ∀ a, ReflectsArrows ((cellsMap k F).app a) := fun a =>
    .of_isWeakEquivalence (fun _ => hZ _) (fun _ => hZ' _) (hF a)
  obtain ⟨w, hw⟩ := (hF (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk ω)
  obtain ⟨ω', rfl⟩ := w.mk_surjective
  obtain ⟨η₁, ε₁, h₁, eη, eε⟩ := exists_unitCounitCellOf_of_π₀_eq (fun _ _ => hZ' _) hw.symm h
  obtain ⟨η₂, ε₂, h₂, rfl, rfl⟩ :=
    exists_unitCounitCellOf_of_map (cellsMap k F) (rows _) (rows _) h₁
  have edge : ∀ i j, mapCells F k (SSet.π₀.mk (edgeOf _ ω' i j)) =
      SSet.π₀.mk (edgeOf (Z'.cells k) ω i j) := fun i j =>
    (π₀_mk_edgeOf_map (cellsMap k F) ω' i j).symm.trans (IsMarked.π₀_levelMap_eq _ hw)
  refine ⟨ω', η₂, ε₂, h₂, (hF (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.1 ((edge p q).trans hpq), ?_, ?_,
    ?_⟩
  · exact (congrArg (· ∈ G k) (edge p' q')).mpr hω
  · exact (congrArg (· ∈ G (k + 1)) ((raise_map F η₂).symm.trans (congrArg raise eη))).mpr hη
  · exact (congrArg (· ∈ G (k + 1)) ((raise_map F ε₂).symm.trans (congrArg raise eε))).mpr hε

end StandardForms.AnySize

namespace Supplements

open StandardForms.AnySize (raise raise_map IsAdjointIn mapCells)

section Underlying

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {κ : Fin n → SimplexCategory}
  (P : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ))))

/-- The `k`-morphisms of the bar construction, among all cubes, all of whose cells of shape `κ` lie
in `P`. -/
def cubesWithin (k : ℕ) : Set (SSet.π₀ ((((deloopingSpace A).cells k) _⦋1⦌) _⦋0⦌)) :=
  {c | ∀ θ : (consFunctor n).obj (⦋1⦌, κ) ⟶ (cellIndexFunctor k (n + 1)).obj (⦋1⦌, ⦋0⦌),
    SSet.mapπ₀ (deloopingCell A θ) c ∈ P}

variable {A P}

/-- On cells of dimension one the bar construction of the underlying n-fold Segal spaces is that of
all cubes. -/
theorem isWeakEquivalence_cellsMap_deloopingι (hA : ∀ p k, SSet.KanComplex ((A.obj p).obj k))
    (a b : SimplexCategoryᵒᵖ) : IsWeakEquivalence (((cellsMap 1 (deloopingι A)).app a).app b) := by
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_id _)
  cases n with
  | zero => exact isWeakEquivalence_id _
  | succ n =>
    exact isWeakEquivalence_underlyingSegalCounit_app_of_succ_eq_zero _ (hA _) _ fun j =>
      congrFun (Functor.congr_obj (cellIndexFunctor_one_eq n) (a.unop, b.unop)) j.succ.succ

/-- **Duals of objects** pass from all cubes to the underlying n-fold Segal spaces. -/
theorem isAdjointIn_of_cubesWithin (hA : ∀ p k, SSet.KanComplex ((A.obj p).obj k))
    {p q p' q' : Fin 5}
    {c : SSet.π₀ ((((deloopingSpace (A ⋙ underlyingSegal n)).cells 1) _⦋1⦌) _⦋0⦌)}
    (h : IsAdjointIn (cubesWithin A P) p q p' q' (mapCells (deloopingι A) 1 c)) :
    IsAdjointIn (cellsWithin A P) p q p' q' c :=
  h.of_mapCells (deloopingι A) (fun _ => kanComplex_underlyingSegal_obj n _ (hA _) _)
    (fun _ => hA _ _) (isWeakEquivalence_cellsMap_deloopingι hA)

end Underlying

variable {m : ℕ}

variable (m) in
/-- The indices of the cells of dimension one split off their first entry. -/
theorem cellIndexFunctor_one_eq_cons (a b : SimplexCategory) :
    (cellIndexFunctor 1 (m + 2)).obj (a, b) = (Canon.MultiSimplex.cons (m + 1)).obj
      (a, (sliceFunctor 0 (zeroIndex (m + 1))).obj b) :=
  (Functor.congr_obj (cellIndexFunctor_one_eq m) (a, b)).trans
    (funext (Fin.cases rfl fun _ => rfl))

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (m + 1)} {κ : Fin (m + 1) → SimplexCategory}

/-- The identification of the cells of dimension one with the plane, before an operator. -/
theorem deloopingPlaneIso_inv_comp_map {b : SimplexCategory}
    (f : (consFunctor (m + 1)).obj (⦋1⦌, κ) ⟶ (cellIndexFunctor 1 (m + 2)).obj (⦋1⦌, b)) :
    ((deloopingPlaneIso A).inv.app (op ⦋1⦌)).app (op b) ≫ (deloopingSpace A).map f.op =
      (deloopingSpace A).map (f ≫ eqToHom (cellIndexFunctor_one_eq_cons m ⦋1⦌ b)).op := by
  have e : ((deloopingPlaneIso A).inv.app (op ⦋1⦌)).app (op b) =
      (deloopingSpace A).map (eqToHom (cellIndexFunctor_one_eq_cons m ⦋1⦌ b)).op := by
    rw [deloopingPlaneIso, Iso.trans_inv, NatTrans.comp_app, NatTrans.comp_app, eqToIso.inv,
      eqToHom_app, eqToHom_app, eqToHom_op, eqToHom_map]
    exact Category.id_comp _
  exact (congrArg (· ≫ (deloopingSpace A).map f.op) e).trans ((deloopingSpace A).map_comp _ _).symm

variable {P : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))}

/-- The cells in the plane of duals of a 1-morphism whose cells lie in a set. -/
theorem mapπ₀_mem_of_mem_cubesWithin_one {c : SSet.π₀ (((deloopingPlane A) _⦋1⦌) _⦋0⦌)}
    (h : SSet.mapπ₀ (((deloopingPlaneIso A).inv.app (op ⦋1⦌)).app (op ⦋0⦌)) c ∈ cubesWithin A P 1)
    (t : κ ⟶ (sliceFunctor 0 (zeroIndex (m + 1))).obj ⦋0⦌) :
    SSet.mapπ₀ ((A.obj (1 : ℕ)).map t.op) c ∈ P := by
  let f : (consFunctor (m + 1)).obj (⦋1⦌, κ) ⟶ (Canon.MultiSimplex.cons (m + 1)).obj
    (⦋1⦌, (sliceFunctor 0 (zeroIndex (m + 1))).obj ⦋0⦌) := Fin.cases (𝟙 ⦋1⦌) t
  let θ := f ≫ eqToHom (cellIndexFunctor_one_eq_cons m ⦋1⦌ ⦋0⦌).symm
  have e := deloopingSpace_map_eq A f (φ := 𝟙 _) (SegalGamma.ofSimplex.map_id _)
  have k := deloopingPlaneIso_inv_comp_map (A := A) θ
  rw [A.map_id, NatTrans.id_app, Category.comp_id] at e
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at k
  refine (congrArg (fun g => SSet.mapπ₀ g c ∈ P) (e.symm.trans k.symm)).mpr ?_
  exact (congrArg (· ∈ P) (SSet.mapπ₀_comp_apply _ _ _)).mpr (h θ)

variable (hP : ∀ w : ((A.obj (0 : ℕ)).obj (op κ)) _⦋0⦌,
    SSet.π₀.mk (((A.map (SegalGamma.foldMorphism 0)).app (op κ)).app (op ⦋0⦌) w) ∈ P)

include hP in
/-- The cells cut out of a cell of dimension one lie in a set that contains those over `⟨0⟩` when
the ones cut out in the plane do. -/
theorem mapπ₀_deloopingPlaneIso_inv_mem {b : SimplexCategory}
    (f : (consFunctor (m + 1)).obj (⦋1⦌, κ) ⟶ (cellIndexFunctor 1 (m + 2)).obj (⦋1⦌, b))
    {c : SSet.π₀ (((deloopingPlane A) _⦋1⦌).obj (op b))}
    (h : ∀ t : κ ⟶ (sliceFunctor 0 (zeroIndex (m + 1))).obj b,
      SSet.mapπ₀ ((A.obj (1 : ℕ)).map t.op) c ∈ P) :
    SSet.mapπ₀ ((deloopingSpace A).map f.op)
      (SSet.mapπ₀ (((deloopingPlaneIso A).inv.app (op ⦋1⦌)).app (op b)) c) ∈ P := by
  obtain ⟨y, rfl⟩ := c.mk_surjective
  refine (congrArg (· ∈ P) ((SSet.mapπ₀_comp_apply _ _ _).symm.trans
    (congrArg (fun g => SSet.mapπ₀ g (SSet.π₀.mk y)) (deloopingPlaneIso_inv_comp_map f)))).mpr ?_
  exact deloopingSpace_map_mem hP _ h

include hP in
/-- **Adjunctions in the plane of duals** whose second edge, unit and counit have their cells in `P`
give adjunctions between 1-morphisms of the bar construction among those with cells in `P`. -/
theorem isAdjointIn_of_deloopingPlane {p q p' q' : Fin 5}
    (H : ∀ f : levelPoint (deloopingPlane A) 1,
      (∀ t : κ ⟶ (sliceFunctor 0 (zeroIndex (m + 1))).obj ⦋0⦌,
        SSet.mapπ₀ ((A.obj (1 : ℕ)).map t.op) (SSet.π₀.mk f) ∈ P) →
      ∃ ω η ε, UnitCounitCellOf (deloopingPlane A) ω η ε ∧
        SSet.π₀.mk (edgeOf (deloopingPlane A) ω p q) = SSet.π₀.mk f ∧
        (∀ t : κ ⟶ (sliceFunctor 0 (zeroIndex (m + 1))).obj ⦋0⦌, SSet.mapπ₀
          ((A.obj (1 : ℕ)).map t.op) (SSet.π₀.mk (edgeOf (deloopingPlane A) ω p' q')) ∈ P) ∧
        ∀ t : κ ⟶ (sliceFunctor 0 (zeroIndex (m + 1))).obj ⦋1⦌,
          SSet.mapπ₀ ((A.obj (1 : ℕ)).map t.op) η.edgeClass ∈ P ∧
            SSet.mapπ₀ ((A.obj (1 : ℕ)).map t.op) ε.edgeClass ∈ P)
    {c : SSet.π₀ ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌)} (hc : c ∈ cubesWithin A P 1) :
    IsAdjointIn (cubesWithin A P) p q p' q' c := by
  obtain ⟨f, hf⟩ := (SSet.mapπ₀ (((deloopingPlaneIso A).hom.app (op ⦋1⦌)).app
    (op ⦋0⦌)) c).mk_surjective
  have hc' : SSet.mapπ₀ (((deloopingPlaneIso A).inv.app (op ⦋1⦌)).app (op ⦋0⦌))
      (SSet.π₀.mk f) = c := by
    rw [hf, ← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, ← NatTrans.comp_app, Iso.hom_inv_id]
    exact SSet.mapπ₀_id_apply _
  subst hc'
  obtain ⟨ω, η, ε, h, hpq, hω, hηε⟩ := H f fun t => mapπ₀_mem_of_mem_cubesWithin_one hc t
  have hr : ∀ u : HoArrow ((deloopingPlane A) _⦋1⦌),
      (∀ t : κ ⟶ (sliceFunctor 0 (zeroIndex (m + 1))).obj ⦋1⦌,
        SSet.mapπ₀ ((A.obj (1 : ℕ)).map t.op) u.edgeClass ∈ P) →
      raise (u.map ((deloopingPlaneIso A).inv.app (op ⦋1⦌))).edgeClass ∈
        cubesWithin A P (1 + 1) := fun u hu θ => by
    rw [edgeClass_map]
    exact (congrArg (· ∈ P) (mapπ₀_map_map (deloopingSpace A) θ _ _)).mpr
      (mapπ₀_deloopingPlaneIso_inv_mem hP _ hu)
  exact ⟨_, _, _, h.map (deloopingPlaneIso A).inv,
    (π₀_mk_edgeOf_map (deloopingPlaneIso A).inv ω p q).trans (congrArg (SSet.mapπ₀ _) hpq),
    (congrArg (· ∈ cubesWithin A P 1) (π₀_mk_edgeOf_map (deloopingPlaneIso A).inv ω p' q')).mpr
      fun θ => mapπ₀_deloopingPlaneIso_inv_mem hP θ hω,
    hr η fun t => (hηε t).1, hr ε fun t => (hηε t).2⟩

end Supplements
