import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.Classes
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.ArrowClasses
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ClosedArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnderlyingTransfer

/-!
# Operators on the cells of a bar construction

The cells of the bar construction of a functor from Segal's category are those of its value at
`⟨1⟩`, one degree up. So the cells that the operators cut out of one lie in a given set when those
cut out of the cell of the value at `⟨1⟩` do, and the degenerate ones, which come from the value at
`⟨0⟩`.

## Main results

* `Supplements.mem_cellsWithin`
* `Supplements.isAdjointIn_cellsWithin`
* `Supplements.isAdjointIn_of_pinned`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLurie.DualizablePart (deloopingCells map_map_app_point sectR_one_eq_sectL_succ)
open StandardForms.AnySize (raise raise_map IsAdjointIn)
open Canon (bindingShape)

noncomputable section

namespace Supplements

/-- Segal's functor on a constant endomorphism of the edge factors over `⟨0⟩`. -/
theorem exists_ofSimplex_map_const (i : Fin 2) :
    ∃ φ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ),
      SegalGamma.ofSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ i).op =
        φ ≫ SegalGamma.foldMorphism 0 :=
  ⟨SegalGamma.ofSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op, by
    fin_cases i <;> exact SegalGamma.hom_ext (by decide)⟩

variable {n : ℕ}

/-- The cell that an operator cuts out of a `k`-morphism. -/
abbrev cellFace {k : ℕ} (X : NUpleSimplicialSpace.{u} n) {κ : Fin n → SimplexCategory}
    (t : κ ⟶ (cellIndexFunctor k n).obj (⦋1⦌, ⦋0⦌)) (y : levelPoint (X.cells k) 1) :
    (X.obj (op κ)) _⦋0⦌ :=
  (X.map t.op).app (op ⦋0⦌) y

/-- The operator of the later places. -/
abbrev laterPlaces {a a' : SimplexCategory} {κ κ' : Fin n → SimplexCategory}
    (f : (consFunctor n).obj (a', κ') ⟶ (Canon.MultiSimplex.cons n).obj (a, κ)) : κ' ⟶ κ :=
  fun j => f j.succ

/-- An operator of a bar construction acts by the first place and by the others. -/
theorem deloopingSpace_map_eq (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {κ κ' : Fin n → SimplexCategory}
    (f : (consFunctor n).obj (⦋1⦌, κ') ⟶ (Canon.MultiSimplex.cons n).obj (⦋1⦌, κ))
    {φ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)} (hφ : SegalGamma.ofSimplex.map (f 0).op = φ) :
    (deloopingSpace A).map f.op =
      (A.obj (1 : ℕ)).map (laterPlaces f).op ≫ (A.map φ).app (op κ') := by
  subst hφ
  exact ((A.map (SegalGamma.ofSimplex.map (f 0).op)).naturality (laterPlaces f).op).symm

/-- The cells cut out of a cell of the bar construction lie in a set that contains those over `⟨0⟩`
when the ones cut out by the later places do. -/
theorem deloopingSpace_map_mem {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {κ κ' : Fin n → SimplexCategory} {P : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ')))}
    (hP : ∀ w : ((A.obj (0 : ℕ)).obj (op κ')) _⦋0⦌,
      SSet.π₀.mk (((A.map (SegalGamma.foldMorphism 0)).app (op κ')).app (op ⦋0⦌) w) ∈ P)
    (f : (consFunctor n).obj (⦋1⦌, κ') ⟶ (Canon.MultiSimplex.cons n).obj (⦋1⦌, κ))
    {y : ((A.obj (1 : ℕ)).obj (op κ)) _⦋0⦌}
    (h : ∀ t : κ' ⟶ κ, SSet.π₀.mk (((A.obj (1 : ℕ)).map t.op).app (op ⦋0⦌) y) ∈ P) :
    SSet.π₀.mk (((deloopingSpace A).map f.op).app (op ⦋0⦌) y) ∈ P := by
  rcases SimplexCategory.eq_of_one_to_one (f 0) with ⟨i, hi⟩ | hi
  · obtain ⟨φ, hφ⟩ := exists_ofSimplex_map_const i
    have e := deloopingSpace_map_eq A f ((congrArg (fun g => SegalGamma.ofSimplex.map
      (Quiver.Hom.op g)) hi).trans hφ)
    rw [A.map_comp] at e
    exact (congrArg (fun k => SSet.π₀.mk (k.app (op ⦋0⦌) y) ∈ P) e).mpr (hP _)
  · have e := deloopingSpace_map_eq A f (φ := 𝟙 _) ((congrArg (fun g => SegalGamma.ofSimplex.map
      (Quiver.Hom.op g)) hi).trans (SegalGamma.ofSimplex.map_id _))
    rw [A.map_id, NatTrans.id_app, Category.comp_id] at e
    exact (congrArg (fun k => SSet.π₀.mk (k.app (op ⦋0⦌) y) ∈ P) e).mpr (h _)

variable {k : ℕ} (hk : 0 < k)

/-- Maps of functors commute with the inclusion of the cells into those of the bar construction. -/
theorem deloopingCells_comp_cellsMap {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⟶ A') :
    deloopingCells A hk ≫ cellsMap (k + 1) ((deloopingSpaceFunctor n).map F) =
      cellsMap k (F.app (1 : ℕ)) ≫ deloopingCells A' hk := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  have h := ((deloopingSpaceFunctor n).map F).naturality
    ((cellIndexSuccIso k n hk).inv.app (a.unop, b.unop)).op
  exact (congrArg (· ≫ ((deloopingSpaceFunctor n).map F).app _) (Category.id_comp _)).trans
    (h.trans (congrArg (((deloopingSpaceFunctor n).map F).app _ ≫ ·) (Category.id_comp _).symm))

/-- A cell of the bar construction that comes from the value at `⟨1⟩`. -/
theorem mapPoint_deloopingCells (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (y : levelPoint ((A.obj (1 : ℕ)).cells k) 1) :
    mapPoint (deloopingCells A hk) y =
      ((deloopingSpace A).map ((cellIndexSuccIso k n hk).inv.app (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌) y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Category.id_comp ((deloopingSpace A).map
    ((cellIndexSuccIso k n hk).inv.app (⦋1⦌, ⦋0⦌)).op)) (op ⦋0⦌)) y

/-- Every cell of the bar construction comes from the value at `⟨1⟩`. -/
theorem exists_deloopingCells_eq (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (z : levelPoint ((deloopingSpace A).cells (k + 1)) 1) :
    ∃ y : levelPoint ((A.obj (1 : ℕ)).cells k) 1, mapPoint (deloopingCells A hk) y = z := by
  refine ⟨((deloopingSpace A).map ((cellIndexSuccIso k n hk).hom.app (⦋1⦌, ⦋0⦌)).op).app
    (op ⦋0⦌) z, (mapPoint_deloopingCells hk A _).trans ?_⟩
  refine (map_map_app_point (deloopingSpace A) _ _ _).trans ?_
  rw [Iso.inv_hom_id_app, op_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((deloopingSpace A).map_id _) (op ⦋0⦌)) z

/-- An operator on a cell of the bar construction that comes from the value at `⟨1⟩`. -/
theorem deloopingCell_deloopingCells (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {κ : Fin n → SimplexCategory}
    (θ : (consFunctor n).obj (⦋1⦌, κ) ⟶ (cellIndexFunctor (k + 1) (n + 1)).obj (⦋1⦌, ⦋0⦌))
    (y : levelPoint ((A.obj (1 : ℕ)).cells k) 1) :
    (deloopingCell A θ).app (op ⦋0⦌) (mapPoint (deloopingCells A hk) y) =
      ((deloopingSpace A).map (θ ≫ (cellIndexSuccIso k n hk).inv.app (⦋1⦌, ⦋0⦌)).op).app
        (op ⦋0⦌) y := by
  rw [mapPoint_deloopingCells]
  exact map_map_app_point (deloopingSpace A) _ θ _

/-- A cell of the bar construction that comes from the value at `⟨1⟩` of the underlying n-fold Segal
spaces, among all cubes. -/
theorem mapCells_deloopingCells (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (g : levelPoint (((A ⋙ underlyingSegal n).obj (1 : ℕ)).cells k) 1) :
    StandardForms.AnySize.mapCells (deloopingι A) (k + 1)
        (SSet.π₀.mk (mapPoint (deloopingCells (A ⋙ underlyingSegal n) hk) g)) =
      SSet.π₀.mk (mapPoint (deloopingCells A hk)
        (mapPoint (cellsMap k ((underlyingSegalCounit n).app (A.obj (1 : ℕ)))) g)) := by
  refine congrArg SSet.π₀.mk ((congrArg (fun f => mapPoint f g) (deloopingCells_comp_cellsMap hk
    (Functor.whiskerLeft A (underlyingSegalCounit n) ≫ (Functor.rightUnitor _).hom))).trans ?_)
  have e : (Functor.whiskerLeft A (underlyingSegalCounit n) ≫ (Functor.rightUnitor _).hom).app
      (1 : ℕ) = (underlyingSegalCounit n).app (A.obj (1 : ℕ)) := Category.comp_id _
  rw [e]
  rfl

/-- **The cells cut out of a cell of the bar construction** lie in a set that contains those over
`⟨0⟩` when those of the cell of the value at `⟨1⟩` do. -/
theorem mem_cellsWithin {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {κ : Fin n → SimplexCategory} {P : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))}
    (hP : ∀ w : ((A.obj (0 : ℕ)).obj (op κ)) _⦋0⦌,
      SSet.π₀.mk (((A.map (SegalGamma.foldMorphism 0)).app (op κ)).app (op ⦋0⦌) w) ∈ P)
    {g : levelPoint (((A ⋙ underlyingSegal n).obj (1 : ℕ)).cells k) 1}
    (h : ∀ t, SSet.π₀.mk (cellFace (A.obj (1 : ℕ)) t
      (mapPoint (cellsMap k ((underlyingSegalCounit n).app (A.obj (1 : ℕ)))) g)) ∈ P) :
    SSet.π₀.mk (mapPoint (deloopingCells (A ⋙ underlyingSegal n) hk) g) ∈
      cellsWithin A P (k + 1) := by
  intro θ
  rw [mapCells_deloopingCells, SSet.mapπ₀_mk, deloopingCell_deloopingCells]
  exact deloopingSpace_map_mem hP (κ := (cellIndexFunctor k n).obj (⦋1⦌, ⦋0⦌)) _ h

/-- The cells cut out of the cell of the value at `⟨1⟩` lie in a set when those cut out of the cell
of the bar construction do. -/
theorem cellFace_mem_of_mem_cellsWithin {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {κ : Fin n → SimplexCategory} {P : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))}
    {g : levelPoint (((A ⋙ underlyingSegal n).obj (1 : ℕ)).cells k) 1}
    (h : SSet.π₀.mk (mapPoint (deloopingCells (A ⋙ underlyingSegal n) hk) g) ∈
      cellsWithin A P (k + 1))
    (t : κ ⟶ (cellIndexFunctor k n).obj (⦋1⦌, ⦋0⦌)) : SSet.π₀.mk (cellFace (A.obj (1 : ℕ)) t
      (mapPoint (cellsMap k ((underlyingSegalCounit n).app (A.obj (1 : ℕ)))) g)) ∈ P := by
  let f : (consFunctor n).obj (⦋1⦌, κ) ⟶ (cellIndexFunctor k n ⋙ Prod.sectR ⦋1⦌ _ ⋙
      Canon.MultiSimplex.cons n).obj (⦋1⦌, ⦋0⦌) := Fin.cases (𝟙 ⦋1⦌) t
  have hf : (f ≫ (cellIndexSuccIso k n hk).hom.app (⦋1⦌, ⦋0⦌)) ≫
      (cellIndexSuccIso k n hk).inv.app (⦋1⦌, ⦋0⦌) = f := by
    rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have e := deloopingSpace_map_eq A f (φ := 𝟙 _) (SegalGamma.ofSimplex.map_id _)
  rw [A.map_id, NatTrans.id_app, Category.comp_id] at e
  have k₁ := h (f ≫ (cellIndexSuccIso k n hk).hom.app (⦋1⦌, ⦋0⦌))
  rw [mapCells_deloopingCells, SSet.mapπ₀_mk, deloopingCell_deloopingCells, hf] at k₁
  exact (congrArg (fun v => SSet.π₀.mk (v.app (op ⦋0⦌)
    (mapPoint (cellsMap k ((underlyingSegalCounit n).app (A.obj (1 : ℕ)))) g)) ∈ P) e).mp k₁

/-- Operators on path components compose. -/
theorem mapπ₀_map_map {N : ℕ} (Z : NUpleSimplicialSpace.{u} N) {κ κ' κ'' : Fin N → SimplexCategory}
    (f : κ ⟶ κ') (g : κ' ⟶ κ'') (c : SSet.π₀ (Z.obj (op κ''))) :
    SSet.mapπ₀ (Z.map f.op) (SSet.mapπ₀ (Z.map g.op) c) = SSet.mapπ₀ (Z.map (f ≫ g).op) c := by
  rw [op_comp, Z.map_comp, SSet.mapπ₀_comp_apply]

/-- The 1-morphisms of a 3-morphism are those of its source and its target. -/
theorem mapπ₀_deloopingCell_raise {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    {P : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op (bindingShape 1 0))))}
    (η : HoArrow (((deloopingSpace A).cells 2) _⦋1⦌))
    (hs : ∀ θ, SSet.mapπ₀ (deloopingCell A θ) (SSet.π₀.mk η.src) ∈ P)
    (ht : ∀ θ, SSet.mapπ₀ (deloopingCell A θ) (SSet.π₀.mk η.tgt) ∈ P)
    (θ : (consFunctor 3).obj (⦋1⦌, bindingShape 1 0) ⟶ (cellIndexFunctor 3 4).obj (⦋1⦌, ⦋0⦌)) :
    SSet.mapπ₀ (deloopingCell A θ) (raise η.edgeClass) ∈ P := by
  let θ' : (consFunctor 3).obj (⦋1⦌, bindingShape 1 0) ⟶ (cellIndexFunctor 2 4).obj (⦋1⦌, ⦋0⦌) :=
    fun i => match i with
    | 0 => θ 0
    | 1 => θ 1
    | 2 => 𝟙 ⦋0⦌
    | 3 => 𝟙 ⦋0⦌
  let g : ⦋0⦌ ⟶ ⦋1⦌ := θ 2
  have e : θ ≫ eqToHom (Functor.congr_obj (sectR_one_eq_sectL_succ 2 4) ⦋1⦌).symm =
      θ' ≫ (cellIndexFunctor 2 4).map ((𝟙 ⦋1⦌, g) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌)) := by
    funext i
    refine (congrArg (θ i ≫ ·) (Functor.eqToHom_proj _ i)).trans ?_
    fin_cases i
    · exact (Category.comp_id (θ 0)).trans (Category.comp_id (θ 0)).symm
    · exact (Category.comp_id (θ 1)).trans (Category.comp_id (θ 1)).symm
    · exact (Category.comp_id (θ 2)).trans (Category.id_comp g).symm
    · exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  obtain ⟨i, hg⟩ : ∃ i : Fin 2, g = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
    SimplexCategory.exists_eq_const_of_zero g
  have k : SSet.mapπ₀ (deloopingCell A θ) (raise η.edgeClass) =
      SSet.mapπ₀ (deloopingCell A θ') (SSet.mapπ₀ ((((deloopingSpace A).cells 2) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) η.edgeClass) := by
    exact (mapπ₀_map_map (deloopingSpace A) θ (eqToHom _) η.edgeClass).trans
      ((congrArg (fun f => SSet.mapπ₀ ((deloopingSpace A).map (Quiver.Hom.op f)) η.edgeClass)
        (e.trans (by rw [hg]; rfl))).trans (mapπ₀_map_map (deloopingSpace A) θ' _ η.edgeClass).symm)
  rw [k]
  obtain ⟨h₀, h₁⟩ := FusionFieldTheory.Dualizable.mapπ₀_const_edgeClass η
  fin_cases i
  · exact (congrArg (fun c => SSet.mapπ₀ (deloopingCell A θ') c ∈ P) h₀).mpr (hs θ')
  · exact (congrArg (fun c => SSet.mapπ₀ (deloopingCell A θ') c ∈ P) h₁).mpr (ht θ')

/-- **Adjunctions of 1-morphisms of the value at `⟨1⟩`** all of whose edges lie in `P` give
adjunctions between 2-morphisms of the bar construction among those with 1-morphisms in `P`. -/
theorem isAdjointIn_cellsWithin {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    {P : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op (bindingShape 1 0))))}
    (hP : ∀ w : ((A.obj (0 : ℕ)).obj (op (bindingShape 1 0))) _⦋0⦌,
      SSet.π₀.mk (((A.map (SegalGamma.foldMorphism 0)).app (op (bindingShape 1 0))).app
        (op ⦋0⦌) w) ∈ P)
    {ω : levelPoint (((A ⋙ underlyingSegal 3).obj (1 : ℕ)).cells 1) 4}
    {η ε : HoArrow ((((A ⋙ underlyingSegal 3).obj (1 : ℕ)).cells 1) _⦋1⦌)}
    (h : UnitCounitCellOf (((A ⋙ underlyingSegal 3).obj (1 : ℕ)).cells 1) ω η ε)
    (hω : ∀ (θ : ⦋1⦌ ⟶ ⦋4⦌) t, SSet.π₀.mk (cellFace (A.obj (1 : ℕ)) t
      (mapPoint (cellsMap 1 ((underlyingSegalCounit 3).app (A.obj (1 : ℕ)))) (levelMap θ ω))) ∈ P)
    (p q p' q' : Fin 5) :
    IsAdjointIn (cellsWithin A P) p q p' q'
      (SSet.π₀.mk (mapPoint (deloopingCells (A ⋙ underlyingSegal 3) Nat.one_pos)
        (edgeOf _ ω p q))) := by
  have key : ∀ x : levelPoint (((A ⋙ underlyingSegal 3).obj (1 : ℕ)).cells 1) 1,
      (∀ t, SSet.π₀.mk (cellFace (A.obj (1 : ℕ)) t
        (mapPoint (cellsMap 1 ((underlyingSegalCounit 3).app (A.obj (1 : ℕ)))) x)) ∈ P) →
      SSet.π₀.mk (mapPoint (deloopingCells (A ⋙ underlyingSegal 3) Nat.one_pos) x) ∈
        cellsWithin A P (1 + 1) := fun x hx => mem_cellsWithin Nat.one_pos hP hx
  have hc := fun θ => key _ (hω θ)
  have e : ∀ u : HoArrow ((((A ⋙ underlyingSegal 3).obj (1 : ℕ)).cells 1) _⦋1⦌),
      (∃ θ : ⦋1⦌ ⟶ ⦋4⦌, u.src = levelMap θ ω) → (∃ θ : ⦋1⦌ ⟶ ⦋4⦌, u.tgt = levelMap θ ω) →
      raise (u.map ((deloopingCells (A ⋙ underlyingSegal 3) Nat.one_pos).app (op ⦋1⦌))).edgeClass ∈
        cellsWithin A P (1 + 1 + 1) := by
    rintro u ⟨θ, hs⟩ ⟨θ', ht⟩ ψ
    rw [← raise_map]
    exact mapπ₀_deloopingCell_raise _
      (fun χ => (congrArg (fun x => SSet.π₀.mk (mapPoint
        (deloopingCells (A ⋙ underlyingSegal 3) Nat.one_pos) x) ∈ cellsWithin A P (1 + 1)) hs).mpr
          (hc θ) χ)
      (fun χ => (congrArg (fun x => SSet.π₀.mk (mapPoint
        (deloopingCells (A ⋙ underlyingSegal 3) Nat.one_pos) x) ∈ cellsWithin A P (1 + 1)) ht).mpr
          (hc θ') χ) ψ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.ends
  refine ⟨_, _, _, h.map (deloopingCells (A ⋙ underlyingSegal 3) Nat.one_pos), ?_, ?_,
    e η ⟨_, h₁⟩ ⟨_, h₂⟩, e ε ⟨_, h₃⟩ ⟨_, h₄⟩⟩
  · exact π₀_mk_edgeOf_map (deloopingCells (A ⋙ underlyingSegal 3) Nat.one_pos) ω p q
  · exact (congrArg (· ∈ cellsWithin A P (1 + 1)) (π₀_mk_edgeOf_map
      (deloopingCells (A ⋙ underlyingSegal 3) Nat.one_pos) ω p' q')).mpr (hc _)

/-- **Adjoints of 2-morphisms of the bar construction** among those with 1-morphisms in `P`, from
adjoints in the pinned cells of the value at `⟨1⟩`. -/
theorem isAdjointIn_of_pinned {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    (hA : ∀ κ, SSet.KanComplex ((A.obj (1 : ℕ)).obj κ))
    {P : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op (bindingShape 1 0))))}
    (hP : ∀ w : ((A.obj (0 : ℕ)).obj (op (bindingShape 1 0))) _⦋0⦌,
      SSet.π₀.mk (((A.map (SegalGamma.foldMorphism 0)).app (op (bindingShape 1 0))).app
        (op ⦋0⦌) w) ∈ P)
    {Q : Set (SSet.π₀ ((((A.obj (1 : ℕ)).cells 1) _⦋1⦌) _⦋0⦌))}
    (hQ : ∀ y, (∀ t, SSet.π₀.mk (cellFace (A.obj (1 : ℕ)) t y) ∈ P) ↔ SSet.π₀.mk y ∈ Q)
    {p q : Fin 5} (H : HasAdjunctionsIn ((A.obj (1 : ℕ)).cells 1) Q p q)
    {c : SSet.π₀ ((((deloopingSpace (A ⋙ underlyingSegal 3)).cells (1 + 1)) _⦋1⦌) _⦋0⦌)}
    (hc : c ∈ cellsWithin A P (1 + 1)) (p' q' : Fin 5) :
    IsAdjointIn (cellsWithin A P) p q p' q' c := by
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := exists_deloopingCells_eq Nat.one_pos (A ⋙ underlyingSegal 3) z
  have hg := cellFace_mem_of_mem_cellsWithin Nat.one_pos hc
  obtain ⟨ω, η, ε, h, hpq, hθ⟩ :=
    exists_unitCounitCellOf_underlyingSegal (by decide) hA H g ((hQ _).1 hg)
  exact π₀_mapPoint_eq (deloopingCells (A ⋙ underlyingSegal 3) Nat.one_pos) hpq ▸
    isAdjointIn_cellsWithin hP h (fun θ => (hQ _).2 (levelMap_mapPoint _ θ ω ▸ hθ θ)) p q p' q'

end Supplements
