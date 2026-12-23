import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure.UnitObject
import Canon.Models.FurtherNotions.UnitObject.LeftCone
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic.Sanity
import Canon.InfinityCat.NerveHomotopy

/-!
# The empty product of the associative ∞-operad is no unit object

Over the commutative ∞-operad the operation `⟨0⟩ → ⟨1⟩` of `Assoc^⊗` is universal on its own, but
not when a second factor is put beside it: then `xy` and `yx` agree after the unit is slotted in.

* `AdditionalLemmas.AssocUnit.sumOne`: the functor `• ⊕ ⟨1⟩` on the active part of `Assoc^⊗`.
* `AdditionalLemmas.AssocUnit.not_isUnitEdge_emptyProduct`: the empty product is no unit object.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace AdditionalLemmas.AssocUnit

open SSet

/-- A map of `Assoc^⊗` beside the identity of one more place. -/
def besideHom {m n : ℕ} (f : Ass.Hom m n) : Ass.Hom (m + 1) (n + 1) where
  toFinPointed := FinPointed.ofPartial (Fin.addCases
    (fun i => (f.toFinPointed.hom.toFun (some i)).map (Fin.castAdd 1)) fun i => some (Fin.natAdd n i))
  fibre := Fin.addCases (fun j => (f.fibre j).map (Fin.castAdd 1)) fun i => [Fin.natAdd m i]
  nodup j := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.addCases_left]
      exact (f.nodup j).map (Fin.castAdd_injective m 1)
    · rw [Fin.addCases_right]
      exact List.nodup_singleton _
  mem_fibre i j := by
    change _ ↔ (Fin.addCases (fun i => (f.toFinPointed.hom.toFun (some i)).map (Fin.castAdd 1))
      (fun i => some (Fin.natAdd n i)) i : Option (Fin (n + 1))) = some j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.addCases_left, Fin.addCases_left, List.mem_map_of_injective (Fin.castAdd_injective m 1),
        f.mem_fibre]
      exact ⟨fun h => by rw [h]; rfl, fun h => by
        obtain ⟨a, ha, h⟩ := Option.map_eq_some_iff.1 h
        rw [ha, Fin.castAdd_injective n 1 h]⟩
    · rw [Fin.addCases_right, Fin.addCases_left, List.mem_singleton]
      refine iff_of_false (fun h => ?_) (fun h => ?_)
      · exact absurd (congrArg Fin.val h) (by simp; omega)
      · obtain ⟨a, -, h⟩ := Option.map_eq_some_iff.1 h
        exact absurd (congrArg Fin.val h) (by simp; omega)
    · rw [Fin.addCases_left, Fin.addCases_right, List.mem_map]
      refine iff_of_false (fun ⟨a, _, h⟩ => ?_) (fun h => ?_)
      · exact absurd (congrArg Fin.val h) (by simp; omega)
      · exact absurd (congrArg Fin.val (Option.some_injective _ h)) (by simp; omega)
    · rw [Fin.addCases_right, Fin.addCases_right, List.mem_singleton]
      exact iff_of_true (congrArg _ (Subsingleton.elim _ _))
        (congrArg (fun x => some (Fin.natAdd n x)) (Subsingleton.elim _ _))

theorem besideHom_toFinPointed_castAdd {m n : ℕ} (f : Ass.Hom m n) (i : Fin m) :
    (besideHom f).toFinPointed.hom.toFun (some (Fin.castAdd 1 i)) =
      (f.toFinPointed.hom.toFun (some i)).map (Fin.castAdd 1) := by
  change (Fin.addCases (fun i => (f.toFinPointed.hom.toFun (some i)).map (Fin.castAdd 1))
    (fun i => some (Fin.natAdd n i)) (Fin.castAdd 1 i) : Option (Fin (n + 1))) = _
  rw [Fin.addCases_left]

theorem besideHom_toFinPointed_natAdd {m n : ℕ} (f : Ass.Hom m n) (i : Fin 1) :
    (besideHom f).toFinPointed.hom.toFun (some (Fin.natAdd m i)) = some (Fin.natAdd n i) := by
  change (Fin.addCases (fun i => (f.toFinPointed.hom.toFun (some i)).map (Fin.castAdd 1))
    (fun i => some (Fin.natAdd n i)) (Fin.natAdd m i) : Option (Fin (n + 1))) = _
  rw [Fin.addCases_right]

theorem besideHom_fibre_castAdd {m n : ℕ} (f : Ass.Hom m n) (j : Fin n) :
    (besideHom f).fibre (Fin.castAdd 1 j) = (f.fibre j).map (Fin.castAdd 1) := by
  change (Fin.addCases (fun j => (f.fibre j).map (Fin.castAdd 1)) (fun i => [Fin.natAdd m i])
    (Fin.castAdd 1 j) : List (Fin (m + 1))) = _
  rw [Fin.addCases_left]

theorem besideHom_fibre_natAdd {m n : ℕ} (f : Ass.Hom m n) (j : Fin 1) :
    (besideHom f).fibre (Fin.natAdd n j) = [Fin.natAdd m j] := by
  change (Fin.addCases (fun j => (f.fibre j).map (Fin.castAdd 1)) (fun i => [Fin.natAdd m i])
    (Fin.natAdd n j) : List (Fin (m + 1))) = _
  rw [Fin.addCases_right]

/-- The composite of two maps of `Assoc^⊗`. -/
abbrev comp {l m n : ℕ} (f : Ass.Hom l m) (g : Ass.Hom m n) : Ass.Hom l n :=
  @CategoryStruct.comp Assoc _ l m n f g

theorem besideHom_id (n : ℕ) : besideHom (𝟙 (show Assoc from n)) = 𝟙 (show Assoc from n + 1) := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
    (funext fun j => ?_)
  · rcases o with _ | i
    · rfl
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact besideHom_toFinPointed_castAdd _ i
      · exact besideHom_toFinPointed_natAdd _ i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact besideHom_fibre_castAdd _ j
    · exact besideHom_fibre_natAdd _ j

theorem besideHom_comp {l m n : ℕ} (f : Ass.Hom l m) (g : Ass.Hom m n) :
    besideHom (comp f g) = comp (besideHom f) (besideHom g) := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
    (funext fun j => ?_)
  · change _ = (besideHom g).toFinPointed.hom.toFun ((besideHom f).toFinPointed.hom.toFun o)
    rcases o with _ | i
    · rfl
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [besideHom_toFinPointed_castAdd, besideHom_toFinPointed_castAdd]
        change (g.toFinPointed.hom.toFun (f.toFinPointed.hom.toFun (some i))).map _ = _
        cases f.toFinPointed.hom.toFun (some i) with
        | none => exact congrArg (Option.map _) g.toFinPointed.hom.map_point
        | some a => exact (besideHom_toFinPointed_castAdd g a).symm
      · rw [besideHom_toFinPointed_natAdd, besideHom_toFinPointed_natAdd,
          besideHom_toFinPointed_natAdd]
  · change _ = ((besideHom g).fibre j).flatMap (besideHom f).fibre
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [besideHom_fibre_castAdd, besideHom_fibre_castAdd]
      change ((g.fibre j).flatMap f.fibre).map _ = _
      rw [List.map_flatMap, List.flatMap_map]
      exact List.flatMap_congr fun a _ => (besideHom_fibre_castAdd f a).symm
    · rw [besideHom_fibre_natAdd, besideHom_fibre_natAdd, List.flatMap_singleton,
        besideHom_fibre_natAdd]

/-- The functor that puts one more place beside an object of `Assoc^⊗`. -/
def beside : Assoc ⥤ Assoc where
  obj n := (show ℕ from n) + 1
  map f := besideHom f
  map_id n := besideHom_id n
  map_comp f g := besideHom_comp f g

/-- The map that forgets the place put beside. -/
def forgetNew (m : ℕ) : Ass.Hom (m + 1) m where
  toFinPointed := FinPointed.collapseLeft m 1
  fibre j := [Fin.castAdd 1 j]
  nodup _ := List.nodup_singleton _
  mem_fibre i j := by
    change _ ↔ (Fin.addCases some (fun _ => none) i : Option (Fin m)) = some j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.addCases_left, List.mem_singleton]
      exact ⟨fun h => congrArg some (Fin.castAdd_injective m 1 h), fun h => by
        rw [Option.some_injective _ h]⟩
    · rw [Fin.addCases_right, List.mem_singleton]
      exact iff_of_false (fun h => absurd (congrArg Fin.val h) (by simp; omega)) (by simp)

/-- The map that keeps the place put beside only. -/
def keepNew (m : ℕ) : Ass.Hom (m + 1) 1 where
  toFinPointed := FinPointed.collapseRight m 1
  fibre j := [Fin.natAdd m j]
  nodup _ := List.nodup_singleton _
  mem_fibre i j := by
    change _ ↔ (Fin.addCases (fun _ => none) some i : Option (Fin 1)) = some j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.addCases_left, List.mem_singleton]
      exact iff_of_false (fun h => absurd (congrArg Fin.val h) (by simp; omega)) (by simp)
    · rw [Fin.addCases_right, List.mem_singleton]
      exact iff_of_true (congrArg _ (Subsingleton.elim _ _)) (congrArg some (Subsingleton.elim _ _))

theorem besideHom_forgetNew {m n : ℕ} (f : Ass.Hom m n) :
    comp (besideHom f) (forgetNew n) = comp (forgetNew m) f := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
    (funext fun j => ?_)
  · change (FinPointed.collapseLeft n 1).hom.toFun ((besideHom f).toFinPointed.hom.toFun o) =
      f.toFinPointed.hom.toFun ((FinPointed.collapseLeft m 1).hom.toFun o)
    rcases o with _ | i
    · exact f.toFinPointed.hom.map_point.symm
    · have h (l : ℕ) (i : Fin l) : (FinPointed.collapseLeft l 1).hom.toFun
          (some (Fin.castAdd 1 i)) = some i := by
        change (Fin.addCases some (fun _ => none) (Fin.castAdd 1 i) : Option (Fin l)) = _
        rw [Fin.addCases_left]
      have h' (l : ℕ) (i : Fin 1) : (FinPointed.collapseLeft l 1).hom.toFun
          (some (Fin.natAdd l i)) = none := by
        change (Fin.addCases some (fun _ => none) (Fin.natAdd l i) : Option (Fin l)) = _
        rw [Fin.addCases_right]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [besideHom_toFinPointed_castAdd, h]
        cases f.toFinPointed.hom.toFun (some i) with
        | none => rfl
        | some a => exact h n a
      · rw [besideHom_toFinPointed_natAdd, h', h']
        exact f.toFinPointed.hom.map_point.symm
  · change ([Fin.castAdd 1 j] : List (Fin (n + 1))).flatMap (besideHom f).fibre =
      (f.fibre j).flatMap fun i => [Fin.castAdd 1 i]
    rw [List.flatMap_singleton, besideHom_fibre_castAdd, List.map_eq_flatMap]

theorem besideHom_keepNew {m n : ℕ} (f : Ass.Hom m n) :
    comp (besideHom f) (keepNew n) = keepNew m := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
    (funext fun j => ?_)
  · change (FinPointed.collapseRight n 1).hom.toFun ((besideHom f).toFinPointed.hom.toFun o) =
      (FinPointed.collapseRight m 1).hom.toFun o
    rcases o with _ | i
    · rfl
    · have h (l : ℕ) (i : Fin l) : (FinPointed.collapseRight l 1).hom.toFun
          (some (Fin.castAdd 1 i)) = none := by
        change (Fin.addCases (fun _ => none) some (Fin.castAdd 1 i) : Option (Fin 1)) = _
        rw [Fin.addCases_left]
      have h' (l : ℕ) (i : Fin 1) : (FinPointed.collapseRight l 1).hom.toFun
          (some (Fin.natAdd l i)) = some i := by
        change (Fin.addCases (fun _ => none) some (Fin.natAdd l i) : Option (Fin 1)) = _
        rw [Fin.addCases_right]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [besideHom_toFinPointed_castAdd, h]
        cases f.toFinPointed.hom.toFun (some i) with
        | none => rfl
        | some a => exact h n a
      · rw [besideHom_toFinPointed_natAdd, h', h']
  · change ([Fin.natAdd n j] : List (Fin (n + 1))).flatMap (besideHom f).fibre = [Fin.natAdd m j]
    rw [List.flatMap_singleton, besideHom_fibre_natAdd]

/-- Forgetting the new place is natural. -/
def forget : beside ⟶ 𝟭 Assoc where
  app n := forgetNew n
  naturality _ _ f := besideHom_forgetNew f

/-- Keeping the new place only is natural. -/
def keep : beside ⟶ (Functor.const Assoc).obj (show Assoc from (1 : ℕ)) where
  app n := keepNew n
  naturality _ _ f := (besideHom_keepNew f).trans (Category.comp_id (obj := Assoc) _).symm

/-- A simplicial set maps to its copy one universe up. -/
def up (X : SSet.{0}) : X ⟶ uliftFunctor.{0}.obj X where
  app _ := TypeCat.ofHom ULift.up

/-- The copy one universe up maps back. -/
def down (X : SSet.{0}) : uliftFunctor.{0}.obj X ⟶ X where
  app _ := TypeCat.ofHom ULift.down

/-- The structure map of the associative ∞-operad over the commutative one over itself. -/
abbrev r : assNerve.{0} ⟶ finPointedNerve.{0} := assProj ≫ 𝟙 _

theorem isActive_besideHom {m n : ℕ} {f : Ass.Hom m n} (hf : FinPointed.IsActive f.toFinPointed) :
    FinPointed.IsActive (besideHom f).toFinPointed := by
  rintro (_ | i) h
  · rfl
  · revert h
    refine Fin.addCases (fun i h => ?_) (fun i h => ?_) i
    · rw [besideHom_toFinPointed_castAdd, Option.map_eq_none_iff] at h
      exact absurd (hf _ h) (by simp)
    · rw [besideHom_toFinPointed_natAdd] at h
      exact absurd h (by simp)

theorem isActiveOver_edge_iff {m n : ℕ} (f : Ass.Hom m n) :
    IsActiveOver r (assEdge f) ↔ FinPointed.IsActive f.toFinPointed := by
  change FinPointed.IsActive (assProj.{0}.app _ (assEdge f)).down.hom ↔ _
  rw [SymmetricMonoidalBasicSanity.assProj_app_edge]
  exact Iff.rfl

/-- The map that puts one more place beside each object. -/
def besideMap : assNerve.{0} ⟶ assNerve.{0} := down _ ≫ nerveMap beside ≫ up _

theorem besideMap_edge {m n : ℕ} (f : Ass.Hom m n) :
    besideMap.app _ (assEdge f) = assEdge (besideHom f) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp (obj := Assoc) _).trans (Category.comp_id (obj := Assoc) _)).symm)

theorem besideMap_mem {m : SimplexCategoryᵒᵖ} {s : assNerve.{0}.obj m}
    (hs : s ∈ (activeSubcategory r).obj m) : besideMap.app _ s ∈ (activeSubcategory r).obj m := by
  rw [OperadBasicSanity.mem_activeSubcategory_iff] at hs ⊢
  intro g
  rw [← NatTrans.naturality_apply]
  obtain ⟨a, b, f, hf⟩ := SymmetricMonoidalBasicSanity.exists_eq_edge (assNerve.{0}.map g.op s)
  have h := hs g
  rw [hf] at h ⊢
  exact (congrArg (IsActiveOver r) (besideMap_edge f)).mpr
    ((isActiveOver_edge_iff _).2 (isActive_besideHom ((isActiveOver_edge_iff f).1 h)))

/-- The functor `• ⊕ ⟨1⟩` on the active part of `Assoc^⊗`. -/
def sumOne : (activeSubcategory r : SSet.{0}) ⟶ activeSubcategory r :=
  Subcomplex.lift ((activeSubcategory r).ι ≫ besideMap) (by
    rintro m _ ⟨s, rfl⟩
    exact besideMap_mem s.2)

/-- The homotopy of a natural transformation between endofunctors of `Assoc^⊗`. -/
def homotopy {F G : Assoc ⥤ Assoc} (α : F ⟶ G) :
    (activeSubcategory r : SSet.{0}) ⊗ Δ[1] ⟶ assNerve.{0} :=
  ((activeSubcategory r).ι ≫ down _) ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α ≫ up _

theorem ι₀_homotopy {F G : Assoc ⥤ Assoc} (α : F ⟶ G) :
    ι₀ ≫ homotopy α = (activeSubcategory r).ι ≫ down _ ≫ nerveMap F ≫ up _ := by
  have h : ι₀ ≫ ((activeSubcategory r).ι ≫ down _) ▷ Δ[1] =
      ((activeSubcategory r).ι ≫ down _) ≫ ι₀ := rfl
  rw [homotopy, ← Category.assoc, h, Category.assoc, InfinityCat.ι₀_nerveHomotopy_assoc,
    Category.assoc]

theorem ι₁_homotopy {F G : Assoc ⥤ Assoc} (α : F ⟶ G) :
    ι₁ ≫ homotopy α = (activeSubcategory r).ι ≫ down _ ≫ nerveMap G ≫ up _ := by
  have h : ι₁ ≫ ((activeSubcategory r).ι ≫ down _) ▷ Δ[1] =
      ((activeSubcategory r).ι ≫ down _) ≫ ι₁ := rfl
  rw [homotopy, ← Category.assoc, h, Category.assoc, InfinityCat.ι₁_nerveHomotopy_assoc,
    Category.assoc]

/-- The components of the homotopy of a transformation are its edges. -/
theorem natTransComponent_homotopy {F G : Assoc ⥤ Assoc} (α : F ⟶ G)
    (x : (activeSubcategory r : SSet.{0}) _⦋0⦌) :
    natTransComponent (homotopy α) x = ULift.up (ComposableArrows.mk₁ (α.app (x.1.down.obj 0))) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by
    refine Eq.trans ?_ ((Category.id_comp (obj := Assoc) _).trans
      (Category.comp_id (obj := Assoc) _)).symm
    refine Eq.trans ?_ (Category.comp_id (obj := Assoc) (α.app (x.1.down.obj 0)))
    exact congrArg (fun w => α.app (x.1.down.obj 0) ≫ w)
      ((congrArg G.map (x.1.down.map_id 0)).trans (G.map_id _))))

/-- A map of `Assoc^⊗` all of whose fibres have one element is inert. -/
theorem isInertOver_edge {m n : ℕ} (f : Ass.Hom m n) (i : Fin n → Fin m)
    (h : ∀ j, f.fibre j = [i j]) : IsInertOver r (assEdge f) := by
  have h' : FinPointed.inert (assProj.{0}.app _ (assEdge f)).down.hom := by
    rw [SymmetricMonoidalBasicSanity.assProj_app_edge]
    change ∀ j : Fin n, ∃! i, f.toFinPointed.hom.toFun i = some j
    intro j
    refine ⟨some (i j), (f.mem_fibre _ j).1 (by rw [h]; exact List.mem_singleton_self _), ?_⟩
    rintro (_ | k) hk
    · exact absurd (f.toFinPointed.hom.map_point.symm.trans hk) (by simp)
    · have := (f.mem_fibre k j).2 hk
      rw [h, List.mem_singleton] at this
      rw [this]
  exact ⟨h', by simpa only [Category.comp_id] using AssCocartesian.isCocartesianEdge_assProj _ h'⟩

/-- `sumOne` is the functor `• ⊕ ⟨1⟩`. -/
theorem isConcatWith_sumOne : IsConcatWith r (assVertex 1) sumOne := by
  refine ⟨homotopy forget, homotopy keep, (ι₀_homotopy _).trans (Subcomplex.lift_ι _ _).symm,
    (ι₀_homotopy _).trans (Subcomplex.lift_ι _ _).symm, (ι₁_homotopy _).trans rfl, ?_, fun x => ?_⟩
  · refine (ι₁_homotopy _).trans ?_
    rw [InfinityCat.nerveMap_const]
    rfl
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, x.1.down.obj 0 = (show Assoc from n) := ⟨_, rfl⟩
    refine ⟨x.1.down.obj 0, 1, ULift.ext _ _ (ComposableArrows.ext₀ rfl),
      ULift.ext _ _ (ComposableArrows.ext₀ rfl), ?_, ?_, ?_, ?_⟩
    · rw [natTransComponent_homotopy]
      exact isInertOver_edge (forgetNew _) (Fin.castAdd 1) fun _ => rfl
    · rw [natTransComponent_homotopy]
      exact isInertOver_edge (keepNew _) (Fin.natAdd _) fun _ => rfl
    · rw [natTransComponent_homotopy]
      exact SymmetricMonoidalBasicSanity.assProj_app_edge (forgetNew _)
    · rw [natTransComponent_homotopy]
      exact SymmetricMonoidalBasicSanity.assProj_app_edge (keepNew _)

/-- The `2`-simplex of two composable maps of `Assoc^⊗`. -/
abbrev triangle {l m n : ℕ} (f : Ass.Hom l m) (g : Ass.Hom m n) : assNerve.{0} _⦋2⦌ :=
  ULift.up (ComposableArrows.mk₂ (X₀ := show Assoc from l) (X₁ := show Assoc from m)
    (X₂ := show Assoc from n) f g)

theorem δ_triangle {l m n : ℕ} (f : Ass.Hom l m) (g : Ass.Hom m n) :
    assNerve.δ 2 (triangle f g) = assEdge f ∧ assNerve.δ 0 (triangle f g) = assEdge g ∧
      assNerve.δ 1 (triangle f g) = assEdge (comp f g) :=
  ⟨ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp (obj := Assoc) _).trans (Category.comp_id (obj := Assoc) _)).symm),
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp (obj := Assoc) _).trans (Category.comp_id (obj := Assoc) _)).symm),
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp (obj := Assoc) _).trans (Category.comp_id (obj := Assoc) _)).symm)⟩

theorem exists_eq_triangle (s : assNerve.{0} _⦋2⦌) :
    ∃ (l m n : ℕ) (f : Ass.Hom l m) (g : Ass.Hom m n), s = triangle f g := by
  obtain ⟨l, m, n, f, g, h⟩ := ComposableArrows.mk₂_surjective s.down
  exact ⟨l, m, n, f, g, ULift.ext _ _ h⟩

/-- The source, the target and the map of an edge of `Assoc^⊗`. -/
theorem sigma_eq_of_assEdge {m n m' n' : ℕ} {f : Ass.Hom m n} {g : Ass.Hom m' n'}
    (h : assEdge.{0} f = assEdge g) :
    (⟨m, n, f⟩ : Σ m n : ℕ, Ass.Hom m n) = ⟨m', n', g⟩ :=
  congrArg (fun e : assNerve.{0} _⦋1⦌ =>
    (⟨e.down.left, e.down.right, e.down.hom⟩ : Σ m n : ℕ, Ass.Hom m n)) h

/-- A `2`-simplex whose last edge is an identity has equal other edges. -/
theorem eq_of_triangle {m n : ℕ} {f g : Ass.Hom m n} {s : assNerve.{0} _⦋2⦌}
    (h2 : assNerve.δ 2 s = assEdge f) (h1 : assNerve.δ 1 s = assEdge g)
    (h0 : assNerve.δ 0 s = assEdge (𝟙 (show Assoc from n))) : f = g := by
  obtain ⟨a, b, c, f', g', rfl⟩ := exists_eq_triangle s
  obtain ⟨e2, e0, e1⟩ := δ_triangle f' g'
  replace h2 := sigma_eq_of_assEdge (e2.symm.trans h2)
  replace h0 := sigma_eq_of_assEdge (e0.symm.trans h0)
  replace h1 := sigma_eq_of_assEdge (e1.symm.trans h1)
  cases h2
  cases h0
  cases h1
  exact (Category.comp_id (obj := Assoc) _).symm

/-- A `2`-simplex with active edges lies in the active part. -/
theorem mem_activeSubcategory_two {O : SSet.{0}} (p : O ⟶ finPointedNerve.{0}) {s : O _⦋2⦌}
    (h : ∀ i, IsActiveOver p (O.δ i s)) : s ∈ (activeSubcategory p).obj (op ⦋2⦌) := by
  refine (OperadBasicSanity.mem_activeSubcategory_iff p s).2 fun g => ?_
  by_cases hg : Function.Injective g.toOrderHom
  · have : Mono g := SimplexCategory.mono_iff_injective.2 hg
    obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono g
    exact h i
  · obtain ⟨i, k, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective g hg
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hk : O.map (SimplexCategory.σ 0 ≫ k).op s = O.σ 0 (O.map k.op s) :=
      Functor.map_comp_apply O _ _ s
    rw [hk]
    exact OperadBasicSanity.isActiveOver_σ p _

theorem triangle_mem {l m n : ℕ} {f : Ass.Hom l m} {g : Ass.Hom m n}
    (hf : FinPointed.IsActive f.toFinPointed) (hg : FinPointed.IsActive g.toFinPointed) :
    triangle f g ∈ (activeSubcategory r).obj (op ⦋2⦌) := by
  obtain ⟨e2, e0, e1⟩ := δ_triangle f g
  refine mem_activeSubcategory_two r fun i => ?_
  fin_cases i
  · exact (congrArg (IsActiveOver r) e0).mpr ((isActiveOver_edge_iff _).2 hg)
  · exact (congrArg (IsActiveOver r) e1).mpr ((isActiveOver_edge_iff _).2 fun i hi => hf i (hg _ hi))
  · exact (congrArg (IsActiveOver r) e2).mpr ((isActiveOver_edge_iff _).2 hf)

/-- The map `⟨0⟩ → ⟨1⟩` of `Assoc^⊗`: the empty product. -/
def emptyProduct : Ass.Hom 0 1 where
  toFinPointed := FinPointed.ofPartial fun i => i.elim0
  fibre _ := []
  nodup _ := List.nodup_nil
  mem_fibre i := i.elim0

/-- The product of two factors in either order. -/
abbrev product (l : List (Fin 2)) (hl : l.Nodup) (h : ∀ i, i ∈ l) : Ass.Hom 2 1 :=
  SymmetricMonoidalBasicSanity.foldAss l hl h

/-- Slotting the empty product in beside a factor changes nothing, on either side. -/
theorem besideHom_emptyProduct {l : List (Fin 2)} (hl : l.Nodup) (h : ∀ i, i ∈ l)
    (hf : l.flatMap (besideHom emptyProduct).fibre = [0]) :
    comp (besideHom emptyProduct) (product l hl h) = 𝟙 (show Assoc from (1 : ℕ)) := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
    (funext fun j => hf.trans (congrArg (fun i => [i]) (Subsingleton.elim (α := Fin 1) _ _)))
  rcases o with _ | i
  · rfl
  · obtain rfl : i = Fin.natAdd 0 0 := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (product l hl h).toFinPointed.hom.toFun
      (besideHom_toFinPointed_natAdd emptyProduct 0)

/-- The triangles that differ in the order of the factors only have one image in `Fin∗`. -/
theorem assProj_triangle_product {m : ℕ} (f : Ass.Hom m 2) {l l' : List (Fin 2)} (hl : l.Nodup)
    (h : ∀ i, i ∈ l) (hl' : l'.Nodup) (h' : ∀ i, i ∈ l') :
    assProj.{0}.app _ (triangle f (product l hl h)) =
      assProj.app _ (triangle f (product l' hl' h')) :=
  ULift.ext _ _ (ComposableArrows.ext₂ rfl rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- If a `3`-simplex has the triangles of `f`, `g` and of `f`, `g'` as faces, and its last edge is an
identity, then `g = g'`. -/
theorem eq_of_faces {l m n : ℕ} {f : Ass.Hom l m} {g g' : Ass.Hom m n} {Φ : assNerve.{0} _⦋3⦌}
    (h3 : assNerve.δ 3 Φ = triangle f g) (h2 : assNerve.δ 2 Φ = triangle f g')
    (h1 : assNerve.δ 0 (assNerve.δ 1 Φ) = assEdge (𝟙 (show Assoc from n))) : g = g' := by
  refine eq_of_triangle (s := assNerve.δ 0 Φ) ?_ ?_ ?_
  · exact (δ_comp_δ_apply (i := 0) (j := 2) (by decide) Φ).symm.trans
      ((congrArg (assNerve.δ 0) h3).trans (δ_triangle f g).2.1)
  · exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) Φ).symm.trans
      ((congrArg (assNerve.δ 0) h2).trans (δ_triangle f g').2.1)
  · exact (δ_comp_δ_self_apply (i := 0) Φ).trans h1

/-- The edge of a diagram, with one more place put beside. -/
theorem edgeOf_sumOne {m n : ℕ} {f : Ass.Hom m n} {φ : rightCone (Δ[0] : SSet.{0}) ≅ Δ[1]}
    {d : rightCone Δ[0] ⟶ (activeSubcategory r : SSet.{0})}
    (hd : d ≫ (activeSubcategory r).ι = φ.hom ≫ SSet.yonedaEquiv.symm (assEdge f)) :
    (LeftCone.edgeOf (d ≫ sumOne)).1 = assEdge (besideHom f) := by
  have e : (LeftCone.edgeOf d).1 = assEdge f := by
    refine (LeftCone.edgeOf_comp d (activeSubcategory r).ι).symm.trans ?_
    rw [hd]
    refine (LeftCone.edgeOf_comp φ.hom _).trans ?_
    rw [LeftCone.edgeOf_iso]
    exact yonedaEquiv_symm_app_id _
  exact (congrArg Subtype.val (LeftCone.edgeOf_comp d sumOne)).trans
    ((congrArg (besideMap.app _) e).trans (besideMap_edge _))

theorem isActive_emptyProduct : FinPointed.IsActive emptyProduct.toFinPointed := by
  rintro (_ | i) -
  · rfl
  · exact i.elim0

theorem isActive_product {l : List (Fin 2)} (hl : l.Nodup) (h : ∀ i, i ∈ l) :
    FinPointed.IsActive (product l hl h).toFinPointed := by
  rintro (_ | i) hi
  · rfl
  · exact absurd hi (by simp [SymmetricMonoidalBasicSanity.foldAss, FinPointed.ofPartial])

theorem δ_σ_assEdge_id {n : ℕ} :
    assNerve.δ 0 (assNerve.σ 1 (assEdge.{0} (𝟙 (show Assoc from n)))) =
      assEdge (𝟙 (show Assoc from n)) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp (obj := Assoc) _).trans (Category.comp_id (obj := Assoc) _)).symm)

/-- The empty product is no unit object of the associative ∞-operad over the commutative one:
slotted in beside a factor, it does not tell `xy` from `yx`. -/
theorem not_isUnitEdge_emptyProduct :
    ¬ IsUnitEdge (𝟙 finPointedNerve.{0}) assProj.{0} (assEdge emptyProduct) := by
  rintro ⟨-, -, φ, d, hd, h⟩
  have hp := h (assVertex 1) sumOne isConcatWith_sumOne
  have he := edgeOf_sumOne hd
  have ha := isActive_besideHom isActive_emptyProduct
  obtain ⟨a2, a0, a1⟩ := δ_triangle (besideHom emptyProduct) (product [0, 1] (by decide) (by decide))
  obtain ⟨b2, b0, b1⟩ := δ_triangle (besideHom emptyProduct) (product [1, 0] (by decide) (by decide))
  rw [besideHom_emptyProduct _ _ rfl] at a1 b1
  have h1 : r.app _ (assNerve.δ 0 (assEdge (𝟙 (show Assoc from (1 : ℕ))))) = finStarVertex 1 :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  obtain ⟨Φ, e3, e2, e1⟩ := LeftCone.exists_homotopy hp
    (s₁ := ⟨triangle (besideHom emptyProduct) (product [0, 1] (by decide) (by decide)),
      triangle_mem ha (isActive_product _ _)⟩)
    (s₂ := ⟨triangle (besideHom emptyProduct) (product [1, 0] (by decide) (by decide)),
      triangle_mem ha (isActive_product _ _)⟩) (Subtype.ext (a2.trans he.symm))
      (Subtype.ext (b2.trans he.symm)) (Subtype.ext (a1.trans b1.symm))
      (assProj_triangle_product _ _ _ _ _) ((congrArg (fun e => r.app _ (assNerve.δ 0 e)) a1).trans h1)
  refine SymmetricMonoidalBasicSanity.foldAss_ne (eq_of_faces (Φ := Φ.1) (congrArg Subtype.val e3)
    (congrArg Subtype.val e2) ((congrArg (assNerve.δ 0) ((congrArg Subtype.val e1).trans
      (congrArg (assNerve.σ 1) a1))).trans δ_σ_assEdge_id))

end AdditionalLemmas.AssocUnit

end
