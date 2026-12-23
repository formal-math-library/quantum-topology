import Canon.Bridge.Proofs.DerivedGeometry.ModuleShift
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.MainEquivalence.SingularSupport.ConeShift
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ConnectingMaps
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.StrictTransformations

/-!
# The shift of modules and the shift of their homotopy category

A semifree module, the cone of its identity and its shift by one form a suspension square in the
infinity-category of modules. So the shift of modules is the shift of the triangulated category,
naturally for all classes of degree zero.

## Main definitions and results

* `DerivedGeometry.stableObject`, `DerivedGeometry.stableClass`: modules and classes of degree zero
  in the triangulated category.
* `DerivedGeometry.shiftConnecting`: the identification of the shifts.
* `DerivedGeometry.stableClass_comp_shiftConnecting`: it is natural.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  InfinityFoundations
open SatakeTheory (StableHomotopy)

noncomputable section

namespace DerivedGeometry

open SemifreeModule DGModule

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [Field k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

section Squares

variable (R) in
/-- The module without generators. -/
def emptyModule : (semifreeModules R).Obj :=
  SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)

instance : IsEmpty (SemifreeModule.basis (emptyModule R : SemifreeModule R.1.obj)) :=
  ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩

/-- The commutative square of a module, the cone of its identity and its shift. -/
abbrev shiftSquare (M : SemifreeModule R.1.obj) : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj :=
  quotientSquare (L := (M : (semifreeModules R).Obj))
    (K := (cone (𝟙 M.toDGModule) : (semifreeModules R).Obj))
    (P := (M.shift 1 : (semifreeModules R).Obj)) (Z := emptyModule R) M.isCellQuotient_coneProj

/-- A corner of the square of a commutative square of modules. -/
theorem strictSquare_vertex (S : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj) (a b : Fin 2) :
    (CoherentNerve.strictSquare S ≫ toModuleCategory R).app _ (unitSquareVertex a b) =
      moduleObject R (S.obj (a, b)) :=
  (congrArg ((toModuleCategory R).app _) (semifreeSquare_vertex _ a b)).trans
    (toModuleCategory_vertexOf _)

/-- The module without generators is a zero object. -/
theorem isZeroVertex_emptyModule :
    IsZeroVertex (moduleCategory R) (moduleObject R (emptyModule R : SemifreeModule R.1.obj)) :=
  toModuleCategory_vertexOf (R := R) (emptyModule R : SemifreeModule R.1.obj) ▸
    isZeroVertex_app_iso (moduleNerveIso R) (isZeroVertex_of_isEmpty (Z := emptyModule R) _ rfl)

/-- Maps into a module without generators agree. -/
theorem hom_ext_of_isEmpty_target {X Z : (semifreeModules R).Obj}
    [IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj))] (f g : X ⟶ Z) : f = g := by
  obtain ⟨f, rfl⟩ := (moduleHom_bijective _ _).2 f
  obtain ⟨g, rfl⟩ := (moduleHom_bijective _ _).2 g
  exact congrArg moduleHom (DGModule.hom_ext fun _ => Finsupp.ext fun i =>
    isEmptyElim (α := SemifreeModule.basis (Z : SemifreeModule R.1.obj)) i)

/-- Maps out of a module without generators agree. -/
theorem hom_ext_of_isEmpty_source {X Z : (semifreeModules R).Obj}
    [IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj))] (f g : Z ⟶ X) : f = g := by
  obtain ⟨f, rfl⟩ := (moduleHom_bijective _ _).2 f
  obtain ⟨g, rfl⟩ := (moduleHom_bijective _ _).2 g
  exact congrArg moduleHom (SemifreeModule.hom_ext _ fun i =>
    isEmptyElim (α := SemifreeModule.basis (Z : SemifreeModule R.1.obj)) i)

/-- Every map from a module to the first corner of a square with a null homotopy extends to a
transformation of the square of the module. -/
theorem exists_shiftSquare_hom (M : SemifreeModule R.1.obj)
    {S : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj}
    [IsEmpty (SemifreeModule.basis (S.obj (0, 1) : SemifreeModule R.1.obj))]
    {i : (S.obj (0, 0) : SemifreeModule R.1.obj).toDGModule ⟶
      (S.obj (1, 0) : SemifreeModule R.1.obj).toDGModule}
    {q : (S.obj (1, 0) : SemifreeModule R.1.obj).toDGModule ⟶
      (S.obj (1, 1) : SemifreeModule R.1.obj).toDGModule} (hiq : i ≫ q = 0)
    (hi : S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0))) = moduleHom i)
    (hq : S.map (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1))) = moduleHom q)
    {κ : (S.obj (0, 0) : SemifreeModule R.1.obj).toDGModule.carrier →+
      (S.obj (1, 0) : SemifreeModule R.1.obj).toDGModule.carrier}
    (hκ : κ ∈ gradedHom _ _ 1) (hd : homD _ _ 1 κ = i.toLinearMap.toAddMonoidHom)
    (b : M.toDGModule ⟶ (S.obj (0, 0) : SemifreeModule R.1.obj).toDGModule) :
    ∃ (τ : shiftSquare M ⟶ S)
      (c : (M.shift 1).toDGModule ⟶ (S.obj (1, 1) : SemifreeModule R.1.obj).toDGModule),
      τ.app (0, 0) = moduleHom (M := (M : (semifreeModules R).Obj)) b ∧
      τ.app (1, 1) = moduleHom (M := (M.shift 1 : (semifreeModules R).Obj)) c ∧
      ∀ x, c.toLinearMap (M.shiftCycle.1 x) = q.toLinearMap (κ (b.toLinearMap x)) := by
  obtain ⟨b', c, h₁, h₂, h₃⟩ := exists_coneMap_shiftMap M hiq hκ hd b
  let α : ∀ x : Fin 2 × Fin 2, (shiftSquare M).obj x ⟶ S.obj x := fun x => match x with
    | (0, 0) => moduleHom (M := (M : (semifreeModules R).Obj)) b
    | (1, 0) => moduleHom (M := (cone (𝟙 M.toDGModule) : (semifreeModules R).Obj)) b'
    | (0, 1) => moduleHom (M := emptyModule R) 0
    | (1, 1) => moduleHom (M := (M.shift 1 : (semifreeModules R).Obj)) c
  refine ⟨CoherentNerve.squareOfHom _ α ?_ ?_ ?_ ?_, c, rfl, rfl, h₃⟩
  · rw [hi]
    exact (moduleHom_comp _ _).symm.trans ((congrArg moduleHom h₁).trans (moduleHom_comp _ _))
  · exact hom_ext_of_isEmpty_target _ _
  · rw [hq]
    exact (moduleHom_comp _ _).symm.trans ((congrArg moduleHom h₂).trans (moduleHom_comp _ _))
  · exact hom_ext_of_isEmpty_source (Z := emptyModule R) _ _

end Squares

section Classes

variable {M N P : SemifreeModule R.1.obj} {m n l : ℤ} {s : homHomology M.toDGModule N.toDGModule m}
  {t : homHomology N.toDGModule M.toDGModule (-m)}

/-- Composition before an invertible class is injective. -/
theorem homComp_injective_of_inverse (hst : homComp (neg_add_cancel m) s t = homId _)
    (h : m + n = l) :
    Function.Injective fun y : homHomology N.toDGModule P.toDGModule n => homComp h y s :=
  Function.LeftInverse.injective (g := fun y => homComp (by omega : -m + l = n) y t) fun y =>
    (homComp_assoc (neg_add_cancel m) h (zero_add n) _ y s t).symm.trans
      ((congrArg (homComp (zero_add n) y) hst).trans (DG.homComp_homId_right y))

/-- Composition after an invertible class is bijective. -/
theorem homComp_bijective_of_inverse (hts : homComp (add_neg_cancel m) t s = homId _)
    (hst : homComp (neg_add_cancel m) s t = homId _) (h : n + m = l) :
    Function.Bijective fun y : homHomology P.toDGModule M.toDGModule n => homComp h s y :=
  Function.bijective_iff_has_inverse.2 ⟨fun y => homComp (by omega : l + -m = n) t y,
    fun y => (homComp_assoc h (add_neg_cancel m) _ (add_zero n) t s y).trans
      ((congrArg (fun z => homComp (add_zero n) z y) hts).trans (DG.homComp_homId_left y)),
    fun y => (homComp_assoc (by omega : l + -m = n) (neg_add_cancel m) _ (add_zero l) s t y).trans
      ((congrArg (fun z => homComp (add_zero l) z y) hst).trans (DG.homComp_homId_left y))⟩

end Classes

variable [CharZero k]

/-- The square of a module is a suspension square. -/
theorem shiftSquare_mem (M : SemifreeModule R.1.obj) :
    diagramVertex (CoherentNerve.strictSquare (shiftSquare M) ≫ toModuleCategory R) ∈
      (suspensionDiagrams (moduleCategory R)).obj (op ⦋0⦌) := by
  have := quasicategory_moduleCategory R
  rw [mem_suspensionDiagrams_iff, homOfVertex_diagramVertex_eq]
  have h := isPushoutSquare_quotientSquare (L := (M : (semifreeModules R).Obj))
    (K := (cone (𝟙 M.toDGModule) : (semifreeModules R).Obj))
    (P := (M.shift 1 : (semifreeModules R).Obj)) (Z := emptyModule R) M.isCellQuotient_coneProj
  have h' := (isPushoutSquare_comp_iso_iff (CoherentNerve.strictSquare (shiftSquare M))
    (toModuleCategory R)).2 h
  exact ⟨⟨(strictSquare_vertex (shiftSquare M) 0 1).symm ▸ isZeroVertex_emptyModule, h'⟩,
    (strictSquare_vertex (shiftSquare M) 1 0).symm ▸ isZeroVertex_cone_id M⟩

/-- The object of a semifree module in the triangulated category of modules. -/
def stableObject (M : SemifreeModule R.1.obj) :
    StableHomotopy (isStableCategory_moduleCategory R) :=
  StableHomotopy.ofVertex _ (moduleObject R M)

/-- The map of the triangulated category given by a class of degree zero. -/
def stableClass {P Q : SemifreeModule R.1.obj} (y : homHomology P.toDGModule Q.toDGModule 0) :
    stableObject P ⟶ stableObject Q :=
  hoClass y

/-- The class of the identity. -/
theorem stableClass_homId (P : SemifreeModule R.1.obj) :
    stableClass (homId P.toDGModule) = 𝟙 (stableObject P) :=
  hoClass_homId

/-- The class of a composite. -/
theorem stableClass_homComp {P Q T : SemifreeModule R.1.obj}
    (y : homHomology Q.toDGModule T.toDGModule 0) (x : homHomology P.toDGModule Q.toDGModule 0) :
    stableClass (homComp (add_zero 0) y x) = stableClass x ≫ stableClass y :=
  hoClass_homComp y x

/-- Every map between modules has a class, and only one. -/
theorem stableClass_bijective {P Q : SemifreeModule R.1.obj} :
    Function.Bijective (stableClass (P := P) (Q := Q)) :=
  hoClass_bijective

/-- The connecting map of a strict suspension square of modules. -/
def strictConnecting {S : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj}
    (hS : diagramVertex (CoherentNerve.strictSquare S ≫ toModuleCategory R) ∈
      (suspensionDiagrams (moduleCategory R)).obj (op ⦋0⦌)) :
    stableObject (S.obj (1, 1) : SemifreeModule R.1.obj) ⟶
      (stableObject (S.obj (0, 0) : SemifreeModule R.1.obj))⟦(1 : ℤ)⟧ :=
  StableHomotopy.connecting _ hS (strictSquare_vertex S 0 0) (strictSquare_vertex S 1 1)

variable (M : SemifreeModule R.1.obj)

/-- The shift of modules is the shift of the triangulated category. -/
def shiftConnecting : stableObject (M.shift 1) ⟶ (stableObject M)⟦(1 : ℤ)⟧ :=
  StableHomotopy.connecting _ (shiftSquare_mem M) (x := moduleObject R M)
    (y := moduleObject R (M.shift 1)) (strictSquare_vertex (shiftSquare M) 0 0)
    (strictSquare_vertex (shiftSquare M) 1 1)

instance : IsIso (shiftConnecting M) :=
  inferInstanceAs (IsIso (StableHomotopy.connecting _ (shiftSquare_mem M)
    (strictSquare_vertex (shiftSquare M) 0 0) (strictSquare_vertex (shiftSquare M) 1 1)))

/-- Connecting maps are natural for transformations. -/
theorem stableClass_comp_strictConnecting {S : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj}
    (hS : diagramVertex (CoherentNerve.strictSquare S ≫ toModuleCategory R) ∈
      (suspensionDiagrams (moduleCategory R)).obj (op ⦋0⦌)) (τ : shiftSquare M ⟶ S)
    {b : M.toDGModule ⟶ (S.obj (0, 0) : SemifreeModule R.1.obj).toDGModule}
    {c : (M.shift 1).toDGModule ⟶ (S.obj (1, 1) : SemifreeModule R.1.obj).toDGModule}
    (hb : τ.app (0, 0) = moduleHom (M := (M : (semifreeModules R).Obj)) b)
    (hc : τ.app (1, 1) = moduleHom (M := (M.shift 1 : (semifreeModules R).Obj)) c) :
    stableClass (homClass (homCycleOfHom c)) ≫ strictConnecting hS =
      shiftConnecting M ≫ (stableClass (homClass (homCycleOfHom b)))⟦(1 : ℤ)⟧' := by
  have h₀ : ι₀ ≫ CoherentNerve.strictHomotopy τ ≫ toModuleCategory R =
      CoherentNerve.strictSquare (shiftSquare M) ≫ toModuleCategory R := by
    rw [← Category.assoc, CoherentNerve.ι₀_strictHomotopy]
  have h₁ : ι₁ ≫ CoherentNerve.strictHomotopy τ ≫ toModuleCategory R =
      CoherentNerve.strictSquare S ≫ toModuleCategory R := by
    rw [← Category.assoc, CoherentNerve.ι₁_strictHomotopy]
  have he (i : Fin 2) : (toModuleCategory R).app (op ⦋1⦌) ((CoherentNerve.ofNerve _).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (τ.app (i, i)))) = yonedaEquiv
        (lift (SSet.const (unitSquareVertex i i)) (𝟙 Δ[1]) ≫
          CoherentNerve.strictHomotopy τ ≫ toModuleCategory R) := by
    rw [← Category.assoc, yonedaEquiv_comp, CoherentNerve.component_strictHomotopy]
  refine StableHomotopy.ofEdge_comp_connecting _ (shiftSquare_mem M) hS _ h₀ h₁ _ _ _ _
    (chainMapEdge (homCycleOfHom b)) (chainMapEdge (homCycleOfHom c)) (Eq.trans ?_ (he 0))
      (Eq.trans ?_ (he 1))
  · rw [hb]
    exact (toModuleCategory_edge b).symm
  · rw [hc]
    exact (toModuleCategory_edge c).symm

/-- The class of the suspension of a module. -/
abbrev shiftClass : homHomology M.toDGModule (M.shift 1).toDGModule 1 :=
  homClass M.shiftCycle

omit [CharZero k] in
/-- The suspension is invertible on classes. -/
theorem exists_shiftClass_inverse : ∃ t : homHomology (M.shift 1).toDGModule M.toDGModule (-1),
    homComp (add_neg_cancel 1) t (shiftClass M) = homId _ ∧
      homComp (neg_add_cancel 1) (shiftClass M) t = homId _ := by
  obtain ⟨t, h₁, h₂⟩ := M.exists_shiftCycle_inverse
  exact ⟨homClass t, congrArg homClass (Subtype.ext (AddMonoidHom.ext h₁)),
    congrArg homClass (Subtype.ext (AddMonoidHom.ext h₂))⟩

/-- **Shifting is natural**: a class and its shift correspond along the connecting maps. -/
theorem stableClass_comp_shiftConnecting {N : SemifreeModule R.1.obj}
    (b : homHomology M.toDGModule N.toDGModule 0)
    (c : homHomology (M.shift 1).toDGModule (N.shift 1).toDGModule 0)
    (h : homComp (add_zero 1) c (shiftClass M) = homComp (zero_add 1) (shiftClass N) b) :
    stableClass c ≫ shiftConnecting N = shiftConnecting M ≫ (stableClass b)⟦(1 : ℤ)⟧' := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  obtain ⟨b, rfl⟩ := exists_homCycleOfHom_eq b
  have hN := N.isCellQuotient_coneProj
  have : IsEmpty (SemifreeModule.basis ((shiftSquare N).obj (0, 1) : SemifreeModule R.1.obj)) :=
    inferInstanceAs (IsEmpty (SemifreeModule.basis (emptyModule R : SemifreeModule R.1.obj)))
  obtain ⟨τ, c₀, hb, hc, hs⟩ := exists_shiftSquare_hom M (S := shiftSquare N)
    hN.incl_comp_proj (CoherentNerve.squareOf_first _ _) (CoherentNerve.squareOf_third _ _)
    N.coneHomotopy_mem N.homD_coneHomotopy b
  obtain ⟨t, -, ht⟩ := exists_shiftClass_inverse M
  obtain rfl : c = homClass (homCycleOfHom c₀) := homComp_injective_of_inverse ht _ (h.trans
    (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => (hs x).symm))))
  exact stableClass_comp_strictConnecting M (shiftSquare_mem N) τ hb hc

end DerivedGeometry

end
