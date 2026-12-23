import Canon.Other.Proofs.HigherCategory.Morita.Monoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CellTuples
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveEquivalence

/-!
# The values of an `E_{m+n}`-monoidal quasicategory at outer indices

The cells of a concatenated multi-simplex are pairs of cells, so at the unit outer index one has an
`E_n`-monoidal quasicategory, whose space of composite algebras is the inner part there.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

variable {m n : ℕ}

namespace MultiSimplex

/-- Two unit indices concatenate to the unit index. -/
theorem joinIndex_one : (MultiSimplex.joinIndex m n).obj (one m, one n) = one (m + n) :=
  funext fun i ↦ by induction i using Fin.addCases <;> simp [joinIndex, Functor.pi']

/-- The outer indices come first. -/
theorem joinIndex_left (a : MultiSimplex m) (k : MultiSimplex n) (i : Fin m) :
    (joinIndex m n).obj (a, k) (Fin.castAdd n i) = a i := by
  simp [joinIndex, Functor.pi']

/-- The inner indices come last. -/
theorem joinIndex_right (a : MultiSimplex m) (k : MultiSimplex n) (j : Fin n) :
    (joinIndex m n).obj (a, k) (Fin.natAdd m j) = k j := by
  simp [joinIndex, Functor.pi']

/-- Unit intervals along an equality of ordinals. -/
theorem mkOfSucc_cast {p q : SimplexCategory} (h : p = q) (c : Fin p.len) :
    SimplexCategory.mkOfSucc (Fin.cast (congrArg SimplexCategory.len h) c) =
      SimplexCategory.mkOfSucc c ≫ eqToHom h := by
  subst h; simp

/-- The cells of `(a, k)` are the pairs of a cell of `a` and one of `k`. -/
def cellEquiv (a : MultiSimplex m) (k : MultiSimplex n) :
    Cell a × Cell k ≃ Cell ((joinIndex m n).obj (a, k)) where
  toFun c := Fin.addCases
    (fun i ↦ Fin.cast (congrArg SimplexCategory.len (joinIndex_left a k i)).symm (c.1 i))
    (fun j ↦ Fin.cast (congrArg SimplexCategory.len (joinIndex_right a k j)).symm (c.2 j))
  invFun d :=
    (fun i ↦ Fin.cast (congrArg SimplexCategory.len (joinIndex_left a k i)) (d (Fin.castAdd n i)),
      fun j ↦ Fin.cast (congrArg SimplexCategory.len (joinIndex_right a k j)) (d (Fin.natAdd m j)))
  left_inv c := Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp)
  right_inv d := funext fun i ↦ by induction i using Fin.addCases <;> simp

/-- On an outer index a cell is the cell of the outer multi-simplex. -/
theorem cellEquiv_left (a : MultiSimplex m) (k : MultiSimplex n) (c : Cell a × Cell k) (i : Fin m) :
    cellEquiv a k c (Fin.castAdd n i) =
      Fin.cast (congrArg SimplexCategory.len (joinIndex_left a k i)).symm (c.1 i) :=
  Fin.addCases_left (motive := fun i ↦ Fin ((joinIndex m n).obj (a, k) i).len)
    (left := fun i ↦ Fin.cast (congrArg SimplexCategory.len (joinIndex_left a k i)).symm (c.1 i))
    (right := fun j ↦ Fin.cast (congrArg SimplexCategory.len (joinIndex_right a k j)).symm (c.2 j))
        i

/-- On an inner index a cell is the cell of the inner multi-simplex. -/
theorem cellEquiv_right (a : MultiSimplex m) (k : MultiSimplex n) (c : Cell a × Cell k) (j : Fin n)
    :
    cellEquiv a k c (Fin.natAdd m j) =
      Fin.cast (congrArg SimplexCategory.len (joinIndex_right a k j)).symm (c.2 j) :=
  Fin.addCases_right (motive := fun i ↦ Fin ((joinIndex m n).obj (a, k) i).len)
    (left := fun i ↦ Fin.cast (congrArg SimplexCategory.len (joinIndex_left a k i)).symm (c.1 i))
    (right := fun j ↦ Fin.cast (congrArg SimplexCategory.len (joinIndex_right a k j)).symm (c.2 j))
        j

/-- The inclusions of corresponding cells agree. -/
theorem cellMap_cellEquiv (a : MultiSimplex m) (k : MultiSimplex n) (c : Cell a × Cell k) :
    cellMap (cellEquiv a k c) = eqToHom joinIndex_one.symm ≫
      (joinIndex m n).map (CategoryTheory.Prod.mkHom (cellMap c.1) (cellMap c.2) :
        (one m, one n) ⟶ (a, k)) := by
  funext i
  simp only [Pi.comp_apply, joinIndex, Functor.pi'_map]
  erw [CategoryTheory.Functor.eqToHom_proj]
  induction i using Fin.addCases with
  | left i =>
    rw [Functor.congr_hom (Fin.addCases_left i)]
    change SimplexCategory.mkOfSucc (cellEquiv a k c _) = _
    rw [cellEquiv_left, mkOfSucc_cast (joinIndex_left a k i).symm]
    simp [cellMap]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  | right j =>
    rw [Functor.congr_hom (Fin.addCases_right j)]
    change SimplexCategory.mkOfSucc (cellEquiv a k c _) = _
    rw [cellEquiv_right, mkOfSucc_cast (joinIndex_right a k j).symm]
    simp [cellMap]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

end MultiSimplex

namespace EnMonoidalQuasicategory

open MultiSimplex

/-- The value at `(a, k)` is a product over the cells of `a` and those of `k`. -/
theorem segal_join (C : EnMonoidalQuasicategory.{u} (m + n)) (a : MultiSimplex m)
    (k : MultiSimplex n) {I : Type} [Fintype I] (e : I ≃ Cell a × Cell k) :
    SSet.IsCategoricalEquivalence_o (Pi.lift fun i : I ↦
      C.diagram.map ((joinIndex m n).map (CategoryTheory.Prod.mkHom (cellMap (e i).1)
        (cellMap (e i).2) : (one m, one n) ⟶ (a, k))).op) := by
  let K := (joinIndex m n).obj (a, k)
  let t : C.underlying ⟶ C.diagram.obj (op ((joinIndex m n).obj (one m, one n))) :=
    eqToHom (congrArg (fun x ↦ C.diagram.obj (op x)) joinIndex_one.symm)
  let w := (Pi.whiskerEquiv (f := fun _ : I ↦ C.diagram.obj
    (op ((joinIndex m n).obj (one m, one n)))) (g := fun _ : Cell K ↦ C.underlying)
    (e.trans (cellEquiv a k)) fun _ ↦ asIso t).inv
  refine Eq.mp (congrArg SSet.IsCategoricalEquivalence_o ?_) ((C.segal K).comp_isIso w)
  refine Pi.hom_ext _ _ fun c ↦ ?_
  simp [w, t, cellMap_cellEquiv]
  rw [eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- At `([1], …, [1])` one has an `E_n`-monoidal quasicategory. -/
theorem exists_underlying (C : EnMonoidalQuasicategory.{u} (m + n)) :
    ∃ D : EnMonoidalQuasicategory.{u} n, D.diagram = C.outerDiagram.obj (op (one m)) := by
  refine ⟨⟨_, fun k ↦ C.isQuasicategory _, fun k ↦ ?_⟩, rfl⟩
  refine Eq.mp (congrArg SSet.IsCategoricalEquivalence_o ?_) (segal_join C (one m) k
    { toFun := fun c ↦ (orderedMonoidEn.oneCell m, c)
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ Prod.ext (funext fun i ↦ Subsingleton.elim (α := Fin 1) _ _) rfl })
  refine Pi.hom_ext _ _ fun c ↦ ?_
  refine (Pi.lift_π _ c).trans ?_
  erw [Pi.lift_π]
  refine congrArg (fun f : one m ⟶ one m ↦ C.diagram.map ((joinIndex m n).map
    (CategoryTheory.Prod.mkHom f (cellMap c) : (one m, one n) ⟶ (one m, k))).op) ?_
  exact funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun (x : Fin 2) ↦ by fin_cases x <;> rfl))

/-- The outer indices of a fixed inner part are constant. -/
theorem outerProj_innerIncl (a : MultiSimplex m) :
    innerIncl a ⋙ outerProj m (n + 1) = (Functor.const _).obj a :=
  CategoryTheory.Functor.ext (fun j ↦ funext fun i ↦ by simp [outerProj, innerIncl, Functor.pi'])
    fun j j' f ↦ funext fun i ↦ by
      simp [outerProj, innerIncl, Functor.pi']
      erw [CategoryTheory.Functor.eqToHom_proj, Functor.congr_hom (Fin.addCases_left i)]
      simp
      rfl

/-- The inner indices of a fixed inner part vary freely. -/
theorem innerProj_innerIncl (a : MultiSimplex m) :
    innerIncl a ⋙ innerProj m (n + 1) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun j ↦ funext fun i ↦ by simp [innerProj, innerIncl, Functor.pi'])
    fun j j' f ↦ funext fun i ↦ by
      simp [innerProj, innerIncl, Functor.pi']
      erw [CategoryTheory.Functor.eqToHom_proj, CategoryTheory.Functor.eqToHom_proj,
          Functor.congr_hom (Fin.addCases_right i)]
      simp
      rfl

/-- At fixed first indices one has the space of composite algebras of that value. -/
theorem innerPart_splitOuterOp_moritaSpace (C : EnMonoidalQuasicategory.{u} (m + n))
    (a : MultiSimplex m) :
    MultiSimplicialSpace.innerPart
        ((splitOuterOp m (n + 1)).functor ⋙ moritaSpace C.outerDiagram) a =
      (Functor.curry.obj (moritaSpace C.outerDiagram)).obj (op a) := by
  change Functor.prod' (innerIncl a ⋙ outerProj m (n + 1)).op
    (innerIncl a ⋙ innerProj m (n + 1)).op ⋙ moritaSpace C.outerDiagram = _
  rw [outerProj_innerIncl, innerProj_innerIncl]
  rfl

end EnMonoidalQuasicategory

end Canon
