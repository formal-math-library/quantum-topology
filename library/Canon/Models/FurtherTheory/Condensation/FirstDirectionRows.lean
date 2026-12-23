import Canon.HigherFusion.Condensation.Completeness
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Models.HigherFusion.Condensation.NerveSplitting

/-!
# The rows of the first direction of a 2-uple simplicial space

For every multi-index `b` of the second direction the levels `(-, b)` of a 2-uple simplicial
space form a 1-uple one, its row at `b`, functorially in `b`.  A map of the row at `0` into the
nerve of a category gives a map into that category seen as a 2-category with identity 2-arrows as
soon as it takes equal values at the two faces of the row at `1`.

## Main definitions

* `FurtherTheory.Condensation.row`, `FurtherTheory.Condensation.rowMap`.
* `FurtherTheory.Condensation.rowComponents`: the objects of a row in given components.

## Main results

* `FurtherTheory.Condensation.exists_natTrans_extension_of_row`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

namespace FurtherTheory.Condensation

variable (R : NUpleSimplicialSpace.{u} 2)

/-- The row at `b`. -/
noncomputable def row (b : Fin 1 → SimplexCategory) : NUpleSimplicialSpace.{u} 1 :=
  ofSimplicial.obj (R.curry ⋙ (evaluation _ _).obj (op b))

/-- The map of rows along a morphism of the second direction. -/
noncomputable def rowMap {b b' : Fin 1 → SimplexCategory} (f : b ⟶ b') : row R b' ⟶ row R b :=
  ofSimplicial.map (Functor.whiskerLeft R.curry ((evaluation _ _).map f.op))

/-- A map of rows acts by the structure map. -/
theorem rowMap_app {b b' : Fin 1 → SimplexCategory} (f : b ⟶ b')
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (rowMap R f).app K = R.map ((consFunctor 1).map
      ((𝟙 (K.unop 0), f) : (K.unop 0, b) ⟶ (K.unop 0, b'))).op := rfl

/-- The maps of rows compose. -/
theorem rowMap_comp {b b' b'' : Fin 1 → SimplexCategory} (f : b ⟶ b') (g : b' ⟶ b'') :
    rowMap R g ≫ rowMap R f = rowMap R (f ≫ g) := by
  refine (ofSimplicial.map_comp _ _).symm.trans (congrArg ofSimplicial.map ?_)
  rw [op_comp, Functor.map_comp, Functor.whiskerLeft_comp]

/-- The identity gives the identity of a row. -/
theorem rowMap_id (b : Fin 1 → SimplexCategory) : rowMap R (𝟙 b) = 𝟙 (row R b) := by
  rw [rowMap, op_id, CategoryTheory.Functor.map_id, Functor.whiskerLeft_id']
  exact ofSimplicial.map_id _

variable {R}

/-- The rows of a 2-fold Segal space are Segal spaces. -/
theorem isNFoldSegal_row (hR : IsNFoldSegal R) (b : Fin 1 → SimplexCategory) :
    IsNFoldSegal (row R b) :=
  (isNFoldSegal_ofSimplicial_iff _).2 (IsNUpleSegal.isSegalSpace_curry_comp_evaluation hR.1 b)

/-- The row at `0` of a complete 2-fold Segal space is a complete Segal space. -/
theorem isCompleteNFoldSegal_row_zero (hR : IsCompleteNFoldSegal R) :
    IsCompleteNFoldSegal (row R (zeroIndex 1)) :=
  (isCompleteNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_zeroSlice hR)

variable (S : Set (SSet.π₀ (R.obj (op (zeroIndex 2)))))

/-- The objects of the row at `b` all of whose vertices lie in the components `S`. -/
def rowComponents (b : Fin 1 → SimplexCategory) :
    Set (SSet.π₀ ((row R b).obj (op (zeroIndex 1)))) :=
  {c | ∀ v : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋0⦌, b), SSet.mapπ₀ (R.map v.op) c ∈ S}

/-- An object of a row lies in the components when all its vertices do. -/
theorem mem_rowComponents_iff {b : Fin 1 → SimplexCategory} (x : (row R b).Obj) :
    SSet.π₀.mk x ∈ rowComponents S b ↔
      ∀ v : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋0⦌, b),
        SSet.π₀.mk ((R.map v.op).app (op ⦋0⦌) x) ∈ S :=
  forall_congr' fun v => iff_of_eq (congrArg (· ∈ S) (SSet.mapπ₀_mk (R.map v.op) x))

/-- The maps of rows preserve these components. -/
theorem objMap_rowMap_mem {b b' : Fin 1 → SimplexCategory} (f : b ⟶ b') (x : (row R b').Obj)
    (hx : SSet.π₀.mk x ∈ rowComponents S b') :
    SSet.π₀.mk (objMap (rowMap R f) x) ∈ rowComponents S b := by
  refine (mem_rowComponents_iff S _).2 fun v => ?_
  have h := (mem_rowComponents_iff S x).1 hx
    (v ≫ (consFunctor 1).map ((𝟙 ⦋0⦌, f) : (⦋0⦌, b) ⟶ (⦋0⦌, b')))
  rw [op_comp, R.map_comp] at h
  exact h

/-- The map between the full subobjects of rows. -/
noncomputable def rowSubMap {b b' : Fin 1 → SimplexCategory} (f : b ⟶ b') :
    fullSub (row R b') (rowComponents S b') ⟶ fullSub (row R b) (rowComponents S b) :=
  fullSubMap (rowMap R f) (objMap_rowMap_mem S f)

/-- A point of the full subobject of the row at `b` is one of the full subobject of `R`. -/
theorem mem_fullSubLevel_of_row {b : Fin 1 → SimplexCategory}
    {K : (Fin 1 → SimplexCategory)ᵒᵖ}
    (w : ((fullSub (row R b) (rowComponents S b)).obj K) _⦋0⦌) :
    (show (R.obj (op ((consFunctor 1).obj (K.unop 0, b)))) _⦋0⦌ from w.1) ∈
      (fullSubLevel R S ((consFunctor 1).obj (K.unop 0, b))).obj (op ⦋0⦌) := by
  intro v
  refine mem_componentsSubcomplex_zero.2 ?_
  let u : zeroIndex 1 ⟶ K.unop := fun j =>
    SimplexCategory.const ⦋0⦌ (K.unop j)
      (Fin.cast (by rw [Subsingleton.elim j 0]; rfl) ((v 0).toOrderHom 0))
  let v' : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋0⦌, b) := fun j =>
    Fin.cases (motive := fun j => zeroIndex 2 j ⟶ (consFunctor 1).obj (⦋0⦌, b) j) (𝟙 ⦋0⦌)
      (fun l => v l.succ) j
  have e : v = v' ≫ (consFunctor 1).map ((u 0, 𝟙 b) : (⦋0⦌, b) ⟶ (K.unop 0, b)) := by
    funext j
    induction j using Fin.cases with
    | zero => exact (SimplexCategory.eq_const_of_zero (v 0)).trans (Category.id_comp (u 0)).symm
    | succ l => exact (Category.comp_id (v l.succ)).symm
  have h := (mem_rowComponents_iff S _).1 (mem_componentsSubcomplex_zero.1 (w.2 u)) v'
  rw [e, op_comp, R.map_comp]
  exact h

variable {D : Type u} [Category.{u} D]

/-- The values of a map of the full subobject into a category seen as a 2-category with identity
2-arrows on a level of the full subobject of a row. -/
noncomputable def rowValue (φ : fullSub R S ⟶ (discreteSpace.obj (nerve D)).extension)
    (b : Fin 1 → SimplexCategory) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    SSet.π₀ ((fullSub (row R b) (rowComponents S b)).obj K) → (nerve D).obj (op (K.unop 0)) :=
  SSet.π₀.lift (fun (w : ((fullSub (row R b) (rowComponents S b)).obj K) _⦋0⦌) =>
        (φ.app (op ((consFunctor 1).obj (K.unop 0, b)))).app (op ⦋0⦌)
        ⟨w.1, mem_fullSubLevel_of_row S w⟩)
      fun w w' p => discrete_app_edge (φ.app (op ((consFunctor 1).obj (K.unop 0, b))))
        (SSet.Edge.mk
          (show ((fullSub R S).obj (op ((consFunctor 1).obj (K.unop 0, b)))) _⦋1⦌ from
            ⟨p.edge.1, fun v => mem_componentsSubcomplex_of_vertex 0 (by
              have h := mem_componentsSubcomplex_zero.1 (mem_fullSubLevel_of_row S w v)
              refine (congrArg (fun z => SSet.π₀.mk z ∈ S) ?_).mpr h
              refine (NatTrans.naturality_apply (R.map v.op)
                (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op p.edge.1).symm.trans ?_
              refine congrArg ((R.map v.op).app (op ⦋0⦌)) ?_
              rw [← SimplexCategory.δ_one_eq_const]
              exact congrArg (fun t : ((fullSub (row R b) (rowComponents S b)).obj K) _⦋0⦌ => t.1)
                p.src_eq)⟩)
          (Subtype.ext (congrArg
            (fun t : ((fullSub (row R b) (rowComponents S b)).obj K) _⦋0⦌ => t.1) p.src_eq))
          (Subtype.ext (congrArg
            (fun t : ((fullSub (row R b) (rowComponents S b)).obj K) _⦋0⦌ => t.1) p.tgt_eq)))

/-- A map of the full subobject into a category seen as a 2-category with identity 2-arrows, read
on the full subobject of a row. -/
noncomputable def rowRestriction (φ : fullSub R S ⟶ (discreteSpace.obj (nerve D)).extension)
    (b : Fin 1 → SimplexCategory) :
    fullSub (row R b) (rowComponents S b) ⟶ discreteSpace.obj (nerve D) where
  app K := discreteHomEquiv.symm (rowValue S φ b K)
  naturality K L f := by
    refine discrete_hom_ext fun w => ?_
    change (discreteHomEquiv.symm (rowValue S φ b L)).app (op ⦋0⦌)
        (((fullSub (row R b) (rowComponents S b)).map f).app (op ⦋0⦌) w) =
      ((nerve D).map (f.unop 0).op)
        ((discreteHomEquiv.symm (rowValue S φ b K)).app (op ⦋0⦌) w)
    refine (discreteHomEquiv_symm_app _ _).trans ?_
    refine Eq.trans ?_ (congrArg ((nerve D).map (f.unop 0).op)
      (discreteHomEquiv_symm_app _ w)).symm
    exact congrArg (fun t => t.app (op ⦋0⦌) ⟨w.1, mem_fullSubLevel_of_row S w⟩)
      (φ.naturality ((consFunctor 1).map
        ((f.unop 0, 𝟙 b) : (L.unop 0, b) ⟶ (K.unop 0, b))).op)

/-- The values of the restrictions do not change along the maps of rows: the 2-arrows of the
target are identities. -/
theorem rowSubMap_comp_rowRestriction
    (φ : fullSub R S ⟶ (discreteSpace.obj (nerve D)).extension)
    {b b' : Fin 1 → SimplexCategory} (f : b ⟶ b') :
    rowSubMap S f ≫ rowRestriction S φ b = rowRestriction S φ b' := by
  ext1
  funext K
  refine discrete_hom_ext fun w => ?_
  change (discreteHomEquiv.symm (rowValue S φ b K)).app (op ⦋0⦌)
      (((rowSubMap S f).app K).app (op ⦋0⦌) w) =
    (discreteHomEquiv.symm (rowValue S φ b' K)).app (op ⦋0⦌) w
  refine (discreteHomEquiv_symm_app _ _).trans ?_
  refine Eq.trans ?_ (discreteHomEquiv_symm_app _ w).symm
  refine (congrArg (fun t => t.app (op ⦋0⦌) ⟨w.1, mem_fullSubLevel_of_row S w⟩)
    (φ.naturality ((consFunctor 1).map
      ((𝟙 (K.unop 0), f) : (K.unop 0, b) ⟶ (K.unop 0, b'))).op)).trans ?_
  change (nerve D).map (𝟙 (op (K.unop 0))) _ = _
  exact Functor.map_id_apply (nerve D) _ _

/-- The vertex `u` of the second direction, at the index `K`. -/
def vertexHom {K : Fin 2 → SimplexCategory} (u : zeroIndex 1 ⟶ restIndex K) :
    (consFunctor 1).obj (K 0, zeroIndex 1) ⟶ K :=
  fun l => Fin.cases (motive := fun l => (consFunctor 1).obj (K 0, zeroIndex 1) l ⟶ K l) (𝟙 (K 0))
    (fun j => u j) l

/-- **A map out of the row at `0` that does not see the 2-arrows** gives a map into the category
seen as a 2-category with identity 2-arrows, with its values on that row. -/
theorem exists_natTrans_extension_of_row
    (β : row R (zeroIndex 1) ⟶ discreteSpace.obj (nerve D))
    (hβ : rowMap R (firstVertex 0 (a := ⦋1⦌) 0) ≫ β =
      rowMap R (firstVertex 0 (a := ⦋1⦌) 1) ≫ β) :
    ∃ G : R ⟶ (discreteSpace.obj (nerve D)).extension,
      ∀ (K : (Fin 2 → SimplexCategory)ᵒᵖ) (u : zeroIndex 1 ⟶ restIndex K.unop)
        (w : (R.obj K) _⦋0⦌), (G.app K).app (op ⦋0⦌) w =
          (β.app (op fun _ => K.unop 0)).app (op ⦋0⦌)
            ((R.map (vertexHom u).op).app (op ⦋0⦌) w) := by
  let v₀ : ∀ K : Fin 2 → SimplexCategory, zeroIndex 1 ⟶ restIndex K := fun K j =>
    SimplexCategory.const ⦋0⦌ (restIndex K j) 0
  have indep : ∀ (K : (Fin 2 → SimplexCategory)ᵒᵖ) (u u' : zeroIndex 1 ⟶ restIndex K.unop),
      R.map (vertexHom u).op ≫ β.app (op fun _ => K.unop 0) =
        R.map (vertexHom u').op ≫ β.app (op fun _ => K.unop 0) := by
    intro K u u'
    wlog h : (u 0).toOrderHom 0 ≤ (u' 0).toOrderHom 0 generalizing u u'
    · exact (this u' u (le_of_not_ge h)).symm
    let e : firstIndex 0 ⦋1⦌ ⟶ restIndex K.unop := fun j =>
      Fin.cases (motive := fun j => firstIndex 0 ⦋1⦌ j ⟶ restIndex K.unop j)
        (SimplexCategory.mkOfLe _ _ h) (fun l => l.elim0) j
    have key : ∀ (v : Fin 2) (w : zeroIndex 1 ⟶ restIndex K.unop),
        firstVertex 0 (a := ⦋1⦌) v ≫ e = w →
        R.map (vertexHom w).op =
          R.map (show (consFunctor 1).obj (K.unop 0, firstIndex 0 ⦋1⦌) ⟶ K.unop from fun l =>
            Fin.cases (motive := fun l => (consFunctor 1).obj (K.unop 0, firstIndex 0 ⦋1⦌) l ⟶
              K.unop l) (𝟙 _) (fun j => e j) l).op ≫
            (rowMap R (firstVertex 0 (a := ⦋1⦌) v)).app (op fun _ => K.unop 0) := by
      rintro v w rfl
      refine Eq.trans ?_ (R.map_comp _ _)
      refine congrArg R.map (Quiver.Hom.unop_inj (funext fun l => ?_))
      induction l using Fin.cases with
      | zero => exact (Category.id_comp (𝟙 (K.unop 0))).symm
      | succ j => rfl
    have hv : ∀ (v : Fin 2) (w : zeroIndex 1 ⟶ restIndex K.unop),
        (SimplexCategory.mkOfLe _ _ h).toOrderHom v = (w 0).toOrderHom 0 →
        firstVertex 0 (a := ⦋1⦌) v ≫ e = w := fun v w hw => funext fun j => by
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      refine (SimplexCategory.const_comp _ _ _).trans ?_
      exact (congrArg (SimplexCategory.const ⦋0⦌ _) hw).trans
        (SimplexCategory.eq_const_of_zero (w 0)).symm
    rw [key 0 u (hv 0 u rfl), key 1 u' (hv 1 u' rfl)]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (R.map _ ≫ ·) (NatTrans.congr_app hβ (op fun _ => K.unop 0))
  refine ⟨
    { app := fun K => R.map (vertexHom (v₀ K.unop)).op ≫ β.app (op fun _ => K.unop 0)
      naturality := fun K L f => ?_ }, fun K u w =>
    congrArg (fun t => t.app (op ⦋0⦌) w) (indep K (v₀ _) u)⟩
  let u : zeroIndex 1 ⟶ restIndex K.unop := v₀ L.unop ≫ restHom f.unop
  let f₀ : (fun _ : Fin 1 => L.unop 0) ⟶ (fun _ : Fin 1 => K.unop 0) := fun _ => f.unop 0
  have e : R.map f ≫ R.map (vertexHom (v₀ L.unop)).op =
      R.map (vertexHom u).op ≫ (row R (zeroIndex 1)).map f₀.op := by
    refine (R.map_comp _ _).symm.trans (Eq.trans ?_ (R.map_comp _ _))
    refine congrArg R.map (Quiver.Hom.unop_inj (funext fun l => ?_))
    induction l using Fin.cases with
    | zero => exact (Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm
    | succ j => exact (Category.id_comp (u j)).symm
  change R.map f ≫ _ ≫ β.app _ = (_ ≫ β.app _) ≫ _
  refine ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ β.app (op fun _ => L.unop 0)) e).trans (Category.assoc _ _ _))).trans ?_
  refine (congrArg (R.map (vertexHom u).op ≫ ·) (β.naturality f₀.op)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (indep K u _))

end FurtherTheory.Condensation
