import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LevelZero
import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyBaseChange
import Canon.Lemmas.LanglandsTheory.UnitAssociative.UnaryClasses

/-!
# Edges with one input and base change

A coCartesian edge of the family of modules over a map of algebras computes, at a position with
one input, the base change of the module there.

## Main results

* `SatakeTheory.exists_baseChange_triangle`, `SatakeTheory.exists_unaryClass_baseChange`: the edge
  factors through the base change edge;
* `SatakeTheory.exists_equiv_unaryClass_eq`: it is the base change on homology.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Koszul InfinityCat LanglandsTheory

namespace SatakeTheory

variable {k : Type u} [CommRing k]

/-- The map to level zero at a position is the inclusion of the constants. -/
theorem positionHom_constants (X : SemifreeTuple k) (a : Fin X.index.card) {n : ℤ}
    {x : (X.obj a).toDGModule.carrier} (hx : x ∈ (X.obj a).toDGModule.deg n) :
    positionHom (X.constants (op ⦋0⦌)) (ModuleTuple.fibre_id a) x =
      DGModule.toLevel (X.obj a) (op ⦋0⦌) x := by
  refine (ModuleTuple.unaryPart_homog (X.constants (op ⦋0⦌)) rfl _ x hx).trans ?_
  exact congrArg (DGModule.toLevel (X.obj a) (op ⦋0⦌)) (by simp [DGModule.slot])

/-- The extension of a map of tuples to level zero, at a position with one input. -/
theorem positionHom_tupleExtension {X Y : SemifreeTuple k} (F : X.toModuleTuple ⟶ Y.toModuleTuple)
    {a : Fin X.index.card} {j : Fin Y.index.card} (h : fibre F.indexHom j = {a})
    (h' : fibre (tupleExtension F (op ⦋0⦌)).indexHom j = {a}) {n : ℤ}
    {x : (X.obj a).toDGModule.carrier} (hx : x ∈ (X.obj a).toDGModule.deg n) :
    positionHom (tupleExtension F (op ⦋0⦌)) h' (DGModule.toLevel (X.obj a) (op ⦋0⦌) x) =
      DGModule.toLevel (Y.obj j) (op ⦋0⦌) (positionHom F h x) := by
  have c := constants_tupleExtension F (op ⦋0⦌)
  have h₁ : fibre (X.constants (op ⦋0⦌) ≫ tupleExtension F (op ⦋0⦌)).indexHom j = {a} :=
    (congrArg (fibre · j) (Category.id_comp _)).trans h'
  have h₂ : fibre (F ≫ Y.constants (op ⦋0⦌)).indexHom j = {a} :=
    (congrArg (fibre · j) (Category.comp_id _)).trans h
  have e₁ := ModuleTuple.unaryPart_comp (X.constants (op ⦋0⦌)) rfl (ModuleTuple.fibre_id a)
    (tupleExtension F (op ⦋0⦌)) rfl h' rfl h₁ x
  have e₂ := ModuleTuple.unaryPart_comp F rfl h (Y.constants (op ⦋0⦌)) rfl
    (ModuleTuple.fibre_id j) rfl h₂ x
  have e₃ := ModuleTuple.unaryPart_congr _ rfl h₁ c rfl h₂ x
  rw [← positionHom_constants X a hx]
  refine (e₁.symm.trans (e₃.trans e₂)).trans (positionHom_constants Y j (n := n) ?_)
  exact (ModuleTuple.unaryPart F rfl h).map_mem hx

/-- After a map onto the positions a map has the single inputs of the composite. -/
theorem fibre_right_eq_singleton {A B C : ModuleTuple.{u} k} {F : A ⟶ B} {G : B ⟶ C} {H : A ⟶ C}
    (e : (F ≫ G).indexHom = H.indexHom) (hF : ∀ b, ∃ a, F.indexHom a = some b)
    {i : Fin A.index.card} {i' : Fin B.index.card} (hi : F.indexHom i = some i')
    {j : Fin C.index.card} (hH : fibre H.indexHom j = {i}) : fibre G.indexHom j = {i'} := by
  have hij := mem_fibre.1 (hH.symm.subset (Finset.mem_singleton_self i))
  ext b
  rw [mem_fibre, Finset.mem_singleton]
  refine ⟨fun hb => ?_, fun hb => hb ▸ indexHom_eq_some_of_comp e hi hij⟩
  obtain ⟨a, ha⟩ := hF b
  have h : H.indexHom a = some j := by
    rw [← e]
    exact (congrArg (Option.bind · G.indexHom) ha).trans hb
  obtain rfl := Finset.mem_singleton.1 (hH.subset (mem_fibre.2 h))
  exact Option.some_injective _ (ha.symm.trans hi)

/-- The classes at level zero of the forms of the module at a position. -/
@[reducible] def levelZeroClass (X : SemifreeTuple k) (i : Fin X.index.card) (n : ℤ) :=
  SemifreeModule.baseChangeHomology ((constIncl X.alg.1).app (op ⦋0⦌)) (X.obj i) n

/-- The extension of a map of tuples to level zero on classes, at a position with one input. -/
theorem unaryClass_tupleExtension {X Y : SemifreeTuple k} (F : X.toModuleTuple ⟶ Y.toModuleTuple)
    {a : Fin X.index.card} {j : Fin Y.index.card} (h : fibre F.indexHom j = {a})
    (h' : fibre (tupleExtension F (op ⦋0⦌)).indexHom j = {a}) {n : ℤ}
    (c : (X.obj a).toDGModule.homology n) :
    unaryClass (tupleExtension F (op ⦋0⦌)) j h' n (levelZeroClass X a n c) =
      levelZeroClass Y j n (unaryClass F j h n c) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
  refine (unaryClass_mk_positionHom _ h' _).trans (Eq.trans ?_ (congrArg (levelZeroClass Y j n)
    (unaryClass_mk_positionHom F h y)).symm)
  exact congrArg QuotientAddGroup.mk (Subtype.ext (positionHom_tupleExtension F h h' y.2.1))

/-- The map to the tuple of base changes, on classes. -/
theorem unaryClass_toBaseChange {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ψ : R.1 ⟶ S.1)
    {m : ℕ} (M : Fin m → SemifreeModule R.1.obj) (a : Fin m) (n : ℤ)
    (c : (M a).toDGModule.homology n) :
    unaryClass (SemifreeTuples.toBaseChange ψ M).hom a
        (ModuleTuple.fibre_id (n := FinPtd.of.{u} m) a) n c =
      SemifreeModule.baseChangeHomology ψ (M a) n c := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact congrArg QuotientAddGroup.mk (Subtype.ext (congrArg ((M a).toBaseChange ψ.hom)
    (congrArg Subtype.val (Function.update_self ..))))

variable [Algebra ℚ k]

/-- **A coCartesian edge over a map of algebras factors through the base change edge**, by an edge
that is coCartesian over a degenerate edge of algebras. -/
theorem exists_baseChange_triangle {X : SemifreeTuple k} {w : (moduleFamily k) _⦋0⦌}
    (φ : SSet.Edge (tupleVertex X) w) (hφ : IsCoCartesianEdge (moduleFamilyProj k) φ.edge)
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ψ : X.alg.1 ⟶ S.1)
    (hA : (moduleFamilyToAlgebra k).app _ φ.edge = (algebraEdge ψ).edge) :
    ∃ (E : SSet.Edge (tupleVertex X) (tupleVertex (baseChangeTuple ψ X.index.card X.obj)))
      (Q : SSet.Edge (tupleVertex (baseChangeTuple ψ X.index.card X.obj)) w),
      levelEdgeMap E = tupleExtension (SemifreeTuples.toBaseChange ψ X.obj).hom (op ⦋0⦌) ∧
      Nonempty (SSet.Edge.CompStruct E Q φ) ∧
      IsCoCartesianEdge (moduleFamilyProj k) Q.edge ∧
      (moduleFamilyToAlgebra k).app _ Q.edge = (DGAlgebra k).σ 0 (algebraVertex S) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensorObj (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have hp := innerFibration_moduleFamilyProj k
  obtain ⟨E, hE, hEl⟩ := exists_edge_levelEdgeMap (SemifreeTuples.toBaseChange ψ X.obj)
  replace hE := hE.trans (SemifreeTuples.edge_toBaseChange ψ X.obj)
  have hEc : IsCoCartesianEdge (moduleFamilyProj k) E.edge :=
    hE ▸ isCoCartesianEdge_baseChangeEdge_proj ψ X.index.card X.obj
  let x := (moduleFamilyToAlgebra k).app _ φ.edge
  let y := (moduleFamilyToNFin k).app _ φ.edge
  let τ : (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) _⦋2⦌ :=
    ((DGAlgebra k).σ 1 x, InfinityCat.NFin.{u + 1}.σ 0 y)
  have hy : InfinityCat.NFin.{u + 1}.δ 1 y = NFin.pt X.index.card :=
    (SSet.δ_naturality_apply (moduleFamilyToNFin k) 1 φ.edge).symm.trans
      (congrArg _ φ.src_eq)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hEc.exists_two_simplex φ.edge (φ.src_eq.trans E.src_eq.symm) τ
    (Prod.ext ((SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) x).trans (hA.trans
        ((congrArg _ hE).trans (moduleFamilyToAlgebra_baseChangeEdge ψ _ _)).symm))
      ((SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) y).trans
        ((congrArg _ hy).trans
          ((congrArg _ hE).trans (moduleFamilyToNFin_baseChangeEdge ψ _ _)).symm)))
    (Prod.ext (SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) x)
      (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) y))
  let Q : SSet.Edge (tupleVertex (baseChangeTuple ψ X.index.card X.obj)) w :=
    SSet.Edge.mk ((moduleFamily k).δ 0 σ)
      ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
        ((congrArg ((moduleFamily k).δ 0) hσ₂).trans E.tgt_eq))
      ((SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
        ((congrArg ((moduleFamily k).δ 0) hσ₁).trans φ.tgt_eq))
  refine ⟨E, Q, hEl, ⟨SSet.Edge.CompStruct.mk σ hσ₂ rfl hσ₁⟩,
    IsCoCartesianEdge.second_of_triangle hp σ (by rw [hσ₂]; exact hEc) (by rw [hσ₁]; exact hφ), ?_⟩
  refine (SSet.δ_naturality_apply (moduleFamilyToAlgebra k) 0 σ).trans ((congrArg _ (congrArg
    Prod.fst hσ : (moduleFamilyToAlgebra k).app _ σ = (DGAlgebra k).σ 1 x)).trans ?_)
  exact (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) x).trans
    (congrArg ((DGAlgebra k).σ 0) ((congrArg ((DGAlgebra k).δ 0) hA).trans (algebraEdge ψ).tgt_eq))

/-- **A coCartesian edge over a map of algebras factors through the base change** at a position
with one input, by an edge over a degenerate edge of algebras that is bijective on classes. -/
theorem exists_unaryClass_baseChange {X : SemifreeTuple k} {w : (moduleFamily k) _⦋0⦌}
    (φ : SSet.Edge (tupleVertex X) w) (hφ : IsCoCartesianEdge (moduleFamilyProj k) φ.edge)
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ψ : X.alg.1 ⟶ S.1)
    (hA : (moduleFamilyToAlgebra k).app _ φ.edge = (algebraEdge ψ).edge)
    {i : Fin X.index.card} {j : Fin (vertexTuple w).index.card}
    (hi : fibre (levelEdgeMap φ).indexHom j = {i}) :
    ∃ (Q : SSet.Edge (tupleVertex (baseChangeTuple ψ X.index.card X.obj)) w)
      (hQ : fibre (levelEdgeMap Q).indexHom j = {i}),
      (moduleFamilyToAlgebra k).app _ Q.edge = (DGAlgebra k).σ 0 (algebraVertex S) ∧
      ∀ n, Function.Bijective (unaryClass (levelEdgeMap Q) j hQ n) ∧
        ∀ c, unaryClass (levelEdgeMap φ) j hi n (levelZeroClass X i n c) =
          unaryClass (levelEdgeMap Q) j hQ n
            (levelZeroClass (baseChangeTuple ψ X.index.card X.obj) i n
              (SemifreeModule.baseChangeHomology ψ (X.obj i) n c)) := by
  obtain ⟨E, Q, hE, ⟨T⟩, hQ, hQA⟩ := exists_baseChange_triangle φ hφ ψ hA
  let B := baseChangeTuple ψ X.index.card X.obj
  have hEi : (levelEdgeMap E).indexHom = 𝟙 X.index :=
    (congrArg ModuleTuple.Hom.indexHom hE).trans (tupleExtension_indexHom _ _)
  have hEf : fibre (levelEdgeMap E).indexHom i = {i} :=
    (congrArg (fibre · i) hEi).trans (ModuleTuple.fibre_id i)
  have hQf : fibre (levelEdgeMap Q).indexHom j = {i} :=
    fibre_right_eq_singleton (levelEdgeMap_comp_indexHom T) (fun b => ⟨b, congrFun hEi b⟩)
      (congrFun hEi i) hi
  have hF : ∀ n c, unaryClass (levelEdgeMap E) i hEf n (levelZeroClass X i n c) =
      levelZeroClass B i n (SemifreeModule.baseChangeHomology ψ (X.obj i) n c) := by
    revert hEf
    rw [hE]
    intro hEf n c
    exact (unaryClass_tupleExtension (SemifreeTuples.toBaseChange ψ X.obj).hom
      (ModuleTuple.fibre_id i) hEf c).trans (congrArg (levelZeroClass B i n)
        (unaryClass_toBaseChange ψ X.obj i n c))
  exact ⟨Q, hQf, hQA, fun n => ⟨bijective_unaryClass_of_isQuasiIsoAt (levelEdgeMap Q) hQf
    (isQuasiIsoAt_of_coCartesian Q hQ hQA hQf) n, fun c =>
      (unaryClass_comp T hEf hQf hi n _).symm.trans
        (congrArg (unaryClass (levelEdgeMap Q) j hQf n) (hF n c))⟩⟩

/-- **A coCartesian edge over a map of algebras is the base change on homology** at a position with
one input. -/
theorem exists_equiv_unaryClass_eq {X : SemifreeTuple k} {w : (moduleFamily k) _⦋0⦌}
    (φ : SSet.Edge (tupleVertex X) w) (hφ : IsCoCartesianEdge (moduleFamilyProj k) φ.edge)
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ψ : X.alg.1 ⟶ S.1)
    (hA : (moduleFamilyToAlgebra k).app _ φ.edge = (algebraEdge ψ).edge)
    {i : Fin X.index.card} {j : Fin (vertexTuple w).index.card}
    (hi : fibre (levelEdgeMap φ).indexHom j = {i}) (n : ℤ) :
    ∃ e : ((X.obj i).baseChange ψ.hom).toDGModule.homology n ≃+ ((vertexTuple w).obj j).homology n,
      ∀ c, unaryClass (levelEdgeMap φ) j hi n (levelZeroClass X i n c) =
        e (SemifreeModule.baseChangeHomology ψ (X.obj i) n c) := by
  obtain ⟨Q, hQ, -, h⟩ := exists_unaryClass_baseChange φ hφ ψ hA hi
  let B := baseChangeTuple ψ X.index.card X.obj
  exact ⟨(AddEquiv.ofBijective (levelZeroClass B i n).toAddMonoidHom
    (SemifreePair.homologyMapAlong_toLevel_bijective (B.obj i) n)).trans
      (AddEquiv.ofBijective _ (h n).1), fun c => (h n).2 c⟩

end SatakeTheory

end
