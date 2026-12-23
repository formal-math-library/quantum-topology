import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.NestedFilling
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelIso
import Canon.Other.Proofs.LinkHomology.BarNatan.ArcDiagramAction

/-!
# Composite arc diagrams act by composite functors

The action of a composite arc diagram on the categories of cobordisms is naturally isomorphic to
the action of the outer diagram after those of the inner ones.
-/

namespace Canon.ArcCode

open BarNatan CategoryTheory Function

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i)) {R : Type*} [CommRing R]
  (P : Set (LocalPicture R)) {S T : ∀ i j, Smoothing (k' i j)}

/-- Classes of cobordisms span. -/
theorem mem_span_localClass {n : ℕ} {U V : Smoothing n} (x : LocalHom P U V) :
    x ∈ Submodule.span R (Set.range (localClass P : Cobordism U V → _)) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | single f c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨f, rfl⟩)

/-- The composite diagram as a multilinear operation, its holes listed by level. -/
noncomputable def compFillLocal :
    MultilinearMap R
      (fun q : Σ i, Fin (d' i) => LocalHom P (S q.1 q.2) (T q.1 q.2))
      (LocalHom P ((D.comp E).fillSmoothing (compFamily S))
        ((D.comp E).fillSmoothing (compFamily T))) where
  toFun x := (D.comp E).fillLocal (S := compFamily S) (T := compFamily T) P
    fun p => x (finSigmaFinEquiv.symm p)
  map_update_add' x q a b := by
    obtain ⟨p, rfl⟩ := finSigmaFinEquiv.symm.surjective q
    simp only [update_comp_eq_of_injective' x finSigmaFinEquiv.symm.injective]
    exact MultilinearMap.map_update_add _ _ _ _ _
  map_update_smul' x q c a := by
    obtain ⟨p, rfl⟩ := finSigmaFinEquiv.symm.surjective q
    simp only [update_comp_eq_of_injective' x finSigmaFinEquiv.symm.injective]
    exact MultilinearMap.map_update_smul _ _ _ _ _

variable {D E P} in
private theorem update_nest [DecidableEq (Σ i, Fin (d' i))]
    (x : ∀ q : Σ i, Fin (d' i), LocalHom P (S q.1 q.2) (T q.1 q.2)) (i : Fin d)
    (j : Fin (d' i)) (a : LocalHom P (S i j) (T i j)) :
    (fun i' => (E i').fillLocal (S := S i') (T := T i') P
        fun j' => update x ⟨i, j⟩ a ⟨i', j'⟩) =
      update (fun i' => (E i').fillLocal (S := S i') (T := T i') P
          fun j' => x ⟨i', j'⟩) i
        ((E i).fillLocal P (update (fun j' => x ⟨i, j'⟩) j a)) := by
  funext i'
  rcases eq_or_ne i' i with rfl | hi
  · rw [update_self]
    refine congrArg _ (funext fun j' => ?_)
    rcases eq_or_ne j' j with rfl | hj
    · rw [update_self, update_self]
    · rw [update_of_ne hj]
      exact update_of_ne (fun h : (⟨i', j'⟩ : Σ i, Fin (d' i)) = ⟨i', j⟩ =>
        hj (eq_of_heq (Sigma.mk.inj h).2)) _ _
  · rw [update_of_ne hi]
    exact congrArg _ (funext fun j' => update_of_ne (fun h => hi (Sigma.mk.inj h).1) _ _)

/-- The inner operations followed by the outer one, as one multilinear operation. -/
noncomputable def nestFillLocal :
    MultilinearMap R
      (fun q : Σ i, Fin (d' i) => LocalHom P (S q.1 q.2) (T q.1 q.2))
      (LocalHom P (D.fillSmoothing (innerFill E S))
        (D.fillSmoothing (innerFill E T))) where
  toFun x := D.fillLocal (S := innerFill E S) (T := innerFill E T) P fun i =>
    (E i).fillLocal P fun j => x ⟨i, j⟩
  map_update_add' x q a b := by
    obtain ⟨i, j⟩ := q
    rw [update_nest, update_nest, update_nest, MultilinearMap.map_update_add,
      MultilinearMap.map_update_add]
  map_update_smul' x q c a := by
    obtain ⟨i, j⟩ := q
    rw [update_nest, update_nest, MultilinearMap.map_update_smul,
      MultilinearMap.map_update_smul]

variable (S) in
/-- The class of the cylinder that renames the circles of a filled composite. -/
noncomputable def nestCylinder :
    LocalHom P ((D.comp E).fillSmoothing (compFamily S))
      (D.fillSmoothing (innerFill E S)) :=
  localClass _ (Cobordism.relabel (D.nestEquiv E S) (D.nest_matching E S))

/-- Filling a composite is filling in two stages, up to the cylinders that rename circles, whatever
local relations are imposed. -/
theorem nest_localComp (x : ∀ i j, LocalHom P (S i j) (T i j)) :
    localComp ((D.comp E).fillLocal (S := compFamily S) (T := compFamily T) P
        fun p => x (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
      (D.nestCylinder E P T) =
    localComp (D.nestCylinder E P S)
      (D.fillLocal (S := innerFill E S) (T := innerFill E T) P fun i =>
        (E i).fillLocal P (x i)) := by
  let H := (localComp.flip (D.nestCylinder E P T)).compMultilinearMap
      (D.compFillLocal E P (S := S) (T := T)) -
    (localComp (D.nestCylinder E P S)).compMultilinearMap (D.nestFillLocal E P (S := S) (T := T))
  refine sub_eq_zero.1 ((Submodule.mem_bot R).1 (H.mem_of_forall_mem_span (P := ⊥)
    (s := fun q : Σ i, Fin (d' i) =>
      Set.range (localClass P : Cobordism (S q.1 q.2) (T q.1 q.2) → _))
    (fun z hz => ?_) (x := fun q => x q.1 q.2) fun q => mem_span_localClass P _))
  choose g hgz using hz
  obtain rfl : (fun q : Σ i, Fin (d' i) => localClass P (g q)) = z := funext hgz
  refine (Submodule.mem_bot R).2 (sub_eq_zero.2 ?_)
  show localComp ((D.comp E).fillLocal (S := compFamily S) (T := compFamily T) P
        fun p => localClass _ (g (finSigmaFinEquiv.symm p))) (D.nestCylinder E P T) =
    localComp (D.nestCylinder E P S)
      (D.fillLocal (S := innerFill E S) (T := innerFill E T) P fun i =>
        (E i).fillLocal P fun j => localClass _ (g ⟨i, j⟩))
  simp only [fillLocal_localClass, nestCylinder, localComp_localClass]
  exact congrArg (localClass _) (Cobordism.relabel_comp_eq _ _ _ _
    ((D.comp E).fillCobordism fun p => g (finSigmaFinEquiv.symm p)) _
    (D.nest_fillComponents E fun i j => g ⟨i, j⟩)).symm

variable (R)

/-- The holes of a composite are those of the inner diagrams. -/
noncomputable abbrev compEval : (∀ i j, UndottedCob R (k' i j)) ⥤ ∀ p,
    UndottedCob R (compHoles k' p) :=
  Functor.pi' fun p => Pi.eval (fun i => ∀ j, UndottedCob R (k' i j)) (finSigmaFinEquiv.symm p).1 ⋙
    Pi.eval (fun j => UndottedCob R (k' (finSigmaFinEquiv.symm p).1 j)) (finSigmaFinEquiv.symm p).2

/-- Substitution of arc diagrams is composition of their actions, up to natural isomorphism. -/
noncomputable def compFunctorIso :
    compEval R ⋙ (D.comp E).cobFunctor R ≅
      Functor.pi (fun i => (E i).cobFunctor R) ⋙ D.cobFunctor R :=
  NatIso.ofComponents
    (fun X => UndottedCob.relabelIso (D.nestEquiv E fun i j => (X i j).smoothing)
      (D.nest_matching E _))
    fun {_ _} f => Subtype.ext
      (D.nest_localComp E (localRelations R) fun i j => (f i j).1)

end Canon.ArcCode
