import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantClasses
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.IncidenceSpectrum

/-!
# Classes of labels of tuples with equal points

A map of operations that is onto on the labels of the outputs restricts tuples along a diagonal and
forgets that some labels are disjoint.  Over a nonzero algebra labels with equal points meet, so the
restricted tuple has the classes of linked labels of the given one.

## Main definitions and results

* `SatakeTheory.CoversOutput f`: the maps of operations.
* `SatakeTheory.CoversOutput.bijective_labelClassMap`: the classes.
* `SatakeTheory.CoversOutput.isConstantAlong_classesOver`: they are constant along homotopies.
-/

universe v u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A map of operations *covers the output* when it is onto on the labels of the outputs, and these
are of the same kind. -/
def CoversOutput {ρ σ : FactorisationOperation.{u}} (f : ρ ⟶ σ) : Prop :=
  Function.Surjective (FactorisationOperation.labelMap f) ∧
    ((FactorisationOperation.colour ρ).isHecke = true →
      (FactorisationOperation.colour σ).isHecke = true)

/-- Labels of a restricted tuple that come from one label meet, over a nonempty base. -/
theorem labelsMeet_of_tupleLabelMap_eq {e e' : (operationTupleFunctor X).Elements} (f : e ⟶ e')
    [h : Nonempty (testScheme e'.1.2).left] {i j : TupleLabel X e'}
    (hij : tupleLabelMap f i = tupleLabelMap f j) : LabelsMeet X e' i j := by
  have e : e'.2.down.1 i = e'.2.down.1 j := by
    rw [point_tupleLabelMap f i, hij, ← point_tupleLabelMap]
  rw [LabelsMeet, e]
  exact fun h' => h.elim fun t => h' t PUnit.unit rfl

/-- **A tuple keeps its classes** along a map of operations that covers the output and an
isomorphism of nonzero algebras. -/
theorem CoversOutput.bijective_labelClassMap {e e' : (operationTupleFunctor X).Elements}
    {f : e ⟶ e'} (hf : CoversOutput f.1.1) [IsIso f.1.2] [Nonempty (testScheme e'.1.2).left] :
    Function.Bijective (LabelClass.map f) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
    refine Subtype.ext ?_
    induction c using Quotient.inductionOn with | h i =>
    induction c' using Quotient.inductionOn with | h j =>
    have h' : labelSetoid X e (tupleLabelMap f i) (tupleLabelMap f j) :=
      Quotient.exact (congrArg Subtype.val h)
    have key : ∀ {a b : TupleLabel X e}, Relation.EqvGen (LabelsMeet X e) a b →
        ∀ i j, tupleLabelMap f i = a → tupleLabelMap f j = b → labelSetoid X e' i j := by
      intro a b hab
      induction hab with
      | rel a b h =>
        rintro i j rfl rfl
        exact .rel _ _ (h.of_map f)
      | refl a =>
        exact fun i j hi hj => .rel _ _ (labelsMeet_of_tupleLabelMap_eq f (hi.trans hj.symm))
      | symm a b _ ih => exact fun i j hi hj => .symm _ _ (ih j i hj hi)
      | trans a b c _ _ ih ih' =>
        intro i j hi hj
        obtain ⟨l, hl⟩ := hf.1 b
        exact .trans _ _ _ (ih i l hi hl) (ih' l j hl hj)
    exact Quotient.sound (key h' i j rfl rfl)
  · rintro ⟨c, hc⟩
    induction c using Quotient.inductionOn with | h j =>
    obtain ⟨i, rfl⟩ := hf.1 j
    exact ⟨⟨Quotient.mk _ i, hf.2 hc⟩, rfl⟩

/-- The base of the reduction of a nonzero ring is not empty. -/
theorem nonempty_testScheme (A : CommAlgCat.{u} k) [Nontrivial A] :
    Nonempty (testScheme ((CommAlgCat.nilradicalReduction k).obj A)).left :=
  have : Nontrivial (A ⧸ nilradical A) := Ideal.Quotient.nontrivial_iff.2
    ((Ideal.ne_top_iff_one _).2 fun h => not_isNilpotent_one (mem_nilradical.1 h))
  inferInstanceAs (Nonempty (PrimeSpectrum (A ⧸ nilradical A)))

/-- The operation of a chain of operations with algebras. -/
private theorem coversOutput_reducedChains {v : (nerve FactorisationOperation.{u + 1} ⊗
    animatedAlgebras k : SSet.{u + 1}) _⦋1⦌} (h : CoversOutput (ComposableArrows.hom v.1)) :
    CoversOutput (ComposableArrows.hom ((reducedChains (k := k)).app _ v)).1 :=
  h

/-- A square of simplicial sets on simplices. -/
private theorem app_eq_of_comp_eq {K L M N : SSet.{v}} {f : K ⟶ L} {g : L ⟶ M} {f' : K ⟶ N}
    {g' : N ⟶ M} (h : f ≫ g = f' ≫ g') {d : SimplexCategoryᵒᵖ} (x : K.obj d) :
    g.app d (f.app d x) = g'.app d (f'.app d x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h d) x

/-- The map of a chain of length one. -/
private theorem isIso_map_hom {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    {c : ComposableArrows C 1} {d : ComposableArrows D 1} (h : (nerveMap F).app (op ⦋1⦌) c = d)
    (hd : IsIso d.hom) : IsIso (F.map c.hom) := by
  subst h
  exact hd

/-- The end of a chain of length one. -/
private theorem nonempty_map_obj {C : Type (u + 1)} [Category.{u} C] (F : C ⥤ CommAlgCat.{u} k)
    {c : ComposableArrows C 1} {d : ComposableArrows (CommAlgCat.{u} k) 1}
    (h : (nerveMap F).app (op ⦋1⦌) c = d) (hd : Nonempty (testScheme (d.obj 1)).left) :
    Nonempty (testScheme (F.obj (c.obj 1))).left := by
  subst h
  exact hd

/-- The classes of labels are constant along homotopies over nonzero algebras and a map of
operations that covers the output. -/
theorem CoversOutput.isConstantAlong_classesOver {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (hf : CoversOutput f) {K : SSet.{u + 1}} {t : K ⊗ Δ[1] ⟶ (operationTuples X).left}
    {b : K ⟶ animatedAlgebras k}
    (ht : t ≫ (operationTuples X).hom ≫ fst _ _ =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hb : t ≫ operationTuples.toAlgebras X = fst _ _ ≫ b)
    (hK : ∀ y, Nontrivial (pointRing (animatedAlgebras.piZero k) b y)) :
    IsConstantAlong (classesOver X).hom t := by
  refine IsConstantAlong.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (isConstantAlong_nerveMap_proj.{u, u + 1} (labelClasses X) fun y => ?_)
  let w : (K ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ := (K.σ 0 y, SSet.yonedaEquiv (𝟙 Δ[1]))
  let z := (homotopyEdge t y).edge
  let c : ComposableArrows (operationTupleFunctor X).Elements 1 := (tupleNerve X).app _ z
  have e : tupleNerve X ≫ nerveMap (CategoryOfElements.π (operationTupleFunctor X)) =
    (operationTuples X).hom ≫ reducedChains := pullback.condition.symm
  have e₁ := (Category.assoc t (operationTuples X).hom (fst _ _)).trans ht
  let F := CategoryOfElements.π (operationTupleFunctor X) ⋙
    CategoryTheory.Prod.snd FactorisationOperation.{u + 1} (CommAlgCat.{u} k)
  have e₂ : tupleNerve X ≫ nerveMap F =
      operationTuples.toAlgebras X ≫ animatedAlgebras.reducedPiZero k := by
    have h : nerveMap F = nerveMap (CategoryOfElements.π (operationTupleFunctor X)) ≫
      nerveMap (CategoryTheory.Prod.snd FactorisationOperation.{u + 1} (CommAlgCat.{u} k)) := rfl
    rw [h, reassoc_of% e, reducedChains_algebras, Category.assoc]
  have h₁ : (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge : (Δ[1] : SSet.{u + 1}) ⟶ _).app _
      (SSet.yonedaEquiv (𝟙 Δ[1])) = (nerve.edgeMk f).edge := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hf' : CoversOutput c.hom.1.1 :=
    (congrArg (fun d : ComposableArrows (OperationWithAlgebra k) 1 => CoversOutput d.hom.1)
      (app_eq_of_comp_eq e z)).mpr (coversOutput_reducedChains
        ((congrArg (fun d : ComposableArrows FactorisationOperation.{u + 1} 1 =>
          CoversOutput d.hom) ((app_eq_of_comp_eq e₁ w).trans h₁)).mpr hf))
  have h₂ : (nerveMap F).app (op ⦋1⦌) c =
      (nerve (CommAlgCat.{u} k)).σ 0 ((animatedAlgebras.reducedPiZero k).app _ (b.app _ y)) :=
    (app_eq_of_comp_eq e₂ z).trans ((congrArg ((animatedAlgebras.reducedPiZero k).app _)
      ((app_eq_of_comp_eq hb w).trans
        (NatTrans.naturality_apply b (SimplexCategory.σ 0).op y))).trans
          (NatTrans.naturality_apply (animatedAlgebras.reducedPiZero k) (SimplexCategory.σ 0).op _))
  have hc : IsIso c.hom.1.2 := isIso_map_hom F h₂ (isIso_hom_σ _)
  have := hK y
  have hn : Nonempty (testScheme (c.obj 1).1.2).left :=
    nonempty_map_obj F h₂ (nonempty_testScheme (pointRing (animatedAlgebras.piZero k) b y))
  have : Nonempty (testScheme c.right.1.2).left := hn
  have hbij := hf'.bijective_labelClassMap
  refine ⟨fun v v' h => ?_, fun v => ?_⟩
  · exact ULift.ext _ _ (hbij.1 (congrArg ULift.down h))
  · obtain ⟨v', hv'⟩ := hbij.2 v.down
    exact ⟨⟨v'⟩, ULift.ext _ _ hv'⟩

end SatakeTheory
