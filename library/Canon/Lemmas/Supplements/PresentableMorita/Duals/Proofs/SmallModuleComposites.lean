import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.InfinityCat.SectionKan.Sections
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CompositionLimits
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyLimits
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallModuleLimits

/-!
# Composition with a small module keeps totalisations

In the Morita category of presentable infinity-categories composition with the module of presheaves
on a small module keeps totalisations, if the objects of the small monoidal infinity-category that
acts have duals.

## Main results

* `Supplements.PointedMorita.preservesColimitsOfShape_op_composeAfter_small`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat ComparisonTheorems.CompositeAlgebra FurtherNotions.CompositeChains
open SSet (opFunctor)

noncomputable section

namespace Supplements

/-- The identity, as a letter of the shape `[1]`. -/
def idLetter : DeltaN.corolla.{1} 1 ⟶ DeltaN.of ((lastShape 1).obj ⦋1⦌) :=
  (fun _ => 𝟙 ⦋1⦌ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌)

/-- The identity crosses. -/
theorem idLetter_ne (i : Fin 2)
    (c' : DeltaN.corolla.{1} 1 ⟶ DeltaN.of.{1} ((lastShape 1).obj ⦋0⦌)) :
    c' ≫ (DeltaN.lift.{1} 1).map ((lastShape 1).map (SimplexCategory.δ i)) ≠ idLetter := fun h => by
  have h' (x : Fin 2) : (SimplexCategory.δ (n := 0) i).toOrderHom 0 = x := by
    refine Eq.trans ?_ (congrArg (fun f : DeltaN.corolla.{1} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌ =>
      (f 0).toOrderHom x) h)
    exact congrArg (SimplexCategory.δ (n := 0) i).toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
  exact absurd ((h' 0).symm.trans (h' 1)) (by decide)

/-- It is the only letter that crosses. -/
theorem eq_idLetter (c : CrossingLetter.{1} 1) : c.1 = idLetter := by
  let f : ⦋1⦌ ⟶ ⦋1⦌ := c.1 0
  have hf : f.toOrderHom 0 = 0 ∧ f.toOrderHom 1 = 1 := by
    by_contra hne
    have hle : f.toOrderHom 0 ≤ f.toOrderHom 1 := f.toOrderHom.monotone (Fin.zero_le _)
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, ∀ x : Fin 2,
        f.toOrderHom x = (SimplexCategory.δ (n := 0) i).toOrderHom 0 := by
      generalize hx : f.toOrderHom 0 = x at *
      generalize hy : f.toOrderHom 1 = y at *
      have : x = y := by
        fin_cases x <;> fin_cases y <;> simp_all
      subst this
      refine ⟨1 - x, fun z => ?_⟩
      have hz : f.toOrderHom z = x := by fin_cases z <;> assumption
      rw [hz]
      fin_cases x <;> rfl
    refine c.2 i (fun _ => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 :
      DeltaN.corolla.{1} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋0⦌) (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim k 0
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => (hi x).symm))
  funext k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  fin_cases x
  · exact hf.1
  · exact hf.2

/-- A map to a power is given by one member if there is only one. -/
theorem preservesColimitsOfShape_op_of_π {K A U : SSet.{1}} {ι : Type} [Subsingleton ι] (i : ι)
    {f : A ⟶ ∏ᶜ fun _ : ι => U}
    (h : PreservesColimitsOfShape K (opFunctor.map (f ≫ Pi.π (fun _ : ι => U) i))) :
    PreservesColimitsOfShape K (opFunctor.map f) := by
  have : IsIso (Pi.π (fun _ : ι => U) i) :=
    ⟨Pi.lift fun _ => 𝟙 U, Pi.hom_ext _ _ fun j => by
      obtain rfl := Subsingleton.elim i j
      simp, by simp⟩
  exact preservesColimitsOfShape_op_of_iso (Iso.refl _) (asIso (Pi.π (fun _ : ι => U) i))
    (Category.id_comp _).symm h

/-- A member of a map to a power keeps the limits that the map keeps. -/
theorem preservesColimitsOfShape_op_comp_π {K A U : SSet.{1}} {ι : Type} [Subsingleton ι] (i : ι)
    {f : A ⟶ ∏ᶜ fun _ : ι => U} (h : PreservesColimitsOfShape K (opFunctor.map f)) :
    PreservesColimitsOfShape K (opFunctor.map (f ≫ Pi.π (fun _ : ι => U) i)) := by
  have : IsIso (Pi.π (fun _ : ι => U) i) :=
    ⟨Pi.lift fun _ => 𝟙 U, Pi.hom_ext _ _ fun j => by
      obtain rfl := Subsingleton.elim i j
      simp, by simp⟩
  exact preservesColimitsOfShape_op_of_iso (Iso.refl _) (asIso (Pi.π (fun _ : ι => U) i)).symm
    (by simp) h

/-- The long edge of the triangle joins its end points. -/
theorem δ_one_eq_endPoints : (fun _ => SimplexCategory.δ 1 :
    DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) = endPoints := by
  funext k
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  fin_cases x <;> rfl

instance : Subsingleton (CrossingLetter.{1} 1) :=
  ⟨fun c c' => Subtype.ext ((eq_idLetter c).trans (eq_idLetter c').symm)⟩

section Restriction

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} {I J : Fin 1 → SimplexCategory} {T : SSet.{1}}

/-- The diagrams of restricted algebras. -/
theorem overMap_wordDiagrams_eq
    (hst : PredStable (deltaPower.proj q 1 (1 : ℕ)) (DeltaAlg.IsComposite _)) (g : I ⟶ J)
    (t : T ⟶ (compositeAlgebras q J : SSet.{1})) :
    NDelta.overMap g ▷ T ≫ wordDiagrams t = wordDiagrams (t ≫ restrAlg hst g) := by
  rw [wordDiagrams, wordDiagrams, ← Category.assoc, Category.assoc t]
  exact congrArg (· ≫ powerValue q 1)
    (SectionKan.uncurry_pre (t ≫ (compositeAlgebras q J).ι) _).symm

/-- The letters of restricted algebras. -/
theorem restrAlg_compositeValue
    (hst : PredStable (deltaPower.proj q 1 (1 : ℕ)) (DeltaAlg.IsComposite _)) (g : I ⟶ J)
    (ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of I) {ξ' : DeltaN.corolla.{1} 1 ⟶ DeltaN.of J}
    (hξ : ξ ≫ (DeltaN.lift.{1} 1).map g = ξ') :
    restrAlg hst g ≫ (compositeValue _ I (corollaVertex ξ).1 : (compositeAlgebras q I : SSet.{1}) ⟶
        (deltaUnderlying 1 (deltaPower.proj q 1 (1 : ℕ)) : SSet.{1})) =
      (compositeValue _ J (corollaVertex ξ').1 :
        (compositeAlgebras q J : SSet.{1}) ⟶
          (deltaUnderlying 1 (deltaPower.proj q 1 (1 : ℕ)) : SSet.{1})) := by
  subst hξ
  exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl)

/-- The diagram of a constant family. -/
theorem wordDiagrams_const (x : (compositeAlgebras q I : SSet.{1}) _⦋0⦌) :
    wordDiagrams (SSet.const x : T ⟶ (compositeAlgebras q I : SSet.{1})) =
      fst _ _ ≫ (homVertexEquiv _ _).symm x.1 ≫ powerValue q 1 := by
  rw [wordDiagrams, ← Category.assoc]
  refine congrArg (· ≫ powerValue q 1) (MonoidalClosed.curry_injective ?_)
  rw [MonoidalClosed.curry_uncurry, KanExtension.curry_fst_comp, Equiv.apply_symm_apply]
  exact SSet.const_comp _ _

end Restriction

namespace PointedMorita

variable {S : PrLModel} {W : SSet.{1}} {w : W ⟶ S.V} (P : PointedMorita S.proj w 1)
  (h : IsPointing S.proj w)

/-- The composite algebra of a triangle. -/
def triangleValue : lastFamily (P.plain.obj (1 : ℕ)) _⦋2⦌ ⟶
    (compositeAlgebras S.proj DeltaN.two : SSet.{1}) :=
  (P.familyIso h le_rfl).hom.app (op ⦋2⦌)

/-- The composite algebra of an arrow. -/
def arrowValue : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ ⟶
    (compositeAlgebras S.proj (fun _ : Fin 1 => ⦋1⦌) : SSet.{1}) :=
  (P.familyIso h le_rfl).hom.app (op ⦋1⦌)

/-- The diagram of an arrow, on the words over `[1]`. -/
def arrowDiagram (N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌) :
    NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ S.V :=
  (homVertexEquiv _ _).symm ((P.arrowValue h).app _ N).1 ≫ powerValue S.proj 1

/-- It is the diagram of the arrow. -/
theorem arrowDiagram_eq (N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌) :
    P.arrowDiagram h N = P.diagram h le_rfl N :=
  rfl

/-- **The underlying object** of a bimodule. -/
def underlyingObject : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ ⟶
    (deltaUnderlying 1 (deltaPower.proj S.proj 1 (1 : ℕ)) : SSet.{1}) :=
  P.arrowValue h ≫ (compositeValue _ (fun _ : Fin 1 => ⦋1⦌) (corollaVertex
    (𝟙 (DeltaN.corolla.{1} 1))).1 : (compositeAlgebras S.proj (fun _ : Fin 1 => ⦋1⦌) : SSet.{1}) ⟶
      (deltaUnderlying 1 (deltaPower.proj S.proj 1 (1 : ℕ)) : SSet.{1}))

/-- The underlying objects of a bimodule are this one. -/
theorem underlyingObjects_π (c : CrossingLetter.{1} 1) :
    P.underlyingObjects h le_rfl ≫ Pi.π (fun _ : CrossingLetter.{1} 1 =>
      (deltaUnderlying 1 (deltaPower.proj S.proj 1 (1 : ℕ)) : SSet.{1})) c =
        P.underlyingObject h := by
  obtain rfl : c = ⟨idLetter, idLetter_ne⟩ := Subsingleton.elim _ _
  exact (Category.assoc ((P.familyIso h le_rfl).hom.app (op ⦋1⦌)) _ _).trans
    (congrArg ((P.familyIso h le_rfl).hom.app (op ⦋1⦌) ≫ ·) (Pi.lift_π _ _))

/-- The underlying objects of the edges of a triangle are values of it. -/
theorem map_underlyingObject (f : ⦋1⦌ ⟶ ⦋2⦌) :
    (lastFamily (P.plain.obj (1 : ℕ))).map f.op ≫ P.underlyingObject h =
      P.triangleValue h ≫ (compositeValue _ DeltaN.two (corollaVertex
        (fun _ => f : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two)).1 :
          (compositeAlgebras S.proj DeltaN.two : SSet.{1}) ⟶
            (deltaUnderlying 1 (deltaPower.proj S.proj 1 (1 : ℕ)) : SSet.{1})) := by
  have hst := (exists_predStable_deltaPower h.isSymmetricMonoidal le_rfl
    h.hasGoodRelativeTensorProducts).1 (1 : ℕ)
  have hn : P.triangleValue h ≫ restrAlg hst (fun _ : Fin 1 => f) =
      (lastFamily (P.plain.obj (1 : ℕ))).map f.op ≫ P.arrowValue h :=
    ((P.familyIso h le_rfl).hom.naturality f.op).symm
  let val₁ : (compositeAlgebras S.proj (fun _ : Fin 1 => ⦋1⦌) : SSet.{1}) ⟶
      (deltaUnderlying 1 (deltaPower.proj S.proj 1 (1 : ℕ)) : SSet.{1}) :=
    compositeValue _ (fun _ : Fin 1 => ⦋1⦌) (corollaVertex (𝟙 (DeltaN.corolla.{1} 1))).1
  change (lastFamily (P.plain.obj (1 : ℕ))).map f.op ≫ P.arrowValue h ≫ val₁ = _
  rw [← Category.assoc, ← hn, Category.assoc]
  exact congrArg (P.triangleValue h ≫ ·) (restrAlg_compositeValue hst
    (fun _ : Fin 1 => f) (𝟙 (DeltaN.corolla.{1} 1)) (Category.id_comp _))

/-- The diagram of the first edge of a triangle. -/
theorem overMap_wordDiagrams {T : SSet.{1}} (t : T ⟶ lastFamily (P.plain.obj (1 : ℕ)) _⦋2⦌)
    {N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌}
    (ht : t ≫ (lastFamily (P.plain.obj (1 : ℕ))).δ 2 = SSet.const N) :
    NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ T ≫
      wordDiagrams (t ≫ P.triangleValue h) =
        fst _ _ ≫ P.arrowDiagram h N := by
  have hst := (exists_predStable_deltaPower h.isSymmetricMonoidal le_rfl
    h.hasGoodRelativeTensorProducts).1 (1 : ℕ)
  refine (overMap_wordDiagrams_eq hst _ _).trans ?_
  have hn : P.triangleValue h ≫ restrAlg hst (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) =
      (lastFamily (P.plain.obj (1 : ℕ))).δ 2 ≫ P.arrowValue h :=
    ((P.familyIso h le_rfl).hom.naturality (SimplexCategory.δ (n := 1) 2).op).symm
  rw [Category.assoc, hn, reassoc_of% ht, SSet.const_comp, wordDiagrams_const]
  rfl

/-- **Composition with a small module keeps totalisations.** -/
theorem preservesColimitsOfShape_op_composeAfter_small (F : PresheafFunctor S.proj S.toPrL)
    (hdual : ∀ v : (underlying S.proj : SSet.{1}) _⦋0⦌, v.1 ∈ Set.range (F.functor.app (op ⦋0⦌)) →
      IsDualisable S.proj v)
    {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
    (hN₀ : IsWordAlgebra CatInftyTimes.proj N₀)
    (hr : IsRigid (lastEndWords ⋙ liftDiagram smallPointsProj N₀))
    {N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌} (hN : P.arrowDiagram h N = N₀ ≫ F.functor)
    (b : lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ _⦋0⦌) :
    PreservesColimitsOfShape (NDelta.{1} 1)
      (opFunctor.map (composeAfter (lastFamily (P.plain.obj (1 : ℕ))) N b)) := by
  let Φ := lastFamily (P.plain.obj (1 : ℕ))
  have hV : HasColimitsOfShape (NDelta.{1} 1) (opFunctor.obj (underlying S.proj : SSet.{1})) :=
    have := S.isSymmetricMonoidal.isCoCartesianFibration.1
    have : SSet.Quasicategory (underlying S.proj : SSet.{1}) := quasicategory_fibre S.proj _
    S.hasSmallLimits_underlying.hasColimitsOfShape_op small_nDelta_one
  have hK := isSifted_nDelta_one.{1}
  have := quasicategory_underlyingObjects (n := 1) h
  let c : CrossingLetter.{1} 1 := ⟨idLetter, idLetter_ne⟩
  let ev := P.underlyingObjects h le_rfl
  let T := trianglesAfter Φ N b
  have hev := P.underlyingObjects_π h c
  refine (P.isSegalFamily h le_rfl).preservesColimitsOfShape_op_composeAfter (ev := ev)
    (P.isConservative_underlyingObjects h le_rfl _ _)
    (P.hasColimitsOfShape_op_arrowsBetween h le_rfl hK hV _ _)
    (P.preservesColimitsOfShape_op_underlyingObjects h le_rfl hK hV _ _) ?_
  have hl := (P.isSegalFamily h le_rfl).preservesColimitsOfShape_op_last (f := N) (b := b)
    (ev := ev) (P.preservesColimitsOfShape_op_underlyingObjects h le_rfl hK hV _ _)
  let t : (T : SSet.{1}) ⟶ (compositeAlgebras S.proj DeltaN.two : SSet.{1}) :=
    T.ι ≫ P.triangleValue h
  have hT : T.ι ≫ Φ.δ 2 = SSet.const N := by
    have := congrArg (· ≫ fst _ _) (fibre_ι_comp (lift (Φ.δ 2)
      (Φ.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ((N, b) : (Φ _⦋1⦌ ⊗ Φ _⦋0⦌ : SSet.{1}) _⦋0⦌))
    rw [Category.assoc, lift_fst] at this
    exact this.trans (SSet.const_comp _ _)
  have key := preservesColimitsOfShape_op_endPoints F h.hasGoodRelativeTensorProducts hdual hN₀ hr t
    (by rw [← hN]; exact P.overMap_wordDiagrams h T.ι hT) (by
      have h₀ := preservesColimitsOfShape_op_comp_π c hl
      rw [Category.assoc, Category.assoc, hev] at h₀
      refine (congrArg (fun f => PreservesColimitsOfShape _ (opFunctor.map f)) ?_).mp h₀
      exact (congrArg (T.ι ≫ ·) (P.map_underlyingObject h (SimplexCategory.δ 0))).trans
        (Category.assoc _ _ _).symm)
  refine preservesColimitsOfShape_op_of_π c ?_
  rw [Category.assoc, Category.assoc, hev]
  refine (congrArg (fun f => PreservesColimitsOfShape _ (opFunctor.map f)) ?_).mpr key
  refine (congrArg (T.ι ≫ ·) (P.map_underlyingObject h (SimplexCategory.δ 1))).trans
    ((Category.assoc _ _ _).symm.trans ?_)
  rw [δ_one_eq_endPoints]
  rfl

end PointedMorita

end Supplements

end
