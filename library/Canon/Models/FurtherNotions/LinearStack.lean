import Canon.Lemmas.DerivedGeometry.CotangentSpace.FamiliesEquivalence
import Canon.Lemmas.DerivedGeometry.CotangentSpace.MapsGroups
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.MooreOfHomotopy
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareLocality
import Canon.Models.FurtherNotions.StrictPrestack

/-!
# Linear stacks

A bounded below complex `L` of projective `k`-modules has a linear stack, whose points over a
simplicial algebra are the maps from `L` to its normalised chains.  Its cotangent space at the
origin is `L`.

## Main results

* `DerivedGeometry.exists_isCotangentSpace`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat LanglandsSpectral EnrichedDGCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

section Stack

variable (k : Type u) [CommRing k]

/-- The ground ring, as an algebra over itself. -/
def selfAlgebra : CommAlgCat.{u} k := CommAlgCat.of k k

/-- The modules that underlie algebras. -/
abbrev algebraModule : CommAlgCat.{u} k ⥤ ModuleCat.{u} (selfAlgebra k) :=
  forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)

/-- The simplicial modules that underlie simplicial algebras. -/
abbrev algebraModules : SimplicialObject (CommAlgCat.{u} k) ⥤
    SimplicialObject (ModuleCat.{u} (selfAlgebra k)) :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (algebraModule k)

variable {k}

/-- Weak equivalences of simplicial algebras are quasi-isomorphisms. -/
theorem quasiIso_of_simplicialWeakEquivalences {A B : SimplicialObject (CommAlgCat.{u} k)}
    {f : A ⟶ B} (hf : ProductDiagram.simplicialWeakEquivalences k f) :
    QuasiIso ((normalisedChains (selfAlgebra k)).map ((algebraModules k).map f)) := by
  have h := IsMooreEquivalence.of_isHomotopyEquivalence (f := Functor.whiskerRight f (tupleGroup 1))
    (hf (op ⟨1⟩))
  let i (C : SimplicialObject (CommAlgCat.{u} k)) :
      moduleGroups ((algebraModules k).obj C) ⟶ C ⋙ tupleGroup 1 :=
    { app := fun d => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun a : C.obj d => fun _ : Fin 1 => a) fun _ _ => rfl) }
  let p (C : SimplicialObject (CommAlgCat.{u} k)) :
      C ⋙ tupleGroup 1 ⟶ moduleGroups ((algebraModules k).obj C) :=
    { app := fun d => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun v : Fin 1 → C.obj d => v 0) fun _ _ => rfl) }
  have hi : IsMooreEquivalence (i A) := .of_bijective fun d => ⟨fun a b h => congrFun h 0,
    fun v => ⟨(show Fin 1 → A.obj d from v) 0,
      funext fun i => congrArg (show Fin 1 → A.obj d from v) (Subsingleton.elim _ _)⟩⟩
  have hp : IsMooreEquivalence (p B) := .of_bijective fun d => ⟨fun v w h => funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h, fun a => ⟨fun _ => a, rfl⟩⟩
  exact quasiIso_of_isMooreEquivalence _ (hi.comp (h.comp hp))

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

/-- The square-zero extension of the ground ring by a module, as a module. -/
abbrev extensionModule (V : ModuleCat.{u} (selfAlgebra k)) : ModuleCat.{u} (selfAlgebra k) :=
  (algebraModule k).obj ((squareZeroOfModule (selfAlgebra k)).obj V)

/-- The inclusion of a module into its square-zero extension. -/
def extensionInr (V : ModuleCat.{u} (selfAlgebra k)) : V ⟶ extensionModule V :=
  ModuleCat.ofHom (R := selfAlgebra k) (Y := extensionModule V)
    { toFun := fun v => (TrivSqZeroExt.inr v : TrivSqZeroExt (selfAlgebra k) V)
      map_add' := TrivSqZeroExt.inr_add _
      map_smul' := fun r v => (TrivSqZeroExt.inl_mul_inr r v).symm }

/-- The module part of a square-zero extension. -/
def extensionSnd (V : ModuleCat.{u} (selfAlgebra k)) : extensionModule V ⟶ V :=
  ModuleCat.ofHom (R := selfAlgebra k) (X := extensionModule V)
    { toFun := fun x => TrivSqZeroExt.snd (show TrivSqZeroExt (selfAlgebra k) V from x)
      map_add' := TrivSqZeroExt.snd_add
      map_smul' := fun r x => congrArg TrivSqZeroExt.snd (TrivSqZeroExt.inl_mul_eq_smul r
        (show TrivSqZeroExt (selfAlgebra k) V from x)) }

/-- The inclusion of the ground ring into a square-zero extension. -/
def extensionInl (V : ModuleCat.{u} (selfAlgebra k)) :
    (algebraModule k).obj (selfAlgebra k) ⟶ extensionModule V :=
  ModuleCat.ofHom (R := selfAlgebra k) (X := (algebraModule k).obj (selfAlgebra k))
    (Y := extensionModule V)
    { toFun := fun a => (TrivSqZeroExt.inl (show selfAlgebra k from a) :
        TrivSqZeroExt (selfAlgebra k) V)
      map_add' := TrivSqZeroExt.inl_add _
      map_smul' := fun r a => TrivSqZeroExt.inl_mul _ r (show selfAlgebra k from a) }

variable (M : SimplicialObject (ModuleCat.{u} (selfAlgebra k)))

/-- The simplicial module that underlies the square-zero extensions. -/
abbrev extensionModules : SimplicialObject (ModuleCat.{u} (selfAlgebra k)) :=
  (algebraModules k).obj (FurtherNotions.extensionAlgebra M)

/-- The inclusion of a simplicial module into its square-zero extension. -/
def simplicialInr : M ⟶ extensionModules M where
  app d := extensionInr (M.obj d)
  naturality _ _ θ := ModuleCat.hom_ext (LinearMap.ext fun v =>
    (TrivSqZeroExt.map_inr (M.map θ).hom v).symm)

/-- The module part of the square-zero extension of a simplicial module. -/
def simplicialSnd : extensionModules M ⟶ M where
  app d := extensionSnd (M.obj d)
  naturality _ _ θ := ModuleCat.hom_ext (LinearMap.ext fun v =>
    TrivSqZeroExt.snd_map (M.map θ).hom v)

/-- The inclusion of the ground ring into the square-zero extension of a simplicial module. -/
def simplicialInl : (algebraModules k).obj (constantSimplicialAlgebra (selfAlgebra k)) ⟶
    extensionModules M where
  app d := extensionInl (M.obj d)
  naturality _ _ θ := ModuleCat.hom_ext (LinearMap.ext fun v =>
    (TrivSqZeroExt.map_inl (M.map θ).hom v).symm)

/-- The augmentation of the square-zero extension of a simplicial module. -/
abbrev simplicialFst : extensionModules M ⟶
    (algebraModules k).obj (constantSimplicialAlgebra (selfAlgebra k)) :=
  (algebraModules k).map ((simplicialAugmentation (selfAlgebra k)).app M)

/-- The module part of the inclusion is the identity. -/
theorem simplicialInr_comp_snd : simplicialInr M ≫ simplicialSnd M = 𝟙 M :=
  rfl

/-- The augmentation vanishes on the module. -/
theorem simplicialInr_comp_fst : simplicialInr M ≫ simplicialFst M = 0 :=
  rfl

/-- The inclusion of the ground ring is a section of the augmentation. -/
theorem simplicialInl_comp_fst : simplicialInl M ≫ simplicialFst M = 𝟙 _ :=
  rfl

/-- A square-zero extension is the sum of the module and the ground ring. -/
theorem simplicialSnd_comp_inr_add : simplicialSnd M ≫ simplicialInr M +
    simplicialFst M ≫ simplicialInl M = 𝟙 (extensionModules M) :=
  NatTrans.ext (funext fun d => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (add_comm _ _).trans (TrivSqZeroExt.inl_fst_add_inr_snd_eq
      (show TrivSqZeroExt (selfAlgebra k) (M.obj d) from x))))

section

open FurtherNotions hiding isPullback_valueIncl

variable (L : ChainComplex (ModuleCat.{u} (selfAlgebra k)) ℤ)

/-- The maps from a complex to simplicial algebras. -/
abbrev algebraMaps : ULiftHom.{u + 1} (SimplicialObject (CommAlgCat.{u} k)) ⥤ SSet.{u + 1} :=
  familiesDiagram L (algebraModules k ⋙ chainCycles (selfAlgebra k))

/-- The maps to a simplicial module, among those to its square-zero extension. -/
def mapsInr : MainEquivalence.mapsDiagram L ⟶
    baseDiagram (coneValues (algebraMaps L) (simplicialAugmentation (selfAlgebra k))) where
  app M := (familiesSpace L).map ((chainCycles _).map (simplicialInr (ULiftHom.down.obj M)))
  naturality M N f := by
    have h : ULiftHom.down.map f ≫ simplicialInr (ULiftHom.down.obj N) =
        simplicialInr (ULiftHom.down.obj M) ≫ (algebraModules k).map
          ((squareZeroSimplicial (selfAlgebra k)).map (ULiftHom.down.map f)) :=
      NatTrans.ext (funext fun d => ModuleCat.hom_ext (LinearMap.ext fun v =>
        (TrivSqZeroExt.map_inr ((ULiftHom.down.map f).app d).hom v).symm))
    refine ((familiesSpace L).map_comp _ _).symm.trans
      (Eq.trans ?_ ((familiesSpace L).map_comp _ _))
    exact congrArg (familiesSpace L).map (((chainCycles _).map_comp _ _).symm.trans
      ((congrArg (chainCycles _).map h).trans ((chainCycles _).map_comp _ _)))

/-- The zero map to the ground ring. -/
def mapsZero : ((algebraMaps L).obj
    (ULiftHom.up.obj (constantSimplicialAlgebra (selfAlgebra k)))) _⦋0⦌ :=
  ULift.up 0

/-- The maps to a simplicial module are the maps to its square-zero extension over zero. -/
theorem isPullback_mapsInr (M : SimplicialObject (ModuleCat.{u} (selfAlgebra k))) :
    IsPullback (toValue (mapsInr L) M) (stdSimplex.isTerminalObj₀.from _)
      (modelFst (algebraMaps L) M) (SSet.const (X := Δ[0]) (mapsZero L)) :=
  isPullback_of_split (a := (mapsGroups L).map (simplicialInr M))
    (b := (mapsGroups L).map (simplicialFst M)) (r := (mapsGroups L).map (simplicialSnd M))
    (s := (mapsGroups L).map (simplicialInl M))
    ((Functor.map_comp _ _ _).symm.trans ((mapsGroups L).map_id M))
    ((Functor.map_comp _ _ _).symm.trans ((mapsGroups L).map_zero _ _))
    (by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, simplicialSnd_comp_inr_add,
        CategoryTheory.Functor.map_id])

/-- The maps to a square-zero extension fibre over the maps to the ground ring. -/
theorem fibration_modelFst_algebraMaps (M : SimplicialObject (ModuleCat.{u} (selfAlgebra k))) :
    Fibration (modelFst (algebraMaps L) M) :=
  fibration_of_section (b := (mapsGroups L).map (simplicialFst M))
    (s := (mapsGroups L).map (simplicialInl M))
    ((Functor.map_comp _ _ _).symm.trans ((mapsGroups L).map_id _))

variable {L}

/-- **Every bounded below complex of projective modules is a cotangent space.** -/
theorem exists_isCotangentSpace (hL : ∀ i, Projective (L.X i)) {n : ℤ}
    (hn : ∀ i < n, IsZero (L.X i)) :
    ∃ (Y : Prestack k) (σ : Y.points _⦋0⦌), Prestack.IsCotangentSpace (selfAlgebra k) Y σ L := by
  have hP : (reindexUp _ L).IsKProjective := by
    have : (reindexUp _ L).IsStrictlyLE (-n) :=
      (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hn (-i) (by omega)
    have : ∀ i, Projective ((reindexUp _ L).X i) := fun i => hL (-i)
    exact CochainComplex.isKProjective_of_projective _ (-n)
  have hT : ∀ B, KanComplex ((algebraMaps L).obj B) := fun _ => kanComplex_familiesSpace L _
  obtain ⟨Y, m, hm⟩ := exists_prestack hT fun f hf => by
    have := quasiIso_of_simplicialWeakEquivalences hf
    exact isWeakEquivalence_familiesSpace_map ((normalisedChains _).map ((algebraModules k).map f))
  have hσ := proj_modelPoint m (mapsZero L)
  have hR := MainEquivalence.leftFibrations_diagramNerve (F := MainEquivalence.mapsDiagram L)
    fun _ => kanComplex_familiesSpace L _
  have hD := leftFibrations_deformationsOver hσ
  have hF : leftFibrations (mapsFrom.proj L) := MorphismProperty.pullback_snd
    (P := SSet.leftHornInclusions.rlp) _ _ (underVertex.leftFibrations_forget (complexVertex L))
  obtain ⟨g, hg⟩ := exists_fibrewiseInverse hR hD
    (modelDeformations m _ (mapsInr L) (isPullback_mapsInr L)) fun b => by
      obtain ⟨M, rfl⟩ := MainEquivalence.exists_objectVertex b
      exact isWeakEquivalence_modelDeformations m _ _ _ M hm hT
        (fibration_modelFst_algebraMaps L M)
  refine ⟨Y, _, hσ, hL, ⟨n, hn⟩, (g ≫ MainEquivalence.familiesMaps L).left,
    isEquivalenceOver_of_isWeakEquivalence_fibres hD hF _ fun b => ?_⟩
  rw [pathFibreProduct.overFibreMap_comp_eq]
  exact (hg b).comp (MainEquivalence.isWeakEquivalence_familiesMaps L b)

end

end Stack

end DerivedGeometry

end
