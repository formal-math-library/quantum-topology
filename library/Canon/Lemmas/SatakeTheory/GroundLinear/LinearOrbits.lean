import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CatTransfer.OverFactor
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.SatakeTheory.GroundLinear.ScalarOrbits
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorCalculus
import Canon.SatakeTheory.GroundLinear

/-!
# The scalars under a linear functor

A `k`-linear functor `E` from the derived ∞-category of a `k`-algebra carries the tensor product of
the unit complex with the scalars and of a fibrant complex without them to a tensor product of
quasi-coherent complexes.  So the image of the complex with the scalars is determined by the image
of the complex alone.

## Main results

* `SatakeTheory.ActionTuple.exists_orbits`
* `SatakeTheory.areNaturallyEquivalent_scalars`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Prestack Simplicial SSet
  MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory

/-- Maps to a fibre are naturally equivalent if they are so over the base. -/
theorem areNaturallyEquivalent_of_fibre_ι {C D S : SSet.{u}} {q : D ⟶ S} {s : S _⦋0⦌}
    {a b : C ⟶ (fibre q s : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (a ≫ (fibre q s).ι) (b ≫ (fibre q s).ι)) :
    AreNaturallyEquivalent a b := by
  have hs : ∀ c : C ⟶ (fibre q s : SSet.{u}), (c ≫ (fibre q s).ι) ≫ q = SSet.const s := fun c => by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  let t : C ⟶ (fibre (SSet.const s : C ⟶ S) s : SSet.{u}) :=
    Subcomplex.lift (𝟙 C) (range_le_fibre _ s (𝟙 C) (Category.id_comp _))
  have ht : ∀ c : C ⟶ (fibre q s : SSet.{u}), t ≫ fibreMap (c ≫ (fibre q s).ι) (hs c) s = c :=
    fun c => by
      rw [← cancel_mono (fibre q s).ι, Category.assoc, Straightening.fibreMap_ι, ← Category.assoc,
        Subcomplex.lift_ι, Category.id_comp]
  have h' := (h.fibreMap (hF := hs a) (hG := hs b) s).comp_left t
  rwa [ht, ht] at h'

namespace ActionTuple

attribute [local instance] uliftCategory

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The action of the scalars on a fibrant complex. -/
noncomputable def fibrantScalars (M : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory) :
    k →* End M where
  toFun c := ObjectProperty.homMk (complexScalars M.obj c)
  map_one' := congrArg ObjectProperty.homMk (map_one (complexScalars M.obj))
  map_mul' c c' := congrArg ObjectProperty.homMk (map_mul (complexScalars M.obj) c c')

variable [Algebra ℚ k] {Y : Prestack k}
  {E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1})}

/-- **The image of a complex with the scalars** under a linear functor is the tensor product of the
image of the unit complex with the scalars and of the image of the complex without them. -/
theorem exists_orbits (hE : IsGroundLinear E)
    (M : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory)
    {V₀ : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1})}
    (hV₀ : AreNaturallyEquivalentOver (vectProj k) (V₀ ≫ evaluation (point k) (groundPoint k))
      (constantForms (groundSemifree k))) :
    ∃ (a : Fin 2 → (nerve (ULift.{u + 1} (SingleObj k)) ⟶ (QCoh Y : SSet.{u + 1})))
      (x : nerve (ULift.{u + 1} (SingleObj k)) ⟶ QCohTensor Y)
      (r : Fin 2 → (nerve (ULift.{u + 1} (SingleObj k)) ⊗ Δ[1] ⟶ QCohTensor Y))
      (b : nerve (ULift.{u + 1} (SingleObj k)) ⟶ (QCoh Y : SSet.{u + 1}))
      (t : nerve (ULift.{u + 1} (SingleObj k)) ⊗ Δ[1] ⟶ QCohTensor Y),
      IsPointwiseTensorOf (qcohProj Y) a x r b t ∧
        AreNaturallyEquivalentOver (qcohProj Y) (a 0 ≫ (QCoh Y).ι)
          (nerveMap (orbit (unitScalars (k := k))) ≫ V₀ ≫ pullback (toPoint Y)) ∧
        AreNaturallyEquivalent (a 1) (nerveMap ((Functor.const _).obj M) ≫
          derivedOfFibrant (ModuleCat.{u} A) ≫ E) ∧
        AreNaturallyEquivalent b (nerveMap (orbit (fibrantScalars (k := k) M)) ≫
          derivedOfFibrant (ModuleCat.{u} A) ≫ E) := by
  obtain ⟨V, Λ, hV, hΛ, hu, -, hE⟩ := hE
  have := quasicategory_dgAlgebra k
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have hp : IsCoCartesianFibration (qcohProj (point k)) := hq.isCoCartesianFibration_familiesProj
  have hY : IsCoCartesianFibration (qcohProj Y) := hq.isCoCartesianFibration_familiesProj
  have hm : IsCoCartesianFibration (vectProj k) := hq.of_isPullback (isPullback_mod _)
  have := hY.1
  have hVV : AreNaturallyEquivalentOver (qcohProj (point k)) V V₀ :=
    CatTransfer.areNaturallyEquivalentOver_of_comp hp hm
      ((isVectAtGround hq).isEquivalenceOver hp hm (evaluation_proj _ _))
      (CatTransfer.areNaturallyEquivalentOver_trans hm hV
        (CatTransfer.areNaturallyEquivalentOver_symm hm hV₀))
  let f : ∀ {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ ActionTuple k A),
      F ⋙ toFinPtd k A = (Functor.const J).obj (FinPtd.of 1) →
        (nerve J ⟶ (QCoh Y : SSet.{u + 1})) := fun F h =>
    toMembers F h ≫ fibreMap Λ hΛ.1 (NFin.pt 1)
  have hf : ∀ {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ ActionTuple k A) hF,
      f F hF ≫ (QCoh Y).ι = nerveMap F ≫ Λ := fun F hF => by
    rw [Category.assoc, Straightening.fibreMap_ι, toMembers_ι_assoc]
  have hG : ∀ G : nerve (ULift.{u + 1} (SingleObj k)) ⟶ nerve (IsFibrantComplex _).FullSubcategory,
      AreNaturallyEquivalentOver (qcohProj Y)
        (G ≫ nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ single k A) ≫ Λ)
        ((G ≫ derivedOfFibrant (ModuleCat.{u} A) ≫ E) ≫ (QCoh Y).ι) := fun G => by
    simpa only [Category.assoc] using CatTransfer.areNaturallyEquivalentOver_comp_left G hE
  refine ⟨![f (unitOrbit k A) (unitOrbit_index k A), f (constOrbit k M.obj)
    (constOrbit_index M.obj)], _, _, f (moduleOrbit k M.obj) (moduleOrbit_index M.obj), _,
    (isPointwiseTensorOf_orbits M.obj).map hΛ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_, ?_,
    areNaturallyEquivalent_of_fibre_ι ?_, areNaturallyEquivalent_of_fibre_ι ?_⟩
  · exact (hf _ _).trans (toMembers_ι_assoc _ (unitOrbit_index k A) Λ).symm
  · exact (hf _ _).trans (toMembers_ι_assoc _ (constOrbit_index M.obj) Λ).symm
  · exact (hf _ _).trans (toMembers_ι_assoc _ (moduleOrbit_index M.obj) Λ).symm
  · exact (hf _ (unitOrbit_index k A)).symm ▸ CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveMap (orbit (unitScalars (k := k)))) (CatTransfer.areNaturallyEquivalentOver_trans hY hu
        (CatTransfer.areNaturallyEquivalentOver_comp_right (pullback (toPoint Y)) (pullback_proj _)
          hVV))
  · exact (hf _ (constOrbit_index M.obj)).symm ▸ hG (nerveMap ((Functor.const _).obj M))
  · exact (hf _ (moduleOrbit_index M.obj)).symm ▸ hG (nerveMap (orbit (fibrantScalars M)))

end ActionTuple

open ActionTuple in
attribute [local instance] uliftCategory in
/-- **The image of a complex with the scalars** under a linear functor depends only on the image of
the complex without them, also when two functors start at modules over different algebras. -/
theorem areNaturallyEquivalent_scalars {k : Type u} [CommRing k] [Algebra ℚ k] {A B : Type u}
    [Ring A] [Ring B] {algA : Algebra k A} {algB : Algebra k B} {Y : Prestack k}
    {E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1})}
    {F : derivedInfinityCategory (ModuleCat.{u} B) ⟶ (QCoh Y : SSet.{u + 1})}
    (hE : IsGroundLinear E) (hF : IsGroundLinear F)
    (M : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory)
    (N : (IsFibrantComplex (ModuleCat.{u} B)).FullSubcategory)
    (h : AreNaturallyEquivalent
      (nerveMap ((Functor.const (ULift.{u + 1} (SingleObj k))).obj M) ≫
        derivedOfFibrant (ModuleCat.{u} A) ≫ E)
      (nerveMap ((Functor.const (ULift.{u + 1} (SingleObj k))).obj N) ≫
        derivedOfFibrant (ModuleCat.{u} B) ≫ F)) :
    AreNaturallyEquivalent
      (nerveMap (orbit (fibrantScalars (k := k) M)) ≫ derivedOfFibrant (ModuleCat.{u} A) ≫ E)
      (nerveMap (orbit (fibrantScalars (k := k) N)) ≫ derivedOfFibrant (ModuleCat.{u} B) ≫ F) := by
  obtain ⟨V, -, hV, -⟩ := id hE
  obtain ⟨a₁, x₁, r₁, b₁, t₁, hT₁, hu₁, hc₁, hb₁⟩ := exists_orbits hE M hV
  obtain ⟨a₂, x₂, r₂, b₂, t₂, hT₂, hu₂, hc₂, hb₂⟩ := exists_orbits hF N hV
  have := quasicategory_dgAlgebra k
  have hS : IsSymmetricMonoidal (qcohProj Y) :=
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y
  have hY := hS.isCoCartesianFibration
  have := hY.1
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := inferInstance
  exact hb₁.symm.trans ((hT₁.areNaturallyEquivalent hT₂ (Fin.forall_fin_two.2
    ⟨areNaturallyEquivalent_of_fibre_ι (CatTransfer.areNaturallyEquivalentOver_trans hY hu₁
      (CatTransfer.areNaturallyEquivalentOver_symm hY hu₂)),
        hc₁.trans (h.trans hc₂.symm)⟩)).trans hb₂)

end SatakeTheory
