import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleInvariance
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.IdempotentSplitting

/-!
# Classes of maps from spheres along a localisation at an idempotent

Along an étale edge that is on `π₀` the localisation at an idempotent, the algebra of classes of
maps from each sphere is localised at the class of constant maps of the idempotent.

## Main results

* `DerivedGeometry.animatedAlgebras.splitsOff_sphereClasses`: along a simplex.
* `DerivedGeometry.animatedAlgebras.splitsOff_classesMap`: along an edge.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k' : Type u} [CommRing k']

/-- Transformations of chains that agree up to an equality of the chains agree on each component. -/
theorem app_comp_eqToHom_of_heq {J J' E : Type*} [Category J] [Category J'] [Category E]
    {C' S' : J' ⥤ E} {C S : J ⥤ E} {θ : J' ⥤ J} (hC : C' = θ ⋙ C) (hS : S' = θ ⋙ S)
    {c' : C' ⟶ S'} {c : C ⟶ S} (h : c' ≍ Functor.whiskerLeft θ c) (j : J') :
    c'.app j ≫ eqToHom (congrArg (·.obj j) hS) =
      eqToHom (congrArg (·.obj j) hC) ≫ c.app (θ.obj j) := by
  subst hC hS
  obtain rfl := eq_of_heq h
  simp

/-- The morphism of the image of an edge splits off an element exactly when that of its chain
between the ends does. -/
theorem splitsOff_homEquiv_map_iff {X : SSet.{u + 1}} (Φ : X ⟶ nerve (CommAlgCat.{u} k'))
    {s t : X _⦋0⦌} (ε : SSet.Edge s t) (x : (nerveEquiv (Φ.app _ s) : CommAlgCat.{u} k')) :
    SplitsOff (nerve.homEquiv (ε.map Φ)).hom.toRingHom x ↔
      SplitsOff ((Φ.app _ ε.edge : ComposableArrows (CommAlgCat.{u} k') 1).map
          (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom
        ((eqToHom (congrArg nerveEquiv (ε.map Φ).src_eq.symm)).hom x) := by
  let a := (CommAlgCat.algEquivOfIso
    (eqToIso (congrArg nerveEquiv (ε.map Φ).src_eq.symm))).toRingEquiv
  let b := (CommAlgCat.algEquivOfIso
    (eqToIso (congrArg nerveEquiv (ε.map Φ).tgt_eq))).toRingEquiv
  refine ⟨fun h => SplitsOff.of_equiv (ψ := (nerve.homEquiv (ε.map Φ)).hom.toRingHom) a.symm
      b.symm (fun z => ?_) ?_,
    fun h => SplitsOff.of_equiv a b (fun _ => rfl) h⟩
  · refine (b.symm_apply_eq.2 ?_).symm
    exact congrArg b (congrArg _ (a.apply_symm_apply z))
  · exact (a.symm_apply_apply x).symm ▸ h

/-- Transformations `c` of the chains of two maps to the nerve that are compatible with restriction
carry splittings along the chain of an edge to splittings along its image. -/
theorem SplitsOff.homEquiv_map {X : SSet.{u + 1}} {Φ Ψ : X ⟶ nerve (CommAlgCat.{u} k')}
    (c : ∀ (m : SimplexCategoryᵒᵖ) (σ : X.obj m),
      (Φ.app m σ : ComposableArrows (CommAlgCat.{u} k') m.unop.len) ⟶ Ψ.app m σ)
    (hc : ∀ {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (σ : X.obj m),
      c m' (X.map θ σ) ≍ Functor.whiskerLeft θ.unop.toOrderHom.monotone.functor (c m σ))
    {s t : X _⦋0⦌} (ε : SSet.Edge s t)
    (h : ∀ e : (Φ.app _ ε.edge : ComposableArrows (CommAlgCat.{u} k') 1).obj 0,
      IsIdempotentElem e → SplitsOff ((Φ.app _ ε.edge : ComposableArrows (CommAlgCat.{u} k') 1).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom e →
      SplitsOff ((Ψ.app _ ε.edge : ComposableArrows (CommAlgCat.{u} k') 1).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom (((c _ ε.edge).app 0).hom e))
    {e : (nerveEquiv (Φ.app _ s) : CommAlgCat.{u} k')} (he : IsIdempotentElem e)
    (hφ : SplitsOff (nerve.homEquiv (ε.map Φ)).hom.toRingHom e) :
    SplitsOff (nerve.homEquiv (ε.map Ψ)).hom.toRingHom (((c _ s).app 0).hom e) := by
  let θ : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌ := (SimplexCategory.δ (1 : Fin 2)).op
  have hs : X.map θ ε.edge = s := ε.src_eq
  have hC : Φ.app _ (X.map θ ε.edge) = θ.unop.toOrderHom.monotone.functor ⋙ Φ.app _ ε.edge :=
    congrArg (fun f => f ε.edge) (Φ.naturality θ)
  have hS : Ψ.app _ (X.map θ ε.edge) = θ.unop.toOrderHom.monotone.functor ⋙ Ψ.app _ ε.edge :=
    congrArg (fun f => f ε.edge) (Ψ.naturality θ)
  have hcs := app_comp_eqToHom_of_heq hC hS (hc θ ε.edge) (0 : Fin 1)
  revert e
  generalize hs' : X.map θ ε.edge = s' at hC hS hcs
  obtain rfl : s = s' := hs.symm.trans hs'
  intro e he hφ
  refine (splitsOff_homEquiv_map_iff Ψ ε _).2 ?_
  refine Eq.mpr (congrArg (SplitsOff _) ?_)
    (h _ (he.map _) ((splitsOff_homEquiv_map_iff Φ ε e).1 hφ))
  exact congrArg (fun f => f.hom e) hcs

namespace animatedAlgebras

open _root_.DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- Along a simplex the classes of maps from a sphere split off an idempotent that the components
split off, when the homotopy group is a base change. -/
theorem splitsOff_sphereClasses (n : ℕ) {m : SimplexCategoryᵒᵖ}
    (σ : (animatedAlgebras k).obj m) {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (hg : (homotopyGroupMap n σ h).IsSemilinearBaseChange) {e : (piZeroChain σ).obj i}
    (he : IsIdempotentElem e)
    (hφ : SplitsOff ((piZeroChain σ).map (homOfLE h)).hom.toRingHom e) :
    SplitsOff ((sphereClasses n σ).map (homOfLE h)).hom.toRingHom
      (((sphereConstants n σ).app i).hom e) := by
  have hac : ∀ l (a : (piZeroChain σ).obj l), ((sphereEvaluation n σ).app l).hom
      (((sphereConstants n σ).app l).hom a) = a := fun l a =>
    DiscreteValues.evaluateClass_constantClass (basePoint.{u} n) a
  obtain ⟨hs, hz⟩ := surjective_and_smul_eq_zero_of_away hg he (isLocalization_of_splitsOff hφ)
  refine splitsOff_of_retraction ((sphereEvaluation n σ).app i).hom.toRingHom
    ((sphereEvaluation n σ).app j).hom.toRingHom ((sphereConstants n σ).app i).hom.toRingHom
    ((sphereConstants n σ).app j).hom.toRingHom (hac j) _ (fun x => ?_) (fun x => ?_) (hac i) he
    hφ (fun y hy => ?_) fun x hx hx' => ?_
  · exact congrArg (·.hom x) ((sphereEvaluation n σ).naturality (homOfLE h))
  · exact (congrArg (·.hom x) ((sphereConstants n σ).naturality (homOfLE h))).symm
  · obtain ⟨z, hz'⟩ := hs ⟨y, RingHom.mem_ker.2 hy⟩
    exact ⟨z.1, RingHom.mem_ker.1 z.2, congrArg Subtype.val hz'⟩
  · exact congrArg Subtype.val (hz ⟨x, RingHom.mem_ker.2 hx⟩ (Subtype.ext hx'))

/-- **Classes along a localisation at an idempotent.** Along a flat edge whose map of components
splits off an idempotent, the classes of maps from each sphere split off its constant class. -/
theorem splitsOff_classesMap (n : ℕ) {s t : (animatedAlgebras k) _⦋0⦌} (ε : SSet.Edge s t)
    (hε : IsFlat ε.edge) {e : (piZeroChain s).obj (0 : Fin 1)} (he : IsIdempotentElem e)
    (hφ : SplitsOff (nerve.homEquiv (ε.map (piZero k))).hom.toRingHom e) :
    SplitsOff (nerve.homEquiv (ε.map (invariantAlgebra (k := k)
        (isProductInvariant_homotopyClassesFunctor (sphere.{u} n))))).hom.toRingHom
      (((sphereConstants n s).app (0 : Fin 1)).hom e) :=
  SplitsOff.homEquiv_map (Φ := piZero k) (Ψ := invariantAlgebra (k := k)
      (isProductInvariant_homotopyClassesFunctor (sphere.{u} n))) (fun _ σ => sphereConstants n σ)
    (fun θ σ => invariantAlgebraHom_map _ _ _ θ σ) ε
    (fun _ he hφ => splitsOff_sphereClasses n ε.edge _ (hε.2 n) he hφ) he hφ

end animatedAlgebras

end SatakeTheory.RankOne.DerivedGeometry
