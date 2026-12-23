import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeValueReductive
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantClasses
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues
import Canon.Lemmas.SatakeTheory.Existence.MiddleSpace
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Space

/-!
# Universal pushes on the middle spaces of kernels

A point of the middle space is a chain of modifications with a point of `W` for each class of linked
labels of its tuple.  A map of operations that keeps the output keeps these classes, so the middle
space is constant over it.  For a connected reductive group on a smooth projective curve the sheaves
on the middle spaces therefore have universal pushes, and pullback from the local Hecke spaces keeps
edges with universal values.

## Main results

* `SatakeTheory.isConstantOver_middleSpace`
* `SatakeTheory.hasUniversalPushes_middleSheaves`
* `SatakeTheory.isUniversalEdge_fromChains`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- A map to a part with the same output keeps the output. -/
theorem keepsOutput_of_post_eq_id {s s' t : FactorisationOperad.{u}} {h : s ⟶ t} {h' : s' ⟶ t}
    {r r' : Fin (FactorisationOperad.toFinPtd.obj t).card}
    (f : (⟨s, t, h, r⟩ : FactorisationOperation.{u}) ⟶ ⟨s', t, h', r'⟩) (hf : f.post = 𝟙 t) :
    KeepsOutput f := by
  obtain ⟨g, p, e, m⟩ := f
  obtain rfl : p = 𝟙 t := hf
  obtain rfl : r' = r := Option.some_injective _ ((congrFun (positionMap_id _ _) r').symm.trans m)
  refine ⟨?_, fun h => h⟩
  have key : FactorisationOperation.labelMap
      (⟨g, 𝟙 t, e, m⟩ : (⟨s, t, h, r'⟩ : FactorisationOperation.{u}) ⟶ ⟨s', t, h', r'⟩) = id :=
    funext fun i => Fin.ext rfl
  rw [key]
  exact Function.bijective_id

/-- The pushes to the outputs of a map of operators keep the outputs. -/
theorem keepsOutput_pushHom (σ : ComposableArrows FactorisationOperad.{u} 1)
    (c : Fin (FactorisationOperad.toFinPtd.obj (σ.obj 1)).card) :
    KeepsOutput ((SubOperation.toOperation σ).map (pushHom c)) :=
  keepsOutput_of_post_eq_id _ (σ.map_id 1)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (W : Prestack k)

/-- **The middle space is constant** over maps of operations that keep the output. -/
theorem isConstantOver_middleSpace {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (hf : KeepsOutput f) :
    IsConstantOver (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)
      (middleSpace.toChains k H (spectralSpace X W)) f := fun K L b hω hb => by
  have e := automorphicPoints.toTuples_hom k H X
  refine IsConstantAlong.of_isPullback (IsPullback.of_hasPullback _ _)
    (isConstantAlong_spectralSpace hf (b := b) ?_ ?_ W)
  · rw [Category.assoc, ← Category.assoc (automorphicPoints.toTuples k H X), e]
    exact hω
  · rw [Category.assoc, ← Category.assoc (automorphicPoints.toTuples k H X), e]
    exact hb

variable (k H X) in
/-- The middle space is a left fibration over the local Hecke spaces. -/
theorem leftFibrations_toChains :
    leftFibrations (middleSpace.toChains k H (spectralSpace X W)) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
    (leftFibrations_spectralSpace X W)

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

include hL in
/-- The points of the middle space form a left fibration. -/
theorem leftFibrations_middleSpace :
    leftFibrations (lift (middleSpace.toOperation k H (spectralSpace X W))
      (middleSpace.toAlgebras k H (spectralSpace X W))) := by
  rw [← comp_lift]
  exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_toChains k H X W)
    (leftFibrations_localPoints hL)

variable [CharZero k]

/-- The pushes of the local Hecke spaces. -/
theorem hasAdjointablePush_localPoints
    (hOut : ∀ ρ : FactorisationOperation.{u + 1}, Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (operationTransport (RootedChainPoint.toBase k H X)
        (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
        (Hecke.toOutputPart ρ)))) (σ : ComposableArrows FactorisationOperad.{u + 1} 1)
    (c : Fin (FactorisationOperad.toFinPtd.obj (σ.obj 1)).card) :
    HasAdjointablePush (leftFibrations_localPoints hL)
      ((SubOperation.toOperation σ).map (pushHom c)) := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hiso : ∀ {A B : Prestack k} (e : A ≅ B), Prestack.IsPointwiseEquivalence e.hom := by
    intro A B e
    have : IsIso (Prestack.Hom.points e.hom) :=
      ⟨Prestack.Hom.points e.inv, congrArg (fun m => Prestack.Hom.points m) e.hom_inv_id,
        congrArg (fun m => Prestack.Hom.points m) e.inv_hom_id⟩
    exact Prestack.isPointwiseEquivalence_of_rlp fun _ _ _ _ => inferInstance
  have key : ∀ (ρ : FactorisationOperation.{u + 1}) (g : ρ.tgt ⟶ ρ.tgt) (_ : g = 𝟙 ρ.tgt)
      (o : ρ ⟶ ⟨ρ.tgt, ρ.tgt, g, ρ.root⟩), o.pre = ρ.hom → o.post = 𝟙 ρ.tgt →
      HasAdjointablePush (leftFibrations_localPoints hL) o := by
    intro ρ g hg o e₁ e₂
    subst hg
    obtain rfl : o = Hecke.toOutputPart ρ := Operation.Hom.ext e₁ e₂
    obtain ⟨L, hω, ha, h₀, h₁⟩ := exists_operationPrestackMap_transport
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
      (isPullback_localChains k H X) (leftFibrations_localPoints hL) (Hecke.toOutputPart ρ)
    exact ⟨_, L, hω, ha, h₀, h₁, (hOut ρ).of_square
      (hiso (operationFibreIso _ _ (isPullback_localChains k H X) _ ρ).symm)
      (hiso (operationFibreIso _ _ (isPullback_localChains k H X) _ (Hecke.outputPart ρ)).symm)
      (by simp)⟩
  exact key ((SubOperation.toOperation σ).obj (startPart c)) _ (σ.map_id 1) _ rfl (σ.map_id 1)

section Reductive

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k)

include hH in
/-- The pushes of the local Hecke spaces of a reductive group. -/
theorem hasAdjointablePush_of_reductive (σ : ComposableArrows FactorisationOperad.{u + 1} 1)
    (c : Fin (FactorisationOperad.toFinPtd.obj (σ.obj 1)).card) :
    HasAdjointablePush (leftFibrations_localPoints (leftFibrations_chains (X := X) hH).1)
      ((SubOperation.toOperation σ).map (pushHom c)) :=
  hasAdjointablePush_localPoints (leftFibrations_chains hH).1
    (fun ρ => Hecke.isUniversallyLeftAdjointable_toOutputPart hH
      (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
      (fun P _ _ _ h => RunMul.exists_bijective_runCompositeMap hH P h)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
      (exists_isHomLift_of_leftFibrations (leftFibrations_chains hH).1)
      (existsUnique_factor_of_leftFibrations (leftFibrations_chains hH).1) ρ) σ c

include hH in
/-- **Universal pushes of sheaves on the middle spaces** of a reductive group. -/
theorem hasUniversalPushes_middleSheaves (σ : ComposableArrows FactorisationOperad.{u + 1} 1) :
    HasUniversalPushes
      (pullback.fst (middleSpace.toAlgebras k H (spectralSpace X W)) (toAnimated k) ≫
        middleSpace.toOperation k H (spectralSpace X W))
      (pullback.snd (middleSpace.toAlgebras k H (spectralSpace X W)) (toAnimated k))
      (moduleFamilyProj k) σ :=
  hasUniversalPushes_of_isConstantOver rfl rfl _
    (leftFibrations_middleSpace W (leftFibrations_chains hH).1) (leftFibrations_toChains k H X W)
    (hasAdjointablePush_of_reductive hH σ)
    fun c => isConstantOver_middleSpace W (keepsOutput_pushHom σ c)

include hH in
/-- **Pullback to the middle spaces keeps edges with universal values.** -/
theorem isUniversalEdge_fromChains {e : (localHeckeSheaves k H X) _⦋1⦌}
    (he : IsUniversalLocalEdge k H X e) : IsUniversalEdge _ _ _
      ((middleSheaves.fromChains k H (spectralSpace X W)).app _ e) :=
  isUniversalEdge_pullback rfl rfl _
    (leftFibrations_middleSpace W (leftFibrations_chains hH).1) (leftFibrations_toChains k H X W)
    (isPullback_dgPointsOverMap _ _).flip _ (pullback.lift_snd _ _ _)
    (hasAdjointablePush_of_reductive hH e.1)
    (fun c => isConstantOver_middleSpace W (keepsOutput_pushHom e.1 c)) he

end Reductive

end SatakeTheory

end
