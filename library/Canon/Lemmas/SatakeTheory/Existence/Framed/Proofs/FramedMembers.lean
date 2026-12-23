import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.DatumFunctors
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementCrystals
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementPushes
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.AttachedMembers

/-!
# Joining a value after a sheaf on framed chains

Transport of chains with an element along a map of operations is a base change of transport of
chains, when the elements of a chain are those of its image.  So the framed chains over the maps
from a tuple to its members are those over the members, and joining a value of a functor of one
label after a sheaf on framed chains is exact in the sheaf.

## Main results

* `SatakeTheory.isEquivalence_fiber_fiberProductSnd`: base change of equivalences over an algebra.
* `SatakeTheory.isPointwiseEquivalence_framedTransport`: transport of framed chains.
* `SatakeTheory.exists_framedOutputMaps`, `SatakeTheory.isPointwiseEquivalence_toMember`,
  `SatakeTheory.isUniversallyLeftAdjointable_toFramedOutput`: the maps from the points over outputs.
* `SatakeTheory.exists_functor_framedAttach`: joining a value.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberInclusion_comp_eq fiberProduct
  fiberProductSnd FiberProductPoint)
open LanglandsStatement.FactorisationOperad (single)

noncomputable section

namespace SatakeTheory

/-- **Base change of morphisms that are equivalences over an algebra.** -/
theorem isEquivalence_fiber_fiberProductSnd {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (R : CommAlgCat.{u} k)
    [h : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence] :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (fiberProductSnd F G) R)).IsEquivalence := by
  let E := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)
  have he : ∀ {S} (P : (fiberProduct F G).p.Fiber S), Z.p.IsHomLift (𝟙 S) P.1.iso.hom := by
    rintro _ ⟨P, rfl⟩
    exact P.isHomLift
  let x (P : (fiberProduct F G).p.Fiber R) : X.p.Fiber R := ⟨P.1.fst, P.2⟩
  let f {P Q : (fiberProduct F G).p.Fiber R} (m : P ⟶ Q) : x P ⟶ x Q := ⟨m.1.fst,
    have := m.2
    IsHomLift.of_fac' X.p _ _ P.2 Q.2 (IsHomLift.fac' (fiberProduct F G).p (𝟙 R) m.1)⟩
  refine { faithful := ⟨fun {P Q m n} h => ?_⟩, full := ⟨fun {P Q} m => ?_⟩,
           essSurj := ⟨fun y => ?_⟩ }
  · have h' : m.1.snd = n.1.snd := congrArg Subtype.val h
    refine Subtype.ext (FiberProductPoint.Hom.ext (congrArg Subtype.val (E.map_injective
      (show E.map (f m) = E.map (f n) from Subtype.ext ?_))) h')
    exact (cancel_mono Q.1.iso.hom).1 (m.1.w.trans ((congrArg (fun g => _ ≫ G.map g) h').trans
      n.1.w.symm))
  · let g : P.1.snd ⟶ Q.1.snd := m.1
    have hg : Z.p.IsHomLift (𝟙 R) (G.map g) := (G.isHomLift_iff _ _).2 m.2
    have h₁ := he P
    have h₂ := he Q
    have h₃ := IsHomLift.lift_id_inv Z.p R Q.1.iso
    have h₄ := IsHomLift.comp_lift_id_right' Z.p (𝟙 R) (G.map g) R Q.1.iso.inv
    obtain ⟨φ, hφ⟩ := E.map_surjective (show E.obj (x P) ⟶ E.obj (x Q) from
      ⟨P.1.iso.hom ≫ G.map g ≫ Q.1.iso.inv,
        IsHomLift.comp_lift_id_left' Z.p R P.1.iso.hom (𝟙 R) (G.map g ≫ Q.1.iso.inv)⟩)
    have hφ' : F.map φ.1 = P.1.iso.hom ≫ G.map g ≫ Q.1.iso.inv := congrArg Subtype.val hφ
    have := φ.2
    exact ⟨⟨⟨φ.1, g, (congrArg (· ≫ Q.1.iso.hom) hφ').trans (by simp)⟩, IsHomLift.of_fac'
      (fiberProduct F G).p _ _ P.2 Q.2 (IsHomLift.fac' X.p (𝟙 R) φ.1)⟩, Subtype.ext rfl⟩
  · obtain ⟨⟨x, hx⟩, ⟨i⟩⟩ := h.essSurj.mem_essImage ⟨G.obj y.1, (G.w_obj y.1).trans y.2⟩
    exact ⟨⟨⟨x, y.1, Functor.Fiber.fiberInclusion.mapIso i, (show X.p.obj x = R from hx).symm ▸
      i.hom.2⟩, hx⟩, ⟨eqToIso (Subtype.ext rfl)⟩⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {F : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1)} {ρ σ : FactorisationOperation.{u + 1}}
  {o : ρ ⟶ σ}

/-- **Transport of chains with an element is an equivalence** with transport of chains, when the
elements of a chain are those of its image. -/
theorem isEquivalence_fiber_elementTransport
    (hF : ∀ b : (localFibre hL ρ).obj, Function.Bijective (F.map (transportHom
      (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) o b)))
    (R : CommAlgCat.{u} k) [(Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (localTransport hL o) R)).IsEquivalence] :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (elementTransport hL F o) R)).IsEquivalence := by
  have := full_imageElements hL hF
  have h₁ := BunPicard.isEquivalence_fibre_of_fullyFaithful _ (reachesPoints_imageElements hL hF) R
  have h₂ := isEquivalence_fiber_fiberProductSnd (localTransport hL o)
    ((elementForget hL F σ).comp (BasedFunctor.id _)) R
  exact Functor.isEquivalence_trans
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (imageElements hL F o) R))
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (fiberProductSnd (localTransport hL o)
      ((elementForget hL F σ).comp (BasedFunctor.id _))) R))

/-- Transport of points with an optional frame along a map of operations. -/
@[reducible] def framedPointTransport (o : ρ ⟶ σ) :
    operationPrestack (elementOperation (startFrames k H X)) (elementAlgebras (startFrames k H X))
      (leftFibrations_elementPoints hL _) ρ ⟶
    operationPrestack (elementOperation (startFrames k H X)) (elementAlgebras (startFrames k H X))
      (leftFibrations_elementPoints hL _) σ :=
  OperationFibre.pointTransport
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL (startFrames k H X)))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL (startFrames k H X)))
    (isPullback_elementChains _) (leftFibrations_elementPoints hL _) o

/-- The maps from the framed points over an output. -/
theorem exists_framedOutputMaps {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z)
    (r : Fin Z.index.card) : ∃ M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1})
      (leftFibrations_elementPoints hL (startFrames k H X)) f r,
      M.toOutput = framedPointTransport hL (toOutputIdentity r f) ∧
        ∀ i, M.toInput i =
          framedPointTransport hL (toInputIdentity ((M.mem_range _).2 ⟨i, rfl⟩)) :=
  OperationFibre.exists_outputMaps _ (existsUnique_factor_of_leftFibrations
    (leftFibrations_elementBase hL (startFrames k H X))) _ _ f r

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  {V : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve V.hom]
  (hV : leftFibrations (nerveMap (RootedChainPoint.toBase k H V)))
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Transport of framed chains to a part with the same labels, nodes and runs** is an
equivalence. -/
theorem isPointwiseEquivalence_framedTransport (ho : IsBijectivePart o) (ho' : KeepsFrames o) :
    Prestack.IsPointwiseEquivalence (deRhamMap (elementTransport hV (startFrames k H V) o)) := by
  refine ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ fun R _ => ?_
  have := Hecke.isEquivalence_fiber_rootedTransport_of_isBijectivePart
    (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
    (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
    (exists_isHomLift_of_leftFibrations hV) (existsUnique_factor_of_leftFibrations hV) ho R
  exact isEquivalence_fiber_elementTransport hV
    (fun b => bijective_startFrames_map ho' (isMapOver_transportHom _ _ b)) R

include hH

/-- The framed points over the map from a tuple to a member are those over the member. -/
theorem isPointwiseEquivalence_toMember (Y : FactorisationOperad.{u + 1}) (b : Fin Y.index.card)
    (r : Fin 1) : Prestack.IsPointwiseEquivalence
        (framedPointTransport hV (toOutputIdentity r (SatakeTheory.positionMap Y b))) ∧
      ∀ {a} (h : InfinityCat.positionMap FactorisationOperad.toFinPtd
        (SatakeTheory.positionMap Y b) a = some r),
          Prestack.IsPointwiseEquivalence (framedPointTransport hV (toInputIdentity h)) := by
  have key {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ} (ho : IsBijectivePart o)
      (ho' : KeepsFrames o) : Prestack.IsPointwiseEquivalence (framedPointTransport hV o) :=
    (Prestack.isPointwiseEquivalence_of_isIso _).comp
      ((isPointwiseEquivalence_framedTransport hV hH ho ho').comp
        (Prestack.isPointwiseEquivalence_of_isIso _))
  obtain rfl : r = 0 := Subsingleton.elim _ _
  refine ⟨key (isBijectivePart_pushHom (σ := ComposableArrows.mk₁ (SatakeTheory.positionMap Y b))
    fun p q hp hq => ((positionMap_eq_some_iff Y b p).1 hp).trans
      ((positionMap_eq_some_iff Y b q).1 hq).symm) (keepsFrames_of_post_eq_id _ rfl),
        fun {a} h => ?_⟩
  obtain rfl := (positionMap_eq_some_iff Y b a).1 h
  have hc := keepsColours_of_isPartArrow (keepsColours_positionMap Y a)
    (a := Arrow.mk (toInputIdentity h)) ⟨_, _, _, rfl⟩
  exact key (isBijectivePart_toInputIdentity Y a h) (keepsFrames_of_keepsColours hc.1 hc.2)

/-- Pullback from the framed points over an output has a left adjoint after all base changes. -/
theorem isUniversallyLeftAdjointable_toFramedOutput {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z)
    (r : Fin Z.index.card) :
    Prestack.IsUniversallyLeftAdjointable (framedPointTransport hV (toOutputIdentity r f)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact (isUniversallyLeftAdjointable_framedTransport hV hH f r).of_square
    (Prestack.isPointwiseEquivalence_of_isIso (elementIso hV _ _).inv)
    (Prestack.isPointwiseEquivalence_of_isIso (elementIso hV _ _).inv)
    (OperationFibre.pointTransport_operationFibreIso _ (existsUnique_factor_of_leftFibrations
      (leftFibrations_elementBase hV (startFrames k H V))) _ _ _).symm

include hV in
/-- **Joining a value after a sheaf on framed chains is exact** in the sheaf. -/
theorem exists_functor_framedAttach {C : Type*} [Category* C] [MonoidalCategory C]
    [InnerFibration (datumSheaves.proj (framedSpace k H V).hom)]
    {S : OneLabelFunctor C (indexFunctor (datumSheaves.proj (framedSpace k H V).hom))}
    {hP : HasTuples _} {c : FactorisationColour.{u + 1}} (hc : c.isHecke = true) (j : c.Label)
    (W : C) :
    ∃ G : StableHomotopy (isStableCategory_fibreQCat (elementOperation (startFrames k H V))
        (elementAlgebras (startFrames k H V)) (single c)) ⥤ StableHomotopy
          (isStableCategory_fibreQCat (elementOperation (startFrames k H V))
            (elementAlgebras (startFrames k H V)) (single c)), IsExactFunctor G ∧
      ∀ {N J : StableHomotopy (isStableCategory_fibreQCat (elementOperation (startFrames k H V))
          (elementAlgebras (startFrames k H V)) (single c))}
        (i : S.add hP ((fibreHo (datumSheaves.proj (framedSpace k H V).hom) (single c)).obj N) W ⟶
          (fibreHo (datumSheaves.proj (framedSpace k H V).hom) (single c)).obj J),
        (indexFunctor (datumSheaves.proj (framedSpace k H V).hom)).IsStronglyCocartesian
          (attachStep hc j (Equiv.swap 0 1)) i → Nonempty (J ≅ G.obj N) := by
  have hf (b : Fin (addStep (single c)).index.card) :=
    exists_framedOutputMaps hV (SatakeTheory.positionMap (addStep (single c)) b)
  choose M hM hM' using hf
  choose L hL using exists_framedOutputMaps hV (attachStep hc j (Equiv.swap 0 1))
  refine exists_functor_attachStep ((isChainDatum_framedSpace k H V).isCoCartesianFibration hH) hc j
    M (fun b r => ?_) (fun b r i => ?_) L (fun r => ?_) W
  · exact (hM b r).symm ▸ (isPointwiseEquivalence_toMember hV hH _ b r).1
  · exact (hM' b r i).symm ▸ (isPointwiseEquivalence_toMember hV hH _ b r).2 _
  · exact (hL r).1.symm ▸ isUniversallyLeftAdjointable_toFramedOutput hV hH _ r

end SatakeTheory

end
