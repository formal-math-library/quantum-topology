import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.SquaresFamily
import Canon.Lemmas.SatakeTheory.Existence.Middle.FibreProductCube
import Canon.Lemmas.SatakeTheory.Existence.Middle.LiftedTransports
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues

/-!
# Squares of operations on spaces that are constant along pushes

Squares of transports of a space lift to a left fibration over it that is constant along the two
transports that are pushed, and the lifted square is a homotopy pullback when the given one is.  So
tensor products have base change at the changed positions of the left fibration, and its sheaves
are a coCartesian fibration over the operators.

## Main results

* `SatakeTheory.exists_square_over`: the lifted squares.
* `SatakeTheory.exists_isTensorBaseChange_of_isConstantOver`: base change of tensor products.
* `SatakeTheory.isCoCartesianFibration_of_isConstantOver`: sheaves on the left fibration.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory.DisjointAction

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k} {g : M ⟶ W}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : SSet.leftFibrations (lift ω a))
  (hM : SSet.leftFibrations (lift ω' a')) (hg : SSet.leftFibrations g)

section Squares

variable {n : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ} {f : x ⟶ y}

/-- A space that is constant over a map of operations is constant along its transports. -/
theorem IsConstantOver.isConstantAlong_path
    (hc : IsConstantOver ω a g ((SubOperation.toOperation σ).map f)) (T : PartTransport ω a f) :
    IsConstantAlong g T.path :=
  hc T.path _ (T.path_toOperation.trans (congrArg (snd _ _ ≫ ·) (partEdge_toOperation _)))
    T.path_base

variable {T' : PartTransport ω' a' f} {T : PartTransport ω a f}

/-- The map of prestacks of a transport lies over that of the one below. -/
theorem IsTransportOver.targetMap_comp (hT : IsTransportOver hω T' T) :
    targetMap hM T' ≫ operationPrestackMap hω ha hW hM _ =
      operationPrestackMap hω ha hW hM _ ≫ targetMap hW T :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext hT.target)

variable [CharZero k]

include ha hg in
/-- **Squares of transports with base change** lift to left fibrations that are constant along the
two transports that are pushed. -/
theorem exists_square_over (hT : IsTransportOver hω T' T)
    (sqT : IsPullback (operationPointsMap hω _) T'.target T.target (operationPointsMap hω _))
    (S : PartSquare T) (hS : IsConstantAlong g S.pushTransport.path)
    (hU : Prestack.IsUniversallyLeftAdjointable (targetMap hW S.pushTransport))
    {φ : operationPrestack ω a hW ((SubOperation.toOperation σ).obj x) ⟶
      Prestack.fibreProduct (targetMap hW S.pushTransport) (targetMap hW S.rightTransport)}
    (h₁ : φ ≫ Prestack.fibreProduct.fst _ _ = targetMap hW S.leftTransport)
    (h₂ : φ ≫ Prestack.fibreProduct.snd _ _ = targetMap hW T)
    (h₃ : Prestack.Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy
      (targetMap hW S.pushTransport).hom (targetMap hW S.rightTransport).hom = S.cylinder)
    (hφ : Prestack.IsPointwiseEquivalence φ) :
    ∃ S' : PartSquare T', S'.left = S.left ∧ S'.right = S.right ∧
      Prestack.IsUniversallyLeftAdjointable (targetMap hM S'.pushTransport) ∧
      ∃ φ' : operationPrestack ω' a' hM ((SubOperation.toOperation σ).obj x) ⟶
        Prestack.fibreProduct (targetMap hM S'.pushTransport) (targetMap hM S'.rightTransport),
        φ' ≫ Prestack.fibreProduct.fst _ _ = targetMap hM S'.leftTransport ∧
        φ' ≫ Prestack.fibreProduct.snd _ _ = targetMap hM T' ∧
        Prestack.Hom.points φ' ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy
          (targetMap hM S'.pushTransport).hom (targetMap hM S'.rightTransport).hom = S'.cylinder ∧
        Prestack.IsPointwiseEquivalence φ' := by
  obtain ⟨P', hP, sqP⟩ := exists_transportOver_of_isConstantAlong (hω := hω) ha S.pushTransport hS
  obtain ⟨L', hL⟩ := exists_isTransportOver (hω := hω) ha hg S.leftTransport
  obtain ⟨R', hR⟩ := exists_isTransportOver (hω := hω) ha hg S.rightTransport
  obtain ⟨V', hV, hV'⟩ := hL.exists_isComposite ha hg hP S.viaLeft_isComposite
  obtain ⟨U', hU', hU''⟩ := hT.exists_isComposite ha hg hR S.viaRight_isComposite
  obtain ⟨r', hr, hr'⟩ := (hV.cast S.comm).exists_isCylinder ha hg hU' S.isCylinder
  obtain ⟨φ', f₁, f₂, f₃⟩ := exists_map_of_path
    (A := operationPrestack ω' a' hM ((SubOperation.toOperation σ).obj x))
    (p := targetMap hM P') (r := targetMap hM R') (targetMap hM L') (targetMap hM T') r' hr'.2.2.1
    (hr'.1.trans ((castTransport_target _ _).trans hV'.1)) (hr'.2.1.trans hU''.1)
  refine ⟨⟨S.left, S.right, S.toLeft, S.push, S.toRight, L', P', R', V', hV', U', hU'', S.comm, r',
    hr'⟩, rfl, rfl, isUniversallyLeftAdjointable_of_isPullback (φ' := targetMap hM P')
      (φ := targetMap hW S.pushTransport) (u := operationPrestackMap hω ha hW hM _)
      (leftFibrations_operationPrestackMap hω ha hW hM hg _) sqP hU, φ', f₁, f₂, f₃, ?_⟩
  refine isPointwiseEquivalence_of_cube (p := targetMap hW S.pushTransport) (p' := targetMap hM P')
    (a := operationPrestackMap hω ha hW hM _) (b := operationPrestackMap hω ha hW hM _)
    (hR.targetMap_comp hω ha hW hM)
    (leftFibrations_operationPrestackMap hω ha hW hM hg _) sqP hφ
    (leftFibrations_operationPrestackMap hω ha hW hM hg _) ?_ ?_ ?_
  · rw [f₂, h₂]
    exact sqT
  · rw [h₁, reassoc_of% f₁]
    exact hL.targetMap_comp hω ha hW hM
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) f₃).trans
      (hr.trans (congrArg (_ ≫ ·) h₃.symm)))

/-- Pullback along the dg points of a transport is an equivalence when the transport is a pointwise
equivalence. -/
theorem isEquivalence_pullFunctor_dgTransport
    (hT : Prestack.IsPointwiseEquivalence (targetMap hM T')) :
    ((dgTransport T').pullFunctor (moduleFamilyProj k)).IsEquivalence := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let q := moduleFamilyProj k
  let ix := operationDGPointsIso hM ((SubOperation.toOperation σ).obj x)
  let iy := operationDGPointsIso hM ((SubOperation.toOperation σ).obj y)
  have hx := operationDGPointsIso_hom_base hM ((SubOperation.toOperation σ).obj x)
  have hy := operationDGPointsIso_hom_base hM ((SubOperation.toOperation σ).obj y)
  have h₁ := isEquivalence_sectionsFunctor_dgPointsMap (targetMap hM T') hT
  have h₂ := isEquivalence_sectionsFunctor_of_iso q iy hy
  have h₃ := isEquivalence_sectionsFunctor_of_iso q ix hx
  have : ((dgTransport T').pullFunctor q ⋙ sectionsFunctor q ix.hom hx).IsEquivalence := by
    have e : (dgTransport T').pullFunctor q ⋙ sectionsFunctor q ix.hom hx =
        sectionsFunctor q iy.hom hy ⋙ sectionsFunctor q (Prestack.dgPointsMap (targetMap hM T'))
          (Prestack.dgPointsMap_algebra _) :=
      (sectionsFunctor_comp q _ _ _ _).trans ((sectionsFunctor_congr q
        (operationDGPointsIso_hom_dgTarget hM T') _ _).trans (sectionsFunctor_comp q _ _ _ _).symm)
    rw [e]
    infer_instance
  exact Functor.isEquivalence_of_comp_right _ (sectionsFunctor q ix.hom hx)

end Squares

section Objects

variable {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))

/-- A transport from transport of corresponding objects is a pointwise equivalence. -/
theorem isPointwiseEquivalence_targetMap {n : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ}
    {f : x ⟶ y} {T : PartTransport ω a f} (hT : IsObjectTransport hlift hfac hc hW T)
    (hf : AreObjectsEquivalent hlift hfac ((SubOperation.toOperation σ).map f)) :
    Prestack.IsPointwiseEquivalence (targetMap hW T) := by
  have hiso : ∀ {A B : Prestack k} (e : A ≅ B), Prestack.IsPointwiseEquivalence e.hom := by
    intro A B e
    have : IsIso (Prestack.Hom.points e.hom) :=
      ⟨Prestack.Hom.points e.inv, congrArg (fun m => Prestack.Hom.points m) e.hom_inv_id,
        congrArg (fun m => Prestack.Hom.points m) e.inv_hom_id⟩
    exact Prestack.isPointwiseEquivalence_of_rlp fun _ _ _ _ => inferInstance
  rw [hT.1]
  exact (hiso (operationFibreIso hlift hfac hc hW _).symm).comp
    (Prestack.IsPointwiseEquivalence.comp (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ hf)
      (hiso (operationFibreIso hlift hfac hc hW _)))

include hω ha hg hc hW in
/-- **Squares at kept positions**: on a left fibration that is constant over a push along which
objects correspond there is a square whose push is a pointwise equivalence. -/
theorem exists_keptSquare {n : ℕ} {σ : ComposableArrows O n} {x y x' y' : SubOperation π σ}
    {f : x ⟶ y} (T' : PartTransport ω' a' f) (toLeft : x ⟶ x') (push : x' ⟶ y') (toRight : y ⟶ y')
    (comm : toLeft ≫ push = f ≫ toRight)
    (hf : AreObjectsEquivalent hlift hfac ((SubOperation.toOperation σ).map push))
    (hcon : IsConstantOver ω a g ((SubOperation.toOperation σ).map push)) :
    ∃ S : PartSquare T', S.left = x' ∧ S.right = y' ∧
      Prestack.IsPointwiseEquivalence (targetMap hM S.pushTransport) := by
  obtain ⟨P, hP⟩ := exists_isObjectTransport hlift hfac hc hW push
  obtain ⟨P', -, sqP⟩ := exists_transportOver_of_isConstantAlong (hω := hω) ha P
    (hcon.isConstantAlong_path P)
  obtain ⟨L'⟩ := exists_partTransport hM toLeft
  obtain ⟨R'⟩ := exists_partTransport hM toRight
  obtain ⟨V', hV⟩ := PartTransport.exists_isComposite hM L' P'
  obtain ⟨U', hU⟩ := PartTransport.exists_isComposite hM T' R'
  obtain ⟨r', hr⟩ := PartTransport.exists_cylinder hM (castTransport comm V') U'
  exact ⟨⟨x', y', toLeft, push, toRight, L', P', R', V', hV, U', hU, comm, r', hr⟩, rfl, rfl,
    isPointwiseEquivalence_baseChange (φ := targetMap hW P) (φ' := targetMap hM P')
      (a := operationPrestackMap hω ha hW hM _)
      (isPointwiseEquivalence_targetMap hW hlift hfac hc hP hf)
      (leftFibrations_operationPrestackMap hω ha hW hM hg _) sqP⟩

variable [CharZero k] [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]

include hω ha hM hg hc hW in
/-- **Base change of tensor products at a changed position**, on a left fibration over the points
that is constant over the pushes. -/
theorem exists_isTensorBaseChange_of_isConstantOver {σ : ComposableArrows O 2}
    (d : Fin (π.obj (σ.obj 2)).card) (h : HasChangedPosition hlift hfac d)
    (h₀ : IsConstantOver ω a g ((SubOperation.toOperation σ).map (initialPush d)))
    (h₁ : ∀ i, IsConstantOver ω a g ((SubOperation.toOperation σ).map (leafPush (c := d) i))) :
    ∃ (T : PartTransport (pullback.fst a' (toAnimated k) ≫ ω') (pullback.snd a' (toAnimated k))
        (initialPush (σ := σ) d))
      (S : Fin (middlePart (σ := σ) d).leaves.card → PartSquare T),
        (∀ i, (S i).left = leafStart i) ∧ (∀ i, (S i).right = leafEnd i) ∧
          (partsChange T S).IsTensorBaseChange (isCoCartesianFamily_moduleFamilyProj (k := k)) := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨T₀, hT₀⟩ := exists_isObjectTransport hlift hfac hc hW (initialPush (σ := σ) d)
  obtain ⟨T, hT, sqT⟩ := exists_transportOver_of_isConstantAlong (hω := hω) ha T₀
    (h₀.isConstantAlong_path T₀)
  have hsq : ∀ i : Fin (middlePart (σ := σ) d).leaves.card,
      toLeafStart i ≫ leafPush i = initialPush d ≫ toLeafEnd i := fun i =>
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  have kept := fun i e => exists_keptSquare hω ha hW hM hg hlift hfac hc T (toLeafStart i)
    (leafPush i) (toLeafEnd i) (hsq i) e (h₁ i)
  obtain ⟨e₀, e₁⟩ | ⟨i₀, e₁, hP, hU⟩ := h
  · choose S hl hr hS using fun i => kept i (e₁ i)
    exact ⟨dgTransport T, fun i => dgPartSquare (S i), hl, hr,
      ChangeFamily.isTensorBaseChange_of_isEquivalence
        (isEquivalence_pullFunctor_dgTransport hM (isPointwiseEquivalence_baseChange
          (φ := targetMap hW T₀) (φ' := targetMap hM T) (a := operationPrestackMap hω ha hW hM _)
          (isPointwiseEquivalence_targetMap hW hlift hfac hc hT₀ e₀)
          (leftFibrations_operationPrestackMap hω ha hW hM hg _) sqT))
        fun i => isEquivalence_pullFunctor_dgTransport hM (hS i)⟩
  · have key : ∀ i, ∃ S : PartSquare T, S.left = leafStart i ∧ S.right = leafEnd i ∧
        (i ≠ i₀ → Prestack.IsPointwiseEquivalence (targetMap hM S.pushTransport)) ∧
        (i = i₀ → Prestack.IsUniversallyLeftAdjointable (targetMap hM S.pushTransport) ∧
          ∃ φ : operationPrestack ω' a' hM ((SubOperation.toOperation σ).obj (initialPart d)) ⟶
            Prestack.fibreProduct (targetMap hM S.pushTransport) (targetMap hM S.rightTransport),
            φ ≫ Prestack.fibreProduct.fst _ _ = targetMap hM S.leftTransport ∧
            φ ≫ Prestack.fibreProduct.snd _ _ = targetMap hM T ∧
            Prestack.Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy
              (targetMap hM S.pushTransport).hom (targetMap hM S.rightTransport).hom =
                S.cylinder ∧ Prestack.IsPointwiseEquivalence φ) := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have key : ∀ {x₁ y₁ x₂ y₂ : SubOperation π σ} (a₁ : x₁ ⟶ y₁) (a₂ : x₂ ⟶ y₂), x₂ = x₁ →
            y₂ = y₁ → ∀ M : (∀ {ρ τ : Operation π}, (ρ ⟶ τ) → Prop),
              M ((SubOperation.toOperation σ).map a₁) →
                M ((SubOperation.toOperation σ).map a₂) := by
          intro x₁ y₁ x₂ y₂ a₁ a₂ hx hy M h
          subst hx hy
          rwa [Subsingleton.elim (α := SubOperation.Hom _ _) a₂ a₁]
        obtain ⟨S, hl, hr, -, hS, -, φ, hφ₁, hφ₂, hφ₃, hφ⟩ := exists_transportSquare hlift hfac hc
          hW (toLeafStart i) (leafPush i) (toLeafEnd i) (hsq i) hP hT₀
        obtain ⟨S', hl', hr', hS'⟩ := exists_square_over hω ha hW hM hg hT sqT S
          (IsConstantOver.isConstantAlong_path
            (key (leafPush i) S.push hl hr (fun f => IsConstantOver ω a g f) (h₁ i)) _)
          (hS.isUniversallyLeftAdjointable _ _ _ _ (key (leafPush i) S.push hl hr
            (fun f => Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
              (operationTransport p hlift hfac f))) hU)) hφ₁ hφ₂ hφ₃ hφ
        exact ⟨S', hl'.trans hl, hr'.trans hr, fun h => absurd rfl h, fun _ => hS'⟩
      · obtain ⟨S, hl, hr, hS⟩ := kept i (e₁ i hi)
        exact ⟨S, hl, hr, fun _ => hS, fun h => absurd h hi⟩
    choose S hl hr hS hS₀ using key
    refine ⟨dgTransport T, fun i => dgPartSquare (S i), hl, hr,
      ChangeFamily.isTensorBaseChange_of_one i₀
        (fun i hi => isEquivalence_pullFunctor_dgTransport hM (hS i hi)) ?_⟩
    obtain ⟨hU', φ, hφ₁, hφ₂, hφ₃, hφ⟩ := hS₀ i₀ rfl
    exact keepsTensor_dgPartSquare hM T S i₀ φ hφ₁ hφ₂ hφ₃ hφ hU'

omit [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] in
include hω ha hM hg hc hW in
/-- **Sheaves on a left fibration that is constant over the pushes form a coCartesian fibration**
over the operators, from universal left adjointability of the pushes below and changed positions
under a generating class of operators. -/
theorem isCoCartesianFibration_of_isConstantOver
    (hcon : ∀ {x y z : O} {h : x ⟶ z} {h' : y ⟶ z} {r r' : Fin (π.obj z).card}
      (f : (⟨x, z, h, r⟩ : Operation π) ⟶ ⟨y, z, h', r'⟩), f.post = 𝟙 z → IsConstantOver ω a g f)
    (hpush : ∀ (σ : ComposableArrows O 1) (i : Fin (π.obj (σ.obj 1)).card),
      HasAdjointablePush hW ((SubOperation.toOperation σ).map (pushHom i)))
    (G : MorphismProperty O) (gen : ∀ ⦃a b : O⦄ (f : a ⟶ b), G.multiplicativeClosure f)
    (hsq : ∀ σ : ComposableArrows O 2, G (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) →
      ∀ d : Fin (π.obj (σ.obj 2)).card, HasChangedPosition hlift hfac d) :
    IsCoCartesianFibration (correspondenceFamily.proj (pullback.fst a' (toAnimated k) ≫ ω')
      (pullback.snd a' (toAnimated k)) (moduleFamilyProj k)) := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hM' := leftFibrations_dgLift hM
  refine CompositeLifts.isCoCartesianFibration_of_generators
    (innerFibration_proj_of_leftFibration _ _ hM' hp hpart)
    (L := fun e => IsUniversalEdge _ _ (moduleFamilyProj k) e)
    (fun e he => fillsHornsOverEdge_of_isInitialEdge hp
      (extendsFromSpines_of_leftFibration hM' hp hpart)
      (isInitialEdge_of_isBoxInitial hM' hp hpart e fun d =>
        isBoxInitial_of_isUniversalValue hM' e.2.2 d (he d)))
    (fun x f hf => ?_) G gen fun t a b f hf ht h₂ h₀ => ?_
  · obtain ⟨s, hs, h₁, hu⟩ := exists_edge_isUniversalValue hp hM' hpart
      (hasUniversalPushes_of_isConstantOver hω ha hW hM hg (hpush f)
        fun c => hcon _ (f.map_id 1)) x hf.symm
    exact ⟨⟨f, s, hs⟩, h₁, rfl, fun d => hu d (𝟙 _) fun i => ⟨i, rfl⟩⟩
  · have key : ∀ F : ComposableArrows O 1, F = ComposableArrows.mk₁ f →
        G (F.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
      rintro _ rfl
      exact hf
    refine isUniversalEdge_composite hM' t h₀ fun d => ?_
    obtain ⟨T, S, hl, hr, hS⟩ := exists_isTensorBaseChange_of_isConstantOver hω ha hW hM hg hlift
      hfac hc d (hsq t.1 (key _ ht) d) (hcon _ (t.1.map_id 2)) fun i => hcon _ (t.1.map_id 1)
    exact isUniversalValue_initialPush_of_edge _ hM' t h₂ d S hl hr hS

end Objects

end SatakeTheory

end
