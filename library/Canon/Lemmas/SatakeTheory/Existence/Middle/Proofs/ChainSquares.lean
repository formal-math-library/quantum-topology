import Canon.Lemmas.LanglandsTheory.Family.LocalFromGlobal
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptColours
import Canon.Lemmas.LanglandsTheory.RunMul.RunSwap
import Canon.Lemmas.LanglandsTheory.SegalLocal.Proofs.ColourPullback
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.SquaresFamily
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddlePushes

/-!
# Chains with roots under operators with one changed colour

Operators on tuples of colours are composites of operators all of whose outputs but one are kept.
For a connected reductive group on a smooth projective curve, chains with roots correspond along the
transports at the kept outputs, and the square of operations at the other output is a pullback of
chains.

## Main definitions and results

* `SatakeTheory.colourSteps`: the operators with at most one output that is not kept.
* `SatakeTheory.multiplicativeClosure_colourSteps`: they generate.
* `SatakeTheory.hasChangedPosition_of_colourSteps`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.DisjointAction
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- The operators on tuples of colours with at most one output that is not kept. -/
def colourSteps : MorphismProperty FactorisationOperad.{u} := fun _ t f =>
  ∀ b b' : Fin t.index.card, ¬ HeckeSteps.IsKeptColour (withModule.map f) b →
    ¬ HeckeSteps.IsKeptColour (withModule.map f) b' → b = b'

/-- **Operators with at most one output that is not kept generate.** -/
theorem multiplicativeClosure_colourSteps {s t : FactorisationOperad.{u}} (f : s ⟶ t) :
    colourSteps.multiplicativeClosure f := by
  have h : HeckeSteps.steps.{u}.multiplicativeClosure ≤
      colourSteps.multiplicativeClosure.inverseImage algebraPart :=
    (MorphismProperty.multiplicativeClosure_le_iff _ _).2 fun X Y g hg =>
      .of _ fun b b' hb hb' => Fin.castAdd_injective _ _ (hg.eq_of_not_isKeptPosition
        (fun h => hb ((HeckeSteps.isKeptPosition_castAdd g b).1 h))
        fun h => hb' ((HeckeSteps.isKeptPosition_castAdd g b').1 h))
  exact h _ (HeckeSteps.multiplicativeClosure_steps (withModule.map f))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Chains with roots correspond below kept colours**, along a part with nothing after it. -/
theorem areObjectsEquivalent_below {a b z : FactorisationOperad.{u + 1}} {w : a ⟶ z} {g : b ⟶ z}
    {r : Fin z.index.card}
    (f : (⟨a, z, w, r⟩ : FactorisationOperation.{u + 1}) ⟶ ⟨b, z, g, r⟩) (hf : f.post = 𝟙 z)
    (h : ∀ d, g.index d = some r → HeckeSteps.IsKeptColour (withModule.map f.pre) d) :
    AreObjectsEquivalent
      (exists_isHomLift_of_leftFibrations (leftFibrations_chains (X := X) hH).1)
      (existsUnique_factor_of_leftFibrations (leftFibrations_chains (X := X) hH).1) f := by
  refine fun R _ => isEquivalence_fiber_rootedTransport_of_isBijectivePart
    (invertible_runDet_chainPoint (X := X) hH) (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') _ _
    (isBijectivePart_of_uniqueInputs f hf fun x hx p q hp hq => ?_) R
  obtain ⟨p₀, hp₀, -⟩ := h x hx
  exact ((hp₀ p).1 hp).trans ((hp₀ q).1 hq).symm

include hH in
/-- **The square of operations at a changed colour is a pullback of chains with roots.** -/
theorem isObjectPullback_chains {a b z : FactorisationOperad.{u + 1}} {h : a ⟶ b} {g : b ⟶ z}
    {d : Fin b.index.card} {r : Fin z.index.card} (hd : g.index d = some r)
    (hothers : ∀ d', g.index d' = some r → d' ≠ d →
      HeckeSteps.IsKeptColour (withModule.map h) d')
    {e : (⟨a, z, h ≫ g, r⟩ : FactorisationOperation.{u + 1}) ⟶ ⟨b, z, g, r⟩}
    {f : (⟨a, z, h ≫ g, r⟩ : FactorisationOperation.{u + 1}) ⟶ ⟨a, b, h, d⟩}
    {e' : (⟨a, b, h, d⟩ : FactorisationOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩}
    {f' : (⟨b, z, g, r⟩ : FactorisationOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩}
    (he₁ : e.pre = h) (he₂ : e.post = 𝟙 z) (hf₁ : f.pre = 𝟙 a) (hf₂ : f.post = g)
    (he₁' : e'.pre = h) (he₂' : e'.post = 𝟙 b) (hf₁' : f'.pre = 𝟙 b) (hf₂' : f'.post = g) :
    IsObjectPullback (RootedChainPoint.toBase k H X) e f e' f' := by
  have key : ∀ {a b : FactorisationOperad.{u + 1}} (g : a ⟶ b) {d : Fin a.index.card}
      {r : Fin b.index.card}, g.index d = some r →
      positionMap HeckeActionOperad.toFinPtd (withModule.map g) (Fin.castAdd _ d) =
        some (Fin.castAdd _ r) :=
    fun g d r h => (algebraEmbedding.map_eq_some (withModule.map g) _ r).2 ⟨d, rfl, h⟩
  obtain rfl : e = ⟨h, 𝟙 z, by simp, rfl⟩ := Operation.Hom.ext he₁ he₂
  obtain rfl : f = ⟨𝟙 a, g, by simp, hd⟩ := Operation.Hom.ext hf₁ hf₂
  obtain rfl : e' = ⟨h, 𝟙 b, by simp, rfl⟩ := Operation.Hom.ext he₁' he₂'
  obtain rfl : f' = ⟨𝟙 b, g, by simp, hd⟩ := Operation.Hom.ext hf₁' hf₂'
  exact isObjectPullback_colour_of_swap (a := withModule.obj a) (b := withModule.obj b)
    (z := withModule.obj z) (h := withModule.map h) (g := withModule.map g) (d := d) (c := r)
    (e := ⟨withModule.map h, 𝟙 _, by simp, key (𝟙 z) rfl⟩)
    (f := ⟨𝟙 _, withModule.map g, by simp, key g hd⟩)
    (e' := ⟨withModule.map h, 𝟙 _, by simp, key (𝟙 b) rfl⟩)
    (f' := ⟨𝟙 _, withModule.map g, by simp, key g hd⟩) hH hd hothers rfl rfl rfl rfl rfl rfl rfl rfl
    fun P {_ _ _} h h' {_ _ _} => RunMul.isRunComposite_swap P hH h h'

include hH in
/-- **Chains with roots under an operator with at most one output that is not kept**: they
correspond along the transports at all positions but one, whose square of operations is a pullback
of chains. -/
theorem hasChangedPosition_of_colourSteps {σ : ComposableArrows FactorisationOperad.{u + 1} 2}
    (hσ : colourSteps (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))))
    (c : Fin (FactorisationOperad.toFinPtd.obj (σ.obj 2)).card) :
    HasChangedPosition
      (exists_isHomLift_of_leftFibrations (leftFibrations_chains (X := X) hH).1)
      (existsUnique_factor_of_leftFibrations (leftFibrations_chains (X := X) hH).1) c := by
  let K (i : Fin (middlePart (σ := σ) c).leaves.card) : Prop := HeckeSteps.IsKeptColour
    (withModule.map (σ.map (homOfLE (Fin.zero_le (1 : Fin 3))))) (leafPosition (c := c) i)
  have hid : ∀ (i : Fin 3) (d r : Fin (σ.obj i).index.card),
      (σ.map (𝟙 i)).index d = some r → d = r := fun i d r h =>
    Option.some_injective _ ((congrArg (fun m => m.index d) (σ.map_id i)).symm.trans h)
  have hleaf : ∀ i, K i → AreObjectsEquivalent
      (exists_isHomLift_of_leftFibrations (leftFibrations_chains (X := X) hH).1)
      (existsUnique_factor_of_leftFibrations (leftFibrations_chains (X := X) hH).1)
      ((SubOperation.toOperation σ).map (leafPush (c := c) i)) := fun i hi =>
    areObjectsEquivalent_below (a := σ.obj 0) (b := σ.obj 1) (z := σ.obj 1) hH _ (σ.map_id 1)
      fun d hd => (hid 1 d _ hd).symm ▸ hi
  have square : ∀ {a b z : FactorisationOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z) (w : a ⟶ z)
      (g' : b ⟶ b) (_ : h ≫ g = w) (_ : g' = 𝟙 b) (d : Fin b.index.card) (r : Fin z.index.card),
      g.index d = some r →
      (∀ d', g.index d' = some r → d' ≠ d → HeckeSteps.IsKeptColour (withModule.map h) d') →
      ∀ (e : (⟨a, z, w, r⟩ : FactorisationOperation.{u + 1}) ⟶ ⟨b, z, g, r⟩)
        (f : (⟨a, z, w, r⟩ : FactorisationOperation.{u + 1}) ⟶ ⟨a, b, h, d⟩)
        (e' : (⟨a, b, h, d⟩ : FactorisationOperation.{u + 1}) ⟶ ⟨b, b, g', d⟩)
        (f' : (⟨b, z, g, r⟩ : FactorisationOperation.{u + 1}) ⟶ ⟨b, b, g', d⟩),
        e.pre = h → e.post = 𝟙 z → f.pre = 𝟙 a → f.post = g → e'.pre = h → e'.post = 𝟙 b →
          f'.pre = 𝟙 b → f'.post = g →
            IsObjectPullback (RootedChainPoint.toBase k H X) e f e' f' := by
    intro a b z h g w g' hw hg' d r hd hothers e f e' f'
    subst hw hg'
    exact isObjectPullback_chains hH hd hothers
  have push : ∀ (ρ : FactorisationOperation.{u + 1}) (g : ρ.tgt ⟶ ρ.tgt) (_ : g = 𝟙 ρ.tgt)
      (o : ρ ⟶ ⟨ρ.tgt, ρ.tgt, g, ρ.root⟩), o.pre = ρ.hom → o.post = 𝟙 ρ.tgt →
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap (operationTransport
        (RootedChainPoint.toBase k H X)
        (exists_isHomLift_of_leftFibrations (leftFibrations_chains (X := X) hH).1)
        (existsUnique_factor_of_leftFibrations (leftFibrations_chains (X := X) hH).1) o)) := by
    intro ρ g hg o e₁ e₂
    subst hg
    obtain rfl : o = Hecke.toOutputPart ρ := Operation.Hom.ext e₁ e₂
    exact Hecke.isUniversallyLeftAdjointable_toOutputPart hH
      (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
      (fun P _ _ _ h => RunMul.exists_bijective_runCompositeMap hH P h)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') _ _ ρ
  by_cases hex : ∃ i, ¬ K i
  · obtain ⟨i₀, hi₀⟩ := hex
    refine Or.inr ⟨i₀, fun i hi => hleaf i ?_, ?_, ?_⟩
    · by_contra h
      exact hi (((middlePart c).leaves.orderEmbOfFin rfl).injective (hσ _ _ h hi₀))
    · exact square _ _ _ _ (SubOperation.map_map _ _) (σ.map_id 1) (leafPosition i₀) c
        (map_leafPosition i₀) (fun d' _ hne => by
          by_contra hd
          exact hne (hσ _ _ hd hi₀)) _ _ _ _
        rfl (σ.map_id 2) (σ.map_id 0) rfl rfl (σ.map_id 1) (σ.map_id 1) rfl
    · exact push ((SubOperation.toOperation σ).obj (leafStart i₀)) _ (σ.map_id 1) _ rfl (σ.map_id 1)
  · simp only [not_exists, Classical.not_not] at hex
    refine Or.inl ⟨areObjectsEquivalent_below hH _ (σ.map_id 2) fun d hd => ?_,
      fun i => hleaf i (hex i)⟩
    obtain ⟨i, hi⟩ : ∃ i, (middlePart c).leaves.orderEmbOfFin rfl i = d := by
      have h : d ∈ Set.range ((middlePart c).leaves.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact SubOperation.mem_leaves.2 hd
      exact h
    exact hi ▸ hex i

end SatakeTheory

end
