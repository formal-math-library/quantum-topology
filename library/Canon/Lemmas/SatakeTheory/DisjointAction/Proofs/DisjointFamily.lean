import Canon.Lemmas.LanglandsTheory.HeckeSteps.Steps
import Canon.Lemmas.SatakeTheory.DisjointAction.AnimatedLocus
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.RestrictedTransports
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.StepSquares
import Canon.Lemmas.SatakeTheory.DisjointAction.RestrictedChains

/-!
# Sheaves over the disjoint locus form a coCartesian fibration

The points over the disjoint locus are chains over operations under a tuple of colours that satisfy
a condition, which maps of chains keep and which is decided by the output.  So the squares of
operations of all chains that make sheaves on them a coCartesian fibration restrict to the locus.

## Main results

* `SatakeTheory.DisjointAction.HasChangedPosition.restrict`: restriction of squares of operations.
* `SatakeTheory.isCoCartesianFibration_disjointFamily_proj`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke

noncomputable section

namespace SatakeTheory

namespace DisjointAction

/-- Classes of morphisms that generate a category generate those under an object. -/
theorem multiplicativeClosure_under {C : Type*} [Category* C] (W : MorphismProperty C) {P : C}
    {A B : Under P} (f : A ⟶ B) (hf : W.multiplicativeClosure f.right) :
    (W.inverseImage (Under.forget P)).multiplicativeClosure f := by
  have key : ∀ {x y : C} (m : x ⟶ y), W.multiplicativeClosure m → ∀ (a : P ⟶ x) (b : P ⟶ y)
      (h : a ≫ m = b), (W.inverseImage (Under.forget P)).multiplicativeClosure
        (Under.homMk m h : Under.mk a ⟶ Under.mk b) := by
    intro x y m hm
    induction hm with
    | of m hm => exact fun a b h => .of _ hm
    | id x =>
      intro a b h
      obtain rfl := (Category.comp_id a).symm.trans h
      exact .id _
    | comp_of m n _ hn ih =>
      intro a b h
      exact MorphismProperty.multiplicativeClosure.comp_of (W := W.inverseImage (Under.forget P))
        (Under.homMk m rfl : Under.mk a ⟶ Under.mk (a ≫ m))
        (Under.homMk n ((Category.assoc _ _ _).trans h) : Under.mk (a ≫ m) ⟶ Under.mk b)
        (ih a _ rfl) hn
  exact key f.right hf A.hom B.hom (Under.w f)

section Restrict

variable {k : Type u} [Field k] [CharZero k] {O K : Type (u + 1)} [Category.{0} O] [Category.{0} K]
  {G : K ⥤ O} {π : O ⥤ FinPtd.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {Q : ∀ (ρ : Operation (G ⋙ π)) (c : C), (p.obj c).1 = (operationImage G π).obj ρ → Prop}
  {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  (hQ : ∀ {ρ σ : Operation (G ⋙ π)} (e : ρ ⟶ σ) {c d : C} (φ : c ⟶ d)
    (hc : (p.obj c).1 = (operationImage G π).obj ρ) (hd : (p.obj d).1 = (operationImage G π).obj σ),
      (p.map φ).1 = eqToHom hc ≫ (operationImage G π).map e ≫ eqToHom hd.symm →
        Q ρ c hc → Q σ d hd)
  (hrefl : ∀ {ρ σ : Operation (G ⋙ π)} (e : ρ ⟶ σ), IsIso e.post →
    ∀ {R : CommAlgCat.{u} k} {c d : C} (φ : c ⟶ d),
      p.IsHomLift (Prod.mkHom ((operationImage G π).map e) (𝟙 R)) φ →
        ∀ hc hd, Q σ d hd → Q ρ c hc)

include hrefl in
/-- **Squares of operations restrict** to points that satisfy a condition decided by the output. -/
theorem HasChangedPosition.restrict {σ : ComposableArrows K 2}
    {d : Fin ((G ⋙ π).obj (σ.obj 2)).card}
    (h : HasChangedPosition (σ := σ ⋙ G) hlift hfac d) :
    HasChangedPosition (σ := σ) (RestrictedObject.exists_isHomLift hlift hQ)
      (RestrictedObject.existsUnique_factor hfac) d := by
  have := quasicategory_moduleBase k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have h₀ : ∀ i, IsIso (σ.map (𝟙 i)) := fun i => inferInstance
  obtain ⟨e, he⟩ | ⟨i₀, he, hP, hU⟩ := h
  · exact Or.inl ⟨fun R hR => RestrictedObject.isEquivalence_fiber_operationTransport hlift hfac hQ
      _ (hrefl _ (h₀ 2)) R (e R hR), fun i R hR =>
        RestrictedObject.isEquivalence_fiber_operationTransport hlift hfac hQ _ (hrefl _ (h₀ 1)) R
          (he i R hR)⟩
  · exact Or.inr ⟨i₀, fun i hi R hR => RestrictedObject.isEquivalence_fiber_operationTransport hlift
      hfac hQ _ (hrefl _ (h₀ 1)) R (he i hi R hR), RestrictedObject.isObjectPullback
        (((SubOperation.toOperation σ).map_comp _ _).symm.trans ((congrArg
          (SubOperation.toOperation σ).map
            (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)).trans
              ((SubOperation.toOperation σ).map_comp _ _))) (hrefl _ (h₀ 2)) hP,
      RestrictedObject.isUniversallyLeftAdjointable_operationTransport hlift hfac hQ _
        (hrefl _ (h₀ 1)) hU⟩

end Restrict

end DisjointAction

section Condition

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {P : HeckeActionOperad.{u + 1}}
  {ρ σ : UnderOperation P} (e : ρ ⟶ σ) {c d : HeckeChain χ hχ} (φ : c ⟶ d)

/-- Maps of chains keep the condition of the disjoint locus. -/
theorem IsOverDisjointLocus.map
    (hc : ((HeckeChain.toBase χ hχ).obj c).1 = (operationImage _ _).obj ρ)
    (hd : ((HeckeChain.toBase χ hχ).obj d).1 = (operationImage _ _).obj σ)
    (h : ((HeckeChain.toBase χ hχ).map φ).1 =
      eqToHom hc ≫ (operationImage _ _).map e ≫ eqToHom hd.symm)
    (H : IsOverDisjointLocus c ρ) : IsOverDisjointLocus d σ :=
  ⟨hd, AreColoursDisjoint.map φ ((congrArg (AreColoursDisjoint c)
    (colours_comp_post hc hd _ e h)).mpr H.2)⟩

/-- The condition of the disjoint locus is reflected by maps of chains that change neither the
output nor the algebra. -/
theorem IsOverDisjointLocus.of_map (he : IsIso e.post) {R : CommAlgCat.{u} k}
    (h : (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom ((operationImage _ _).map e) (𝟙 R)) φ)
    (H : IsOverDisjointLocus d σ) : IsOverDisjointLocus c ρ := by
  let f := Prod.mkHom ((operationImage _ _).map e) (𝟙 R)
  have hc := IsHomLift.domain_eq (HeckeChain.toBase χ hχ) f φ
  have hd := IsHomLift.codomain_eq (HeckeChain.toBase χ hχ) f φ
  have hf := (IsHomLift.fac' (HeckeChain.toBase χ hχ) f φ).trans
    (DisjointAction.RestrictedObject.fac_mkHom hc hd _ _)
  have h₁ := congrArg Prod.fst hf
  have h₂ : IsIso ((HeckeChain.toBase χ hχ).map φ).2 := by
    rw [hf]
    infer_instance
  exact ⟨congrArg Prod.fst hc, (congrArg (AreColoursDisjoint c)
    (colours_comp_post (congrArg Prod.fst hc) (congrArg Prod.fst hd) _ e h₁)).mp
      (AreColoursDisjoint.of_map φ (isIso_post (congrArg Prod.fst hc) (congrArg Prod.fst hd) _ e
        h₁ he) h₂ H.2)⟩

end Condition

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (P : HeckeActionOperad.{u + 1})

include hH in
/-- **Sheaves over the disjoint locus form a coCartesian fibration** over the operators that start
in a tuple of colours, for a connected reductive group. -/
theorem isCoCartesianFibration_disjointFamily_proj :
    IsCoCartesianFibration (disjointFamily.proj χ hχ P) := by
  have := quasicategory_moduleBase k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
  obtain ⟨c', hc'⟩ := DisjointAction.exists_isPullback_restrictedChains
    (F := operationImage (Under.forget P) HeckeActionOperad.toFinPtd)
    (Q := fun ρ c _ => IsOverDisjointLocus c ρ) (isPullback_globalChains χ hχ)
    (P := animatedLocus χ hχ P) fun v h => Iff.rfl
  refine DisjointAction.isCoCartesianFibration_proj_restrictedPoints _ _ _ _
    (fun v => (mem_animatedLocus_iff v).symm) _ ?_
  exact DisjointAction.isCoCartesianFibration_of_squares
    (DisjointAction.RestrictedObject.exists_isHomLift (exists_isHomLift_of_leftFibrations hG)
      IsOverDisjointLocus.map)
    (DisjointAction.RestrictedObject.existsUnique_factor (existsUnique_factor_of_leftFibrations hG))
    hc' (leftFibrations_animatedLocus hG)
    (fun σ i => DisjointAction.RestrictedObject.isUniversallyLeftAdjointable_operationTransport
      _ _ IsOverDisjointLocus.map _ (fun φ h _ _ => IsOverDisjointLocus.of_map _ φ
        (inferInstanceAs (IsIso (σ.map (𝟙 1)))) h)
        (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG (σ ⋙ Under.forget P) i))
    (HeckeSteps.steps.inverseImage (Under.forget P))
    (fun _ _ f => DisjointAction.multiplicativeClosure_under _ f
      (HeckeSteps.multiplicativeClosure_steps _))
    fun σ hσ d => DisjointAction.HasChangedPosition.restrict IsOverDisjointLocus.map
      (fun e he _ _ _ φ h _ _ => IsOverDisjointLocus.of_map e φ he h)
      (DisjointAction.hasChangedPosition_of_isStep hH χ hχ hG (σ := σ ⋙ Under.forget P) hσ d)

end SatakeTheory

end
