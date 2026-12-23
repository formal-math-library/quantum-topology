import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TransportChains
import Canon.Lemmas.SatakeTheory.DisjointAction.AnimatedLocus
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.BackLifts
import Canon.Lemmas.SatakeTheory.DisjointAction.SubprestackTransport

/-!
# Transport over the disjoint locus

Whether a point lies over the disjoint locus depends on its chain.  So a map of operations from one
whose chains all lie over the locus, such that the chains over the locus have backward lifts along
it, gives an equivalence of the points over the locus.

## Main results

* `SatakeTheory.DisjointAction.exists_disjointTransport`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke ClassicalLanglands
  AlgebraicGeometry LanglandsStatement LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (classicalPointAt classicalPoints)

noncomputable section

namespace SatakeTheory.DisjointAction

section Chains

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))

/-- The comparison of the points over an operation with a prestack keeps the objects under them. -/
theorem fibreSpaceIso_hom_chains (ρ : Operation π) :
    (fibreSpaceIso hlift hfac hc hW ρ).hom ≫ pullback.snd _ _ ≫ pullback.fst a (toAnimated k) ≫ c =
      classicalPoints (operationFibre p hlift hfac ρ) ≫ nerveMap
        (Functor.Fiber.fiberInclusion (p := p ⋙ CategoryTheory.Prod.fst _ _) (S := ρ)) := by
  rw [← operationDGPointsForget_snd_assoc, reassoc_of% LanglandsTheory.fibreSpaceIso_hom_forget hlift
    hfac hc hW ρ]
  exact (Category.assoc _ _ _).trans (congrArg ((Prestack.dgPoints _).ι ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
      (operationFibreIso_hom_chains hlift hfac hc hW ρ))))

end Chains

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {P : HeckeActionOperad.{u + 1}}

omit [CharZero k] in
/-- The disjoint locus is closed under maps of chains over maps of operations. -/
theorem isOverDisjointLocus_map {c c' : HeckeChain χ hχ} (f : c ⟶ c') {ρ σ : UnderOperation P}
    (g : ρ ⟶ σ) (h₀ : ((HeckeChain.toBase χ hχ).obj c).1 = (operationImage _ _).obj ρ)
    (h₁ : ((HeckeChain.toBase χ hχ).obj c').1 = (operationImage _ _).obj σ)
    (h : ((HeckeChain.toBase χ hχ).map f).1 =
      eqToHom h₀ ≫ (operationImage _ _).map g ≫ eqToHom h₁.symm)
    (hc : IsOverDisjointLocus c ρ) : IsOverDisjointLocus c' σ :=
  ⟨h₁, AreColoursDisjoint.map f
    ((congrArg (AreColoursDisjoint c) (colours_comp_post h₀ h₁ _ g h)).mpr hc.2)⟩

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hW : leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
    (globalAutomorphicPoints.toAlgebras χ hχ)))

omit [CharZero k] in
/-- **A point over an operation lies over the disjoint locus when its chain does.** -/
theorem areColoursDisjoint_iff {κ : UnderOperation P}
    (v : (operationPoints (globalOperations χ hχ) ((operationImage _ _).obj κ)) _⦋0⦌) :
    AreColoursDisjoint
        (underPoints.chain ((operationInclusion (F := operationImage _ _) κ).app (op ⦋0⦌) v))
        (underPoints.colours ((operationInclusion (F := operationImage _ _) κ).app (op ⦋0⦌) v)) ↔
      IsOverDisjointLocus (classicalPointAt
        ((fibreSpaceIso (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ) hW _).inv.app
            _ v)).1 κ := by
  let I := fibreSpaceIso (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ) hW
    ((operationImage _ _).obj κ)
  let i := operationInclusion (F := operationImage (Under.forget P) HeckeActionOperad.toFinPtd)
    (ω := globalOperations χ hχ) κ
  have h₁ : i ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have h₂ : i ≫ pullback.fst _ _ = pullback.fst _ _ ≫ SSet.const (nerveEquiv.symm κ) :=
    pullback.lift_fst _ _ _
  have h₃ : pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ = I.inv ≫
      classicalPoints _ ≫ nerveMap Functor.Fiber.fiberInclusion :=
    (Iso.eq_inv_comp _).2 (fibreSpaceIso_hom_chains _ _ (isPullback_globalChains χ hχ) hW _)
  have h₄ : underPoints.chain (i.app _ v) = (classicalPointAt (I.inv.app _ v)).1 := by
    exact (congrArg (fun z : ComposableArrows (HeckeChain χ hχ) 0 => z.left)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (((reassoc_of% h₁) _).trans h₃) (op ⦋0⦌)) v)).trans rfl
  have h₅ : underPoints.operation (i.app _ v) = κ := by
    exact congrArg (fun z : ComposableArrows (UnderOperation P) 0 => z.left)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) v)
  have h := iff_of_eq (congrArg₂ IsOverDisjointLocus h₄ h₅)
  exact ⟨fun h' => h.1 ⟨underPoints.toBase_chain _, h'⟩, fun h' => (h.2 h').2⟩

include hG hW in
/-- **Transports over the disjoint locus that are equivalences**: the chains over the first
operation lie over it, and those over the second one that do have backward lifts. -/
theorem exists_disjointTransport {n : ℕ} {σ : ComposableArrows (Under P) n}
    {x y : SubOperation (Under.forget P ⋙ HeckeActionOperad.toFinPtd) σ} (f : x ⟶ y)
    (hx : ∀ c : HeckeChain χ hχ, ((HeckeChain.toBase χ hχ).obj c).1 =
      (operationImage _ _).obj ((SubOperation.toOperation σ).obj x) →
        IsOverDisjointLocus c ((SubOperation.toOperation σ).obj x))
    (hback : ∀ c : HeckeChain χ hχ, IsOverDisjointLocus c ((SubOperation.toOperation σ).obj y) →
      HasBackLift (HeckeChain.toBase χ hχ)
        ((operationImage _ _).map ((SubOperation.toOperation σ).map f)) c) :
    ∃ t : PartTransport (disjointLocus.toOperation χ hχ P)
        (disjointLocus.toPoint χ hχ P ≫ pullback.snd _ _) f,
      IsEquivalenceOver
        (partSpace.base _ (disjointLocus.toPoint χ hχ P ≫ pullback.snd _ _) x)
        (partSpace.base _ (disjointLocus.toPoint χ hχ P ≫ pullback.snd _ _) y) t.target := by
  have := quasicategory_dgAlgebra k
  let F := operationImage (Under.forget P) HeckeActionOperad.toFinPtd.{u + 1}
  let Q : ObjectProperty (operationFibre (HeckeChain.toBase χ hχ)
      (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
      (F.obj ((SubOperation.toOperation σ).obj y))).obj :=
    fun c => IsOverDisjointLocus c.1 ((SubOperation.toOperation σ).obj y)
  have hT : ∀ z, Q ((operationTransport (HeckeChain.toBase χ hχ)
      (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
        (F.map ((SubOperation.toOperation σ).map f))).obj z) := fun z =>
    let h := exists_isHomLift_of_leftFibrations hG
    isOverDisjointLocus_map
      (transportHom (HeckeChain.toBase χ hχ) h (F.map ((SubOperation.toOperation σ).map f)) z)
      ((SubOperation.toOperation σ).map f) z.2
      (transportObj (HeckeChain.toBase χ hχ) h (F.map ((SubOperation.toOperation σ).map f)) z).2
      (congrArg Prod.fst (map_transportHom (HeckeChain.toBase χ hχ) h
        (F.map ((SubOperation.toOperation σ).map f)) z)) (hx z.1 z.2)
  have hx' : ∀ c : (operationFibre (HeckeChain.toBase χ hχ)
      (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
        (F.obj ((SubOperation.toOperation σ).obj x))).obj,
      IsOverDisjointLocus c.1 ((SubOperation.toOperation σ).obj x) := fun c => hx c.1 c.2
  exact exists_restrictedPartTransport _ _ (isPullback_globalChains χ hχ) hW
    (P := {v | AreColoursDisjoint (underPoints.chain v) (underPoints.colours v)})
    (fun v w e hv => (mem_animatedLocus_iff w).1 (animatedLocus.mem_of_edge
      (e.map (beforeChange _ _ _ _)) ((mem_animatedLocus_iff v).2 hv))) f
    (fun v => (areColoursDisjoint_iff hG hW v).2 (hx' _))
    (hQ := fun {c c'} φ h => isOverDisjointLocus_map φ.1 (𝟙 _) c.2 c'.2
      ((fiber_map_fst _ φ).trans (by simp)) h)
    (fun v => areColoursDisjoint_iff hG hW v) hT
    fun R _ => isEquivalence_restrictedTransport _ _ _ hT R fun c => hback c.1

end SatakeTheory.DisjointAction

end
