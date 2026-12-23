import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.CartesianCylinder

/-!
# The local Hecke spaces lift backwards along maps with cartesian lifts

Let the chains of modifications have cartesian lifts along some maps of operations, over a constant
algebra.  A family of such maps then lifts to the local Hecke spaces from its end, and so it does
to their dg points.

See more: Lurie, *Higher topos theory*, 2.1.2.

## Main results

* `SatakeTheory.LiftsBackwardsAlong.pullback`: lifts pass to other algebras.
* `SatakeTheory.liftsBackwardsAlong_automorphicPoints`
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- Lifts that are constant in the base pass to the base change of the base. -/
theorem LiftsBackwardsAlong.pullback {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    {W B D : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ B} {P : Arrow (Operation π) → Prop}
    (h : LiftsBackwardsAlong ω a P) (c : D ⟶ B) :
    LiftsBackwardsAlong (pullback.fst a c ≫ ω) (pullback.snd a c) P := by
  intro C θ hθ A w hw hA
  obtain ⟨l, h₁, h₂, h₃, h₄⟩ := h θ hθ A (w ≫ pullback.fst _ _) (by rw [Category.assoc, hw])
    (by rw [hA, Category.assoc])
  refine ⟨pullback.lift l (fst _ _ ≫ w ≫ pullback.snd _ _) ?_, pullback.hom_ext ?_ ?_,
    pullback.hom_ext ?_ ?_, ?_, ?_⟩
  · simp only [h₄, Category.assoc, pullback.condition]
  · rw [Category.assoc, pullback.lift_fst, h₁]
  · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
  · rw [Category.assoc, pullback.lift_fst, h₂]
    simp only [Category.assoc]
  · simp only [Category.assoc, pullback.lift_snd, whiskerRight_fst_assoc]
  · rw [pullback.lift_fst_assoc, h₃]
  · rw [pullback.lift_snd]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The arrows of a cylinder of chains of operations over constant algebras. -/
theorem arrow_reducedChains {C : SSet.{u + 1}}
    (θ : C ⟶ nerve (Arrow FactorisationOperation.{u + 1})) (α : C ⟶ animatedAlgebras k)
    (c : C _⦋0⦌) :
    ComposableArrows.mk₁ (nerve.homEquiv (homotopyEdge
        (lift (nerveArrowCylinder θ) (fst _ _ ≫ α) ≫ reducedChains (k := k)) c)) =
      ComposableArrows.mk₁
        (((nerveEquiv (θ.app (op ⦋0⦌) c)).hom,
          𝟙 (nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))) :
          ((((nerveEquiv (θ.app (op ⦋0⦌) c)).left,
            nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))) :
              OperationWithAlgebra k) ⟶ ((nerveEquiv (θ.app (op ⦋0⦌) c)).right, _)) := by
  refine ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans ?_
  have h₁ := arrowCylinder_component θ c
  have h₂ : (α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋1⦌) (C.σ 0 c) =
      ComposableArrows.mk₁
        (𝟙 (nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))) := by
    rw [σ_naturality_apply, show (α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c =
      ComposableArrows.mk₀ (nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))
      from ComposableArrows.ext₀ rfl, nerve.σ₀_mk₀_eq]
    rfl
  refine (congrArg₂ (fun (a : ComposableArrows FactorisationOperation.{u + 1} 1)
    (b : ComposableArrows (CommAlgCat.{u} k) 1) => Functor.prod' a b) h₁ h₂).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The local Hecke spaces lift backwards** along maps of operations along which chains have
cartesian lifts. -/
theorem liftsBackwardsAlong_automorphicPoints {P : Arrow FactorisationOperation.{u + 1} → Prop}
    (hP : ∀ (y : RootedChainPoint.{u, u + 1} k H X) (a : Arrow FactorisationOperation.{u + 1}),
      P a → ((RootedChainPoint.toBase k H X).obj y).1 = a.right →
        ∃ (x : RootedChainPoint.{u, u + 1} k H X) (m : x ⟶ y),
          (RootedChainPoint.toBase k H X).IsStronglyCartesian
            ((a.hom, 𝟙 ((RootedChainPoint.toBase k H X).obj y).2) :
              ((a.left, ((RootedChainPoint.toBase k H X).obj y).2) : OperationWithAlgebra k) ⟶
                (a.right, ((RootedChainPoint.toBase k H X).obj y).2)) m) :
    LiftsBackwardsAlong (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)
      P := by
  intro C θ hθ A γ hw hA
  let φ : C ⟶ nerve (RootedChainPoint.{u, u + 1} k H X) := γ ≫ automorphicPoints.toChains k H X
  let α : C ⟶ animatedAlgebras k := γ ≫ automorphicPoints.toAlgebras k H X
  let h : C ⊗ Δ[1] ⟶ nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k :=
    lift (nerveArrowCylinder θ) (fst _ _ ≫ α)
  have hι₁ : ι₁ ≫ h = γ ≫ (automorphicPoints k H X).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₁_nerveArrowCylinder, ← hw]
      exact (Category.assoc _ _ _).symm
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc, Category.assoc]
  have hAh : A.ι ▷ Δ[1] ≫ h = fst _ _ ≫ A.ι ≫ γ ≫ (automorphicPoints k H X).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [h, Category.assoc, lift_fst]
      exact hA
    · simp only [h, α, Category.assoc, lift_snd, whiskerRight_fst_assoc]
  have hφ : φ ≫ nerveMap (RootedChainPoint.toBase k H X) =
      γ ≫ (automorphicPoints k H X).hom ≫ reducedChains (k := k) :=
    (Category.assoc _ _ _).trans (congrArg (γ ≫ ·) pullback.condition.symm)
  obtain ⟨G, hG₁, hG, hGA⟩ := exists_cartesian_cylinder (RootedChainPoint.toBase k H X) φ
    (h ≫ reducedChains) (by rw [reassoc_of% hι₁, hφ]) A
    (by rw [reassoc_of% hAh, hφ]) fun c => by
      have hy : nerveEquiv ((φ ≫ nerveMap (RootedChainPoint.toBase k H X)).app (op ⦋0⦌) c) =
          ((nerveEquiv ((γ ≫ automorphicPoints.toOperation k H X).app (op ⦋0⦌) c),
            nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c)) :
              OperationWithAlgebra k) := by
        rw [hφ]
        rfl
      have hy₁ : ((RootedChainPoint.toBase k H X).obj (nerveEquiv (φ.app (op ⦋0⦌) c))).1 =
          (nerveEquiv (θ.app (op ⦋0⦌) c)).right := by
        refine (congrArg Prod.fst hy).trans ?_
        rw [hw]
        rfl
      obtain ⟨x, m, hm⟩ := hP (nerveEquiv (φ.app (op ⦋0⦌) c)) (nerveEquiv (θ.app (op ⦋0⦌) c))
        (hθ c) hy₁
      have key : ∀ {f g : Arrow (OperationWithAlgebra k)}, f = g →
          (RootedChainPoint.toBase k H X).IsStronglyCartesian f.hom m →
            (RootedChainPoint.toBase k H X).IsStronglyCartesian g.hom m := fun h h' => h ▸ h'
      refine ⟨x, m, key (f := Arrow.mk _) (g := Arrow.mk _) ?_ hm⟩
      have hy₂ : ((RootedChainPoint.toBase k H X).obj (nerveEquiv (φ.app (op ⦋0⦌) c))).2 =
          nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c) :=
        (congrArg Prod.snd hy).trans rfl
      rw [hy₂]
      exact (congrArg (fun z : ComposableArrows (OperationWithAlgebra k) 1 => Arrow.mk z.hom)
        (arrow_reducedChains θ α c)).symm
  have hl : h ≫ reducedChains = G ≫ nerveMap (RootedChainPoint.toBase k H X) := hG.symm
  let p : C ⊗ Δ[1] ⟶ (automorphicPoints k H X).left := pullback.lift h G hl
  have hp : p ≫ (automorphicPoints k H X).hom = h := pullback.lift_fst _ _ _
  have assoc₃ : ∀ {P Q R S T : SSet.{u + 1}} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) (d : S ⟶ T),
      a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by simp
  refine ⟨p, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hp).trans hι₁)
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans hG₁)
  · refine (Category.assoc _ _ _).trans ((congrArg (A.ι ▷ _ ≫ ·) hp).trans ?_)
    exact hAh.trans (assoc₃ _ _ _ _)
  · exact (Category.assoc _ _ _).trans ((congrArg (A.ι ▷ _ ≫ ·)
      (pullback.lift_snd _ _ _)).trans (hGA.trans (assoc₃ _ _ _ _)))
  · rw [reassoc_of% hp, lift_fst]
  · rw [reassoc_of% hp, lift_snd]

end SatakeTheory

end
