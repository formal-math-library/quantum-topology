import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.LanglandsTheory.Family.Proofs.LocalUniversalEdges
import Canon.Lemmas.MainEquivalence.Isogeny.HomotopicPullbacks

/-!
# Inverse images of families of sheaves along functors of chains

Two functors to the chains of modifications with a natural transformation over the operations and
algebras give naturally equivalent inverse images of families of sheaves.

## Main results

* `MainEquivalence.areNaturallyEquivalentOver_sheafPullback_of_natTrans`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  LanglandsStatement DerivedGeometry AlgebraicGeometry LanglandsTheory LanglandsTheory.Hecke

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {C : Type (u + 1)} [Category.{u} C]
  {q : C ⥤ OperationWithAlgebra k} {F G : C ⥤ RootedChainPoint.{u, u + 1} k H X}

/-- **Inverse images of families of sheaves along functors of chains** with a natural transformation
over the operations and algebras are naturally equivalent. -/
theorem areNaturallyEquivalentOver_sheafPullback_of_natTrans
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    (hF : F ⋙ RootedChainPoint.toBase k H X = q) (hG : G ⋙ RootedChainPoint.toBase k H X = q)
    (τ : F ⟶ G) (hτ : ∀ c, (RootedChainPoint.toBase k H X).IsHomLift (𝟙 (q.obj c)) (τ.app c))
    {T : SSet.{u + 1}} {ω : T ⟶ nerve FactorisationOperation.{u + 1}} {a : T ⟶ animatedAlgebras k}
    [InnerFibration (sheafFamily.proj ω a)] {c : T ⟶ nerve C}
    (hc : lift ω a ≫ reducedChains (k := k) = c ≫ nerveMap q)
    {g₀ g₁ : T ⟶ (automorphicPoints k H X).left}
    (h₀ : g₀ ≫ automorphicPoints.toChains k H X = c ≫ nerveMap F)
    (h₁ : g₁ ≫ automorphicPoints.toChains k H X = c ≫ nerveMap G)
    (hω₀ : g₀ ≫ automorphicPoints.toOperation k H X = ω)
    (ha₀ : g₀ ≫ automorphicPoints.toAlgebras k H X = a)
    (hω₁ : g₁ ≫ automorphicPoints.toOperation k H X = ω)
    (ha₁ : g₁ ≫ automorphicPoints.toAlgebras k H X = a) :
    AreNaturallyEquivalentOver (sheafFamily.proj ω a) (sheafFamily.pullback g₀ hω₀ ha₀)
      (sheafFamily.pullback g₁ hω₁ ha₁) := by
  let p : RootedChainPoint.{u, u + 1} k H X ⥤ _ := RootedChainPoint.toBase k H X
  have hτ' : nerveHomotopy (Functor.whiskerRight τ p) = fst _ _ ≫ nerveMap q := by
    refine (nerveHomotopy_congr hF hG (β := 𝟙 q) fun c ↦ ?_).trans (nerveHomotopy_id q)
    exact (conj_eqToHom_iff_heq _ _ (IsHomLift.domain_eq p (𝟙 (q.obj c)) (τ.app c))
      (IsHomLift.codomain_eq p (𝟙 (q.obj c)) (τ.app c))).1 (IsHomLift.fac' p (𝟙 _) _)
  have hw : (fst _ _ ≫ lift ω a) ≫ reducedChains (k := k) =
      (c ▷ Δ[1] ≫ nerveHomotopy τ) ≫ nerveMap p := by
    rw [Category.assoc, Category.assoc, nerveHomotopy_whiskerRight, hτ', whiskerRight_fst_assoc, hc]
  let h : T ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (automorphicPoints k H X).left := pullback.lift _ _ hw
  have h' : h ≫ (automorphicPoints k H X).hom = fst _ _ ≫ lift ω a := pullback.lift_fst _ _ _
  have key (i : T ⟶ T ⊗ (Δ[1] : SSet.{u + 1})) (hi : i ≫ fst _ _ = 𝟙 T)
      {g : T ⟶ (automorphicPoints k H X).left}
      (hω : g ≫ automorphicPoints.toOperation k H X = ω)
      (ha : g ≫ automorphicPoints.toAlgebras k H X = a)
      (hg : g ≫ automorphicPoints.toChains k H X = i ≫ c ▷ Δ[1] ≫ nerveHomotopy τ) : i ≫ h = g := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) h').trans ?_)
      rw [reassoc_of% hi]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, ← hω]
        rfl
      · rw [lift_snd, ← ha]
        rfl
    · exact (Category.assoc _ _ _).trans
        ((congrArg (i ≫ ·) (pullback.lift_snd _ _ _)).trans hg.symm)
  refine areNaturallyEquivalentOver_sheafPullback (leftFibrations_localPoints hL) h ?_ ?_
    (key ι₀ (ι₀_fst _) hω₀ ha₀ ?_) (key ι₁ (ι₁_fst _) hω₁ ha₁ ?_) _ _ _ _
  · rw [← Category.assoc, h', Category.assoc, lift_fst]
  · rw [← Category.assoc, h', Category.assoc, lift_snd]
  · rw [h₀, ι₀_comp_assoc, ι₀_nerveHomotopy]
  · rw [h₁, ι₁_comp_assoc, ι₁_nerveHomotopy]

end MainEquivalence

end
