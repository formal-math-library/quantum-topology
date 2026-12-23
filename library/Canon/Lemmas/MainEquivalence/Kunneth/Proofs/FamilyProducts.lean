import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ExchangedImages
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MiddlePush

/-!
# Products of spaces of points with a prestack

Let a space over operations and animated algebras be the product of another one with a prestack `A`
whose structure sheaf is compact over every algebra.  Over each operation its points are then the
product of those of the other with `A`, so pullback of sheaves over a tuple has a right adjoint.

## Main results

* `SatakeTheory.MainEquivalence.exists_isPullback_operationPrestackMap`
* `SatakeTheory.MainEquivalence.exists_adjunction_fibreMap_of_isPullback`
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry LanglandsSpectral LanglandsStatement
open DerivedGeometry.Prestack (Hom.points dgPoints.algebra)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k}
  {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : leftFibrations (lift ω a))
  (hM : leftFibrations (lift ω' a')) {A : Prestack k} {b : M ⟶ A.points}
  (sq : IsPullback b g A.proj a)

include sq

/-- **Over each operation** the points are the product with `A`. -/
theorem exists_isPullback_operationPrestackMap (ρ : Operation π) :
    ∃ c : operationPrestack ω' a' hM ρ ⟶ A, Hom.points c = Limits.pullback.snd _ _ ≫ b ∧
      IsPullback (Hom.points c) (Hom.points (operationPrestackMap hω ha hW hM ρ)) A.proj
        (operationPrestack ω a hW ρ).proj := by
  have h := (isPullback_operationPointsMap hω ρ).paste_horiz sq
  exact ⟨ObjectProperty.homMk (Over.homMk (Limits.pullback.snd _ _ ≫ b) (by
    refine h.w.trans ?_
    exact Over.w (operationPrestackMap hω ha hW hM ρ).hom)), rfl, h⟩

variable [CharZero k] [Quasicategory (DGAlgebra k)]
  (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra A))

include hA

/-- The points over each operation have compact units over those of the other space. -/
theorem hasCompactUnits_operationPrestackMap (ρ : Operation π) :
    leftFibrations (Prestack.dgPointsMap (operationPrestackMap hω ha hW hM ρ)) ∧
      HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra _)
        (Prestack.dgPointsMap (operationPrestackMap hω ha hW hM ρ)) := by
  obtain ⟨c, -, h⟩ := exists_isPullback_operationPrestackMap hω ha hW hM sq ρ
  have h' := hA.of_isPullback (isPullback_dgPointsMap_of_proj h)
    (Prestack.leftFibrations_dgPointsAlgebra _)
  rw [Category.comp_id] at h'
  exact ⟨Prestack.leftFibrations_dgPointsMap _
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h A.property), h'⟩

include hW hM in
/-- **Pullback of sheaves over a tuple has a right adjoint.** -/
theorem exists_adjunction_fibreMap_of_isPullback (σ₀ : ComposableArrows O 0)
    [hP : Quasicategory (tupleFibre (Limits.pullback.fst a (toAnimated k) ≫ ω)
      (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ₀)]
    [hQ : Quasicategory (tupleFibre (Limits.pullback.fst a' (toAnimated k) ≫ ω')
      (Limits.pullback.snd a' (toAnimated k)) (moduleFamilyProj k) σ₀)] :
    ∃ R, Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
      (fibreMap (correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap g ha)
        (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _))
          (correspondenceFamily.pullback_proj _ _ _ _) (σ₀ : (nerve O) _⦋0⦌)) :
        (⟨_, hP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hQ⟩) R) :=
  exists_adjunction_fibreMap_dgPointsOverMap hω ha hW hM σ₀ fun r => by
    obtain ⟨h₁, h₂⟩ := hasCompactUnits_operationPrestackMap hω ha hW hM sq hA
      (LanglandsTheory.Sections.positionOperation σ₀ r)
    obtain ⟨-, G, adj, -⟩ := exists_pushforward_of_hasCompactUnits _ h₁ h₂
    exact ⟨G, ⟨adj⟩⟩

include hW hM in
/-- **Pullback of sheaves has a right adjoint over the operators.** -/
theorem exists_adjunction_isOver_of_isPullback
    (hq : IsCoCartesianFibration (correspondenceFamily.proj
      (Limits.pullback.fst a (toAnimated k) ≫ ω)
      (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k)))
    (hq' : IsCoCartesianFibration (correspondenceFamily.proj
      (Limits.pullback.fst a' (toAnimated k) ≫ ω')
      (Limits.pullback.snd a' (toAnimated k)) (moduleFamilyProj k)))
    (hF : ∀ e, IsCoCartesianEdge (correspondenceFamily.proj _ _ _) e →
      IsCoCartesianEdge (correspondenceFamily.proj _ _ _)
        ((correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap g ha)
          (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _)).app _ e)) :
    ∃ (hE : Quasicategory (operationSheaves ω a)) (hE' : Quasicategory (operationSheaves ω' a'))
      (G : (⟨_, hE'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hE⟩)
      (adj : InfinityCat.Adjunction (ObjectProperty.homMk
        (correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap g ha)
          (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _))) G),
        adj.IsOver (correspondenceFamily.proj _ _ _) (correspondenceFamily.proj _ _ _) := by
  have := hq.1
  have := hq'.1
  have hE := quasicategory_of_innerFibration (correspondenceFamily.proj
    (Limits.pullback.fst a (toAnimated k) ≫ ω) (Limits.pullback.snd a (toAnimated k))
      (moduleFamilyProj k))
  have hE' := quasicategory_of_innerFibration (correspondenceFamily.proj
    (Limits.pullback.fst a' (toAnimated k) ≫ ω') (Limits.pullback.snd a' (toAnimated k))
      (moduleFamilyProj k))
  have hp := correspondenceFamily.pullback_proj (moduleFamilyProj k) (dgPointsOverMap g ha)
    (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _)
  obtain ⟨G, adj, hadj⟩ := exists_adjunction_isOver_of_fibres (M := ⟨_, hE⟩) (N := ⟨_, hE'⟩)
    (r := correspondenceFamily.proj _ _ _) (ρ := 𝟙 _) (ObjectProperty.homMk _)
    (Category.comp_id _) hp (hp ▸ isIsofibration_of_isCoCartesianFibration hq) hq hq' hF fun s => by
      have h₁ := quasicategory_fibre (correspondenceFamily.proj
        (Limits.pullback.fst a (toAnimated k) ≫ ω) (Limits.pullback.snd a (toAnimated k))
          (moduleFamilyProj k)) s
      have h₂ := quasicategory_fibre (correspondenceFamily.proj
        (Limits.pullback.fst a' (toAnimated k) ≫ ω') (Limits.pullback.snd a' (toAnimated k))
          (moduleFamilyProj k)) s
      obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_fibreMap_of_isPullback hω ha hW hM sq hA s
      exact ⟨h₁, h₂, R, adj, fun y => by
        refine isInvertibleEdge_of_edge_eq (f := Edge.id _) ?_ (isInvertibleEdge_id s)
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp
          (correspondenceFamily.proj (Limits.pullback.fst a' (toAnimated k) ≫ ω')
            (Limits.pullback.snd a' (toAnimated k)) (moduleFamilyProj k)) s) _) _).symm
        exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve O).map θ.op s) (Subsingleton.elim _ _)⟩
  exact ⟨hE, hE', G, adj, hp ▸ hadj⟩

end SatakeTheory.MainEquivalence

end
