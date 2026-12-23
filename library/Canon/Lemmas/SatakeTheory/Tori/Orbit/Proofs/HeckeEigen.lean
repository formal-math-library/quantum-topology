import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.TwistValue
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.EigenClass

/-!
# The eigen property of the kernel of a torus on the Hecke stack

Let a family of modifications of bundles of a split torus at one moving point be the twist by a
cocharacter `l` at this point.  The class of the kernel of the torus along the modified bundles is
then that along the first bundles times the universal local system at the point, in the
representation `l` of the dual torus.

## Main results

* `SatakeTheory.Tori.pullbackClass_torusClass_hecke`: the kernel class.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  InfinityCat.SymmetricMonoidalInfinityCategory AlgebraicGeometry
  AlgebraicGeometry.TrivialisedTorsor DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  HopfAlgebra LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

/-- Powers of the multiplicative group, moved by natural powers. -/
theorem power_mul_pow (k : Type u) [Field k] {d : ℤ} {n n' : ℕ} (h : d + n' = n) :
    power k d * 𝟙 (multiplicativeGroup k) ^ n' = 𝟙 (multiplicativeGroup k) ^ n := by
  let f : Multiplicative ℤ →* (multiplicativeGroup k ⟶ multiplicativeGroup k) :=
    MonoidHom.mk' (fun n => power k n.toAdd) fun m n => power_add _ _
  have hf : ∀ n : ℤ, power k n = 𝟙 (multiplicativeGroup k) ^ n := fun n =>
    (MonoidHom.apply_mint _ f (.ofAdd n)).trans (congrArg (· ^ n) power_one)
  rw [hf, ← zpow_natCast, ← zpow_natCast, ← zpow_add, h]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [IsCommMonObj (hopfGroup k H)]
  {BG Z : Prestack k} {r : ℕ} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
  {D : OffDiagonal X (multiplicativeGroup k)}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {Y : ClassicalPrestack k}

/-- **The kernel class of a torus on the Hecke stack**: along modifications that are twists by a
cocharacter its values differ by the universal local system at the point. -/
theorem pullbackClass_torusClass_hecke
    (hP : HasPoincareLaws L (D.pointFunctor.comp (bunLineMap X)) m P) (hm : IsGroupTensorMap m)
    (f : Fin r → (BG ⟶ Z)) (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H))
    {l : multiplicativeGroup k ⟶ hopfGroup k H} [IsMonHom l] {d : Fin r → ℤ}
    (hl : ∀ i, l ≫ algHomEquivSpec (χ i : AddMonoidAlgebra k ℤ →ₐ[k] H) = power k (d i))
    {g : Y.toBasedCategory ⥤ᵇ (heckeStack X (hopfGroup k H) PUnit.{u + 1}).toBasedCategory}
    (hg : ∀ a, _root_.IsReduced (Y.p.obj a) → IsTwist D (lift_id_one_translation l) (g.obj a))
    {n n' : Fin r → ℕ} (hn : ∀ i, d i + n' i = n i) {σ : SheafClasses BG}
    (hσ : σ * ∏ i, pullbackClass (f i) (sheafClass L) ^ n' i =
      ∏ i, pullbackClass (f i) (sheafClass L) ^ n i) :
    pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap
        (g.comp (heckeModified X (hopfGroup k H) PUnit.{u + 1}))))
          (torusClass X f χ (sheafClass P)) =
      pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap
          (g.comp (heckeSource X (hopfGroup k H) PUnit.{u + 1}))))
            (torusClass X f χ (sheafClass P)) *
        pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap
          (g.comp (heckePoint X (hopfGroup k H)))) ≫ universalMap X BG) σ := by
  refine pullbackClass_torusClass_of_values hP f χ (fun i => ?_) hσ
  have := BorelTorus.isMonHom_algHomEquivSpec (χ i)
  have e₁ : ∀ F : Y.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory,
      F.comp (bunCharacter X (χ i)) = (F.comp (bunStackMap X
        (algHomEquivSpec (χ i : AddMonoidAlgebra k ℤ →ₐ[k] H)))).comp (bunLineMap X) :=
    fun F => (BasedFunctor.comp_assoc F _ _).symm
  rw [e₁, e₁]
  exact familyClassAt_heckeModified hP hm
    (isSymmetricMonoidal_qcoh (prod (localSystems X BG) Y.deRham))
    (prod.fst _ _ ≫ localSystemsMap X (f i)) (prod.snd _ _) l hg _
    (by rw [hl, power_mul_pow k (hn i)])

end SatakeTheory.Tori

end
