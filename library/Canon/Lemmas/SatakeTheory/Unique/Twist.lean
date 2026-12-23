import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres
import Canon.Lemmas.SSet.CoconeSpaceMap

/-!
# Twists of Satake maps

The twist of representations by a local system changes nothing over the colours of base kind, so
followed by a map that is the identity on tuples it is again one.  Maps that preserve values and
colimits compose.

## Main results

* `SatakeTheory.representationPullback_twist`: the twist fixes the sheaves pulled back from tuples.
* `SatakeTheory.isIdentityOnTuples_twist_comp`: a twist keeps the identity on tuples.
* `SatakeTheory.preservesValuesAndColimits_comp`: values and colimits are kept by composites.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory AlgebraicGeometry DerivedGeometry
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- Pullbacks of families on correspondences compose. -/
theorem correspondenceFamilyPullback_comp {O : Type (u + 1)} [Category.{0} O]
    {π : O ⥤ FinPtd.{u + 1}} {B E W W' W'' : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
    {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} {ω'' : W'' ⟶ nerve (Operation π)}
    {β'' : W'' ⟶ B} (p : E ⟶ B ⊗ NFin.{u + 1}) {g : W' ⟶ W} {g' : W'' ⟶ W'} {g'' : W'' ⟶ W}
    (h : g' ≫ g = g'') (hω : g ≫ ω = ω') (hβ : g ≫ β = β') (hω' : g' ≫ ω' = ω'')
    (hβ' : g' ≫ β' = β'') (hω'' : g'' ≫ ω = ω'') (hβ'' : g'' ≫ β = β'') :
    correspondenceFamily.pullback p g hω hβ ≫ correspondenceFamily.pullback p g' hω' hβ' =
      correspondenceFamily.pullback p g'' hω'' hβ'' := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.2.1) ?_)) _ _
  change partPoints.map g' hω' x.1 ≫ partPoints.map g hω x.1 = partPoints.map g'' hω'' x.1
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation x.1)) (g := ω) ?_ ?_
  · simp only [partPoints.map, Category.assoc, pullback.lift_fst]
  · simp only [partPoints.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, h]

/-- Pullbacks of sheaves on spaces over the operations compose. -/
theorem sheafFamilyPullback_comp {k : Type u} [CommRing k] [Algebra ℚ k]
    {W W' W'' : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
    {a : W ⟶ animatedAlgebras k} {ω' : W' ⟶ nerve FactorisationOperation.{u + 1}}
    {a' : W' ⟶ animatedAlgebras k} {ω'' : W'' ⟶ nerve FactorisationOperation.{u + 1}}
    {a'' : W'' ⟶ animatedAlgebras k} {g : W' ⟶ W} {g' : W'' ⟶ W'} {g'' : W'' ⟶ W}
    (h : g' ≫ g = g'') (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hω' : g' ≫ ω' = ω'')
    (ha' : g' ≫ a' = a'') (hω'' : g'' ≫ ω = ω'') (ha'' : g'' ≫ a = a'') :
    sheafFamily.pullback g hω ha ≫ sheafFamily.pullback g' hω' ha' =
      sheafFamily.pullback g'' hω'' ha'' := by
  refine correspondenceFamilyPullback_comp _ ?_ _ _ _ _ _ _
  refine pullback.hom_ext (f := a) (g := toAnimated k) ?_ ?_
  · simp only [dgPointsOverMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, h]
  · simp only [dgPointsOverMap, Category.assoc, pullback.lift_snd]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W V : Prestack k} (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj)
  (τ : schemeDeRham X ⟶ V)

/-- **The twist fixes the sheaves pulled back from tuples.** -/
theorem representationPullback_twist :
    representationPullback X W ≫ representationFamily.twist X m τ = representationPullback X W :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (sheafFamilyPullback_comp (Over.w (representationTwist X m τ)) _ _ _ _ _ _))

/-- **A twist followed by a map that is the identity on tuples is the identity on tuples.** -/
theorem isIdentityOnTuples_twist_comp {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [IsAlgClosed k] [IsProper X.hom]
    {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsIdentityOnTuples S) :
    IsIdentityOnTuples (representationFamily.twist X m τ ≫ S) := by
  refine Eq.trans ?_ hS
  rw [Category.assoc, ← Category.assoc (representationPullback X W),
    representationPullback_twist]

/-- **Maps that preserve values and colimits compose.** -/
theorem preservesValuesAndColimits_comp {A B C S : SSet.{u + 1}} {p : A ⟶ S} {q : B ⟶ S}
    {r : C ⟶ S} {Φ : A ⟶ B} {Ψ : B ⟶ C} (hΦ : PreservesValuesAndColimits p q Φ)
    (hΨ : PreservesValuesAndColimits q r Ψ) : PreservesValuesAndColimits p r (Φ ≫ Ψ) := by
  obtain ⟨h₁, e₁, c₁⟩ := hΦ
  obtain ⟨h₂, e₂, c₂⟩ := hΨ
  refine ⟨by rw [Category.assoc, h₂, h₁], fun e he => e₂ _ (e₁ e he), fun s => ?_⟩
  have hcomp : fibreMap (Φ ≫ Ψ) (by rw [Category.assoc, h₂, h₁] : (Φ ≫ Ψ) ≫ r = p) s =
      fibreMap Φ h₁ s ≫ fibreMap Ψ h₂ s := by
    rw [← cancel_mono (fibre r s).ι, Straightening.fibreMap_ι, Category.assoc (fibreMap Φ h₁ s),
      Straightening.fibreMap_ι, Straightening.fibreMap_ι_assoc]
  rw [hcomp]
  exact fun K hK d c hc => (c₁ s K hK d c hc).comp fun c' hc' => c₂ s K hK _ c' hc'

end SatakeTheory

end
