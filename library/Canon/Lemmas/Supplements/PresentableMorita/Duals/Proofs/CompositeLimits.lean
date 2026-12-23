import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.ShortShapes
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesLimits
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.DeltaPowerEvaluation
import Canon.Lemmas.InfinityCat.Proofs.CompositeAlgebraColimits
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.AlgebraLimits
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra

/-!
# Limits of composite algebras of short shapes

Every algebra of a shape with sides `[0]` and `[1]` is composite, so composite algebras of such a
shape have the limits that the underlying infinity-category has.  They are computed place by place,
and restrictions keep them.  They are stated as colimits in the opposites.

## Main results

* `Supplements.hasColimitsOfShape_op_composites`
* `Supplements.preservesColimitsOfShape_op_restrAlg`
* `Supplements.preservesColimitsOfShape_op_compositeValue`
* `Supplements.hasUnderlyingLimits_deltaPower_one`: the first power of a symmetric monoidal
  infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat HigherCat.Bridge

noncomputable section

namespace Supplements

variable {K L X Y : SSet.{u}}

attribute [local instance] SSet.opFunctor_isEquivalence

/-- Limit cones, read in the opposites. -/
theorem exists_isColimitCocone_op [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y}
    (h : ∀ d : L ⟶ X, ∃ (c : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌), ι₁ ≫ c = d ∧ ι₀ ≫ c = const x ∧
      IsFinalCone c x ∧ IsFinalCone (c ≫ F) (F.app _ x)) (d : L.op ⟶ X.op) :
    ∃ (c : L.op ⊗ Δ[1] ⟶ X.op) (x : X.op _⦋0⦌), ι₀ ≫ c = d ∧ IsColimitCocone c x ∧
      IsColimitCocone (c ≫ opFunctor.map F) ((opFunctor.map F).app _ x) := by
  obtain ⟨c, x, h₁, h₀, hc, hF⟩ := h (opFunctor.preimage d)
  refine ⟨opCylinder L ≫ opFunctor.map c, opObjEquiv.symm x, ?_,
    (isFinalCone_iff_opCylinder h₀).1 hc, ?_⟩
  · rw [← Category.assoc, ι₀_opCylinder, ← Functor.map_comp, h₁, Functor.map_preimage]
  · rw [Category.assoc, ← Functor.map_comp]
    exact (isFinalCone_iff_opCylinder (x := F.app _ x)
      (by rw [← Category.assoc, h₀, const_comp])).1 hF

/-- Colimits in the opposite are limits. -/
theorem exists_isFinalCone_of_op [Quasicategory X] (h : HasColimitsOfShape L.op X.op)
    (d : L ⟶ X) : ∃ (c : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌),
      ι₁ ≫ c = d ∧ ι₀ ≫ c = const x ∧ IsFinalCone c x := by
  obtain ⟨c, x, hd, hc⟩ := h (opFunctor.map d)
  obtain ⟨z, rfl, rfl⟩ := exists_coconeCylinder_eq c x hd hc.1
  exact FoundationalLemmas.SigmaInfinity.exists_isFinalCone_of_coconeSpace d ⟨z, hc.sset⟩

section Composites

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I J : Fin n → SimplexCategory}

variable (L p) in
/-- The underlying infinity-category has limits of shape `L`. -/
abbrev HasUnderlyingLimits : Prop :=
  ∀ d : L ⟶ (deltaUnderlying n p : SSet.{u}), ∃ (h : L ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u}))
    (y : (deltaUnderlying n p : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const y ∧ IsFinalCone h y

/-- Composite algebras of short shapes have limits, computed place by place. -/
theorem exists_isFinalCone_composites (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hI : ∀ k, (I k).len ≤ 1) (hlim : HasUnderlyingLimits L p)
    (d : L ⟶ (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}))
      (x : (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) _⦋0⦌),
      ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x ∧
        ∀ k, IsFinalCone (h ≫ compositeValue p I k) ((compositeValue p I k).app _ x) :=
  exists_isFinalCone_algebras hp hlim (fun t ht => by
    simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    exact ⟨fun h => h.2.2.1, ComparisonTheorems.TCPresentation.isComposite_of_le_one hp hgood hI⟩) d

/-- A cone in a fibre is a limit cone if it is one in an equal fibre. -/
theorem isFinalCone_of_comp_fibre_ι_eq {X S : SSet.{u}} {q : X ⟶ S} {s s' : S _⦋0⦌}
    (hs : s = s') {c : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})} {x : (fibre q s : SSet.{u}) _⦋0⦌}
    {c' : L ⊗ Δ[1] ⟶ (fibre q s' : SSet.{u})} {x' : (fibre q s' : SSet.{u}) _⦋0⦌}
    (hc : c ≫ (fibre q s).ι = c' ≫ (fibre q s').ι) (hx : x.1 = x'.1) (h : IsFinalCone c x) :
    IsFinalCone c' x' := by
  subst hs
  obtain rfl := (cancel_mono (fibre q s).ι).1 hc
  obtain rfl := Subtype.ext hx
  exact h

/-- Restrictions of composite algebras are limits if the algebras are, place by place. -/
theorem isFinalCone_restrAlg (hp : IsDeltaMonoidal n p)
    (hP : PredStable p (DeltaAlg.IsComposite p)) (f : I ⟶ J)
    {h : L ⊗ Δ[1] ⟶ (predAlg p (DeltaAlg.IsComposite p) J : SSet.{u})}
    {x : (predAlg p (DeltaAlg.IsComposite p) J : SSet.{u}) _⦋0⦌}
    (hk : ∀ k, IsFinalCone (h ≫ compositeValue p J k) ((compositeValue p J k).app _ x)) :
    IsFinalCone (h ≫ restrAlg hP f) ((restrAlg hP f).app _ x) := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  refine isFinalCone_fullSections hp.isCoCartesianFibration fun b => ?_
  refine isFinalCone_of_comp_fibre_ι_eq ?_ ?_ ?_
    (hk (((NDelta.overFunctor.{u} n).map f).app _ b))
  · rfl
  · exact NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun t => rfl)
  · rfl

variable (hp : IsDeltaMonoidal n p)
  (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
  (hlim : HasUnderlyingLimits L p)

include hp hgood hlim

/-- **The opposites of the composite algebras of a short shape have colimits.** -/
theorem hasColimitsOfShape_op_composites (hI : ∀ k, (I k).len ≤ 1) :
    HasColimitsOfShape L.op (opFunctor.obj (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u})) := by
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  intro d
  obtain ⟨c, x, hd, hc, -⟩ := exists_isColimitCocone_op (F := 𝟙 _) (fun d => by
    obtain ⟨h, x, h₁, h₀, hh, -⟩ := exists_isFinalCone_composites hp hgood hI hlim d
    exact ⟨h, x, h₁, h₀, hh, by rwa [Category.comp_id]⟩) d
  exact ⟨c, x, hd, hc⟩

/-- **Restrictions of composite algebras between short shapes preserve them.** -/
theorem preservesColimitsOfShape_op_restrAlg (hP : PredStable p (DeltaAlg.IsComposite p))
    (hJ : ∀ k, (J k).len ≤ 1) (f : I ⟶ J) :
    PreservesColimitsOfShape L.op (opFunctor.map (restrAlg hP f)) := by
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have hq (I : Fin n → SimplexCategory) :
      Quasicategory (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory (opFunctor.obj (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u})) :=
    SSet.JoyalHorn.quasicategory_op
  exact preservesColimitsOfShape_of_exists _ (exists_isColimitCocone_op fun d => by
    obtain ⟨h, x, h₁, h₀, hh, hk⟩ := exists_isFinalCone_composites hp hgood hJ hlim d
    exact ⟨h, x, h₁, h₀, hh, isFinalCone_restrAlg hp hP f hk⟩)

/-- **The values of composite algebras of a short shape preserve them.** -/
theorem preservesColimitsOfShape_op_compositeValue (hI : ∀ k, (I k).len ≤ 1)
    (k : (NDelta.over.{u} I) _⦋0⦌) :
    PreservesColimitsOfShape L.op (opFunctor.map (compositeValue p I k)) := by
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have hq : Quasicategory (fibre p ((NDelta.overProj.{u} I).app _ k) : SSet.{u}) :=
    quasicategory_fibre p _
  have : Quasicategory (opFunctor.obj (fibre p ((NDelta.overProj.{u} I).app _ k) : SSet.{u})) :=
    SSet.JoyalHorn.quasicategory_op
  exact preservesColimitsOfShape_of_exists _ (exists_isColimitCocone_op fun d => by
    obtain ⟨h, x, h₁, h₀, hh, hk⟩ := exists_isFinalCone_composites hp hgood hI hlim d
    exact ⟨h, x, h₁, h₀, hh, hk k⟩)

end Composites

section Powers

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ}

/-- The infinity-category underlying the first power is equivalent to the given one. -/
theorem exists_isEquivalence_deltaUnderlying (hq : InfinityCat.IsSymmetricMonoidal q) :
    ∃ F : (deltaUnderlying n (deltaPower.proj q n (1 : ℕ)) : SSet.{u}) ⟶ (underlying q : SSet.{u}),
      IsEquivalence F := by
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} n)
  have hp := isDeltaMonoidal_of_isPullback_cut sq hq
  obtain ⟨e, he, hr⟩ :=
    exists_trivialFibration_deltaPower_one q hq.isCoCartesianFibration ⟨_, sq⟩
  rw [← he]
  obtain ⟨f, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have := hp.isCoCartesianFibration.1
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying n (pullback.snd q (NDelta.cut.{u} n)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  exact ⟨_, (FurtherNotions.isEquivalence_of_rlp
    (rlp_fibreComp hr (pullback.snd q (NDelta.cut.{u} n)) (NDelta.corolla n))).comp
      (isEquivalence_of_isIso_map f.hom)⟩

/-- The infinity-category underlying the first power has the limits that the given one has. -/
theorem hasUnderlyingLimits_deltaPower_one (hq : InfinityCat.IsSymmetricMonoidal q)
    (hV : HasColimitsOfShape L.op (opFunctor.obj (underlying q : SSet.{u}))) :
    HasUnderlyingLimits L (deltaPower.proj q n (1 : ℕ)) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨F, hF⟩ := exists_isEquivalence_deltaUnderlying (n := n) hq
  have := hF.1
  exact ComplementaryLemmas.CochainAlgebras.exists_isFinalCone_of_isEquivalence hF
    (exists_isFinalCone_of_op hV)

end Powers

end Supplements

end
