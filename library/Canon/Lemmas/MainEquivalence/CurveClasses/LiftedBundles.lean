import Canon.Lemmas.MainEquivalence.CurveClasses.BorelWords
import Canon.Lemmas.MainEquivalence.CurveClasses.DegreeForms
import Canon.Lemmas.MainEquivalence.CurveClasses.EqualDegrees
import Canon.Lemmas.MainEquivalence.CurveClasses.InducedDegrees
import Canon.Lemmas.MainEquivalence.Groups.FiniteIndex
import Canon.Lemmas.MainEquivalence.Groups.RootLifts
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopIsom
import Canon.Lemmas.MainEquivalence.Uniformisation.PrescribedLoops

/-!
# Bundles lift along an isogeny by their degree

An isogeny of split reductive groups in characteristic zero is bijective on Lie algebras, and its
cocharacters form a subgroup of finite index. A bundle on a curve under the second group is induced
from the first one if a degree of it lies in this subgroup.

## Main results

* `SatakeTheory.MainEquivalence.IsDegree.exists_torsorMapAlong`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
  ClassicalLanglands HopfAlgebra LanglandsSpectral Opposite
open Multiplicative (ofAdd)
open LanglandsStatement (hopfGroup)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

/-- The image of a point of a torus. -/
theorem HopfAlgebra.CellDatum.comap_torusPoint {k : Type u} [Field k] {H H' : Type u} [CommRing H]
    [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {φ : H →ₐc[k] H'} {ι Λ Y Λ' : Type*}
    [AddCommGroup Λ] [AddCommGroup Y] [AddCommGroup Λ'] (D : CellDatum k H ι Λ Y)
    {τ : H' →ₐc[k] AddMonoidAlgebra k Λ'} {f : Λ →+ Λ'}
    (hf : ∀ a, τ (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (D.torus a)) {R : Type*}
    [CommRing R] [Algebra k R] (t : Multiplicative Λ' →* R) :
    Points.comap φ (torusPoint (τ : H' →ₐ[k] AddMonoidAlgebra k Λ') t) =
      D.tor (t.comp (AddMonoidHom.toMultiplicative f)) := by
  refine Points.toAlgHom_injective (AlgHom.ext fun a => ?_)
  have h : (AddMonoidAlgebra.lift k R Λ' t).comp (AddMonoidAlgebra.mapDomainBialgHom k f :
      AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k Λ') =
        AddMonoidAlgebra.lift k R Λ (t.comp (AddMonoidHom.toMultiplicative f)) :=
    algHom_ext_single fun χ => by simp
  have h₁ := DFunLike.congr_fun (Points.toAlgHom_ofAlgHom
    ((AddMonoidAlgebra.lift k R Λ' t).comp (τ : H' →ₐ[k] AddMonoidAlgebra k Λ'))) (φ a)
  have h₂ := DFunLike.congr_fun (Points.toAlgHom_ofAlgHom
    ((AddMonoidAlgebra.lift k R Λ (t.comp (AddMonoidHom.toMultiplicative f))).comp
      (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ))) a
  exact h₁.trans ((congrArg (AddMonoidAlgebra.lift k R Λ' t) (hf a)).trans
    ((DFunLike.congr_fun h (D.torus a)).trans h₂.symm))

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  {φ : H →ₐc[k] H'}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

/-- **A bundle is induced** if points of the first group make one of its rational frames regular. -/
theorem exists_torsorMapAlong_of_isLoop {s : RationalFrame X ⟨.of k k, T⟩}
    {γ : Place k (FunctionField X) → Points k H' (FunctionField X)} (hγ : {x | γ x ≠ 1}.Finite)
    (h : ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t),
      ∃ r : DiscFrame ht ⟨.of k k, T⟩, IsLoop s r (pointsMap k H (FunctionField.expansion ht)
        (Points.comap φ (γ (FunctionField.place x))))⁻¹) :
    ∃ T' : SchemeTorsor (hopfGroup k H') (X ⊗ (algSpec (.of k)).obj (op (.of k k))),
      Nonempty (TorsorMapAlong φ T' T) := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  have := CurveBridge.isIntegral X.hom
  have hp : Function.Injective (FunctionField.place (X := X)) := fun x y h =>
    Over.OverMorphism.ext (ext_of_apply_closedPoint_eq X.hom (Over.w x) (Over.w y)
      (congrArg Subtype.val (CurveBridge.toPlace_injective X.hom h)))
  choose t ht using fun x => LanglandsTheory.LoopFamilies.exists_uniformizer (X := X) x
  obtain ⟨T', s', h'⟩ := exists_forall_isLoop ht (H := H')
    (g := fun x => (pointsMap k H' (FunctionField.expansion (ht x)) (γ (FunctionField.place x)))⁻¹)
    ((hγ.preimage hp.injOn).subset fun x hx h => hx (by simp [h]))
  obtain ⟨T₁, ⟨w⟩⟩ := _root_.MainEquivalence.exists_torsorMapAlong φ T'
  obtain ⟨u, hu, -⟩ := exists_hom_of_isLoop (s'.along w) s fun x => by
    obtain ⟨r, hr⟩ := h (ht x)
    obtain ⟨r', hr'⟩ := h' x
    exact ⟨t x, ht x, r'.along w, r, _, hr'.along w, hr⟩
  have hm : u.torsor.hom ≫ T.proj = T₁.proj := by
    refine u.torsor.isPullback.w.trans ?_
    rw [hu]
    simp
  refine ⟨T', ⟨⟨w.hom ≫ u.torsor.hom, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, hm, w.hom_proj]
  · rw [← Category.assoc, w.act_hom, Category.assoc, u.torsor.act_hom, ← Category.assoc, comp_lift,
      lift_fst_assoc, Category.assoc, lift_snd]

variable [CharZero k] {ι Λ Y Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Y] [AddCommGroup Λ']
  {D : CellDatum k H ι Λ Y} {b : D.P.Base}

/-- **Bundles lift along an isogeny by their degree.** -/
theorem IsDegree.exists_torsorMapAlong [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ']
    [Module.Finite ℤ Λ'] (hφ : Function.Bijective (PointDerivation.map φ))
    {τ : H' →ₐc[k] AddMonoidAlgebra k Λ'} {f : Λ →+ Λ'}
    (hf : ∀ a, τ (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (D.torus a))
    (hf' : Function.Injective f) [Finite (Λ' ⧸ f.range)] {d : Λ' →+ ℤ}
    (hd : IsDegree b T (d.comp f)) :
    ∃ T' : SchemeTorsor (hopfGroup k H') (X ⊗ (algSpec (.of k)).obj (op (.of k k))),
      Nonempty (TorsorMapAlong φ T' T) := by
  classical
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  let F := FunctionField X
  obtain ⟨β, hβ, h⟩ := hd.exists_borelForm
  let o (x : Place k F) : Λ →+ ℤ :=
    { toFun χ := CurveField.ord x (β.torus x (ofAdd χ))
      map_zero' := by simp
      map_add' χ χ' := by
        have h0 (χ) : β.torus x χ ≠ 0 := ((β.torus x).toHomUnits χ).ne_zero
        rw [ofAdd_add, map_mul, CurveField.ord_mul x (h0 _) (h0 _)] }
  have ho (x) (hx : β.torus x = 1) : o x = 0 := AddMonoidHom.ext fun χ => by simp [o, hx]
  let δ : Place k F →₀ Λ →+ ℤ := Finsupp.onFinset β.finite_torus.toFinset o fun x hx =>
    β.finite_torus.mem_toFinset.2 fun h => hx (ho x h)
  let Q : AddSubgroup (Λ →+ ℤ) := (AddMonoidHom.compHom' f : (Λ' →+ ℤ) →+ Λ →+ ℤ).range
  have hQ : Q.FiniteIndex := by
    have := _root_.MainEquivalence.finite_quotient_range_dualMap hf'
    let E : (Λ →+ ℤ) ≃ₗ[ℤ] Λ →ₗ[ℤ] ℤ := addMonoidHomLequivInt ℤ
    let R := f.toIntLinearMap.dualMap.toAddMonoidHom.range.comap E.toAddEquiv.toAddMonoidHom
    have : R.FiniteIndex := AddSubgroup.finiteIndex_iff.2 <|
      (AddSubgroup.index_comap_of_surjective _ E.surjective).trans_ne
        AddSubgroup.index_ne_zero_of_finite
    exact AddSubgroup.finiteIndex_of_le (H := R) fun l ⟨m, hm⟩ =>
      ⟨m.toAddMonoidHom, AddMonoidHom.ext fun x => DFunLike.congr_fun hm x⟩
  have hδ : δ.sum (fun _ l => l) ∈ Q := by
    refine ⟨-d, AddMonoidHom.ext fun χ => ?_⟩
    have h₁ := DFunLike.congr_fun hβ χ
    have h₂ : β.degree χ = -∑ x ∈ β.finite_torus.toFinset, o x χ :=
      congrArg Neg.neg (finsum_eq_sum_of_support_subset _ fun x hx =>
        β.finite_torus.mem_toFinset.2 fun h => hx (DFunLike.congr_fun (ho x h) χ))
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddMonoidHom.finsetSum_apply]
    simpa using (neg_eq_iff_eq_neg.1 (h₂.symm.trans h₁)).symm
  obtain ⟨p, D', hD', hp⟩ := CurveField.exists_eq_add_principal hQ hδ
  choose e he using hD'
  have key (x : Place k F) : ∃ u : Points k H' F,
      (Points.comap φ u)⁻¹ * ((D.tor p)⁻¹ * β.point x) ∈ integralPoints k H x := by
    obtain ⟨n, hn⟩ := D.rootSubgroup_le_range_comap hφ _
      (D.inv_tor_mul_mul_mem_rootSubgroup p (β.unipotent_mem x))
    obtain ⟨z, hz⟩ := CurveField.exists_forall_ord_eq (Set.finite_singleton x) fun _ => 1
    let t : Multiplicative Λ' →* F := cocharacterPoint (e x).toIntLinearMap z
    refine ⟨n * torusPoint (τ : H' →ₐ[k] AddMonoidAlgebra k Λ') t, ?_⟩
    have h := D.inv_tor_mul_tor_mem_integralPoints (x := x)
      (t := p * t.comp (AddMonoidHom.toMultiplicative f)) (τ := β.torus x) fun χ => by
        have h0 (t : Multiplicative Λ →* F) : t χ ≠ 0 := (t.toHomUnits χ).ne_zero
        have h₁ : o x χ.toAdd = _ := hp x χ.toAdd
        have h₂ : CurveField.ord x (t (AddMonoidHom.toMultiplicative f χ)) = D' x χ.toAdd := by
          refine (congrArg _ (Units.val_zpow_eq_zpow_val z _)).trans
            ((CurveField.ord_zpow x _ _).trans ?_)
          rw [hz x rfl, mul_one, ← he]
          rfl
        rw [MonoidHom.mul_apply, CurveField.ord_mul x (h0 _) (h0 _)]
        exact (add_comm _ _).trans ((congrArg (· + _) h₂).trans h₁.symm)
    convert h using 1
    have h₁ : D.tor (p * t.comp (AddMonoidHom.toMultiplicative f)) = D.tor p * D.tor _ :=
      torusPoint_mul D.torus _ _
    rw [map_mul, hn, D.comap_torusPoint hf, h₁, CellDatum.BorelForm.point]
    group
  choose γ hγ using key
  let S : Set (Place k F) := {x | β.unipotent x ≠ 1} ∪ {x | β.torus x ≠ 1} ∪
    {x | ∃ a, (D.tor p).toAlgHom a ∉ x.ring}
  have hS : S.Finite := (β.finite_unipotent.union β.finite_torus).union
    (CurveField.finite_setOf_exists_notMem (D.tor p).toAlgHom)
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨q, hq⟩ := h (restriction C ⟨.of k k, T⟩)
  refine exists_torsorMapAlong_of_isLoop (s := .ofPoint _ (q.act (D.tor p)))
    (γ := fun x => if x ∈ S then γ x else 1) (hS.subset fun x hx => ?_) fun {x _} ht =>
      (isRegularAt_act_iff ht _).1 ?_
  · by_contra hxS
    exact hx (if_neg hxS)
  · rw [BunG.TwoChartTorsor.RationalPoint.act_act]
    refine (hq _).of_inv_mul_mem ?_
    rw [mul_inv_rev, mul_assoc]
    by_cases hx : FunctionField.place x ∈ S
    · rw [if_pos hx]
      exact hγ _
    · have h₁ : β.unipotent (FunctionField.place x) = 1 :=
        by_contra fun h => hx (Or.inl (Or.inl h))
      have h₂ : β.torus (FunctionField.place x) = 1 :=
        by_contra fun h => hx (Or.inl (Or.inr h))
      have h₃ : D.tor (1 : Multiplicative Λ →* F) = 1 := torusPoint_one _
      rw [if_neg hx, map_one, inv_one, one_mul, CellDatum.BorelForm.point, h₁, h₂, h₃, mul_one,
        mul_one]
      exact inv_mem (mem_integralPoints_of_forall fun a => by_contra fun h => hx (Or.inr ⟨a, h⟩))

end SatakeTheory.MainEquivalence

end
