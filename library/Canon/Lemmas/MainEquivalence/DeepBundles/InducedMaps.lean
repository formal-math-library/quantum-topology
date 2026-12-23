import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.MainEquivalence.Chart.WeightZero
import Canon.Lemmas.MainEquivalence.DeepBundles.ContractedPairs
import Canon.Lemmas.MainEquivalence.DeepBundles.InductionSteps

/-!
# Maps of induced bundles

A map of bundles for a subgroup is determined by the map of the bundles that they induce. A map of
the induced bundles comes from one of the bundles for the subgroup if this is so for families on two
charts of the curve.

## Main results

* `MainEquivalence.inducedFunctor_map_injective`
* `MainEquivalence.exists_inducedFunctor_map_eq`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra TensorProduct
open LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace MainEquivalence

variable {k H H₁ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H₁]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {π : H →ₐc[k] H₁} [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]

/-- The restriction of a map to an induced bundle after a map of bundles. -/
theorem IsRestrictionAlong.map_hom_eq {F F' : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {b : BunPoint X ((Spec (.of H₁)).asOver (Spec (.of k)))} {A : Restriction C F}
    {A' : Restriction C F'} {B : Restriction C b} {g : F' ⟶ F}
    {m : F ⟶ (inducedFunctor X (groupMap π)).obj b}
    {m' : F' ⟶ (inducedFunctor X (groupMap π)).obj b}
    {κ : ChartFamily.MapAlong π ⟨F.algebra, A.family⟩ ⟨b.algebra, B.family⟩}
    {κ' : ChartFamily.MapAlong π ⟨F'.algebra, A'.family⟩ ⟨b.algebra, B.family⟩}
    (h : IsRestrictionAlong A B m κ) (h' : IsRestrictionAlong A' B m' κ') (hg : g ≫ m = m') :
    κ'.map.hom₀.toAlgHom = κ.map.hom₀.toAlgHom.comp (A'.hom A g).map₀ ∧
      κ'.map.hom₁.toAlgHom = κ.map.hom₁.toAlgHom.comp (A'.hom A g).map₁ := by
  subst hg
  obtain ⟨g₀, g₁⟩ := A'.hom_spec A g
  have hb {B₀ : Type u} [CommRing B₀] [Algebra k B₀] (a : F'.algebra ⊗[k] B₀) :
      Algebra.TensorProduct.map κ'.base.hom (AlgHom.id k B₀) a =
        Algebra.TensorProduct.map κ.base.hom (AlgHom.id k B₀)
          (Algebra.TensorProduct.map g.map.hom (AlgHom.id k B₀) a) := by
    rw [h'.base, h.base, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
    rfl
  have key {Z Z' : Over (Spec (CommRingCat.of k))} {p : Z ⟶ b.torsor.tot} {q : Z ⟶ Z'}
      {r : Z' ⟶ F.torsor.tot}
      (e : q ≫ r = p ≫ toInducedAlong (groupMap π) b.torsor ≫ m.torsor.hom) :
      p ≫ toInducedAlong (groupMap π) b.torsor ≫ (g ≫ m).torsor.hom = q ≫ r ≫ g.torsor.hom := by
    refine .trans ?_ ((congrArg (· ≫ g.torsor.hom) e.symm).trans (Category.assoc _ _ _))
    refine (congrArg (p ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  constructor
  · refine algHom_eq_of_isBaseChange A'.isRealisation.isBaseChange₀ (fun a ↦ ?_) ?_
    · refine (κ'.map.hom₀.map_algebraMap a).trans ((congrArg _ (hb a)).trans ?_)
      refine (κ.map.hom₀.map_algebraMap _).symm.trans (congrArg κ.map.hom₀.toAlgHom ?_)
      exact ((A'.hom A g).hom₀.map_algebraMap a).symm
    · refine h'.comm₀.trans ((key h.comm₀).trans ((congrArg (κ.map.hom₀.specMap ≫ ·) g₀.symm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ A'.map₀) (algHomEquivSpec_comp _ _)).symm)))
  · refine algHom_eq_of_isBaseChange A'.isRealisation.isBaseChange₁ (fun a ↦ ?_) ?_
    · refine (κ'.map.hom₁.map_algebraMap a).trans ((congrArg _ (hb a)).trans ?_)
      refine (κ.map.hom₁.map_algebraMap _).symm.trans (congrArg κ.map.hom₁.toAlgHom ?_)
      exact ((A'.hom A g).hom₁.map_algebraMap a).symm
    · refine h'.comm₁.trans ((key h.comm₁).trans ((congrArg (κ.map.hom₁.specMap ≫ ·) g₁.symm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ A'.map₁) (algHomEquivSpec_comp _ _)).symm)))

/-- **A map of bundles for a closed subgroup** is determined by the map of the induced bundles. -/
theorem inducedFunctor_map_injective (hπ : Function.Surjective π)
    {E E' : BunPoint X ((Spec (.of H₁)).asOver (Spec (.of k)))} {m n : E ⟶ E'}
    (h : (inducedFunctor X (groupMap π)).map m = (inducedFunctor X (groupMap π)).map n) :
    m = n := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let B := restriction C E
  let B' := restriction C E'
  obtain ⟨κ, hκ⟩ := exists_isRestrictionAlong
    (restriction C ((inducedFunctor X (groupMap π)).obj E)) B (𝟙 _)
  have e := (hκ.comp (B' := B') m).right_unique (h ▸ hκ.comp (B' := B') n)
  have hm : m.map = n.map := (congrArg BunPoint.Hom.map h :)
  obtain ⟨q, h₀, h₁⟩ := κ.exists_familyAlong_eq hκ.base
  have e₀ : (B.hom B' m).map₀ = (B.hom B' n).map₀ :=
    (AlgHom.cancel_right (h₀ ▸ q.hom₀.surjective_toAlgHom hπ)).1
      (congrArg (fun κ ↦ κ.map.hom₀.toAlgHom) e)
  have e₁ : (B.hom B' m).map₁ = (B.hom B' n).map₁ :=
    (AlgHom.cancel_right (h₁ ▸ q.hom₁.surjective_toAlgHom hπ)).1
      (congrArg (fun κ ↦ κ.map.hom₁.toAlgHom) e)
  exact SatakeTheory.CoarseFunctor.Presentation.Restriction.eq_of_maps_eq B B' hm
    (TwoChartTorsor.Hom.maps_ext (congrArg CommAlgCat.Hom.hom hm) (DFunLike.congr_fun e₀)
      (DFunLike.congr_fun e₁))

variable {H₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FinitePresentation k H₂]
  {σ : H₁ →ₐc[k] H₂} [IsAffineHom ((Spec (.of H₁)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H₁)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H₁)).asOver (Spec (CommRingCat.of k))).hom]
  {M M' : BunPoint X ((Spec (.of H₂)).asOver (Spec (.of k)))}

/-- **Maps of bundles that are induced in two steps** come from maps of the bundles of the first
step if this is so for families on two charts. -/
theorem exists_inducedFunctor_map_eq
    (φ : (inducedFunctor X (groupMap π)).obj ((inducedFunctor X (groupMap σ)).obj M) ⟶
      (inducedFunctor X (groupMap π)).obj ((inducedFunctor X (groupMap σ)).obj M'))
    (h : ∀ {f : M.algebra ⟶ M'.algebra} {W : TwoChartTorsor H₂ C.toTwoChartCurve M'.algebra}
      {T : TwoChartTorsor H C.toTwoChartCurve M'.algebra}
      {E : TwoChartTorsor H₁ C.toTwoChartCurve M'.algebra}
      (_ : TwoChartTorsor.Hom f.hom (restriction C M).family W) (e : FamilyAlong π T E)
      (_ : FamilyAlong σ E W) (r : FamilyAlong (σ.comp π) T (restriction C M').family),
      ∃ q : FamilyAlong σ E (restriction C M').family,
        q.hom₀.toAlgHom.comp e.hom₀.toAlgHom = r.hom₀.toAlgHom ∧
          q.hom₁.toAlgHom.comp e.hom₁.toAlgHom = r.hom₁.toAlgHom) :
    ∃ χ, (inducedFunctor X (groupMap π)).map χ = φ := by
  obtain ⟨W, w, z, -, hz, -, hφ⟩ := exists_iso_induced (groupMap π) φ
  obtain ⟨N, n, z', -, hz', -, -⟩ := exists_iso_induced (groupMap σ) w
  let E' := (inducedFunctor X (groupMap σ)).obj M'
  let A := restriction C ((inducedFunctor X (groupMap π)).obj E')
  let B := restriction C (⟨M'.algebra, W⟩ : BunPoint X ((Spec (.of H₁)).asOver (Spec (.of k))))
  let D := restriction C (⟨M'.algebra, N⟩ : BunPoint X ((Spec (.of H₂)).asOver (Spec (.of k))))
  let B' := restriction C E'
  let D' := restriction C M'
  obtain ⟨κ, hκ⟩ := exists_isRestrictionAlong A B z.hom
  obtain ⟨κ₁, hκ₁⟩ := exists_isRestrictionAlong B D z'.hom
  obtain ⟨κ', hκ'⟩ := exists_isRestrictionAlong A B' (𝟙 _)
  obtain ⟨κ₁', hκ₁'⟩ := exists_isRestrictionAlong B' D' (𝟙 _)
  obtain ⟨e, he₀, he₁⟩ := κ.exists_familyAlong_eq (hκ.base.trans hz)
  obtain ⟨q, hq₀, hq₁⟩ := κ₁.exists_familyAlong_eq (hκ₁.base.trans hz')
  obtain ⟨e', he₀', he₁'⟩ := κ'.exists_familyAlong_eq hκ'.base
  obtain ⟨q', hq₀', hq₁'⟩ := κ₁'.exists_familyAlong_eq hκ₁'.base
  obtain ⟨p, hp₀, hp₁⟩ := h ((restriction C M).hom D n) e q (e'.trans q')
  obtain ⟨χ, hχ⟩ := exists_isRestrictionAlong_of_mapAlong B D' (p.mapAlong (𝟙 _))
  obtain ⟨hχ₀, hχ₁⟩ := hκ₁'.map_hom_eq hχ (Category.comp_id χ)
  have hz : z.hom ≫ (inducedFunctor X (groupMap π)).map χ = 𝟙 _ := by
    refine (hκ.comp (B' := B') χ).left_unique ?_
    convert hκ' using 1
    refine ChartFamily.MapAlong.ext_of_eq ?_ ?_ ?_
    · exact (congrArg₂ (· ≫ ·) (hκ.base.trans hz) hχ.base.symm).trans hκ'.base.symm
    · refine q'.hom₀.toAlgHom_eq_of_comp_eq ?_
      exact (congrArg₂ AlgHom.comp ((congrArg (AlgHom.comp · _) hq₀').trans hχ₀.symm)
        he₀.symm).trans (hp₀.trans (congrArg q'.hom₀.toAlgHom.comp he₀'))
    · refine q'.hom₁.toAlgHom_eq_of_comp_eq ?_
      exact (congrArg₂ AlgHom.comp ((congrArg (AlgHom.comp · _) hq₁').trans hχ₁.symm)
        he₁.symm).trans (hp₁.trans (congrArg q'.hom₁.toAlgHom.comp he₁'))
  exact ⟨w ≫ χ, ((inducedFunctor X (groupMap π)).map_comp w χ).trans
    ((congrArg (· ≫ _) hφ.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (φ ≫ ·) hz).trans (Category.comp_id φ))))⟩

end MainEquivalence

end
