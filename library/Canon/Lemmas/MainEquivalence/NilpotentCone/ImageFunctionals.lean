import Canon.Lemmas.DerivedGeometry.SingularSupport.FieldCycles
import Canon.Lemmas.LanglandsSpectral.LS.BetaNaturality
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AnnihilatedImages

/-!
# Functionals that vanish on images of deformations

A functional on the classes of degree two of a smooth chart at a point with values in a field, onto
which the functions of the chart surject, annihilates the image of an affine smooth over `Y'` if it
is zero on the classes of the deformations that come from a point of `Y'`.

## Main results

* `LanglandsSpectral.exists_annihilatesImage_of_isImage`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

/-- A combination of tests is the test of one class. -/
theorem exists_shiftMap_eq {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}
    [Fact (IsSemifree R)] (G : FreeGenerators R) {K : CommAlgCat.{u} k} {θ : R.zeroHomology →ₐ[k] K}
    (hθ : Function.Surjective θ) (Λ : singularityFunctionals (θ : _ →+* K)) {V : Type u}
    [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
    [IsScalarTower k K V] (w : V) {n : ℕ}
    (g : Fin n → homCycles (differentials R) (DGModule.self R.obj) (-1)) (c : Fin n → K) :
    ∃ f, Λ.1 (homClass f) = ∑ l, c l * Λ.1 (homClass (g l)) ∧
      G.shiftMap θ (fun _ : Fin 1 ↦ f) (fun _ ↦ w) = G.shiftMap θ g fun l ↦ c l • w := by
  choose r hr using fun l ↦ hθ (c l)
  choose z hz using fun l ↦ (Ideal.Quotient.mk_surjective (r l) : ∃ z, toZeroHomology R z = r l)
  let f (l : Fin n) : homCycles (differentials R) (DGModule.self R.obj) (-1) :=
    ⟨(scalarCycle _ (z l)).1.comp (g l).1,
      comp_mem_homCycles (add_zero _) (scalarCycle _ (z l)).2 (g l).2⟩
  have hf (l) : homClass (f l) = r l • homClass (g l) := by
    rw [← hz]
    rfl
  refine ⟨∑ l, f l, ?_, hom_ext_apply fun a ↦ ?_⟩
  · refine (map_sum (Λ.1.comp (QuotientAddGroup.mk' _)) f _).trans
      (Finset.sum_congr rfl fun l _ ↦ ?_)
    exact (congrArg Λ.1 (hf l)).trans ((Λ.2 _ _).trans (congrArg (· * _) (hr l)))
  · rw [shiftMap_apply, shiftMap_apply, Fin.sum_univ_one]
    refine congrArg (fun y ↦ (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr y : TrivSqZeroExt K V)) ?_
    have h₁ : G.pointValue θ (∑ l, f l) a = ∑ l, G.pointValue θ (f l) a := by
      refine (congrArg (G.pointEval θ) ?_).trans (map_sum _ _ _)
      exact map_sum ((AddMonoidHom.eval (universalDerivation R a)).comp
        (homCycles (differentials R) (DGModule.self R.obj) (-1)).subtype) f _
    rw [h₁, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h₂ : G.pointValue θ (f l) a = G.pointValue θ (g l) a * c l := by
      refine (map_mul (G.pointEval θ) (z l).1 _).trans ((mul_comm _ _).trans (congrArg (_ * ·) ?_))
      exact (congrArg θ (G.classZero_coe (z l))).trans ((congrArg θ (hz l)).trans (hr l))
    rw [h₂, mul_smul]

/-- Deformations isomorphic to a pushforward are pushforwards. -/
theorem ShiftDeformation.IsPushforward.of_rel {k : Type u} [CommRing k] [Algebra ℚ k]
    {Y : Prestack k} {K : CommAlgCat.{u} k} {V : Type u} [AddCommGroup V] [Module k V] [Module K V]
    [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V] {σ : Y.points _⦋0⦌}
    {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj x.1.1 ⟶ hoObj σ}
    {T : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ squareZeroShift k K V 1}
    {d d' : ShiftDeformation K V σ} (hd : d.IsPushforward h T) (hd' : d.Rel d') :
    d'.IsPushforward h T :=
  (congrArg₂ d'.IsPushforward (Category.comp_id h) (Category.comp_id T)).mp
    (isPushforward_trans hd (𝟙 _) ((congrArg₂ (d'.IsPushforward (x := resolvedDGPoint d.point))
      (Category.comp_id d.map) (Category.comp_id _)).mpr hd'.isPushforward))

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k} {F : Y' ⟶ Y}
  {K : CommAlgCat.{u} k} {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌}
  {m : hoObj ((Hom.points F).app _ σ') ⟶ hoObj σ}

/-- **A functional that vanishes on the deformations of a point of `Y'`** annihilates the image of
an affine smooth over `Y'`. -/
theorem exists_annihilatesImage_of_isImage (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hK : IsField K)
    (hm : ∀ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (a : hoObj w.1.1 ⟶ hoObj ((Hom.points F).app _ σ'))
      (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K),
        dgPoints.IsEvaluationAlong a θ → dgPoints.IsEvaluationAlong (a ≫ m) θ)
    (x : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) {h : hoObj x.1.1.1 ⟶ hoObj σ}
    (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ x.1)).1)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x.1)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ) (hθ : Function.Surjective θ)
    (Λ : singularityFunctionals (θ : _ →+* K))
    (hΛ : ∀ f (d' : ShiftDeformation K (Fin 1 → K) σ') (d : ShiftDeformation K (Fin 1 → K) σ),
      d'.IsImage F m d → d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 ↦ f) fun _ ↦ 1) →
        Λ.1 (homClass f) = 0)
    (z : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌) {hz : hoObj z.1.1.1 ⟶ hoObj σ'}
    {θz : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ z.1)).1 →ₐ[k] K}
    (hhz : dgPoints.IsEvaluationAlong hz θz) :
    haveI : IsDomain K := IsField.isDomain hK
    ∃ (y' : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌)
      (e : SSet.Edge x.1 ((dgPointsMap F).app _ y'.1))
      (φ : (algebraOf ((dgPoints.algebra Y).app _ x.1)).1 ⟶
        (algebraOf ((dgPoints.algebra Y').app _ y'.1)).1)
      (q : PrimeSpectrum (zeroHomology (algebraOf ((dgPoints.algebra Y').app _ y'.1)).1)),
      (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge ∧
        AnnihilatesImageAt φ (functionalPoint (θ : _ →+* K) Λ) q := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨w, φ, E, h', θ', hE, hh', hEh⟩ :=
    exists_chart_over_chart hT hm x h z hhz
  obtain rfl := eq_of_isEvaluationAlong (x := x.1) hh (isEvaluationAlong_comp_map E hE hEh hh' hm)
  obtain ⟨G'⟩ := FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra Y').app _ w.1)).2
  have : IsDomain K := IsField.isDomain hK
  refine ⟨w, E, φ, _, hE.symm, annihilatesImage_functionalPoint hK
    (θ' : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ w.1)).1 →+* K) rfl Λ
    fun n b ξ ξ' hb => ?_⟩
  obtain ⟨g, g', hg, rfl, hval⟩ := exists_isImageValues_of_isRelatedCombination G G' φ hb
  obtain ⟨d', d, D, -, hd, hD, hdD⟩ := exists_isImage_combination E hE hEh hh' hm G G' b g g' hval
  obtain ⟨f, hf, hGf⟩ := exists_shiftMap_eq G hθ Λ (1 : Fin 1 → K) g fun l ↦
    θ' (CommDGAlgCat.toZeroHomology _ (b l))
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans (hf.symm.trans (hΛ f d' D ?_ (hGf ▸ hD)))
  · exact congrArg (_ * Λ.1 ·) (hg l).symm
  · exact hd.of_rel hdD

end LanglandsSpectral

end
