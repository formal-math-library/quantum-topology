import Canon.Lemmas.MainEquivalence.Deformations.SliceMaps
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ShiftDerivedPoint
import Canon.Lemmas.MainEquivalence.NilpotentCone.Proofs.ParabolicFunctionals
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.AttractorSystem
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.VanishingTraces

/-!
# Functionals that vanish with the traces of a nilpotent section

Let `s` be a section of the coadjoint bundle on `X` at a local system `σ`, nilpotent at a point. A
functional on the singularities at `σ` that vanishes on all deformations on which the traces of `s`
vanish is a point of the global nilpotent cone: the traces of `s` vanish on the deformations of a
reduction of `σ` to a parabolic subgroup.

## Main results

* `SatakeTheory.MainEquivalence.functionalPoint_mem_nilpotentSupport_of_traces`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack CommDGAlgCat
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori SatakeTheory.CoarseFunctor HopfAlgebra
  _root_.MainEquivalence SatakeTheory.Parabolic

noncomputable section

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : CommAlgCat.{u} k} {Y Y' : Prestack k}

/-- Evaluations in the ground ring do not see maps of points. -/
theorem isEvaluationAlong_comp_of_surjective (hK : Function.Surjective (algebraMap k K))
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {σ τ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = constantVertex K) {a : hoObj w.1.1 ⟶ hoObj τ} (m : hoObj τ ⟶ hoObj σ)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (h : dgPoints.IsEvaluationAlong a θ) : dgPoints.IsEvaluationAlong (a ≫ m) θ := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨hτ, -⟩ := id h
  refine (isEvaluationAlong_iff hσ).2 fun z => ?_
  have h₁ := (isEvaluationAlong_iff hτ).1 h z
  obtain ⟨r, hr⟩ := hK (θ z)
  let R := pointRingFunctor (animatedAlgebras.piZero k) Y.proj
  refine (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (R.map_comp a m)) _).trans
    ((congrArg (R.map m).hom h₁).trans ?_)
  rw [← hr]
  exact (congrArg (R.map m).hom ((constantEquiv hτ).commutes r)).trans
    (((R.map m).hom.commutes r).trans ((constantEquiv hσ).commutes r).symm)

variable {F : Y' ⟶ Y} {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V]
  [IsCentralScalar K V] [IsScalarTower k K V]

/-- The image of a deformation lies over an isomorphic point. -/
theorem exists_iso_of_isImage {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌}
    {m : hoObj ((Hom.points F).app _ σ') ⟶ hoObj σ} {d' : ShiftDeformation K V σ'}
    {d : ShiftDeformation K V σ} (h : d'.IsImage F m d) :
    ∃ g : hoObj ((Hom.points F).app _ (resolvedDGPoint d'.point).1.1) ⟶
      hoObj (resolvedDGPoint d.point).1.1,
      IsIso g ∧ g ≫ d.map = imageClass (Hom.points F) d'.map ≫ m := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  obtain ⟨φ, g, hφ, hg, hgd⟩ := h
  have h₀ : IsHomologyBijective (resolutionProj (squareZeroShift k K V 1)) :=
    isHomologyBijective_resolutionProj fun i hi =>
      (Submodule.eq_bot_iff _).2 (eq_zero_of_neg_shift i hi)
  have h₁ : IsHomologyBijective φ := h₀.of_trans (hφ.symm ▸ h₀)
  have := quasicategory_dgAlgebra k
  have h₂ : (animatedAlgebras k).IsInvertibleEdge (Y.proj.app _ g.edge) := by
    rw [hg]
    exact (isInvertibleEdge_iff_edge _).1 ((h₁.isInvertibleEdge_algebraEdge
      (S := resolvedAlgebra _)).map (toAnimated k))
  exact ⟨edgeClass g, (isInvertibleEdge_iff_isIso_class g).1 ((isInvertibleEdge_iff_edge _).2
    (Y.property.isInvertibleEdge_of_map h₂)), hgd⟩

end Points

attribute [local instance] FreeGenerators.order preadditiveColours

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor BG : SSet.{u + 1})}

/-- **A functional that vanishes where the traces of a nilpotent section do** is a point of the
global nilpotent cone. -/
theorem functionalPoint_mem_nilpotentSupport_of_traces (hH : IsReductive k H)
    (hη : IsClassifyingStack k H η) (hG : IsRealisation η G) {K : CommAlgCat.{u} k}
    (hK : IsField K) (hKb : Function.Bijective (algebraMap k K))
    {σ : (localSystems X BG).points _⦋0⦌}
    (hσ : (localSystems X BG).proj.app (op ⦋0⦌) σ = constantVertex K)
    (s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map (pointSlice.toBase _ σ) (𝟙 _) ≫
      universalMap X BG)).obj (hG.sheaves.obj (coadjointComodule k H)))
    {x : point k ⟶ prod (pointSlice (localSystems X BG) σ) (schemeDeRham X)}
    (hs : ∀ {V : FDComod.{u, u} k H} (t : coadjointComodule k H ⊗ V ⟶ V),
      IsNilpotent (End.of ((pullbackColourMap hm x).map (sectionMap (W := hG.sheaves ⋙
        pullbackColourMap hm (prod.map (pointSlice.toBase _ σ) (𝟙 _) ≫ universalMap X BG)) s t))))
    (y : (smoothPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) {h : hoObj y.1.1.1 ⟶ hoObj σ}
    (F : FreeGenerators (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ) (hθ : Function.Surjective θ)
    (Λ : singularityFunctionals
      (θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1 →+* K))
    (hΛ : ∀ g (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward h (F.shiftMap θ (fun _ : Fin 1 ↦ g) fun _ ↦ 1) →
        (∀ e : SSet.Edge (resolvedDGPoint d.point).1.1 σ, edgeClass e = d.map →
          TracesVanishOn hm hG s (pointSlice.toBase _ (resolvedDGPoint d.point).1.1)
            (altSlice.edgeVertex _ e)) → Λ.1 (homClass g) = 0) :
    haveI : IsDomain K := IsField.isDomain hK
    functionalPoint (θ : zeroHomology
      (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1 →+* K) Λ ∈
        nilpotentSupport X H η y := by
  have := pointSlice.quasicategory_base (localSystems X BG)
  have := animatedAlgebras.quasicategory k
  have hK₀ : IsStronglyInitial (constantVertex K) := isStronglyInitial_constantVertex hKb
  obtain ⟨H', _, _, π, hπ, BP, η', hη', f, hf, τ, hτ, v, hv, hvan⟩ := exists_parabolic_traces hm hH
    hη hG (S := pointSlice (localSystems X BG) σ) (HomInitial.isStronglyInitial_identity σ) hKb
    ((proj_identityPoint _ σ).trans hσ) (pointSlice.leftFibrations_points _ σ) s hs
  have h₁ : (Hom.points (pointSlice.toBase _ σ)).app _ ((Hom.points v).app _
      (pointSlice.identityPoint _ τ)) = (Hom.points (localSystemsMap X f)).app _ τ :=
    (congrArg (fun g : pointSlice (localSystems X BP) τ ⟶ localSystems X BG =>
      (Hom.points g).app _ (pointSlice.identityPoint _ τ)) hv).trans
        (congrArg ((Hom.points (localSystemsMap X f)).app _) (pointSlice.toBase_identityPoint _ τ))
  have h₂ : (localSystems X BG).proj.app _ ((Hom.points (localSystemsMap X f)).app _ τ) =
      constantVertex K :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (localSystemsMap X f)) _)
      τ).trans hτ
  obtain ⟨b⟩ := (HomInitial.isStronglyInitial_identity σ).nonempty_edge
    ((Hom.points v).app _ (pointSlice.identityPoint _ τ))
  let β : hoObj (pointSlice.identityPoint _ σ) ⟶
    hoObj ((Hom.points v).app _ (pointSlice.identityPoint _ τ)) := edgeClass b
  let c : hoObj σ ⟶ hoObj ((Hom.points (localSystemsMap X f)).app _ τ) :=
    eqToHom (congrArg hoObj (pointSlice.toBase_identityPoint _ σ)).symm ≫
      imageClass (Hom.points (pointSlice.toBase _ σ)) β ≫ eqToHom (congrArg hoObj h₁)
  have hβ : imageClass (Hom.points (pointSlice.toBase _ σ)) β ≫ eqToHom (congrArg hoObj h₁) =
      eqToHom (congrArg hoObj (pointSlice.toBase_identityPoint _ σ)) ≫ c :=
    (eqToHom_comp_iff _ _ _).1 rfl
  have hσK := (congrArg IsStronglyInitial hσ).mpr hK₀
  have hτK := (congrArg IsStronglyInitial hτ).mpr hK₀
  have : IsIso c := isIso_of_isStronglyInitial_base (localSystems X BG).property hσK
    ((congrArg IsStronglyInitial h₂).mpr hK₀) c
  refine functionalPoint_mem_nilpotentSupport hH hη hπ hη' hf hK hτ (m := inv c)
    (fun w a θ h => isEvaluationAlong_comp_of_surjective hKb.2 hσ (inv c) h) y F hh hθ Λ
      fun g d' d hd hp => hΛ g d hp fun e he => ?_
  intro u hu hu' L κ
  obtain ⟨g₀, _, hg₀⟩ := exists_iso_of_isImage hd
  have h₃ : g₀ ≫ edgeClass e ≫ c = imageClass (Hom.points (localSystemsMap X f)) d'.map :=
    (congrArg (fun t => g₀ ≫ t ≫ c) he).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c) hg₀).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsIso.inv_hom_id c)).trans (Category.comp_id _)))))
  obtain ⟨ι', r, q, h₄, h₅, h₆, h₇, h₈, j, y', hj⟩ :=
    exists_slice_maps (F := localSystemsMap X f) hσK hτK e hu hu' β h₁ hβ h₃
  have h₉ : 𝟙 (pointSlice (localSystems X BP) τ) ≫ pointSlice.toBase _ τ =
      ι' ≫ pointSlice.toBase _ (resolvedDGPoint d'.point).1.1 := (Category.id_comp _).trans h₄.symm
  have h₁₀ : (𝟙 _ ≫ v) ≫ pointSlice.toBase _ σ =
      ι' ≫ pointSlice.toBase _ (resolvedDGPoint d'.point).1.1 ≫ localSystemsMap X f := by
    rw [Category.id_comp, hv, ← h₄, Category.assoc]
  intro V
  refine tracesVanish_of_isEquivalence hm hG s (pointSlice.leftFibrations_points _ σ) hu h₁₀ h₇ h₅
    h₈ h₆ (HomInitial.isStronglyInitial_identity τ) j hj (fun κ' V t Y _ => ?_) κ
  exact hvan h₉ κ' t Y

end SatakeTheory.MainEquivalence
