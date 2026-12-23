import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourDetection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LocalColour
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RationalLineBundle
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ShiftStack
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.TrivialRoots
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ChainKernel
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SmallMappingSpaces

/-!
# The factors of the colours of characters are line bundles

On modifications of bundles of a torus that shift the degrees, the colour of a character acts on
untwisted crystals by a factor that comes from the curve.  There is such a modification at every
rational point, where the colour has homology in degree zero, so the factor is a line bundle.

## Main results

* `SatakeTheory.Tori.exists_tupleFunctor_obj_eq`: chains through every tuple over a domain;
* `SatakeTheory.Tori.exists_isLineBundle_of_factor`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.HeckeActionOperad CommDGAlgCat
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap)
open DerivedGeometry.Prestack (underlyingPullback pullbackClass sheafClass QCoh IsLineBundle
  dgPoints dgPointsMap valueTuple valueFunctor valueTuple_eq_pointValue)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory.Tori

section Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] {r : ℕ}
  (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] [Unique I] {ρ : ModuleOperation.{u + 1}}
  {l : I → Fin ρ.tgt.size} (h : IsStep l)

include h in
/-- **There is a chain through every tuple over a domain** that shifts the degrees as given. -/
theorem exists_tupleFunctor_obj_eq (n : Fin r → ℤ)
    (x : (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).obj) [IsDomain x.1] :
    ∃ a, ShiftsDegrees H f X ρ n a ∧ (ModuleFibre.tupleFunctor X (hopfGroup k H) ρ).obj a = x := by
  have : Algebra.FiniteType k H :=
    Algebra.FiniteType.equiv inferInstance (f : H ≃ₐ[k] AddMonoidAlgebra k (Fin r → ℤ)).symm
  have := flat_hopfGroup k H
  have := locallyOfFinitePresentation_hopfGroup k H
  let Q : BunPoint X (hopfGroup k H) := ⟨x.1, SchemeTorsor.trivial _ _⟩
  obtain ⟨m, e, he, hd⟩ := exists_degrees_cover (coordinate f) Q
  obtain ⟨i, hi⟩ : ∃ i, e i = 1 := by
    by_contra! hn
    refine zero_ne_one (α := x.1) (Eq.trans ?_ he.complete)
    exact (Finset.sum_eq_zero fun i _ =>
      ((IsIdempotentElem.iff_eq_zero_or_one.1 (he.idem i)).resolve_right (hn i))).symm
  obtain ⟨d, hd⟩ := hd i Q (𝟙 Q) hi
  let y : ((bunStack X (hopfGroup k H)).prod
      (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).obj :=
    ⟨Q, x, Iso.refl _, IsHomLift.map (ClassicalPrestack.base k).p (𝟙 _)⟩
  obtain ⟨a, ha, ⟨g⟩⟩ := exists_lastPair_hom f h n d (y := y) hd
  let F := curveFibre X (hopfGroup k H) ρ
  let ψ : F.p.obj a ⟶ x.1 := g.snd.1
  obtain ⟨b, φ, hφ⟩ := F.exists_lift a ψ
  have e₁ : F.p.obj b = x.1 := IsHomLift.codomain_eq F.p ψ φ
  have hmap : F.p.map φ ≫ eqToHom e₁ = ψ := by
    rw [IsHomLift.fac' F.p ψ φ]
    simp
  refine ⟨b, ha.of_hom f φ, Functor.Elements.ext _ _ e₁ ?_⟩
  refine (congrArg _ ((ModuleFibre.tupleFunctor X (hopfGroup k H) ρ).map φ).2.symm).trans
    ((Functor.map_comp_apply _ _ _ _).symm.trans (Eq.trans ?_ g.snd.2))
  exact congrArg (fun m => ((algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X _).map m _) hmap

end Chains

section Values

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  (hz : (dgPoints.algebra X).app _ z = algebraVertex R) {x y : (QCoh X : SSet.{u + 1}) _⦋0⦌}

include hz in
/-- Sheaves of one class have homology in the same degrees. -/
theorem homologyVanishes_value_of_sheafClass_eq (h : sheafClass x = sheafClass y) {n : ℤ}
    (hx : ∀ a, ((valueTuple X x z).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((valueTuple X y z).obj a).toDGModule.HomologyVanishes n := by
  have := Prestack.quasicategory_qcoh X
  obtain ⟨e⟩ := Prestack.sheafClass_eq_iff.1 h
  rw [valueTuple_eq_pointValue hz] at hx ⊢
  exact fun _ => homologyVanishes_moduleOf_of_iso ((valueFunctor hz).mapIso e) (hx 0)

omit [CharZero k] in
/-- Images of dg points along composites. -/
theorem dgPointsMap_comp_apply {Y Y' Y'' : Prestack k} (m : Y ⟶ Y') (m' : Y' ⟶ Y'')
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (dgPointsMap (m ≫ m')).app _ w = (dgPointsMap m').app _ ((dgPointsMap m).app _ w) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.dgPointsMap_comp m m') (op ⦋0⦌)) w

/-- The homology of a pullback at a dg point is that at its image. -/
theorem homologyVanishes_pullback_iff {Y Y' : Prestack k} (m : Y ⟶ Y')
    {q : (QCoh Y' : SSet.{u + 1}) _⦋0⦌} {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {z : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} (h : (dgPointsMap m).app _ w = z) {n : ℤ} :
    (∀ a, ((valueTuple Y ((underlyingPullback m).app _ q) w).obj a).toDGModule.HomologyVanishes
      n) ↔ ∀ a, ((valueTuple Y' q z).obj a).toDGModule.HomologyVanishes n := by
  subst h
  rw [Prestack.valueTuple_pullback]

/-- The homology of a pullback along the last of several maps of prestacks in groupoids, at the
image of a dg point. -/
theorem homologyVanishes_pullback_comp_iff {V A B C D : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ A.toBasedCategory) (G : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (J : B.toBasedCategory ⥤ᵇ C.toBasedCategory) (K : C.toBasedCategory ⥤ᵇ D.toBasedCategory)
    {q : (QCoh D.deRham : SSet.{u + 1}) _⦋0⦌} {w : (dgPoints V.deRham : SSet.{u + 1}) _⦋0⦌}
    {n : ℤ} :
    (∀ a, ((valueTuple C.deRham ((underlyingPullback (deRhamMap K)).app _ q)
      ((dgPointsMap (deRhamMap J)).app _ ((dgPointsMap (deRhamMap (F.comp G))).app _ w))).obj
        a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((valueTuple D.deRham q ((dgPointsMap (deRhamMap
        (F.comp (G.comp (J.comp K))))).app _ w)).obj a).toDGModule.HomologyVanishes n := by
  refine homologyVanishes_pullback_iff _ ?_
  rw [← dgPointsMap_comp_apply, ← dgPointsMap_comp_apply]
  exact congrArg (fun m => (dgPointsMap m).app _ w) (by simp only [Hecke.deRhamMap_comp,
    Category.assoc])

end Values

section Curve

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} (hT : Function.Injective P.torus) {μ : Λ →+ ℤ}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀}
  (hS : ∀ x, IsSimpleOfWeightAt P ⟨_, v₀, hv₀⟩ rfl x μ)
  {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {l : Fin r → ℤ}
  (hn : ∀ i, P.cocharacterHom μ (coordinate f i (.single 1 1)) =
    AddMonoidAlgebra.single (-l i) 1)

include hH hT hS hn in
/-- **The factor of the colour of a character is a line bundle on the curve.** -/
theorem exists_isLineBundle_of_factor
    {τ : Prestack.SheafClasses (tuplesDeRham X (ULift.{u} (Fin 1)))} (hu : IsUnit τ)
    (hτ : ∀ {V : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ (curveFibre X (hopfGroup k H)
        (mapOperation (colourAction.{u + 1} 0 fun _ => (0 : Fin 1)))).toBasedCategory),
      (∀ (v : V.obj) (d d' : Fin r → ℤ), Nontrivial (V.p.obj v) →
        HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj (F.obj v)) →
        HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj (F.obj v)) → d' = d + l) →
      pullbackClass (deRhamMap (F.comp ((trivialRoots t _).comp
        ((chainColour hG fun _ => (0 : Fin 1)).comp (discChain hL hG 1)))))
          (sheafClass (discSheaf hL hv₀)) =
      pullbackClass (deRhamMap (F.comp (ModuleFibre.tupleFunctor X _ _)) ≫ stackTuples X _ ≫
        tuplesDiagonal X fun _ => ULift.up (0 : Fin 1)) τ) :
    ∃ N, IsLineBundle _ N ∧ sheafClass N = τ := by
  obtain ⟨N, rfl⟩ := Prestack.exists_sheafClass_eq τ
  refine ⟨N, ?_, rfl⟩
  let W : ClassicalPrestack k := pointsStack X (ULift.{u} (Fin 1))
  let M : W.deRham ⟶ tuplesDeRham X (ULift.{u} (Fin 1)) :=
    stackTuples X (ULift.{u} (Fin 1)) ≫ tuplesDiagonal X fun _ => ULift.up (0 : Fin 1)
  let q := (underlyingPullback M).app _ N
  have hq : IsUnit (sheafClass q) := Prestack.pullbackClass_sheafClass M N ▸ hu.map _
  have key : IsLineBundle W.deRham q := by
    refine isLineBundle_of_forall_rational (fun x hx => ?_) hq fun z hz h => ?_
    · obtain ⟨a, φ, ha, hφ⟩ := (hasDescent_pointsStack X (ULift.{u} (Fin 1)) x hx).exists_point
      exact ⟨a, ⟨φ⟩, ha, isReduced_of_injective (W.p.map φ).hom.toRingHom hφ⟩
    let ρ := mapOperation (colourAction.{u + 1} 0 fun _ => (0 : Fin 1))
    let F := shiftInclusion H f X ρ l
    obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (CommAlgCat.of k k)
    let x : (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).obj := classicalPointAt z
    have : IsDomain x.1 := (CommAlgCat.algEquivOfIso
      (eqToIso (ClassicalPrestack.obj_classicalPointAt hz) ≪≫ ε.symm)).toMulEquiv.isDomain k
    obtain ⟨a, ha, hx⟩ := exists_tupleFunctor_obj_eq f (ρ := ρ) (isStep_oneLabel (0 : Fin 1)) l x
    obtain ⟨w, hw, hcw⟩ := exists_dgPoint_lift (F.comp (ModuleFibre.tupleFunctor X _ ρ)) z
      (w := ⟨a, ha⟩) hx
    have hwk : (dgPoints.algebra _).app _ w = algebraVertex (resolvedAlgebra (ofAlgebra k k)) :=
      (algebra_dgPointsMap _ w).symm.trans ((congrArg _ hw).trans hz)
    have h₁ := (homologyVanishes_pullback_iff M (q := N) (w := z) rfl).1 h
    have hτ' := hτ F fun v d d' hv hd hd' => by
      obtain ⟨d₀, h₀, h₀'⟩ := v.2
      obtain rfl := HasDegrees.eq hv h₀ hd
      exact (HasDegrees.eq hv h₀' hd').symm
    rw [Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass] at hτ'
    have h₂ := (homologyVanishes_pullback_iff _ rfl).1
      (homologyVanishes_value_of_sheafClass_eq hwk hτ'.symm
        ((homologyVanishes_pullback_iff _ (z := (dgPointsMap M).app _ z)
          ((dgPointsMap_comp_apply _ M w).trans (congrArg ((dgPointsMap M).app _) hw))).2 h₁))
    let y := (dgPointsMap (deRhamMap (F.comp (trivialRoots t ρ)))).app _ w
    have hy : (dgPoints.algebra _).app _ y = algebraVertex (resolvedAlgebra (ofAlgebra k k)) :=
      (algebra_dgPointsMap _ w).trans hwk
    have hyc : classicalPointAt y = (trivialRoots t ρ).obj a :=
      (classicalPointAt_dgPointsMap _ w).trans (congrArg (F.comp (trivialRoots t ρ)).obj hcw)
    obtain ⟨d, hd, hd'⟩ := ha
    refine not_homologyVanishes_colourSheaf hG hv₀ hH hT hS (isFieldAlgebra_resolvedAlgebra k) ε hy
      f hn (d := d + l) ?_ ?_ ?_
    · rw [hyc, show d + l + (fun i => -l i) = d from funext fun i => add_neg_cancel_right _ _]
      exact hd
    · rw [hyc]
      exact hd'
    · rw [colourSheaf_eq_pullback hL hG]
      exact (homologyVanishes_pullback_comp_iff F (trivialRoots t ρ) _ _).2 h₂
  have hM : M = stackTuples X (ULift.{u} (Fin 1)) := by
    have h : (fun _ => ULift.up 0 : ULift.{u} (Fin 1) → ULift.{u} (Fin 1)) = id :=
      funext fun _ => Subsingleton.elim _ _
    simp only [M, h, tuplesDiagonal_id, Category.comp_id]
  have : IsIso M := hM ▸ isIso_stackTuples X _
  have h := key.pullback (inv M)
  rwa [Prestack.underlyingPullback_underlyingPullback, IsIso.inv_hom_id,
    Prestack.underlyingPullback_id] at h

end Curve

end SatakeTheory.Tori

end
