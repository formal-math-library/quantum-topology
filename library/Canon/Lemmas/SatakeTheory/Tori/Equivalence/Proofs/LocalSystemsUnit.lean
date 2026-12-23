import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.Proofs.CurvePointClass
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.DegreeZeroTwists
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.Detection
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.TransformUnit
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.UnitEndomorphisms
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusTransform

/-!
# The structure sheaf of the local systems of a torus

Let a functor of sheaves on the local systems of a torus keep global sections, the parts for
characters of the values of colours and the sheaf at a point.  Then the structure sheaf has a
universal morphism to its value, and this is invertible.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.exists_isIso_unit_localSystems`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat LanglandsStatement
  DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry ClassicalLanglands HopfAlgebra
  AlgebraicGeometry.TrivialisedTorsor LanglandsTheory LanglandsTheory.BunPicard LanglandsSpectral
  InfinityCat.SymmetricMonoidalInfinityCategory
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open LanglandsTheory.RanTuples (Labels)
open Limits (pullback.snd)

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup
  RK1.quasicategory_hoSheaves RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves
  RK1.hasZeroObject_hoSheaves RK1.additive_shift_hoSheaves RK1.pretriangulated_hoSheaves

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H Hd : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing Hd] [HopfAlgebra k Hd] {Z BG : Prestack k}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  {η : classifyingPoints k Hd ⟶ BG.obj} {r : ℕ} {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {D : OffDiagonal X (multiplicativeGroup k)}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
  {Λ : Type u} [AddCommGroup Λ]

omit [Quasicategory (DGAlgebra k)] in
/-- A class of degree two on the stack of line bundles, additive for tensor products and not zero
on the curve. -/
theorem exists_additiveClass (hD : Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine =
      (Autoduality.graphIdealClass (𝟙 X))⁻¹) :
    ∃ ε : LanglandsSpectral.unitSheaf (ClassicalPrestack.deRham (k := k) (picardPrestack X)) ⟶
        (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (picardPrestack X)))).obj
          ((LanglandsSpectral.unitSheaf (point k))⟦(2 : ℤ)⟧),
      RK1.pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
        (D.pointFunctor.comp (bunLineMap X))) ε ≠ 0 ∧
      ∀ m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
        HasTensorValues m →
        RK1.pointClassPullback (ClassicalPrestack.deRhamMap (k := k) m) ε =
          RK1.pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X)) ε +
            RK1.pointClassPullback
              (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)) ε := by
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  obtain ⟨x₀⟩ := RK1.nonempty_rationalPoint (X := X)
  obtain ⟨ε, -, hε, hε'⟩ := RK1.exists_evaluationClass x₀ _ (Iso.refl _) fun c hc =>
    CurveClasses.pointClassPullback_abelJacobi_ne_zero x₀ (hasPointValues_pointFunctor X hD)
      (Iso.refl _) c hc
  exact ⟨ε, hε, hε'⟩

/-- **The structure sheaf of the local systems of a torus** is isomorphic to its value under a
functor that keeps global sections, the parts for characters of the values of colours and the sheaf
at a point. -/
theorem exists_isIso_unit_localSystems
    -- the kernel of the torus
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    (hD : Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine =
      (Autoduality.graphIdealClass (𝟙 X))⁻¹) (hm : HasTensorValues m)
    (hm' : IsGroupTensorMap m) (hQ : HasPoincareLaws M (D.pointFunctor.comp (bunLineMap X)) m Q)
    (hW : IsPerfectArtinStack (localSystems X Z)) (hQ' : IsTransformKernel hq Q)
    (hη : IsClassifyingStack k Hd η) (ed : Hd ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {f : Fin r → (BG ⟶ Z)}
    (hf : ∀ i, IsInducedClassifyingMap (coordinate ed i) η ζ (f i)) {g : (SheafClasses Z)ˣ}
    (hg : g.val = sheafClass M) {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ} {b : Λ → Fin r → ℤ}
    (hψ : ∀ l, (ψ (.ofAdd l)).val = ∏ i, pullbackClass (f i) (g ^ b l i).val)
    (hb : Function.Surjective b)
    -- the values of colours
    {E R : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}} [InnerFibration q]
    {t : R ⟶ nerve FactorisationOperad.{u + 1}} [InnerFibration t] {col : E ⟶ R}
    (Y : ColourEmbedding q t col) {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
      fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0))} (hj : IsEquivalence j)
    {N : ∀ n, (QCoh (localSystemsWithTuples X BG (Labels n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd q (nerveMap LabelledOperator.relabel))
        ((fibre (nerveMap LabelledOperator.proj) _).ι.app _ (newLabels n))}
    (hN : ∀ n, IsEquivalence (N n))
    (h₀ : ∀ n, AreNaturallyEquivalent
      (j ≫ SectionFamily.pairValue (newLabels n) Y.restrict Y.restrict_comp)
      (underlyingPullback (forgetTuple X BG (Labels n)) ≫ N n))
    {E' : ∀ n, (QCoh (spreadPrestack X BG (Labels n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd t (nerveMap LabelledOperator.colours))
        ((fibre (nerveMap LabelledOperator.proj) _).ι.app _ (newLabels n))}
    (hE' : ∀ n, IsEquivalence (E' n))
    (h₁ : ∀ n, AreNaturallyEquivalent
      (underlyingPullback (restrictToTuple X BG (Labels n)) ≫ N n)
      (E' n ≫ fibreMap Y.orbit Y.orbit_comp _))
    {T : ∀ n, (QCoh (spreadPrestack X BG (Labels n)) : SSet.{u + 1}) ⊗
      (QCoh (spreadPrestack X BG (Labels n)) : SSet.{u + 1}) ⟶
        (QCoh (spreadPrestack X BG (Labels n)) : SSet.{u + 1})}
    (hT : ∀ n, (qcohMonoidal hq (spreadPrestack X BG (Labels n))).IsTensorProduct (T n))
    {V : ∀ n, (Labels n → Λ) → (QCoh (spreadPrestack X BG (Labels n)) : SSet.{u + 1}) _⦋0⦌}
    (hV : ∀ n l, sheafClass (V n l) = characterClass X ψ (Labels n) (.ofAdd l))
    {P : ∀ n, (Labels n → Λ) → ((⟨_, (hE' n).2.1⟩ : SSet.QCat.{u + 1}) ⟶
      underlyingQCat (qcohMonoidal hq (tuplesDeRham X (Labels n))))}
    (hP : ∀ n l, Nonempty (InfinityCat.Adjunction (twistedPullback hq (spreadProj X BG (Labels n))
      (T n) (V n l) ≫ ObjectProperty.homMk (E' n)) (P n l)))
    (hP' : ∀ {x y} (f : Edge x y), (∀ n l, IsInvertibleEdge (f.map (fibreMap Y.map Y.map_proj _ ≫
      SectionFamily.fibreValue (newLabels n) ≫ (P n l).hom))) → IsInvertibleEdge f)
    -- a functor that keeps global sections and these values
    {S : underlyingQCat (qcohMonoidal hq (localSystems X BG)) ⟶
      underlyingQCat (qcohMonoidal hq (point k))}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq (localSystems X BG))
      (isSymMonFunctor_pullback hq (toPoint (localSystems X BG)))) S)
    {Ψ : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hΨ : SSet.PreservesSmallColimits.{u} Ψ) (hΨS : AreNaturallyEquivalent (Ψ ≫ S.hom) S.hom)
    (hΨP : ∀ n l, AreNaturallyEquivalent (Ψ ≫ j ≫ fibreMap Y.map Y.map_proj _ ≫
      SectionFamily.fibreValue (newLabels n) ≫ (P n l).hom) (j ≫ fibreMap Y.map Y.map_proj _ ≫
        SectionFamily.fibreValue (newLabels n) ≫ (P n l).hom))
    -- the structure sheaf
    {O : hoFunctor.obj (QCoh (localSystems X BG) : SSet.{u + 1})}
    (hO : (hoPullback (toPoint (localSystems X BG))).obj (LanglandsSpectral.unitSheaf (point k)) =
      O)
    -- the sheaf at a point
    {w : point k ⟶ localSystems X BG} {K : hoFunctor.obj (QCoh (localSystems X BG) : SSet.{u + 1})}
    (θ : (hoPullback w).obj K ⟶ LanglandsSpectral.unitSheaf (point k))
    (hθ : ∀ N, Function.Bijective fun φ : N ⟶ K => (hoPullback w).map φ ≫ θ)
    (hK : Nonempty ((hoFunctor.map Ψ).toFunctor.obj K ≅ K)) :
    ∃ u : O ⟶ (hoFunctor.map Ψ).toFunctor.obj O, IsIso u ∧
      ∀ K, Function.Bijective fun v : O ⟶ K => u ≫ (hoFunctor.map Ψ).toFunctor.map v := by
  have hLS := isPerfectArtinStack_localSystems X hη ed
  -- the transform of the kernel
  obtain ⟨K', hK'⟩ := exists_sheafClass_eq (torusClass X f (coordinate e) (sheafClass Q))
  obtain ⟨c, hc⟩ := RK1.isUnit_sheafClass (isLineBundle_of_pairClass _ _ hQ.1 hK')
  have hc' := hc.trans hK'
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hLS
    (bunStack X (hopfGroup k H)).deRham
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct (qcohMonoidal hq
    (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham))
  obtain ⟨s⟩ := nonempty_pointToBase k
  have hΦ := isTransformKernel_torus hq hζ hW hQ.1 hQ' r hη ed e hf hK' adj hT₀
  -- its restrictions to twists of the trivial bundle
  choose a ha using fun t : Σ n, Labels.{u} n → Λ =>
    exists_pullbackClass_torusClass_eq_inv e hm hm' hQ f hg hψ (Labels t.1) t.2
  have hG (n : ℕ) (l : Labels.{u} n → Λ) := Y.isTransform_fibreValue_character
    (hC := (hE' n).2.1) hq (newLabels n) X (hN n) (h₀ n) (h₁ n) (hT n) (hV n l) (hP n l).some
  obtain ⟨h₂, h₃, h₄, v, h₅⟩ := exists_generators_unitSheaf X hη ed hO
  refine IsTransform.exists_isIso_unit hLS (c := c) ⟨G, adj, T₀, hT₀, K', hc.symm,
    areNaturallyEquivalent_refl _⟩ hΦ
    ((congrArg _ hc').trans (pullbackClass_torusClass_trivialBundle X hm hQ f (coordinate e) s))
    adjS a (G := fun t => j ≫ fibreMap Y.map Y.map_proj _ ≫
      SectionFamily.fibreValue (newLabels t.1) ≫ (P t.1 t.2).hom) (fun t => ?_)
    (fun f hf => hj.isInvertibleEdge_of_map f (hP' _ fun n l => hf ⟨n, l⟩)) hΨ hΨS
    (fun t => hΨP t.1 t.2) hO h₂ h₃ h₄ h₅ fun u hu x hx => ?_
  · rw [hc', ha]
    exact hG t.1 t.2
  · -- the universal morphism kills no morphism of degree minus one
    obtain ⟨ε, hε, hε'⟩ := exists_additiveClass hD
    choose z n b' l hz hb' hdet using
      exists_detectingTwists (k := k) hq hD e hm hm' hQ f hg hψ hb (Iso.refl _) (hε' m hm) hε
    refine IsTransform.eq_zero_of_comp_universal (k := k) hLS (c := c) ⟨G, adj, T₀, hT₀, K',
      hc.symm, areNaturallyEquivalent_refl _⟩ hΦ hΨ θ hθ hK b' (fun i t => ?_)
      (fun i t => hΨP _ (l i t)) (fun i => ClassicalPrestack.deRhamMap (k := k) (z i))
      (fun i s => ?_) (Iso.refl _) _ (fun i w τ => hdet i τ w) adjS hO h₃ h₅ hu hx
    · rw [hc', hb']
      exact hG _ (l i t)
    · rw [hc']
      exact hz i s

end SatakeTheory.Tori

end
