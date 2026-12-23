import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Dual.Universal
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.CurveFibres
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.ClassifiedPowers
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.KernelMultiplicative
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.TransportedTorsorMap
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.CurveBundle

/-!
# A multiplicative kernel restricts to the Poincaré bundle

Let `W` be over the dual of the Jacobian of a pointed curve and carry the connection of a formal
section.  A line bundle on `Ŵ × A_dR` that is multiplicative for the addition of `A` and restricts
on the curve without its point to the universal local system restricts on `A × W` to the pullback
of the Poincaré bundle or to its inverse: both classes are multiplicative and agree on the curve
over every rational point, and the classes at torsors of a curve are the lines up to one sign.

See more: Laumon, *Transformation de Fourier généralisée*, §2; Milne, *Jacobian varieties*,
Section 6.

## Main results

* `LanglandsSpectral.RankOne.apply_along_whiskerRight`
* `LanglandsSpectral.RankOne.pullbackClass_reductionPair_eq_poincare`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat DeRhamCrystal
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass SheafClasses)
open DerivedGeometry.Prestack (QCoh IsLineBundle)
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement.RankOne
open ClassicalLanglands hiding associatedBundle
open SatakeTheory.RankOne.ClassicalLanglands
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open ClassicalLanglands.Picard (TwoChartCover)
open AlgebraicGeometry.Scheme.LineClass (along along_along along_one along_mul)
open scoped MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne _root_.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
  {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
  (hθ : ∀ Y, SSet.IsUniversalMapTo IsDerivedStack (θ.app Y))

variable
  {ψ : ∀ Y : (qcsSchemes k).FullSubcategory, Y.obj.left.LineClass →* SheafClasses (F.obj Y.obj)}
  (hψn : ∀ (Y Y' : (qcsSchemes k).FullSubcategory) (f : Y' ⟶ Y) (a : Y.obj.left.LineClass),
    ψ Y' (along f.hom a) = pullbackClass (F.map f.hom) (ψ Y a))
  {A W : (qcsSchemes k).FullSubcategory}
  {κ : SheafClasses (Prestack.prod (F.obj W.obj) (schemeDeRham A.obj))}
  {g : F.obj A.obj ⟶ schemeDeRham A.obj} (hg : IsReduction θ g)
  {a : (A ⊗ W).obj.left.LineClass}
  (ha : ψ (A ⊗ W) a = pullbackClass (reductionPair W.obj g) κ)

include hθ hψn hg ha in
/-- The class on a product is natural in the first scheme. -/
theorem apply_along_whiskerRight {A' : (qcsSchemes k).FullSubcategory} (h : A' ⟶ A)
    {g' : F.obj A'.obj ⟶ schemeDeRham A'.obj} (hg' : IsReduction θ g') :
    ψ (A' ⊗ W) (along (h.hom ▷ W.obj) a) =
      pullbackClass (reductionPair W.obj g')
        (pullbackClass (prodDeRhamMap (F.obj W.obj) h.hom) κ) := by
  refine (hψn (A ⊗ W) (A' ⊗ W) (h ▷ W) a).trans ?_
  rw [ha]
  exact pullbackClass_reductionPair_natural hθ h.hom hg hg' κ

section Kernel

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.Smooth k (LaurentPolynomial k)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} (C : TwoChartCover X.hom)
  {A : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor p 0).RepresentableBy A)

/-- **A multiplicative kernel restricting on the curve without its point to the universal local
system restricts to the Poincaré bundle or to its inverse.** -/
theorem pullbackClass_reductionPair_eq_poincare :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety A] [IsCommMonObj A] [Smooth A.hom]
      {D : Over (Spec (CommRingCat.of k))} {Pd : RigidifiedLineBundle η[A] D},
      IsDualAbelianVariety A D Pd →
    ∀ (φ : D ≅ A) {U : RigidifiedLineBundle p A}, (r.homEquiv (𝟙 A)).1 = Quotient.mk'' U →
      (∀ (T : Over (Spec (CommRingCat.of k))) (y : T ⟶ D),
        Nonempty ((Scheme.Modules.pullback (X ◁ (y ≫ φ.hom)).left).obj U.bundle.1 ≅
          (Scheme.Modules.pullback (Autoduality.curveMap r ▷ T).left).obj
            ((Scheme.Modules.pullback (A ◁ y).left).obj Pd.bundle.1))) →
    ∀ {W : Over (Spec (CommRingCat.of k))} [AlgebraicGeometry.IsReduced W.left]
      [LocallyOfFiniteType W.hom]
      (π : W ⟶ D) {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ W)} {e₀ : W ⟶ E.tot}
      {Φ : E.Addition e₀} {S : Φ.FormalSection}
      {P₀ : SchemeTorsor (multiplicativeGroup k) (X ⊗ W)}
      {m₀ : SchemeTorsor.MapOver (Autoduality.curveMap r ▷ W) P₀ E}
      {c : P₀.ConnectionAlongFst},
      Nonempty (E.characterLine ≅ (Scheme.Modules.pullback (A ◁ π).left).obj Pd.bundle.1) →
      e₀ ≫ E.proj = lift 1 (𝟙 _) → IsCurveConnection S m₀ c →
    ∀ {Z : Prestack k} {ζ : classifyingPoints k (LaurentPolynomial k) ⟶ Z.obj},
      IsClassifyingStack k (LaurentPolynomial k) ζ →
    ∀ {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
      {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _},
      (∀ Y, SSet.IsUniversalMapTo IsDerivedStack (θ.app Y)) →
    ∀ {a : F.obj W ⟶ localSystems X Z}
      {ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj}
      {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
      {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
      {f₁ : (schemeOrdinaryPoints k).obj W ⟶ (localSystems X Z).obj},
      constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
        Limits.pullback.fst (schemeDeRham X).obj.hom (𝟙 _) →
      AreNaturallyEquivalentOver Z.obj.hom
        (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k (LaurentPolynomial k)) ≫
          ψ).left ζ.left →
      IsClassifyingFamily (CategoryOfElements.π
        ((Scheme.schemePoints (CommRingCat.of k)).obj W)) (ReductionPoint.forget X) ψ ρ hρ
        (LanglandsStatement.classicalPointsMap X) (familyTorsors P₀ c) f₁ →
      AreNaturallyEquivalentOver (localSystems X Z).obj.hom (θ.app W ≫ a.hom).left f₁.left →
    ∀ L, Prestack.IsGeneratingLineBundle Z L →
    ∀ K : (QCoh (Prestack.prod (F.obj W) (schemeDeRham A)) : SSet.{u + 1}) _⦋0⦌,
      IsLineBundle _ K →
      pullbackClass (prodDeRhamMap (F.obj W) μ[A]) (sheafClass K) =
        pullbackClass (prodDeRhamMap (F.obj W) (fst A A)) (sheafClass K) *
          pullbackClass (prodDeRhamMap (F.obj W) (snd A A)) (sheafClass K) →
      (∀ {U₀ : Over (Spec (CommRingCat.of k))} (j : U₀ ⟶ X) [IsOpenImmersion j.left],
        Set.range j.left.base = {p.left.base (IsLocalRing.closedPoint k)}ᶜ →
        pullbackClass (prodDeRhamMap (F.obj W) (j ≫ Autoduality.curveMap r)) (sheafClass K) =
          pullbackClass (Prestack.prod.map a
            (ClassicalPrestack.deRhamMap (schemePrestackMap j) :
              schemeDeRham U₀ ⟶ schemeDeRham X)) (sheafClass (universalBundle L))) →
    ∀ ψc : ∀ Y : (qcsSchemes k).FullSubcategory,
        Y.obj.left.LineClass →* SheafClasses (F.obj Y.obj),
      (∀ Y, Function.Injective (ψc Y)) →
      (∀ (Y : (qcsSchemes k).FullSubcategory) (N : (QCoh (F.obj Y.obj) : SSet.{u + 1}) _⦋0⦌),
        IsLineBundle (F.obj Y.obj) N → ∃ b, ψc Y b = sheafClass N) →
      (∀ (Y Y' : (qcsSchemes k).FullSubcategory) (f : Y' ⟶ Y) (b : Y.obj.left.LineClass),
        ψc Y' (along f.hom b) = pullbackClass (F.map f.hom) (ψc Y b)) →
    ∀ (hA : qcsSchemes k A) (hW : qcsSchemes k W),
      let A₀ : (qcsSchemes k).FullSubcategory := ⟨A, hA⟩
      let Y : (qcsSchemes k).FullSubcategory := ⟨W, hW⟩
      let d : (A₀ ⊗ Y).obj.left.LineClass := along (A ◁ π) Pd.lineClass
      (∀ g : F.obj A ⟶ schemeDeRham A, IsReduction θ g →
        pullbackClass (reductionPair W g) (sheafClass K) = ψc (A₀ ⊗ Y) d) ∨
      ∀ g : F.obj A ⟶ schemeDeRham A, IsReduction θ g →
        pullbackClass (reductionPair W g) (sheafClass K) = ψc (A₀ ⊗ Y) d⁻¹ := by
  let := jacobianGrpObj C p r
  intro _ _ _ D Pd hPd φ U hU hφ W _ _ π E e₀ Φ S P₀ m₀ c hline he₀ hc Z ζ hζ F θ hθ a ψ ρ hρ f₁
    hρc hψ hf₁ ha L hL K hK hμ hf ψc hψi hψs hψn hA hW A₀ Y d
  have : IsProper X.hom := inferInstance
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  let X₀ : (qcsSchemes k).FullSubcategory := ⟨X, ⟨inferInstance, inferInstance⟩⟩
  let cm : X₀ ⟶ A₀ := ObjectProperty.homMk (Autoduality.curveMap r)
  -- the transported family and its classes
  obtain ⟨fT, hfT, hlines⟩ := exists_multiplicative_transportedFamily S he₀ hζ (hθ W) ψ hψ
  obtain ⟨hκl, hκm⟩ := hlines L hL.1
  let κ := pullbackClass fT (sheafClass L)
  have hκc : pullbackClass (prodDeRhamMap (F.obj W) (Autoduality.curveMap r)) κ =
      pullbackClass (Prestack.prod.map a (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) :=
    pullbackClass_transportedFamily_curve he₀ hc hζ.2.1 (hθ W) hρc hfT hf₁ ha L
  obtain ⟨β, hβ, hβn, hβ1⟩ := exists_classifiedClasses hθ hζ.2.1 hψi hψs hψn hL.1 (ψt := ψ)
  obtain ⟨n, hn, hβX⟩ := exists_sign_classifiedClasses hθ hζ hψ hψi hψn hL hβ hβn hβ1 X₀
    (ObjectProperty.homMk p)
  let a₀ := β (A₀ ⊗ Y) (Scheme.LineClass.mk _ E.isInvertible_characterLine)
  have hd : Scheme.LineClass.mk _ E.isInvertible_characterLine = d :=
    (Scheme.LineClass.mk_eq_mk_iff (hM := Pd.bundle.2.pullback _)).2 hline
  have ha₀ : ∀ g, IsReduction θ g → ψc (A₀ ⊗ Y) a₀ = pullbackClass (reductionPair W g) κ :=
    fun g hg => (hβ (A₀ ⊗ Y) E _ (isTorsorMap_reductionPair S he₀ hfT hg)).trans
      (Prestack.pullbackClass_pullbackClass _ _ _).symm
  -- the family on the curve
  let x₀ : (X₀ ⊗ Y).obj.left.LineClass := along (Autoduality.curveMap r ▷ W) d
  have hxσ : along (sectionAlong p W) x₀ = 1 := by
    have e : along (X ◁ (π ≫ φ.hom)) (Scheme.LineClass.mk U.bundle.1 U.bundle.2) = x₀ :=
      (Scheme.LineClass.mk_eq_mk_iff (hL := U.bundle.2.pullback _)
        (hM := (Pd.bundle.2.pullback _).pullback _)).2 (hφ W π)
    rw [← e, along_along, sectionAlong, lift_whiskerLeft, Category.id_comp]
    exact UniversalClass.along_lift_eq_one U _
  have hpow : ∀ (m : ℤ) {P Q : Over (Spec (CommRingCat.of k))} (h : P ⟶ Q)
      (b : Q.left.LineClass), along h (b ^ m) = along h b ^ m :=
    fun m _ _ h b => map_zpow (Scheme.LineClass.pullback h.left) b m
  have hslice : ∀ v : (X ⊗ 𝟙_ _).left.LineClass,
      β (X₀ ⊗ 𝟙_ _) v = v ^ n := fun v => by
    have hv : along (ρ_ X).hom (along (ρ_ X).inv v) = v := by
      rw [along_along, Iso.hom_inv_id]
      simp [Scheme.LineClass.along, Scheme.LineClass.pullback_id]
    rw [← hv]
    refine (hβn X₀ (X₀ ⊗ 𝟙_ _) (ρ_ X₀).hom _).trans ?_
    rw [hβX]
    exact hpow n _ _
  have hx₀ : β (X₀ ⊗ Y) x₀ = x₀ ^ n := by
    refine div_eq_one.1 (Scheme.LineClass.eq_one_of_forall_rational_point (X := X) (S := W) p _
      ?_ fun s => ?_)
    · let σ : Y ⟶ X₀ ⊗ Y := lift (toUnit Y ≫ ObjectProperty.homMk p) (𝟙 Y)
      have h := hβn (X₀ ⊗ Y) Y σ x₀
      refine (Scheme.LineClass.along_div _ _ _).trans ?_
      rw [hpow]
      change along σ.hom (β (X₀ ⊗ Y) x₀) / along σ.hom x₀ ^ n = 1
      have hσ : along σ.hom x₀ = 1 := hxσ
      rw [← h, hσ, hβ1, one_zpow, div_one]
    · let s' : 𝟙_ (qcsSchemes k).FullSubcategory ⟶ Y := ObjectProperty.homMk s
      refine (Scheme.LineClass.along_div _ _ _).trans ?_
      rw [hpow]
      change along (X₀ ◁ s').hom (β (X₀ ⊗ Y) x₀) / along (X₀ ◁ s').hom x₀ ^ n = 1
      rw [← hβn, hslice, div_self']
  obtain ⟨g₀, hg₀⟩ := exists_isReduction hθ A
  have hm₀ := along_mul_of_pullbackClass_prodDeRhamMap_mul hθ hψi hψn (A := A₀) (W := Y) hκm hg₀
    (ha₀ g₀ hg₀)
  have hn2 : n * n = 1 := by rcases hn with rfl | rfl <;> rfl
  have hq : a₀ ^ n = d := by
    refine lineClass_eq_of_multiplicative r hU hPd φ hφ ?_ π ?_
    · rw [hpow, hpow, hpow, hm₀, mul_zpow]
    · refine (hpow _ _ _).trans ?_
      have e : along (Autoduality.curveMap r ▷ W) a₀ = x₀ ^ n := by
        refine Eq.trans ?_ hx₀
        refine (hβn (A₀ ⊗ Y) (X₀ ⊗ Y) (cm ▷ Y) _).symm.trans ?_
        rw [hd]
        rfl
      rw [e, ← zpow_mul, hn2, zpow_one]
      rfl
  have hval : a₀ = d ^ n := by rw [← hq, ← zpow_mul, hn2, zpow_one]
  -- the kernel differs from the family by nothing
  have key : ∀ g, IsReduction θ g →
      pullbackClass (reductionPair W g) (sheafClass K) = ψc (A₀ ⊗ Y) a₀ := fun g hg => by
    obtain ⟨b, hb⟩ := hψs (A₀ ⊗ Y) _ (hK.pullback (reductionPair W g))
    replace hb : ψc (A₀ ⊗ Y) b = pullbackClass (reductionPair W g) (sheafClass K) :=
      hb.trans (Prestack.pullbackClass_sheafClass _ _).symm
    suffices hba : b / a₀ = 1 by rw [← hb, div_eq_one.1 hba]
    have hmb := along_mul_of_pullbackClass_prodDeRhamMap_mul hθ hψi hψn (A := A₀) (W := Y) hμ hg
      hb
    have hmq := (Scheme.LineClass.along_div (μ[A] ▷ W) b a₀).trans
      ((congrArg₂ (· / ·) hmb hm₀).trans ((div_mul_div_comm _ _ _ _).symm.trans
        (congrArg₂ (· * ·) (Scheme.LineClass.along_div (fst A A ▷ W) b a₀).symm
          (Scheme.LineClass.along_div (snd A A ▷ W) b a₀).symm)))
    refine eq_one_of_multiplicative_of_forall_fibre r hU hPd φ hφ hmq fun s => ?_
    let x : closedPoints X.left := ⟨p.left.base (IsLocalRing.closedPoint k), by
      have : IsClosedImmersion (p.left ≫ X.hom) := by
        rw [show p.left ≫ X.hom = 𝟙 _ from Over.w p]; infer_instance
      have : IsClosedImmersion p.left := IsClosedImmersion.of_comp _ X.hom
      let : Unique (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
        inferInstanceAs (Unique (PrimeSpectrum k))
      rw [mem_closedPoints_iff, Subsingleton.elim (IsLocalRing.closedPoint k) default,
        ← Set.range_unique]
      exact p.left.isClosedEmbedding.isClosed_range⟩
    let U₀ : (qcsSchemes k).FullSubcategory := ⟨openOver (punctured x), by
      have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
      have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
      exact ⟨inferInstanceAs (QuasiCompact ((punctured x).ι ≫ X.hom)),
        inferInstanceAs (IsSeparated ((punctured x).ι ≫ X.hom))⟩⟩
    let j : U₀ ⟶ X₀ := ObjectProperty.homMk (openι (punctured x))
    have : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion (punctured x).ι)
    obtain ⟨gU, hgU⟩ := exists_isReduction hθ U₀.obj
    obtain ⟨gX, hgX⟩ := exists_isReduction hθ X
    have hb' := apply_along_whiskerRight hθ hψn (A := A₀) (W := Y) hg hb (j ≫ cm) hgU
    have ha' := apply_along_whiskerRight hθ hψn (A := A₀) (W := Y) hg (ha₀ g hg) cm hgX
    have ha'' := apply_along_whiskerRight hθ hψn (A := X₀) (W := Y) hgX ha' j hgU
    have hj : along ((j.hom ≫ cm.hom) ▷ W) b = along ((j.hom ≫ cm.hom) ▷ W) a₀ := by
      apply hψi (U₀ ⊗ Y)
      refine hb'.trans (Eq.trans ?_ (ha''.symm.trans (congrArg _ ?_)))
      · refine congrArg _ ((hf j.hom (Scheme.Opens.range_ι _)).trans ?_)
        change _ = pullbackClass (prodDeRhamMap (F.obj W) j.hom)
          (pullbackClass (prodDeRhamMap (F.obj W) (Autoduality.curveMap r)) κ)
        rw [hκc, Prestack.pullbackClass_pullbackClass, prodDeRhamMap,
          DerivedGeometry.Prestack.prod.map_map,
          Category.id_comp, Category.comp_id]
      · rw [along_along, ← comp_whiskerRight]
        rfl
    refine along_eq_one_of_punctured r hU hPd φ hφ ?_ x (nonempty_punctured X.hom x)
      (fun q => congrArg _ (Subsingleton.elim (α := PrimeSpectrum k) _ _)) ?_
    · exact multiplicative_along s hmq
    · have e : (j.hom ▷ 𝟙_ _ ≫ Autoduality.curveMap r ▷ 𝟙_ _) ≫ A ◁ s =
          U₀.obj ◁ s ≫ (j.hom ≫ cm.hom) ▷ W := by
        rw [← comp_whiskerRight, ← whisker_exchange]
        rfl
      refine (along_along _ _ _).trans ((along_along _ _ _).trans ?_)
      refine (congrArg (fun m => along m (b / a₀)) e).trans ((along_along _ _ _).symm.trans ?_)
      rw [Scheme.LineClass.along_div]
      exact (congrArg _ (div_eq_one.2 hj)).trans (along_one _)
  rcases hn with rfl | rfl
  · exact Or.inl fun g hg => by rw [key g hg, hval, zpow_one]
  · exact Or.inr fun g hg => by rw [key g hg, hval, zpow_neg_one]

end Kernel

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
