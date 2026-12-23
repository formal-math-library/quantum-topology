import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairFactorKunneth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightLineReadings
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightPairDegrees

/-!
# The weights at the origin of a family on the line

Let a module over a level be, on an open part, the direct image of the product of two levels by a
family of sums. When the classes of the two levels live in degrees of one parity each, a class of it
which at a point of the open part reads as products of weights of sum `w` or of degree above it
restricts at another fibre to classes that die on the closures of the other semi-infinite orbits of
at most the degree of `w`. On the product of a level with the line this applies to the origin.

## Main results

* `LanglandsSatake.comp_comp_eq_zero_of_puncturedFamily`
* `LanglandsSatake.comp_comp_eq_zero_of_lineFamily`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison HopfAlgebra
  LanglandsStatement

open scoped TensorProduct DirectSum Polynomial

open Polynomial (X C)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra HasDerivedCategory.standard
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

/-- Gysin maps pass a morphism of the fibre to the slice. -/
theorem gysinClass_comp_mk₀_of_eq {C D : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    [Category D] [Abelian D] [HasExt.{w'} D] (J : C ⥤ D) [J.Additive] [PreservesFiniteLimits J]
    [PreservesFiniteColimits J] {O L K : D} {Z M M' : C} {c : ℕ} (γ : Ext O (J.obj Z) c)
    (g : M ⟶ M') (n : ℕ) (y : Ext Z M n) (ξ : Ext O L n) (l : Ext L K c) (θ : K ⟶ J.obj M)
    (h : gysinClass J γ (add_comm c n) y = ξ.comp (l.comp (Ext.mk₀ θ) (add_zero c)) rfl) :
    gysinClass J γ (add_comm c n) (y.comp (Ext.mk₀ g) (add_zero n)) =
      ξ.comp (l.comp (Ext.mk₀ (θ ≫ J.map g)) (add_zero c)) rfl := by
  rw [gysinClass, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero]
  rw [gysinClass] at h
  rw [h]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H)
  {ρ : MatrixRealisation k H} {P : BorelTorus k H Λ}
  (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {a b c : ℕ}
  [Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom]
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
  (hA : ρ.IsSatakeModule P a A) (hB : ρ.IsSatakeModule P c B)
  (hpair : Function.Bijective
      (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
        (levelClasses (ρ.latticeAmbient a k) (M := A))
        (levelClasses (ρ.latticeAmbient c k) (M := B)))) {rA rB : ℤ}
  (hparA : ∀ e, (totalPointPushforwardGrading (ρ.latticeAmbient a k)).part A e ≠ ⊥ →
    Even (e - rA))
  (hparB : ∀ e, (totalPointPushforwardGrading (ρ.latticeAmbient c k)).part B e ≠ ⊥ →
    Even (e - rB))
  (σ₀ : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ ρ.latticeAmbient b k)
  [IsClosedImmersion σ₀.left]
  [PreservesFiniteLimits (pushforwardDModule σ₀)] [PreservesFiniteColimits (pushforwardDModule σ₀)]
  (γσ : ∀ d, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj
    (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj
      (structureModule (ρ.latticeAmbient a k))).obj (structureModule (ρ.latticeAmbient c k)))) d)
  (hγσ : ∀ M, Function.Bijective fun x : ∀ i,
      Ext (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj
      (structureModule (ρ.latticeAmbient a k))).obj (structureModule (ρ.latticeAmbient c k))) M i =>
        gradedComp γσ (LanglandsSatake.gradedMap (pushforwardDModule σ₀) x))
  (hγσd : ∀ m : ℕ, gradedPost γσ ((pushforwardDModule σ₀).map ((clopenProjection
      (differentialOperatorSheaf (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))
      (isClosed_dimensionLocus' (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) m)).app _)) ∈
    degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient b k)) _)

section Punctured

variable {R : Type u} [CommRing R] [Algebra k R]
  [Smooth ((ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R).hom]
  {T V : Over (Spec (CommRingCat.of k))} [Smooth T.hom] [Smooth V.hom]
  (p : T ⟶ ρ.latticeAmbient b k) [SmoothOfRelativeDimension 1 p.left]
  {D : T.left.Opens} (hD : ∀ W, IsAffineOpen W → IsAffineOpen (D ⊓ W))
  (j : V ⟶ T) [IsOpenImmersion j.left] (hj : j.left.opensRange = D)
  (σ : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R ⟶ V)
  [IsClosedImmersion σ.left]
  (hsum : ∀ l m : Λ →+ ℤ, (σ ≫ j ≫ p).left ⁻¹ᵁ flagOpen hG F b (l + m) ≤
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).left ⁻¹ᵁ
      pairFlagOpen hG F l m)
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]
  [PreservesFiniteLimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  [PreservesFiniteColimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  {L : SheafOfModules.{u} (differentialOperatorSheaf T)}
  (φ : (restrictDModules j).obj L ≅ (modulePullback prod.fst ⋙ pushforwardDModule σ).obj
    (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B))
  (γ : ∀ d, Ext ((restrictDModules j).obj (structureModule T)) ((modulePullback prod.fst ⋙
    pushforwardDModule σ).obj (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj
      (structureModule (ρ.latticeAmbient a k))).obj (structureModule (ρ.latticeAmbient c k)))) d)
  (hγ : ∀ e : ℤ, degreeClasses (e - 1)
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj
      (structureModule (ρ.latticeAmbient a k))).obj (structureModule (ρ.latticeAmbient c k)))
          (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B) = ⊥ →
    ∀ x ∈ degreeClasses (e - 1) ((restrictDModules j).obj (structureModule T))
      ((modulePullback prod.fst ⋙ pushforwardDModule σ).obj
          (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B)),
    ∃ y, gradedComp γ (LanglandsSatake.gradedMap (modulePullback prod.fst ⋙ pushforwardDModule σ)
        y) = x)
  (s₁ : Γ(T.left, ⊤)) [(sliceImage p s₁).Additive] [(sliceImage p s₁).Linear k]
  [PreservesFiniteLimits (sliceImage p s₁)] [PreservesFiniteColimits (sliceImage p s₁)]
  (hK₁ : isQuasicoherentDModule T ((cutTarget s₁).obj L))
  [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf T)).app ((cutTarget s₁).obj L))]
  (θ₁ : (cutTarget s₁).obj L ≅ (sliceImage p s₁).obj ((pushforwardDModule σ₀).obj
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B)))
  (hcut₁ : ∀ n, Function.Bijective fun x : Ext (structureModule T) L n =>
    x.comp (cut s₁ L) rfl)
  (hgysin : ∀ M, IsHolonomicDModule M → ∀ m, Function.Bijective (gysinClass (sliceImage p s₁)
    (sliceClass p s₁) (N := (pushforwardDModule σ₀).obj M) (m := m) rfl))
  (s₀ : Γ(T.left, ⊤)) [(sliceImage p s₀).Additive] [PreservesFiniteLimits (sliceImage p s₀)]
  [PreservesFiniteColimits (sliceImage p s₀)]
  {K : SheafOfModules.{u} (differentialOperatorSheaf T)} (hK : isQuasicoherentDModule T K)
  [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf T)).app K)] (e : Ext L K 1)
  (w₁ : (pushforwardDModule σ₀).obj
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B) ⟶
    (pushforwardDModule σ₀).obj
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B))
  (hw₁ : Function.Bijective fun x : ∀ n, Ext (structureModule (ρ.latticeAmbient b k))
      ((pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B)) n =>
    gradedPost x w₁)

include hA hB hpair hparA hparB hγσ hγσd hD hj hsum φ hγ hK₁ hcut₁ hgysin hK hw₁ in
set_option maxHeartbeats 2000000 in
-- the classes of the open part are compared with those of two fibres
/-- **The weights at a fibre of a punctured family**: a class reading at a point of the open part as
products of weights of sum `w` or of degree above it dies at another fibre on the closures of the
other orbits of at most the degree of `w`. -/
theorem comp_comp_eq_zero_of_puncturedFamily {w : Λ →+ ℤ}
    (hdisj : ∀ l m v : Λ →+ ℤ, ¬(l + m = w ∨ w P.twoRho < (l + m) P.twoRho) →
      v = w ∨ w P.twoRho < v P.twoRho → ∀ u,
      (prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left u ∈
        ρ.semiInfiniteClosure P a l →
      (prod.snd : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left u ∈
        ρ.semiInfiniteClosure P c m → σ₀.left u ∉ flagClosure F b v)
    {ξ : ∀ n, Ext (structureModule T) L n}
    {h : ((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) ⊗[k]
      ((totalPointPushforward (ρ.latticeAmbient c k)).obj B : Type u)}
    (hh : h ∈ aboveWeights P A B w)
    (hξ : ∀ n, gysinClass (sliceImage p s₁) (sliceClass p s₁) (add_comm 1 n)
        (gradedComp γσ (LanglandsSatake.gradedMap (pushforwardDModule σ₀)
            ((tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
        (levelClasses (ρ.latticeAmbient a k) (M := A))
        (levelClasses (ρ.latticeAmbient c k) (M := B))) h)) n) =
      (ξ n).comp ((cut s₁ L).comp (Ext.mk₀ (θ₁.hom ≫ (sliceImage p s₁).map w₁)) (add_zero 1))
        rfl)
    {q : Λ →+ ℤ} (hq : q ≠ w) (hqd : q P.twoRho ≤ w P.twoRho) {n i r : ℕ} (hi : n + i = r)
    {N O₀ A' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (γ₀ : Ext (structureModule T) ((sliceImage p s₀).obj O₀) 1)
    (hγ₀ : Function.Injective (gysinClass (sliceImage p s₀) γ₀ (N := N) (rfl : 1 + r = 1 + r)))
    (ε : K ⟶ (sliceImage p s₀).obj A') (z : Ext O₀ A' n)
    (hz : gysinClass (sliceImage p s₀) γ₀ (add_comm 1 n) z =
      (ξ n).comp (e.comp (Ext.mk₀ ε) (add_zero 1)) rfl)
    (ψ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P b q).isLocallyClosed).obj A') N i) :
    z.comp ((Ext.mk₀ (restrictToClosed A' (ρ.isClosed_semiInfiniteClosure P b q))).comp ψ
      (zero_add i)) hi = 0 := by
  have hsm : Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom := inferInstance
  have : CompactSpace (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).left :=
    (quasiCompact_iff_compactSpace (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom).1
      (prodVariety (ambientVariety ρ a) (ambientVariety ρ c)).property.2.2
  have := linear_restrictDModules (k := k) j
  have : (modulePullback (prod.fst : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯
      baseOver k R ⟶ _)).Linear k := linear_transferPullback _
  obtain ⟨g, hg⟩ := exists_linearMap_gradedComp (pushforwardDModule σ₀) γσ
      (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
        (levelClasses (ρ.latticeAmbient a k) (M := A))
        (levelClasses (ρ.latticeAmbient c k) (M := B)))
  obtain ⟨G, hG'⟩ := exists_linearMap_gradedComp
    (modulePullback prod.fst ⋙ pushforwardDModule σ) γ
        (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
        (levelClasses (ρ.latticeAmbient a k) (M := A))
        (levelClasses (ρ.latticeAmbient c k) (M := B)))
  have hpiece : ∀ i : ℤ × ℤ, totalPartsProduct A B i ≠ ⊥ →
      degreeClasses (i.1 + i.2 - 1) _ _ ≤ LinearMap.range G := fun i hne x hx => by
    have hl : (totalPointPushforwardGrading (ρ.latticeAmbient a k)).part A i.1 ≠ ⊥ :=
      fun h0 => hne (by rw [totalPartsProduct, h0, Submodule.map₂_bot_left])
    have hr : (totalPointPushforwardGrading (ρ.latticeAmbient c k)).part B i.2 ≠ ⊥ :=
      fun h0 => hne (by rw [totalPartsProduct, h0, Submodule.map₂_bot_right])
    obtain ⟨y, hy⟩ := hγ (i.1 + i.2) (degreeClasses_pairs_eq_bot A B hpair.2 hparA hparB
      fun h => Int.not_even_one (by
        have := ((hparA _ hl).add (hparB _ hr)).sub h
        rwa [show (i.1 - rA) + (i.2 - rB) - (i.1 + i.2 - 1 - rA - rB) = (1 : ℤ) by ring] at this))
      x hx
    obtain ⟨h, rfl⟩ := hpair.2 y
    exact ⟨h, (hG' h).trans hy⟩
  have hM' := hgysin _ (isHolonomicDModule_externalProduct hsm hA.1 hB.1)
  obtain ⟨f₀, hf₀, hread₀, hres, hS⟩ := exists_point_readings j p s₁ hD hj hK₁ θ₁ hM' hcut₁
    (totalPartsProduct A B) (iSup_map₂_totalParts_eq_top A B) (fun i => i.1 + i.2) g
    (fun x => by
      obtain ⟨h, hh⟩ := ((hγσ _).2.comp hpair.2) x
      exact ⟨h, (hg h).trans hh⟩)
    (fun i h hh => by
      rw [hg]
      exact gradedComp_gradedMap_mem_degreeClasses (pushforwardDModule σ₀) γσ hγσd
        (tensorClasses_mem_degreeClasses A B hh))
    φ (LinearMap.range G) hpiece
  let f := gradedPostLinear k _ w₁ ∘ₗ f₀
  have hf : Function.Bijective f := hw₁.comp hf₀
  have hread : ∀ ξ n, gysinClass (sliceImage p s₁) (sliceClass p s₁) (add_comm 1 n) (f ξ n) =
      (ξ n).comp ((cut s₁ L).comp (Ext.mk₀ (θ₁.hom ≫ (sliceImage p s₁).map w₁)) (add_zero 1))
        rfl := fun ξ n => gysinClass_comp_mk₀_of_eq (sliceImage p s₁) (sliceClass p s₁) w₁ n _
      (ξ n) _ θ₁.hom (hread₀ ξ n)
  have hξ' : f ξ = gradedComp γσ (LanglandsSatake.gradedMap (pushforwardDModule σ₀)
      ((tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
        (levelClasses (ρ.latticeAmbient a k) (M := A))
        (levelClasses (ρ.latticeAmbient c k) (M := B))) h)) :=
    funext fun m => by
      have hb : ∀ d (e : 1 + m = d), Function.Injective (gysinClass (sliceImage p s₁)
          (sliceClass p s₁) (N := (pushforwardDModule σ₀).obj (((externalProduct
              (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B)) e) := by
        rintro _ rfl
        exact (hM' m).1
      exact hb _ (add_comm 1 m) ((hread ξ m).trans (hξ m).symm)
  have hS' := fun ξ => (hS ξ).imp fun h e m => (congrFun e m).symm.trans (congrFun (hG' h) m)
  have key := comp_comp_eq_zero_of_family hG F hA hB p hD j hj σ hsum φ γ hres hS' σ₀ γσ hγσ hpair
    s₁ hK₁ (cut s₁ L) (θ₁.hom ≫ (sliceImage p s₁).map w₁) (sliceClass p s₁) f hf hread
        (fun n₁ n₂ r =>
      (hgysin _ (isHolonomicDModule_externalProduct hsm (isHolonomicDModule_structureModuleOfDim n₁)
        (isHolonomicDModule_structureModuleOfDim n₂)) r).1)
    s₀ hK e ε γ₀ (w := w) hdisj (ξ := ξ) (h := h) hh hξ' (q := q) hq hqd (n := n) (i := i)
    (r := r) hi (N := N) hγ₀ z hz ψ
  exact key

end Punctured

section Line

variable [Algebra.Smooth k k[X]] [Smooth (ρ.latticeAmbient b k ⨯ baseOver k k[X]).hom]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R]
  [IsLocalization.Away (X : k[X]) R]
  [Smooth ((ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R).hom]
  [Smooth (ρ.latticeAmbient b k ⨯ baseOver k R).hom]
  (σ : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R ⟶
    ρ.latticeAmbient b k ⨯ baseOver k R) [IsClosedImmersion σ.left]
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]
  [PreservesFiniteLimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  [PreservesFiniteColimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  [IsOpenImmersion
    (parameterChange (IsScalarTower.toAlgHom k k[X] R) (ρ.latticeAmbient b k)).left]
  (hsum : ∀ l m : Λ →+ ℤ, (σ ≫ prod.fst).left ⁻¹ᵁ flagOpen hG F b (l + m) ≤
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).left ⁻¹ᵁ
      pairFlagOpen hG F l m)
  {L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X]))}
  (hL : IsHolonomicDModule L)
  (φ : (restrictDModules
      (parameterChange (IsScalarTower.toAlgHom k k[X] R) (ρ.latticeAmbient b k))).obj L ≅
    (modulePullback prod.fst ⋙ pushforwardDModule σ).obj
        (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B))
  {c₁ : k} (hc₁ : c₁ ≠ 0)
  (θ₁ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).obj L ≅
    (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).obj ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B)))
  (hcut₁ : ∀ n, Function.Bijective fun x : Ext
      (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n =>
    x.comp (cut (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X])) L) rfl)
  [Mono ((localisationUnit (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).app L)]
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
      ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [PreservesFiniteColimits (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
      ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
      (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).Additive]
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
      (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).Linear k]
  [PreservesFiniteLimits (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
      ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X])))]
  [PreservesFiniteColimits (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
      ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X])))]

variable (w₁ : (pushforwardDModule σ₀).obj
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B) ⟶
    (pushforwardDModule σ₀).obj
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B))
  (hw₁ : Function.Bijective fun x : ∀ n, Ext (structureModule (ρ.latticeAmbient b k))
      ((pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B)) n =>
    gradedPost x w₁)

include hA hB hpair hparA hparB hsum hL φ hγσ hγσd hc₁ θ₁ hcut₁ hw₁ in
set_option maxHeartbeats 2000000 in
-- the geometry of the line is supplied to the punctured family
/-- **The weights at the origin**: a class reading at `c ≠ 0` as products of weights of sum `w` or
of degree above it (after an endomorphism of the fibre bijective on classes) dies at the origin on the closures of the other orbits of at most the degree of
`w`, read with any class of the slice there whose Gysin map is injective at the target. -/
theorem comp_comp_eq_zero_of_lineFamily {w : Λ →+ ℤ}
    (hdisj : ∀ l m v : Λ →+ ℤ, ¬(l + m = w ∨ w P.twoRho < (l + m) P.twoRho) →
      v = w ∨ w P.twoRho < v P.twoRho → ∀ u,
      (prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left u ∈
        ρ.semiInfiniteClosure P a l →
      (prod.snd : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left u ∈
        ρ.semiInfiniteClosure P c m → σ₀.left u ∉ flagClosure F b v)
    {ξ : ∀ n, Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n}
    {h : ((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) ⊗[k]
      ((totalPointPushforward (ρ.latticeAmbient c k)).obj B : Type u)}
    (hh : h ∈ aboveWeights P A B w)
    (hξ : ∀ n, gysinClass (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))) (sliceClass (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))) (add_comm 1 n)
        (gradedComp γσ (LanglandsSatake.gradedMap (pushforwardDModule σ₀)
            ((tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
        (levelClasses (ρ.latticeAmbient a k) (M := A))
        (levelClasses (ρ.latticeAmbient c k) (M := B))) h)) n) =
      (ξ n).comp ((cut (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X])) L).comp (Ext.mk₀ (θ₁.hom ≫ (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).map w₁)) (add_zero 1)) rfl)
    {q : Λ →+ ℤ} (hq : q ≠ w) (hqd : q P.twoRho ≤ w P.twoRho) {n i r : ℕ} (hi : n + i = r)
    {N O₀ A' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (γ₀ : Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X]))
      ((sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
          (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj O₀) 1)
    (hγ₀ : Function.Injective
      (gysinClass (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) γ₀ (N := N) (rfl : 1 + r = 1 + r)))
    (ε : (localisation (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj L ⟶ (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj A')
    (z : Ext O₀ A' n)
    (hz : gysinClass (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) γ₀ (add_comm 1 n) z =
      (ξ n).comp ((localCut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L).comp
          (Ext.mk₀ ε) (add_zero 1)) rfl)
    (ψ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P b q).isLocallyClosed).obj A') N i) :
    z.comp ((Ext.mk₀ (restrictToClosed A' (ρ.isClosed_semiInfiniteClosure P b q))).comp ψ
      (zero_add i)) hi = 0 := by
  have hsm : Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom := inferInstance
  have : QuasiCompact (ρ.latticeAmbient b k).hom := (ambientVariety ρ b).property.2.2
  have : QuasiCompact (ρ.latticeAmbient b k ⨯ baseOver k R).hom := quasiCompact_prod_baseOver R
  have := smoothOfRelativeDimension_fst_line (W₀ := ρ.latticeAmbient b k) (ambientVariety ρ b) rfl
  have := isIso_extendFromOpenUnit_localisation
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) hL.isQuasicoherent
  have := isIso_extendFromOpenUnit_cutTarget
      (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X])) (L := L)
    (basicOpen_sup_basicOpen_eq_top (W₀ := ρ.latticeAmbient b k) hc₁)
  obtain ⟨u⟩ : Nonempty ((restrictDModules
      (parameterChange (IsScalarTower.toAlgHom k k[X] R) (ρ.latticeAmbient b k))).obj
        (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) ≅
      structureModule (ρ.latticeAmbient b k ⨯ baseOver k R)) :=
    ⟨((sheafTensorTransferIso _).app _).symm ≪≫ transferPullbackEvalIso _⟩
  obtain ⟨v⟩ := nonempty_structureModule_iso_externalProduct (ρ.latticeAmbient a k)
    (ρ.latticeAmbient c k)
  obtain ⟨γ, hγ⟩ := exists_openPart_classes σ
    (prodVariety (ambientVariety ρ a) (ambientVariety ρ c)) rfl
    (isHolonomicDModule_externalProduct hsm hA.1 hB.1) v u
  have hsum' : ∀ l m : Λ →+ ℤ, (σ ≫ parameterChange (IsScalarTower.toAlgHom k k[X] R)
      (ρ.latticeAmbient b k) ≫ prod.fst).left ⁻¹ᵁ flagOpen hG F b (l + m) ≤
      (prod.fst : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R ⟶
        ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).left ⁻¹ᵁ pairFlagOpen hG F l m := by
    rw [show parameterChange (IsScalarTower.toAlgHom k k[X] R) (ρ.latticeAmbient b k) ≫ prod.fst
      = prod.fst from (prod.map_fst _ _).trans (Category.comp_id _)]
    exact hsum
  have key := comp_comp_eq_zero_of_puncturedFamily hG F hA hB hpair hparA hparB σ₀ γσ hγσ hγσd
    (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
        (fun _ hU => isAffineOpen_basicOpen_inf _ hU)
    (parameterChange (IsScalarTower.toAlgHom k k[X] R) (ρ.latticeAmbient b k))
    opensRange_parameterChange_eq_basicOpen σ hsum' φ γ hγ
        (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))
    (isQuasicoherentDModule_cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))
        hL.isQuasicoherent) θ₁ hcut₁
    (fun M hM m => bijective_gysinClass_sliceClass_point_pushforward
      (W₀ := ρ.latticeAmbient b k) (ambientVariety ρ b) rfl c₁
      (Z := ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k)
      (prodVariety (ambientVariety ρ a) (ambientVariety ρ c)) rfl σ₀ hM m)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) (isQuasicoherentDModule_localisation (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) hL.isQuasicoherent) (localCut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L) w₁ hw₁
    (w := w) hdisj (ξ := ξ) (h := h) hh hξ (q := q) hq hqd (n := n) (i := i) (r := r) hi
    (N := N) (O₀ := O₀) (A' := A') γ₀ hγ₀ ε z hz ψ
  exact key

end Line

end SatakePackage.LanglandsSatake

end
