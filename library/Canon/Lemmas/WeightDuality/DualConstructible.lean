import Canon.Lemmas.EtaleDuality.BidualitySmooth
import Canon.Lemmas.Supplements.WebsterWilliamson.FiniteAtlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.NoetherianRestrictions
import Canon.Lemmas.WeightDuality.AffineSpaceCartesian
import Canon.Lemmas.WeightDuality.DualRestriction
import Canon.Lemmas.WeightDuality.NoetherianConstructible
import Canon.Lemmas.WeightDuality.SmoothScheme

/-!
# The dual of a constructible sheaf on a smooth quotient stack

Let `κ` be a finite field of characteristic `ℓ`, and `M` a constructible sheaf of `κ`-modules on the
quotient stack of a smooth space over a field in which `ℓ` is invertible. Then the sheaves
`Ext^j(M, κ)` are constructible, and zero for large `j`.

## Main result

* `WeightDuality.constructibleSheaf_extSheaf_constantSheaf`
-/

open CategoryTheory Limits AlgebraicGeometry Opposite WebsterWilliamson QuotientStack EtaleDuality
open DerivedCategory Supplements.WebsterWilliamson ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace WeightDuality

/-- The cohomology sheaves of the dual of a noetherian sheaf on a smooth scheme are noetherian, and
zero in large degrees. -/
theorem isNoetherianObject_dualSheaf {k : Type} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) {κ : Type} [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ] {X : Scheme.{0}}
    [IsNoetherian X] (s : X ⟶ Spec (.of k)) [Smooth s] (N : EtaleSheaf κ X) [IsNoetherianObject N] :
    (∀ j, IsNoetherianObject (dualSheaf j N)) ∧ ∃ b : ℤ, ∀ j, b ≤ j → IsZero (dualSheaf j N) := by
  obtain ⟨L, ⟨⟨b, hb⟩, hL⟩, ⟨e⟩⟩ := (isReflexive_of_smooth hℓ s
    (EtaleComplex.isConstructible_single (κ := κ) (isNoetherianObject.prop_of_is N) 0)).1.2
  exact ⟨fun j ↦ ⟨isNoetherianObject.prop_of_iso ((homologyFunctor _ j).mapIso e) (hL j)⟩,
    b + 1, fun j hj ↦ ((plus_isLE_iff _ _).1 hb j hj).of_iso ((homologyFunctor _ j).mapIso e).symm⟩

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

/-- A sheaf that is compatible with inverse images is zero, if its restrictions to the schemes of a
covering are. -/
theorem isZero_of_isZero_lisseToSmall {R : Type} [CommRing R]
    {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hK : IsCartesian S F R K) {ι : Type}
    {p : ι → LisseEtale S F} (hp : ∀ (q : LisseEtale S F) (P : PrimeSpectrum q.ring),
      ∃ (q' : LisseEtale S F) (f : q' ⟶ q) (i : ι) (_ : q' ⟶ p i),
        LisseEtale.IsEtale f ∧ P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom))
    (h : ∀ i, IsZero ((lisseToSmall (p i) R).obj K)) : IsZero K := by
  refine (IsZero.iff_id_eq_zero K).2 (Sheaf.hom_ext (NatTrans.ext (funext fun q ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ Weil.eq_zero_of_vanishesAt fun P ↦ ?_))))
  obtain ⟨q', f, i, g, hf, P, rfl⟩ := hp q.unop P
  refine Weil.vanishesAt_of_map hf ?_
  obtain ⟨p', r, a, b, g', t, ha, hb, hP, -, hs⟩ := ((hK g).sections P).1 (K.obj.map f.op s)
  obtain ⟨c, u, v, huv, -⟩ := exists_smallToLisse hb
  have h₀ : IsZero ((siteRestriction _ _ (smallToLisse (p i)) R).obj K) :=
    .of_full_of_faithful_of_isZero (Scheme.AffineEtale.sheafEquiv _ _).functor _ (h i)
  have h₁ : K.obj.map v.op t = 0 :=
    congr(($((IsZero.iff_id_eq_zero _).1 h₀)).hom.app (op c) (K.obj.map v.op t))
  refine ⟨p', a, ha, hP, hs.trans ?_⟩
  have h₂ : t = 0 := by
    rw [← map_zero (K.obj.map u.op).hom, ← h₁]
    refine Eq.trans ?_ (map_comp_section u v t).symm
    rw [huv, op_id, K.obj.map_id]
    rfl
  rw [h₂, map_zero]

variable {p q : LisseEtale S F} {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0) {κ : Type}
  [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ]
  {M : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} κ)}

include hℓ

/-- The duals on affine spaces are the inverse images of the duals. -/
theorem nonempty_pull_dualSheaf_lisseToSmall_iso (hM : IsCartesian S F κ M) (f : q ⟶ p) {d : ℕ}
    (e : MvPolynomial (Fin d) p.ring ≃+* q.ring)
    (he : e.toRingHom.comp MvPolynomial.C = f.algHom.toRingHom) (j : ℤ) :
    Nonempty ((EtaleSheaf.pull κ (schemeMap f)).obj (dualSheaf j ((lisseToSmall p κ).obj M)) ≅
      dualSheaf j ((lisseToSmall q κ).obj M)) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have : IsNoetherianRing p.ring := by
    let := p.structureMap.toRingHom.toAlgebra
    have : Algebra.FiniteType F p.ring := p.finiteType
    exact Algebra.FiniteType.isNoetherianRing F p.ring
  have : IsIso ((lissePull f κ).app M) := isIso_smallPushHom hM
  have w : Spec.map e.toCommRingCatIso.hom ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) =
      schemeMap f := by
    rw [← Spec.map_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) he
  obtain ⟨i⟩ := nonempty_pull_dualSheaf_iso_comp w
    (nonempty_pull_dualSheaf_iso_affineSpace hℓ
      (Spec.map (CommRingCat.ofHom p.structureMap.toRingHom)) ((lisseToSmall p κ).obj M) j d)
    (nonempty_pull_dualSheaf_iso_of_etale _ _ j)
  exact ⟨i ≪≫ dualSheafIso (asIso ((lissePull f κ).app M)).symm j⟩

/-- **Finiteness of the dual**: for a constructible sheaf `M` on a smooth quotient stack the sheaves
`Ext^j(M, κ)` are constructible, and zero for large `j`. -/
theorem constructibleSheaf_extSheaf_constantSheaf [S.IsAlgebraic] [Fact S.HasSmoothSpace]
    [HasDerivedCategory.{1} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} κ))]
    [LocallySmall.{0} (Plus (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} κ)))]
    (hM : constructibleSheaf S F κ M) :
    (∀ j, constructibleSheaf S F κ (((extSheaf _ κ j).obj (op ((Plus.singleFunctor _ 0).obj M))).obj
      ((Plus.singleFunctor _ 0).obj ((constantSheaf _ (ModuleCat.{0} κ)).obj (.of κ κ))))) ∧
    ∃ b : ℤ, ∀ j, b ≤ j →
      IsZero (((extSheaf _ κ j).obj (op ((Plus.singleFunctor _ 0).obj M))).obj
        ((Plus.singleFunctor _ 0).obj ((constantSheaf _ (ModuleCat.{0} κ)).obj (.of κ κ)))) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hM' : IsCartesian S F κ M := fun _ _ f ↦ (constructibleSheaf_iff.1 hM).2 f
  have h₀ (p : LisseEtale S F) :
      (∀ j, IsNoetherianObject (dualSheaf j ((lisseToSmall p κ).obj M))) ∧
        ∃ b : ℤ, ∀ j, b ≤ j → IsZero (dualSheaf j ((lisseToSmall p κ).obj M)) := by
    have : IsNoetherianRing p.ring := by
      let := p.structureMap.toRingHom.toAlgebra
      have : Algebra.FiniteType F p.ring := p.finiteType
      exact Algebra.FiniteType.isNoetherianRing F p.ring
    have := smooth_specMap_structureMap p
    have : IsNoetherianObject ((lisseToSmall p κ).obj M) := isNoetherianObject_smallRestriction hM p
    exact isNoetherianObject_dualSheaf hℓ (X := p.spectrum)
      (Spec.map (CommRingCat.ofHom p.structureMap.toRingHom)) _
  let E (j : ℤ) := ((extSheaf _ κ j).obj (op ((Plus.singleFunctor _ 0).obj M))).obj
    ((Plus.singleFunctor _ 0).obj ((constantSheaf _ (ModuleCat.{0} κ)).obj (.of κ κ)))
  have e (p : LisseEtale S F) (j : ℤ) := nonempty_lisseToSmall_dual_iso (p := p) hM' j
  have h₁ (j : ℤ) (p : LisseEtale S F) : IsNoetherianObject ((lisseToSmall p κ).obj (E j)) :=
    ⟨isNoetherianObject.prop_of_iso (e p j).some.symm ((h₀ p).1 j).1⟩
  have h₂ (j : ℤ) : IsCartesian S F κ (E j) := by
    refine isCartesian_of_affineSpace (h₁ j) fun {p q} f d i hi ↦ ?_
    obtain ⟨c⟩ := nonempty_pull_dualSheaf_lisseToSmall_iso hℓ hM' f i hi j
    exact ⟨(EtaleSheaf.pull κ (schemeMap f)).mapIso (e p j).some ≪≫ c ≪≫ (e q j).some.symm⟩
  refine ⟨fun j ↦ constructibleSheaf_of_isNoetherianObject (h₂ j) (h₁ j), ?_⟩
  obtain ⟨ι, _, p, hp⟩ := exists_finite_schemes S F
  choose b hb using fun i ↦ (h₀ (p i)).2
  obtain ⟨a, ha⟩ := Finite.exists_le b
  exact ⟨a, fun j hj ↦ isZero_of_isZero_lisseToSmall (h₂ j) hp fun i ↦
    (hb i j ((ha i).trans hj)).of_iso (e (p i) j).some⟩

end WeightDuality
