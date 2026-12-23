import Canon.Lemmas.MainEquivalence.Covectors.FormBaseChange
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwistedCharts

/-!
# Limits of covectors of half-twisted crystals

A family of covectors of the stack of bundles over the affine line, which at the generic point is a
multiple of a constant covector of a half-twisted crystal, has its value at zero in the
characteristic variety of the crystal.

## Main results

* `SatakeTheory.MainEquivalence.IsCovectorOf.of_degeneration`: the limit.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsStatement ClassicalLanglands SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open scoped PowerSeries TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {x y z : X.obj}

/-- The image of a point under a map of its algebra. -/
theorem exists_image (b : X.obj) {R : Type u} [CommRing R] [Algebra k R] (f : X.p.obj b →ₐ[k] R) :
    ∃ (b' : X.obj) (m : b ⟶ b') (e : R ≃ₐ[k] X.p.obj b'), ∀ a, (X.p.map m).hom a = e (f a) := by
  obtain ⟨b', m, e, h⟩ := X.exists_lift_iso b (CommAlgCat.ofHom f)
  exact ⟨b', m, CommAlgCat.algEquivOfIso e, fun a => congrArg (fun g => g.hom a) h⟩

/-- Maps to points with values in fields extend to the generic point. -/
theorem exists_comp_eq_of_isFractionRing {j : y ⟶ z}
    (hz : @IsFractionRing _ _ (X.p.obj z) _ (X.p.map j).hom.toRingHom.toAlgebra) {t : X.obj}
    (ht : IsField (X.p.obj t)) {g : y ⟶ t} (hg : Function.Injective (X.p.map g).hom) :
    ∃ v : z ⟶ t, j ≫ v = g := by
  let := (X.p.map j).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj y) (X.p.obj z) :=
    .of_algebraMap_eq fun r => ((X.p.map j).hom.commutes r).symm
  let := ht.toField
  have hu (a : nonZeroDivisors (X.p.obj y)) : IsUnit ((X.p.map g).hom a) := by
    have := ht.nontrivial
    have := (X.p.map g).hom.toRingHom.domain_nontrivial
    exact isUnit_iff_ne_zero.2 fun h =>
      nonZeroDivisors.coe_ne_zero a (hg (h.trans (map_zero _).symm))
  obtain ⟨v, -, hv⟩ := X.exists_factor j g (CommAlgCat.ofHom (IsLocalization.liftAlgHom hu)) (by
    ext a
    exact (IsLocalization.lift_eq hu a).symm)
  exact ⟨v, hv⟩

/-- Maps of points over a rational point, along any map of algebras. -/
theorem exists_factor_of_surjective (hx : Function.Surjective (algebraMap k (X.p.obj x)))
    (u : x ⟶ y) (v : x ⟶ z) (f : X.p.obj y →ₐ[k] X.p.obj z) :
    ∃ g : y ⟶ z, (X.p.map g).hom = f ∧ u ≫ g = v := by
  obtain ⟨g, hg, h⟩ := X.exists_factor u v (CommAlgCat.ofHom f) (by
    ext a
    obtain ⟨a, rfl⟩ := hx a
    exact ((X.p.map v).hom.commutes a).trans
      ((X.p.map u ≫ CommAlgCat.ofHom f).hom.commutes a).symm)
  exact ⟨g, congrArg CommAlgCat.Hom.hom hg, h⟩

/-- Images of multiples. -/
theorem Covector.IsMap.smul {ξ : Covector x} {ξ' : Covector y} {u : x ⟶ y} (h : ξ.IsMap u ξ')
    (a : X.p.obj x) : (a • ξ).IsMap u ((X.p.map u).hom a • ξ') := fun _ g D =>
  (congrArg ((X.p.map u).hom a * ·) (h g D)).trans (map_mul (X.p.map u).hom _ _).symm

end DerivedGeometry.ClassicalPrestack

/-- A line over a local algebra has a square root. -/
theorem LanglandsStatement.exists_squareRootPoint_of_isLocalRing {k : Type u} [Field k]
    {X : ClassicalPrestack k} (L : StackLine X) (b : X.obj) [IsLocalRing (X.p.obj b)] :
    ∃ Q : SquareRootPoint L, Q.point = b := by
  have := L.invertible b
  have : Module.Free (X.p.obj b) (L.module b) := Module.free_of_flat_of_isLocalRing
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1 this
  exact ⟨.ofGenerator b (e.symm 1) (Submodule.eq_top_iff'.2 fun x =>
    Submodule.mem_span_singleton.2 ⟨e x, by
      rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]⟩), rfl⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {A : Type u} [CommRing A]
  [Algebra k A] [IsNoetherianRing A] {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)}

/-- **Specialisation**: a covector over a local domain belongs to a crystal at every point if it
does at the generic point, with values of the algebra in the domain. -/
theorem isCharacteristic_of_specialisation (hG : HopfAlgebra.IsReductive k H)
    {Q R Q₀ : SquareRootPoint L} [IsLocalRing ((squareRootGerbe L).p.obj Q)]
    [IsDomain ((squareRootGerbe L).p.obj Q)] [IsDomain ((squareRootGerbe L).p.obj R)]
    [IsDomain ((squareRootGerbe L).p.obj Q₀)] (hR : IsField ((squareRootGerbe L).p.obj R))
    {r : Q ⟶ R} (hr : Function.Injective ((squareRootGerbe L).p.map r).hom) {s : Q ⟶ Q₀}
    {χ : A →ₐ[k] (squareRootGerbe L).p.obj Q} {ζ : Covector Q.point} {ζ₁ : Covector R.point}
    {ζ₀ : Covector Q₀.point} (h₁ : ζ.IsMap r.point ζ₁) (h₀ : ζ.IsMap s.point ζ₀)
    (h : IsCharacteristic α (((squareRootGerbe L).p.map r).hom.comp χ) (rootCovector ζ₁)) :
    IsCharacteristic α (((squareRootGerbe L).p.map s).hom.comp χ) (rootCovector ζ₀) := by
  have : IsLocalRing ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj Q.point) := ‹_›
  obtain ⟨w, n, c, g, hw, _⟩ := exists_chart hG Q
  exact (IsCharacteristic.of_map α χ (fun _ _ _ _ ha hb => haveSmoothCoproduct L ha hb) hw c g hR
    hr (isMap_rootCovector_iff.2 h₁) h).map (isMap_rootCovector_iff.2 h₀)

/-- **Limits of covectors**: a family over the affine line, which at the generic point is constant
up to a factor, has its limit in the characteristic variety. -/
theorem IsCovectorOf.of_degeneration (hG : HopfAlgebra.IsReductive k H)
    {x x' y z : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj}
    {ξ : Covector x} {ξ' : Covector x'} {ζ : Covector y} {η : Covector z} (h : IsCovectorOf α ξ)
    (hx : Function.Surjective
      (algebraMap k ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj x)))
    [Nontrivial ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj x')]
    (e : Polynomial k ≃ₐ[k] (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj y)
    {p : y ⟶ x'} (hp : ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.map p).hom (e .X) = 0)
    (hξ' : ζ.IsMap p ξ')
    {j : y ⟶ z} (c : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj z)
    (hz : @IsFractionRing _ _ ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj z) _
      ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.map j).hom.toRingHom.toAlgebra)
    (hζ : ζ.IsMap j (c • η)) {i : x ⟶ z} (hη : ξ.IsMap i η) : IsCovectorOf α ξ' := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨P, u, ξ₁, _, χ, hP, hu, h⟩ := h
  let B := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))
  -- a field with maps from the two algebras
  have := hP.nontrivial
  obtain ⟨z₀, -, q, hK, -⟩ := B.exists_isField P.point (R := B.p.obj P.point ⊗[k] B.p.obj x')
    Algebra.TensorProduct.includeLeft
  let K := B.p.obj z₀
  have : IsDomain K := hK.isDomain
  have : IsLocalRing K := let := hK.toField; inferInstanceAs (IsLocalRing K)
  -- the family over power series, with a square root
  obtain ⟨yS, m, eS, hm⟩ := B.exists_image y
    ((Polynomial.coeToPowerSeries.algHom (R := k) K).comp e.symm.toAlgHom)
  have : IsLocalRing (B.p.obj yS) := eS.toRingEquiv.isLocalRing
  obtain ⟨Q, rfl⟩ := exists_squareRootPoint_of_isLocalRing L yS
  let q₁ : B.p.obj P.point →ₐ[k] K⟦X⟧ := ((Algebra.ofId K K⟦X⟧).restrictScalars k).comp
    (q.comp Algebra.TensorProduct.includeLeft)
  have hmi : Function.Injective (B.p.map m).hom := by
    rw [funext hm]
    exact eS.injective.comp (((PowerSeries.map_injective _ (algebraMap k K).injective).comp
      (Polynomial.coe_injective k)).comp e.symm.injective)
  -- the generic point
  let F := FractionRing K⟦X⟧
  obtain ⟨Q₁, r, e₁, hr⟩ := (squareRootGerbe L).exists_image Q
    ((IsScalarTower.toAlgHom k K⟦X⟧ F).comp eS.symm.toAlgHom)
  have hri : Function.Injective ((squareRootGerbe L).p.map r).hom := by
    rw [funext hr]
    exact e₁.injective.comp ((IsFractionRing.injective K⟦X⟧ F).comp eS.symm.injective)
  have hF : IsField ((squareRootGerbe L).p.obj Q₁) := e₁.symm.toMulEquiv.isField (Field.toIsField F)
  obtain ⟨v, hv⟩ := exists_comp_eq_of_isFractionRing hz (t := Q₁.point) hF (g := m ≫ r.point) (by
    rw [Functor.map_comp]
    exact hri.comp hmi)
  obtain ⟨f, hf, huf⟩ := exists_factor_of_surjective hx u (i ≫ v)
    (e₁.toAlgHom.comp ((IsScalarTower.toAlgHom k K⟦X⟧ F).comp q₁))
  -- a common extension
  have := hF.nontrivial
  have : Nontrivial (B.p.obj Q₁.point) := this
  obtain ⟨R, a, b, hR, hab⟩ := SquareRootPoint.exists_common_isField
    (isUnit_iff_ne_zero.2 (two_ne_zero (α := k))) hP (P := P) (Q := Q₁) (𝟙 _) f
  have hab' : a.point = f ≫ b.point := (Category.id_comp _).symm.trans hab
  -- the point at zero
  let ε : K⟦X⟧ →ₐ[k] K := { PowerSeries.constantCoeff (R := K) with
    commutes' := fun a => by simp [PowerSeries.algebraMap_apply] }
  obtain ⟨Q₀, s, e₀, hs⟩ := (squareRootGerbe L).exists_image Q (ε.comp eS.symm.toAlgHom)
  obtain ⟨f', -, hpf⟩ := B.exists_factor p (m ≫ s.point) (CommAlgCat.ofHom
    (e₀.toAlgHom.comp (q.comp Algebra.TensorProduct.includeRight))) (by
      have h0 : (B.p.map (m ≫ s.point)).hom.comp e.toAlgHom =
          (e₀.toAlgHom.comp (q.comp Algebra.TensorProduct.includeRight)).comp
            ((B.p.map p).hom.comp e.toAlgHom) := by
        refine Polynomial.algHom_ext ?_
        have h1 : (B.p.map (m ≫ s.point)).hom (e .X) =
            e₀ (ε (eS.symm ((B.p.map m).hom (e .X)))) := by
          rw [Functor.map_comp]
          exact hs _
        have h2 : ε (eS.symm ((B.p.map m).hom (e .X))) = 0 := by simp [hm, ε]
        have h3 : q (1 ⊗ₜ (B.p.map p).hom (e .X)) = 0 := by
          rw [hp, TensorProduct.tmul_zero, map_zero]
        exact h1.trans (congrArg e₀ (h2.trans h3.symm))
      ext a
      obtain ⟨a, rfl⟩ := e.surjective a
      exact DFunLike.congr_fun h0 a)
  -- the covectors
  obtain ⟨ζS, hζS, -⟩ := existsUnique_isMap_bunStack hμ ζ m
  obtain ⟨ζ₀, hζ₀, -⟩ := existsUnique_isMap_bunStack hμ ζS s.point
  obtain ⟨η₁, hη₁, -⟩ := existsUnique_isMap_bunStack hμ ξ₁ a.point
  have h1 : η.IsMap (v ≫ b.point) η₁ := isMap_of_comp hμ hη rfl (by
    have := hu.comp hη₁
    rwa [hab', ← Category.assoc, huf, Category.assoc] at this)
  have h2 : ζS.IsMap (r ≫ b).point ((B.p.map (v ≫ b.point)).hom c • η₁) :=
    isMap_of_comp hμ hζS (w := j ≫ v ≫ b.point) (by
      rw [← Category.assoc, hv, Category.assoc]
      rfl) (hζ.comp (h1.smul c))
  -- the characteristic variety
  have : IsDomain ((squareRootGerbe L).p.obj Q) := eS.symm.toMulEquiv.isDomain
  have : IsLocalRing ((squareRootGerbe L).p.obj Q) := ‹IsLocalRing (B.p.obj Q.point)›
  have : IsDomain ((squareRootGerbe L).p.obj R) := hR.isDomain
  have hK₀ : IsField ((squareRootGerbe L).p.obj Q₀) := e₀.symm.toMulEquiv.isField hK
  have : IsDomain ((squareRootGerbe L).p.obj Q₀) := hK₀.isDomain
  have : IsLocalRing (B.p.obj P.point) :=
    let := hP.toField
    inferInstanceAs (IsLocalRing (B.p.obj P.point))
  have hχ : ((squareRootGerbe L).p.map a).hom.comp χ =
      ((squareRootGerbe L).p.map (r ≫ b)).hom.comp (eS.toAlgHom.comp (q₁.comp χ)) := by
    refine AlgHom.ext fun c => ?_
    have h3 : (B.p.map a.point).hom (χ c) = (B.p.map b.point).hom ((B.p.map f).hom (χ c)) := by
      rw [hab', Functor.map_comp]
      rfl
    refine h3.trans (Eq.trans ?_ (congrArg (fun g => g.hom (eS (q₁ (χ c))))
      ((squareRootGerbe L).p.map_comp r b)).symm)
    refine congrArg (B.p.map b.point).hom ((DFunLike.congr_fun hf _).trans
      (Eq.trans ?_ (hr _).symm))
    exact congrArg (fun t => e₁ (algebraMap K⟦X⟧ F t)) (eS.symm_apply_apply _).symm
  have h3 := (h.map (isMap_rootCovector_iff.2 hη₁)).smul ((B.p.map (v ≫ b.point)).hom c)
  rw [hχ] at h3
  refine ⟨Q₀, f', ζ₀, inferInstance, _, hK₀, isMap_of_comp hμ hξ' hpf (hζS.comp hζ₀),
    isCharacteristic_of_specialisation hG hR ?_ h2 hζ₀ h3⟩
  let := hF.toField
  refine ((squareRootGerbe L).p.map_comp r b) ▸ ?_
  exact ((squareRootGerbe L).p.map b).hom.toRingHom.injective.comp hri

end SatakeTheory.MainEquivalence

end
