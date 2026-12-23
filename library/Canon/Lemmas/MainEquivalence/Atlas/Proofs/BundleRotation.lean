import Canon.Lemmas.MainEquivalence.Atlas.CocycleAtlas
import Canon.Lemmas.MainEquivalence.Atlas.RotatedFrames
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CentralParts
import Canon.Lemmas.SatakeTheory.Parabolic.Attractor

/-!
# The rotation of the atlas of bundles by a cocharacter

Let `a` be a bundle with a fixed torus bundle, glued by root elements with free parameters `x_q`,
and `l` a cocharacter of the torus.  Over Laurent polynomials the constant bundle `b`, rotated by
`l (T)`, is the image of `a` along `x_q ↦ T^(l root) x_q`.  If `l (ζ)` is central, then `T ↦ ζ T`
multiplies this map by `l (ζ)`.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_rotate`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsStatement ClassicalLanglands DerivedGeometry
  LaurentPolynomial LanglandsStatement.TorusFrame BunUnipotent BunUnipotent.Cospan
open Multiplicative (ofAdd)
open SatakeTheory.Parabolic (cocharacterPoint)
open scoped MonObj TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}

/-- A point of the torus that is a point of the centre. -/
theorem charPoint_eq_central {B : CommAlgCat.{u} k} {t : Multiplicative Λ →* B}
    {z : 𝟙_ _ ⟶ centre P} (h : ∀ β : Λ, t (ofAdd β) = algebraMap k B
      (pointCharacter (β : Λ ⧸ AddSubgroup.closure P.simpleRoots) z)) :
    charPoint t ≫ P.torusInclusion ≫ P.borelInclusion = toUnit _ ≫ z ≫ centreMap P := by
  let v := algHomEquivSpec.symm (toUnit ((Spec (.of k)).asOver (Spec (.of k))) ≫ z)
  have hv : algHomEquivSpec v = toUnit _ ≫ z := algHomEquivSpec.apply_symm_apply _
  have h₁ : algHomEquivSpec ((Algebra.ofId k B).comp v) = toUnit (affineBase B) ≫ z := by
    rw [algHomEquivSpec_comp, hv, comp_toUnit_assoc]
    rfl
  have h₂ : AddMonoidAlgebra.lift k B Λ t = ((Algebra.ofId k B).comp v).comp
      (AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' (AddSubgroup.closure
        P.simpleRoots)) : AddMonoidAlgebra k Λ →ₐc[k] _).toAlgHom := by
    refine AddMonoidAlgebra.algHom_ext (fun β => ?_) (Subsingleton.elim _ _)
    have e : v (.single (β : Λ ⧸ AddSubgroup.closure P.simpleRoots) 1) =
        pointCharacter (β : Λ ⧸ AddSubgroup.closure P.simpleRoots) z := rfl
    simp [h, e, Algebra.ofId_apply]
  have h₃ : charPoint t ≫ P.torusInclusion ≫ P.borelInclusion =
      algHomEquivSpec ((AddMonoidAlgebra.lift k B Λ t).comp (P.torus : H →ₐ[k] _)) := by
    refine Over.OverMorphism.ext ?_
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  refine h₃.trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ centreMap P) h₁.symm)).symm)
  have h₄ : (AddMonoidAlgebra.lift k B Λ t).comp (P.torus : H →ₐ[k] _) =
      ((Algebra.ofId k B).comp v).comp (P.centreHom : H →ₐ[k] _) := by
    rw [h₂]
    exact AlgHom.ext fun _ => rfl
  rw [h₄]
  exact algHomEquivSpec_comp _ _

/-- Positive roots are sums of simple roots. -/
theorem mem_closure_simpleRoots {deg : Λ →+ ℤ} (h : ∀ α ∈ P.positiveRoots, 0 < deg α) {α : Λ}
    (hα : α ∈ P.positiveRoots) : α ∈ AddSubgroup.closure P.simpleRoots := by
  induction hm : (deg α).toNat using Nat.strong_induction_on generalizing α with
  | _ m ih =>
    by_cases hs : α ∈ P.simpleRoots
    · exact AddSubgroup.subset_closure hs
    · have : ∃ β ∈ P.positiveRoots, ∃ δ ∈ P.positiveRoots, β + δ = α := by
        by_contra! H
        exact hs ⟨hα, H⟩
      obtain ⟨β, hβ, δ, hδ, rfl⟩ := this
      have h₁ := h β hβ
      have h₂ := h δ hδ
      rw [map_add] at hm
      exact add_mem (ih _ (by omega) hβ rfl) (ih _ (by omega) hδ rfl)

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- Points of the torus conjugate products of root elements. -/
theorem conj_prod_rootPoints {κ Y R : Type u} [AddCommGroup Y] (D : CellDatum k H κ Λ Y)
    [CommRing R] [Algebra k R] (t : Multiplicative Λ →* R) {n : ℕ} (j : Fin n → κ) (x : Fin n → R) :
    D.tor t * (List.ofFn fun q ↦ D.x (j q) (x q)).prod * (D.tor t)⁻¹ =
      (List.ofFn fun q ↦ D.x (j q) (t (ofAdd (D.P.root (j q))) * x q)).prod := by
  refine (map_list_prod (MulAut.conj (D.tor t)) _).trans ?_
  rw [List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun q ↦ D.tor_x t (j q) (x q)))

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} (w : TorusFrame F)
  (hG : IsReductive k H) (hZ : IsCentralPoint (centreMap P))
  {κ Y : Type u} [AddCommGroup Y] {D : CellDatum k H κ Λ Y} (hD : D.torus = P.torus)
  {a : BunUnipotentPoint P.toBorelTorus X F} {n : ℕ} {j : Fin n → κ}
  (hj : ∀ q, D.P.root (j q) ∈ P.positiveRoots) {f : Fin n → w.curve.A}
  {x : Fin n → a.borel.algebra} (hx : Function.Bijective (MvPolynomial.aeval (R := k) x))
  (ha : w.IsGluedBy a (w.gluing D j f x)) (l : Λ →+ ℤ)

include hG hD hj hx ha

/-- **The rotation of the atlas.** -/
theorem exists_hom_rotate :
    ∃ (b : BunUnipotentPoint P.toBorelTorus X F) (i : a ⟶ b)
      (e : a.borel.algebra[T;T⁻¹] ≃ₐ[k] b.borel.algebra)
      (s : a ⟶ b.rotate (e.toAlgHom.toMonoidHom.comp (cocharacterPoint l _))),
      (∀ r, i.borel.map r = e (C r)) ∧
      (∀ q, s.borel.map (x q) = e (.single (l (D.P.root (j q))) (x q))) ∧
      ∀ (ζ : kˣ) (z : 𝟙_ _ ⟶ centre P),
        (∀ β : Λ, pointCharacter (β : Λ ⧸ AddSubgroup.closure P.simpleRoots) z = ζ ^ l β) →
          ∀ τ : b ⟶ b, i ≫ τ = i → τ.borel.map (e (T 1)) = (ζ : k) • e (T 1) →
            s.group ≫ τ.group = centralHom hZ z a.groupPoint ≫ s.group := by
  classical
  let A := a.borel.algebra
  let B : CommAlgCat.{u} k := .of k A[T;T⁻¹]
  obtain ⟨deg, hA, hdeg, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.toBorelTorus.productHom_injective (P.toBorelTorus.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.toBorelTorus.exists_torusRetraction hinj hA
  obtain ⟨g, hg, hg'⟩ := exists_radicalPoint_gluing (w := w) hG hD hj f x
  obtain ⟨e₀, e₁, h⟩ := ha.exists_isTransition hinj hr hg'
  let φ : A ⟶ B := CommAlgCat.ofHom ((MvPolynomial.aeval fun q ↦
    (.single (l (D.P.root (j q))) (x q) : A[T;T⁻¹])).comp
      (AlgEquiv.ofBijective _ hx).symm.toAlgHom)
  have hφ (q) : φ (x q) = (.single (l (D.P.root (j q))) (x q) : A[T;T⁻¹]) := by
    have : (AlgEquiv.ofBijective _ hx).symm (x q) = MvPolynomial.X q := by
      rw [AlgEquiv.symm_apply_eq]
      simp
    change MvPolynomial.aeval _ ((AlgEquiv.ofBijective _ hx).symm (x q)) = _
    rw [this, MvPolynomial.aeval_X]
  have hgm (m : A ⟶ B) : subgroupPoints P.radical ((P.toBorelTorus.radicalCospan
      (CommAlgCat.ofHom w.curve.i₀) (CommAlgCat.ofHom w.curve.i₁) w.point).M.map m g) =
        (List.ofFn fun q ↦ D.x (j q) (f q ⊗ₜ[k] m (x q))).prod := by
    refine (pointsMap_subgroupPoints P.radical _ g).symm.trans ?_
    rw [hg, map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun q ↦ (D.map_x _ _ _).trans
      (congrArg _ (Algebra.TensorProduct.map_tmul ..))))
  obtain ⟨b, e, i, s, hi, hs, H⟩ := FramedPoint.exists_hom_rotate (c := w.twoCharts) hinj hr hA
    ⟨a, g, e₀, e₁, h⟩ (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A A[T;T⁻¹]) : A ⟶ B) φ
    (cocharacterPoint l A) (by
      refine subgroupPoints_injective P.radical (Eq.trans ?_
        (PositiveGradedBialgebra.CharacterAction.subgroupPoints_act _ _ _).symm)
      refine (hgm φ).trans (Eq.trans ?_ (congrArg (fun u ↦ _ * u * _) (hgm _).symm))
      rw [← hD]
      refine Eq.trans ?_ (conj_prod_rootPoints D _ j _).symm
      refine congrArg List.prod (congrArg List.ofFn (funext fun q ↦ congrArg (D.x (j q)) ?_))
      rw [hφ, single_eq_C_mul_T, mul_comm]
      exact (congrArg (· ⊗ₜ[k] _) (one_mul (f q)).symm).trans
        (Algebra.TensorProduct.tmul_mul_tmul ..).symm)
  refine ⟨b, i, e, s, hi, fun q ↦ (hs _).trans (congrArg e (hφ q)), fun ζ z hz τ hτ hT ↦ ?_⟩
  have hC (y : A) : τ.borel.map (e (C y)) = e (C y) := by
    have := congrArg (fun m : a ⟶ b ↦ m.borel.map y) hτ
    rw [← show i.borel.map y = e (C y) from hi y]
    exact this
  have hTn (m : ℤ) : τ.borel.map (e (T m)) =
      algebraMap k b.borel.algebra (ζ ^ m : kˣ) * e (T m) := by
    let θ : Multiplicative ℤ →* b.borel.algebra := e.toAlgHom.toMonoidHom.comp
      { toFun m := T m.toAdd
        map_one' := T_zero
        map_mul' _ _ := T_add _ _ }
    have hθ : τ.borel.map.hom.toMonoidHom.comp θ = ((algebraMap k b.borel.algebra).toMonoidHom.comp
        ((Units.coeHom k).comp (zpowersHom kˣ ζ))) * θ := MonoidHom.ext_mint (hT.trans (by
      simp [θ, Algebra.smul_def]))
    exact DFunLike.congr_fun hθ (ofAdd m)
  have hroot (q) : ζ ^ l (D.P.root (j q)) = 1 := by
    rw [← hz, (QuotientAddGroup.eq_zero_iff _).2 (mem_closure_simpleRoots hdeg (hj q))]
    exact Units.ext (map_one (algHomEquivSpec.symm _))
  have hsq (q) : s.borel.map (x q) = e (C (x q)) * e (T (l (D.P.root (j q)))) := by
    refine ((hs _).trans (congrArg e (hφ q))).trans ?_
    rw [single_eq_C_mul_T, map_mul]
  refine H τ hτ (CommAlgCat.hom_ext ((AlgHom.cancel_right hx.2).1
    (MvPolynomial.algHom_ext fun q ↦ ?_))) hZ z ?_
  · refine (congrArg (fun y ↦ τ.borel.map (s.borel.map y)) (MvPolynomial.aeval_X x q)).trans
      (Eq.trans ?_ (congrArg (fun y ↦ s.borel.map y) (MvPolynomial.aeval_X x q)).symm)
    refine (congrArg τ.borel.map (hsq q)).trans (Eq.trans ?_ (hsq q).symm)
    rw [map_mul, hC, hTn, hroot, Units.val_one, map_one, one_mul]
  · let t : Multiplicative Λ →* b.borel.algebra :=
      e.toAlgHom.toMonoidHom.comp (cocharacterPoint l A)
    let t' : Multiplicative Λ →* b.borel.algebra := (algebraMap k b.borel.algebra).toMonoidHom.comp
      ((Units.coeHom k).comp ((zpowersHom kˣ ζ).comp (AddMonoidHom.toMultiplicative l)))
    have ht : τ.borel.map.hom.toRingHom.toMonoidHom.comp t = t * t' :=
      MonoidHom.ext fun β ↦ (hTn (l β.toAdd)).trans (mul_comm _ _)
    have ht' : charPoint t' ≫ P.torusInclusion ≫ P.borelInclusion = toUnit _ ≫ z ≫ centreMap P :=
      charPoint_eq_central fun β ↦ congrArg (algebraMap k b.borel.algebra)
        (congrArg Units.val (hz β)).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((affineMap_charPoint τ.borel.map t).trans (congrArg charPoint ht))).trans ?_)
    have h₁ (t) := BorelTorus.charPoint_borelInclusion (P := P.toBorelTorus)
      (A := b.borel.algebra) t
    refine (h₁ _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (h₁ t) ((h₁ t').symm.trans ht').symm).symm)
    rw [torusPoint_mul, map_mul]

end SatakeTheory.MainEquivalence
