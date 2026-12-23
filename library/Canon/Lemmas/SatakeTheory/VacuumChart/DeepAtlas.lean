import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootedPoint
import Canon.Lemmas.SatakeTheory.VacuumChart.DeepBundle
import Canon.Lemmas.SatakeTheory.VacuumChart.Slice
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceChart
import Canon.Lemmas.SatakeTheory.VacuumChart.TwistedMaps
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightLift

/-!
# The fibres of deep families

The members of a deep family with a fixed torsor of the torus are an atlas of the bundles of the
unipotent radical that are twisted by this torsor, and characters given by functionals are linear
forms in the parameters. The atlas maps to the family over the gerbe of square roots of a line.

## Main results

* `SatakeTheory.CoarseFunctor.exists_hom_ofGenerator_of_isSquare`: maps of points lift to the gerbe of
  square roots of a line.
* `SatakeTheory.CoarseFunctor.DeepFamily.exists_atlas`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SplitTorus
open HopfAlgebra (PointDerivation adjointCoact IsReductive Pinning)
open BunUnipotent LanglandsStatement DerivedGeometry
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (span_square_self)

universe u

namespace SatakeTheory.CoarseFunctor

section Root

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Maps of points lift to the gerbe of square roots** of a line if the root at the target is free
and the units there are squares. -/
theorem exists_hom_ofGenerator_of_isSquare {a : X.obj} {l : L.module a}
    (hl : Submodule.span (X.p.obj a) {l} = ⊤) (Q : SquareRootPoint L)
    [Module.Free (X.p.obj Q.point) Q.root] (hsq : ∀ u : X.p.obj Q.point, IsUnit u → IsSquare u)
    (f : a ⟶ Q.point) : ∃ g : SquareRootPoint.ofGenerator a l hl ⟶ Q, g.point = f := by
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free (X.p.obj Q.point) Q.root)
  have hδ : Submodule.span (X.p.obj Q.point) {e.symm 1} = ⊤ :=
    Submodule.eq_top_iff'.2 fun x ↦ Submodule.mem_span_singleton.2
      ⟨e x, by rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]⟩
  have hl' := L.span_map f hl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (span_square_self Q hδ ▸ Submodule.mem_top (x := L.map f l))
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1
    (hl' ▸ Submodule.mem_top (x := Q.square (e.symm 1) (e.symm 1)))
  have h : IsUnit c := .of_mul_eq_one c' (smul_left_injective_of_span_eq_top hl' (by
    rw [mul_smul, hc', hc, one_smul]))
  obtain ⟨s, rfl⟩ := hsq c h
  obtain ⟨g, hg, -⟩ := SquareRootPoint.exists_hom_ofGenerator (he := hl) Q f (s • e.symm 1)
    (by rw [Submodule.span_singleton_smul_eq (isUnit_of_mul_isUnit_left h), hδ])
    (by rw [LinearMap.map_smul₂, map_smul, smul_smul, hc])
  exact ⟨g, hg⟩

end Root

namespace DeepFamily

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsAddTorsionFree Λ]
  (hG : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H} {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
  {V : ModuleCat.{u} k} [Module.Invertible k V]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
  (c : TwoCharts Λ X F (chartAlg X.hom C.U₀) (chartAlg X.hom C.U₁) (chartAlg X.hom (C.U₀ ⊓ C.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι C.isAffineOpen₀) (hc₁ : c.chart₁ = chartι C.isAffineOpen₁)
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve k}
  (F₀ : U₀.Frame (TwoChartTorsor.torusTransition (overlapPoint C c)))
  (D : DeepFamily C.toTwoChartCurve P.toBorelTorus hd)

include hG hc₀ hc₁ F₀ in
/-- **The fibres of a deep family are atlases** of the bundles with fixed torus bundle. -/
theorem exists_atlas {l : L.module D.bundle} (hl : Submodule.span
    ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj D.bundle) {l} = ⊤)
    {φ : D.Base →ₐ[k] k} (u : TwoChartTorsor.Hom φ D.torus U₀) :
    ∃ (N : ℕ) (a₀ : BunUnipotentPoint P.toBorelTorus X F)
      (g : (SquareRootPoint.ofGenerator D.bundle l hl : (squareRootGerbe L).obj) ⟶
        (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a₀),
      let x (i : Fin D.rank) := ((squareRootGerbe L).p.map g).hom
        (.X i : MvPolynomial (Fin D.rank) D.Base)
      (∀ y : D.Base, ((squareRootGerbe L).p.map g).hom (.C y : MvPolynomial (Fin D.rank) D.Base) =
        algebraMap k _ (φ y)) ∧ Function.Bijective (MvPolynomial.aeval (R := k) x) ∧
      (∀ a : BunUnipotentPoint P.toBorelTorus X F, ∃ (b : BunUnipotentPoint P.toBorelTorus X F)
        (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
          ∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
            ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀) ∧
      ∀ ψ l', HasRootFunctionals c ψ l' → ∃ value : Fin D.rank → k,
        (∀ j, value j ≠ 0 → -D.weight j ∈ P.simpleRoots) ∧
        (∀ α, l' α ≠ 0 → ∃ j, -D.weight j = α ∧ value j ≠ 0) ∧
          lineValue ψ a₀ = ∑ j, value j • x j := by
  obtain ⟨T₀, ⟨p⟩⟩ := D.split.exists_hom φ
  obtain ⟨r₀, hr₀⟩ := D.reduction.exists_familyAlong_hom p u
  have hv (l) : p.homOverlap.mapRows (D.row l) ∈ weightRows r₀.hom _ (D.weight l) :=
    map_mem_weightRows (u := u.homOverlap) hr₀.comp (D.row_mem l)
  let R := MvPolynomial (Fin D.rank) k
  obtain ⟨T', ⟨j⟩⟩ := T₀.exists_hom (IsScalarTower.toAlgHom k k R)
  choose η hη using fun l ↦
    exists_nilpotentDerivation j.homOverlap (weightDerivation r₀ hd (D.weight_ne_zero l) (hv l))
  obtain ⟨E, v, hv', G, w, hw, W, ⟨h⟩, ⟨N, -, hN⟩, hchar⟩ := exists_slicePoint hG C c hc₀ hc₁ r₀ F₀
    hd D.neg_weight_mem D.weight_ne_zero hv (D.existsUnique_sub_sum_mem φ r₀ p u hr₀) j hη
  obtain ⟨q⟩ := nonempty_hom_twist_map p
    (δ := fun l ↦ weightDerivation D.reduction hd (D.weight_ne_zero l) (D.row_mem l))
    (δ' := fun l ↦ weightDerivation r₀ hd (D.weight_ne_zero l) (hv l))
    (fun l a ↦ apply_adjointDerivation hd p.homOverlap (D.row l) a) D.inclusion D.field_map j hη
  let a₀ : BunUnipotentPoint P.toBorelTorus X F := ⟨⟨.of k R, E⟩, v, hv', G, w, hw⟩
  let Q : SquareRootPoint L := (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a₀
  obtain ⟨f, hf⟩ := (D.restriction.arrow_bijective W).surjective
    ⟨CommAlgCat.ofHom (MvPolynomial.mapAlgHom φ), h.comp q⟩
  have hf : f.map = CommAlgCat.ofHom (MvPolynomial.mapAlgHom φ) :=
    congrArg LanglandsSpectral.ChartFamily.Map.base hf
  have : IsDomain ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj Q.point) :=
    inferInstanceAs (IsDomain R)
  have : UniqueFactorizationMonoid
      ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj Q.point) :=
    inferInstanceAs (UniqueFactorizationMonoid R)
  obtain ⟨g, hg⟩ := exists_hom_ofGenerator_of_isSquare hl Q (fun (u : R) hu ↦ by
    obtain ⟨c, -, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_eq_mul_self c
    exact ⟨.C z, map_mul _ _ _⟩) f
  have hg (y : MvPolynomial (Fin D.rank) D.Base) :
      ((squareRootGerbe L).p.map g).hom y = MvPolynomial.map (φ : D.Base →+* k) y :=
    (congrArg (fun f : D.bundle ⟶ Q.point ↦ f.map.hom y) hg).trans
      (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hf) y)
  have hX (l) : ((squareRootGerbe L).p.map g).hom (.X l : MvPolynomial (Fin D.rank) D.Base) =
      (.X l : R) := (hg _).trans (MvPolynomial.map_X _ _)
  refine ⟨N, a₀, g, fun y ↦ (hg _).trans (MvPolynomial.map_C _ _), ?_, hN, fun ψ l' hψ ↦ ?_⟩
  · refine (congrArg (fun x : Fin D.rank → R ↦ Function.Bijective (MvPolynomial.aeval (R := k) x))
      (funext hX)).mpr ?_
    rw [MvPolynomial.aeval_X_left]
    exact Function.bijective_id
  · obtain ⟨value, h₁, h₂, h₃⟩ := hchar ψ l' hψ
    exact ⟨value, fun j hj ↦ (h₁ j hj).fst, h₂,
      h₃.trans (Finset.sum_congr rfl fun l _ ↦ congrArg _ (hX l).symm)⟩

end DeepFamily

end SatakeTheory.CoarseFunctor
