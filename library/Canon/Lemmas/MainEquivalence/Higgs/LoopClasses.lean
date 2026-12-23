import Canon.Lemmas.MainEquivalence.Covectors.BundleForms
import Canon.Lemmas.MainEquivalence.Higgs.OffPlaces

/-!
# The class of a bundle changed by a loop

Let a bundle be changed at a point by the loop `1 + ε u`.  Over two charts of the curve the
deformation has a class: the difference of the lifts of the derivation `ε ↦ 1`.  The value of a
covector of the stack of bundles on the loop is its value on the class, and the class is the
difference of two sections of the adjoint bundle, one for each chart, that are regular off the point
and equal to `u` on the disc there.

## Main definitions

* `ClassicalLanglands.Glueing.IsLoopClass`: the sections of the adjoint bundle on a chart.

## Main results

* `ClassicalLanglands.Glueing.IsLoopClass.mem_generatedLattice`: they are regular off the point.
* `ClassicalLanglands.Glueing.IsLoopClass.exists_adjointValue_add_eq`: their values on the disc.
* `ClassicalLanglands.Glueing.exists_isLoopClass`: the class is the difference of two of them.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicSet BeilinsonDrinfeldGrassmannian CurveField HopfAlgebra LaurentSeries TensorProduct
open SatakeTheory.CoarseFunctor
open IsUniformizerAt (expansionWith)
open LanglandsStatement (hopfGroup)
open scoped PowerSeries LaurentSeries

namespace ClassicalLanglands.Glueing

section Precomp

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {P : OffPoint (hopfGroup k H) C} {D : CommAlgCat.{u} k} {δ : P.algebra ⟶ D}
  {g : C.meet.obj (op D) ⟶ hopfGroup k H} {E : Glueing P} {F : Glueing ((P.push δ).move g)}
  {B₁ B₂ B₁' B₂' : Type u} [CommRing B₁] [Algebra k B₁] [CommRing B₂] [Algebra k B₂] [CommRing B₁']
  [Algebra k B₁'] [CommRing B₂'] [Algebra k B₂'] {φ : B₂ →ₐ[k] B₁} {φ' : B₂' →ₐ[k] B₁'}
  {N₁ : AffineTorsor k H B₁} {N₂ : AffineTorsor k H B₂} {M₁ : AffineTorsor k H B₁'}
  {M₂ : AffineTorsor k H B₂'} {e₁ : N₁.torsor.tot ⟶ E.torsor.tot}
  {f₂ : N₂.torsor.tot ⟶ F.torsor.tot} {q : AffineTorsor.Hom φ N₂ N₁}
  {q' : AffineTorsor.Hom φ' M₂ M₁} {ψ₁ : B₁' →ₐ[k] B₁}
  {ψ₂ : B₂' →ₐ[k] B₂} {S : Type u} [CommRing S] [Algebra k S] {a : N₁ →ₐ[k] S} {τ : N₂ →ₗ[k] S}

/-- Constant derivations over a larger part of the curve. -/
theorem IsConstantDerivation.precomp (h : IsConstantDerivation e₁ f₂ q a τ)
    (m₁ : AffineTorsor.Hom ψ₁ M₁ N₁) (m₂ : AffineTorsor.Hom ψ₂ M₂ N₂)
    (hq : ∀ y, q.toAlgHom (m₂.toAlgHom y) = m₁.toAlgHom (q'.toAlgHom y))
    {e₁' : M₁.torsor.tot ⟶ E.torsor.tot} {f₂' : M₂.torsor.tot ⟶ F.torsor.tot}
    (he : m₁.specMap ≫ e₁' = e₁) (hf : m₂.specMap ≫ f₂' = f₂) :
    IsConstantDerivation e₁' f₂' q' (a.comp m₁.toAlgHom) (τ ∘ₗ m₂.toAlgHom.toLinearMap) := by
  obtain ⟨t, ht, hc⟩ := h
  refine ⟨t.comp m₂.toAlgHom, fun y ↦ (ht _).trans
    (congrArg (fun z ↦ TrivSqZeroExt.inl (a z) + TrivSqZeroExt.inr (τ (m₂.toAlgHom y))) (hq y)), ?_⟩
  rw [← he, ← hf, AffineTorsor.pointEquiv_specMap_assoc,
    AffineTorsor.pointEquiv_specMap_assoc] at hc
  exact hc

end Precomp

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t} {A : Type u} [CommRing A]
  [Algebra k A] (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X)
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {P : OffPoint (hopfGroup k H) (pointCover ht)} {E : Glueing P}
  {N : AffineTorsor k H (P.algebra ⊗[k] A)} (i : N.torsor.tot ⟶ E.torsor.tot)
  {K : Type u} [Field K] [Algebra k K] {Q : AffineTorsor k H K}
  {χ : P.algebra ⊗[k] A →ₐ[k] K} (a : AffineTorsor.Hom χ N Q) {d : ℕ}
  (e : Module.Basis (Fin d) k (adjointComodule k H)) (u : tangentSpace k H P.algebra⸨X⸩)
  (v : Q.rows (adjointCoeff e))

/-- The section `v` of the adjoint bundle is the difference of a lift of the derivation `ε ↦ 1` to
the bundle changed by the loop `1 + ε u`, over a chart, and the lift that is constant off the
point. -/
def IsLoopClass : Prop :=
  ∃ (F : Glueing ((P.push (toDualNumbers P.algebra)).move
      (loopSection k H (dualNumbers P.algebra) (tangentLoop u))))
    (M : AffineTorsor k H (DualNumber P.algebra ⊗[k] A)) (f : M.torsor.tot ⟶ F.torsor.tot)
    (q : AffineTorsor.Hom (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k P.algebra P.algebra)
      (AlgHom.id k A)) M N) (τ : M →ₗ[k] Q) (δ : M →ₗ[k] N),
    IsBaseChange M.torsor F.torsor (prodChart j (DualNumber P.algebra)) f ∧
    q.specMap ≫ f = i ≫ (F.hom E (OffPoint.moveTo P.ofConstant
      (map_loopSection_tangentLoop u))).torsor.hom ∧
    IsTorsorDerivation (a.comp q (χ := χ.comp (Algebra.TensorProduct.map
      (TrivSqZeroExt.fstHom k P.algebra P.algebra) (AlgHom.id k A))) fun _ ↦ rfl) (χ.toLinearMap ∘ₗ
        ((TrivSqZeroExt.sndHom P.algebra P.algebra).restrictScalars k).rTensor A) τ ∧
    IsConstantDerivation i f q a.toAlgHom τ ∧
    IsTorsorDerivation q
      (((TrivSqZeroExt.sndHom P.algebra P.algebra).restrictScalars k).rTensor A) δ ∧
    ∀ y, (AffineTorsor.rowsEquivVertical e Q v).1 (a.toAlgHom (q.toAlgHom y)) =
      a.toAlgHom (δ y) - τ y

variable {j i a e u v}

/-- The class is regular off the point. -/
theorem IsLoopClass.mem_generatedLattice (h : IsLoopClass j i a e u v)
    (h₁ : IsBaseChange N.torsor E.torsor (prodChart j P.algebra) i)
    {L : Type*} [Field L] [Algebra L K] {z : Place L K} {χ' : P.algebra ⊗[k] A →+* z.ring}
    (hχ : ∀ b, (χ' b : K) = χ b) (hz : ∀ p : PrimeSpectrum z.ring, j.left (p.comap (χ'.comp
      (Algebra.TensorProduct.includeRight (R := k)).toRingHom)) ≠ ratPointImage x) :
    letI := AffineTorsor.constantsModule (c := adjointCoeff e) L Q
    v ∈ generatedLattice (fun u : N.rows (adjointCoeff e) ↦ a.mapRows u) z := by
  obtain ⟨F, M, f, q, τ, δ, h₂, hq, hτ, hτc, hδ, hv⟩ := h
  exact Glueing.mem_generatedLattice e _ h₁ h₂ hq hτ hτc hδ hv hχ hz

/-- The class is `u` in a frame on the disc, up to tangent vectors without poles. -/
theorem IsLoopClass.exists_adjointValue_add_eq (h : IsLoopClass j i a e u v) {ε : A →ₐ[k] k⟦X⟧}
    (hε : discMap ht = algHomEquivSpec ε ≫ j) {σ : N →ₐ[k] P.algebra⟦X⟧}
    (hσ : N.pointEquiv σ ≫ i = E.frame)
    (hσ' : σ.comp (IsScalarTower.toAlgHom k (P.algebra ⊗[k] A) N) = expansionWith ε P.algebra)
    {S : Type u} [CommRing S] [Algebra k S] {f : P.algebra⸨X⸩ →ₐ[k] S} {ρ : Q →ₐ[k] S}
    (hρ : ∀ y, ρ (a.toAlgHom y) = f (ofPowerSeriesAlgHom k P.algebra (σ y))) :
    ∃ v', AffineTorsor.adjointValue e ρ v +
      tangentBaseChange (f.comp (ofPowerSeriesAlgHom k _)) v' = tangentBaseChange f u := by
  obtain ⟨F, M, f, q, τ, δ, h₂, hq, hτ, hτc, hδ, hv⟩ := h
  exact Glueing.exists_adjointValue_add_eq e _ hε h₂ hq hσ hσ' hρ hτ hτc hδ hv

section Charts

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.BunG.TwoChartTorsor (IsLiftDifference)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

/-- The restriction of a torsor to the overlap of two charts. -/
theorem _root_.ClassicalLanglands.BunG.IsRealisation.isBaseChange_overlap {C : TwoChartCover X.hom}
    {R : Type u} [CommRing R] [Algebra k R]
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {M : TwoChartTorsor H C.toTwoChartCurve R} {q₀ : M.P₀.torsor.tot ⟶ T.tot}
    {q₁ : M.P₁.torsor.tot ⟶ T.tot} (h : BunG.IsRealisation T M q₀ q₁) :
    IsBaseChange M.P.torsor T (prodChart (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) R)
      (M.ι₀.specMap ≫ q₀) := by
  have h₁ := algHomEquivSpec_map_prodChart (AlgHom.id k R) (g := C.toTwoChartCurve.i₀)
    (ι₀ := C.ι₀) rfl
  rw [algHomEquivSpec_id, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h₁
  have h₂ : algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫ C.chart₀ R =
      prodChart (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) R :=
    Eq.trans (congrArg (algHomEquivSpec · ≫ _) (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)) h₁
  exact h₂ ▸ M.ι₀.isBaseChange.comp h.isBaseChange₀

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {P : OffPoint (hopfGroup k H) (pointCover ht)} {E : Glueing P} {C : TwoChartCover X.hom}
  {B : Restriction C E.toBun} {ψ : P.algebra ⊗[k] C.toTwoChartCurve.A →ₐ[k] K}
  {Q : AffineTorsor k H K} (b : AffineTorsor.Hom ψ B.family.P Q)
  {χ₀ : P.algebra ⊗[k] C.toTwoChartCurve.A₀ →ₐ[k] K}
  (h₀ : ∀ c, χ₀ c = ψ (C.toTwoChartCurve.res₀ P.algebra c))
  {χ₁ : P.algebra ⊗[k] C.toTwoChartCurve.A₁ →ₐ[k] K}
  (h₁ : ∀ c, χ₁ c = ψ (C.toTwoChartCurve.res₁ P.algebra c))
  (e : Module.Basis (Fin d) k (adjointComodule k H)) {u : tangentSpace k H P.algebra⸨X⸩}
  (hψ : ∀ p : PrimeSpectrum K, (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀).left (p.comap
    (ψ.comp Algebra.TensorProduct.includeRight).toRingHom) ≠ ratPointImage x)

include hψ

/-- The classes of a loop in the restrictions of the changed bundle to two charts. -/
theorem exists_isLoopClass_of_isRealisation
    {F : Glueing ((P.push (toDualNumbers P.algebra)).move
      (loopSection k H (dualNumbers P.algebra) (tangentLoop u)))}
    {M : TwoChartTorsor H C.toTwoChartCurve (DualNumber P.algebra)}
    {f₀ : M.P₀.torsor.tot ⟶ F.torsor.tot} {f₁ : M.P₁.torsor.tot ⟶ F.torsor.tot}
    (hM : BunG.IsRealisation F.torsor M f₀ f₁)
    {h : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k P.algebra P.algebra) M B.family}
    (hh₀ : h.hom₀.specMap ≫ f₀ = B.map₀ ≫ (F.hom E (OffPoint.moveTo P.ofConstant
      (map_loopSection_tangentLoop u))).torsor.hom)
    (hh₁ : h.hom₁.specMap ≫ f₁ = B.map₁ ≫ (F.hom E (OffPoint.moveTo P.ofConstant
      (map_loopSection_tangentLoop u))).torsor.hom)
    {κ : B.family.P.rows (adjointCoeff e)}
    (hκ : IsLiftDifference h ((TrivSqZeroExt.sndHom P.algebra P.algebra).restrictScalars k)
      (AffineTorsor.rowsEquivVertical e _ κ)) :
    ∃ v₀ v₁ : Q.rows (adjointCoeff e), v₀ + b.mapRows κ = v₁ ∧
      IsLoopClass C.ι₀ B.map₀ (b.comp B.family.ι₀ h₀) e u v₀ ∧
      IsLoopClass C.ι₁ B.map₁ (b.comp B.family.ι₁ h₁) e u v₁ := by
  obtain ⟨-, d₀, d₁, d, hd₀, hd₁, hd, hι₀, hι₁⟩ := hκ
  have hi₀ : B.family.ι₀.specMap ≫ h.hom₀.specMap = h.homOverlap.specMap ≫ M.ι₀.specMap :=
    (algHomEquivSpec_comp _ _).symm.trans
      ((congrArg algHomEquivSpec h.comm₀).symm.trans (algHomEquivSpec_comp _ _))
  have hi₁ : B.family.ι₁.specMap ≫ h.hom₁.specMap = h.homOverlap.specMap ≫ M.ι₁.specMap :=
    (algHomEquivSpec_comp _ _).symm.trans
      ((congrArg algHomEquivSpec h.comm₁).symm.trans (algHomEquivSpec_comp _ _))
  have hq : h.homOverlap.specMap ≫ M.ι₀.specMap ≫ f₀ = (B.family.ι₀.specMap ≫ B.map₀) ≫
      (F.hom E (OffPoint.moveTo P.ofConstant (map_loopSection_tangentLoop u))).torsor.hom := by
    rw [← reassoc_of% hi₀, hh₀, Category.assoc]
  obtain ⟨τ, hτ, hτc⟩ := exists_isConstantDerivation_chart _ B.isRealisation.isBaseChange_overlap
    hM.isBaseChange_overlap hq b hψ
  obtain ⟨w, hw⟩ := (hd.postcomp (g' := b) (e := b.comp h.homOverlap (χ := ψ.comp
    (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k P.algebra P.algebra) (AlgHom.id k _)))
      fun _ ↦ rfl) fun _ ↦ rfl).exists_vertical_sub hτ
  obtain ⟨v, rfl⟩ := (AffineTorsor.rowsEquivVertical e Q).surjective w
  have hc₀ (y : M.P₀) : h.homOverlap.toAlgHom (M.ι₀.toAlgHom y) =
    B.family.ι₀.toAlgHom (h.hom₀.toAlgHom y) := DFunLike.congr_fun h.comm₀ y
  have hc₁ (y : M.P₁) : h.homOverlap.toAlgHom (M.ι₁.toAlgHom y) =
    B.family.ι₁.toAlgHom (h.hom₁.toAlgHom y) := DFunLike.congr_fun h.comm₁ y
  let D := (TrivSqZeroExt.sndHom P.algebra P.algebra).restrictScalars k
  refine ⟨v, _, rfl, ⟨F, M.P₀, f₀, h.hom₀, τ ∘ₗ M.ι₀.toAlgHom.toLinearMap, d₀, hM.isBaseChange₀,
    hh₀, ?_, hτc.precomp B.family.ι₀ M.ι₀ hc₀ rfl rfl, hd₀, fun y ↦ ?_⟩, ⟨F, M.P₁, f₁, h.hom₁,
    τ ∘ₗ M.ι₁.toAlgHom.toLinearMap, d₁, hM.isBaseChange₁, hh₁, ?_,
    hτc.precomp B.family.ι₁ M.ι₁ hc₁ B.isRealisation.comm.symm hM.comm.symm, hd₁, fun y ↦ ?_⟩⟩
  · have hl : χ₀.toLinearMap ∘ₗ D.rTensor _ = (ψ.toLinearMap ∘ₗ D.rTensor _) ∘ₗ
          ((C.toTwoChartCurve.res₀ (DualNumber P.algebra)).restrictScalars k).toLinearMap :=
      TensorProduct.ext' fun r a ↦ h₀ _
    exact hl ▸ hτ.precomp (g := M.ι₀) fun y ↦ congrArg b.toAlgHom (hc₀ y).symm
  · refine (congrArg _ (congrArg b.toAlgHom (hc₀ y).symm)).trans ((hw _).trans ?_)
    exact congrArg (b.toAlgHom · - _) (hι₀ y)
  · have hl : χ₁.toLinearMap ∘ₗ D.rTensor _ = (ψ.toLinearMap ∘ₗ D.rTensor _) ∘ₗ
          ((C.toTwoChartCurve.res₁ (DualNumber P.algebra)).restrictScalars k).toLinearMap :=
      TensorProduct.ext' fun r a ↦ h₁ _
    exact hl ▸ hτ.precomp (g := M.ι₁) fun y ↦ congrArg b.toAlgHom (hc₁ y).symm
  · rw [map_add]
    refine (congrArg₂ (· + ·) ((congrArg _ (congrArg b.toAlgHom (hc₁ y).symm)).trans (hw _))
      (b.rowsEquivVertical_mapRows e κ _)).trans ?_
    rw [sub_add_eq_add_sub]
    exact congrArg (· - _) ((map_add b.toAlgHom _ _).symm.trans (congrArg b.toAlgHom (hι₁ y)))

/-- **The class of a loop on two charts.** -/
theorem exists_isLoopClass {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) (u) :
    ∃ κ : B.family.P.rows (adjointCoeff e),
      (∀ (ξ : Covector (X := bunStack X (hopfGroup k H)) E.toBun) (l : B.family.AdjointForm),
        (∀ {w : BunPoint X (hopfGroup k H)} (W : Restriction C w) (g : w ⟶ E.toBun) (D)
          (κ : B.family.P.vertical), IsLiftDifference (W.hom B g) D.1 κ → ξ.toFun g D = l.toFun κ) →
        E.loopForm ξ u = l.toFun (AffineTorsor.rowsEquivVertical e _ κ)) ∧
      ∃ v₀ v₁ : Q.rows (adjointCoeff e), v₀ + b.mapRows κ = v₁ ∧
        IsLoopClass C.ι₀ B.map₀ (b.comp B.family.ι₀ h₀) e u v₀ ∧
        IsLoopClass C.ι₁ B.map₁ (b.comp B.family.ι₁ h₁) e u v₁ := by
  let F := (Glueing.nonempty ((P.push (toDualNumbers P.algebra)).move
    (loopSection k H (dualNumbers P.algebra) (tangentLoop u)))).some
  let W := restriction C F.toBun
  let g := F.hom E (OffPoint.moveTo P.ofConstant (map_loopSection_tangentLoop u))
  let D : tangentVectors g.map.hom := dualVector P.algebra
  have hD (a b : F.toBun.algebra) :
    D.1 (a * b) = g.map.hom a * D.1 b + g.map.hom b * D.1 a := D.2 a b
  have h : ∃ κ, IsLiftDifference (W.hom B g) D.1 (AffineTorsor.rowsEquivVertical e _ κ) :=
    (TwoChartTorsor.exists_isLiftDifference hμ (W.hom B g) hD).elim fun κ hκ ↦
      ⟨(AffineTorsor.rowsEquivVertical e _).symm κ,
        ((AffineTorsor.rowsEquivVertical e _).apply_symm_apply κ).symm ▸ hκ⟩
  refine h.elim fun κ hκ ↦ ⟨κ, fun ξ l hl ↦ ?_, ?_⟩
  · exact (toFun_hom ξ F _ D).symm.trans (hl W g D _ hκ)
  · exact exists_isLoopClass_of_isRealisation (F := F) (M := W.family) (h := W.hom B g) b h₀ h₁ e hψ
      W.isRealisation (W.hom_spec B g).1 (W.hom_spec B g).2 hκ

end Charts

end ClassicalLanglands.Glueing
