import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ChartCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AdaptedPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CompatibleCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ResultCovectors

/-!
# Compatible covectors from a chart

Let a closed subscheme `S` of a smooth scheme `T` map to the scheme of types of modifications.  A
characteristic covector of the direct image to the product with `T` of a crystal given by
modifications gives a compatible one of the crystal that is modified, near a chart of `T`.

## Main results

* `SatakeTheory.Transforms.LocalModification.exists_isCompatiblePoint`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint Opposite TensorProduct
open AlgebraicGeometry (Spec Scheme IsClosedImmersion IsSeparated LocallyOfFiniteType QuasiCompact
  algSpec IsOpenImmersion)
open CategoryTheory.Limits (IsZero)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Γ S T : Over (Spec (.of k))} {E E' E'' B Z : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {N : Crystals B} {P : Crystals E}
  {ν : A →ₐ[k] End N} {π : A →ₐ[k] End P}

/-- **Compatible covectors** from the product with a chart of a smooth scheme. -/
theorem LocalModification.exists_isCompatiblePoint (hE : IsProduct s t) (hB : B.HasFibreProducts)
    (hB' : HasCharts B) (hZ : Z.HasFibreProducts) [IsSeparated T.hom] [QuasiCompact T.hom]
    [LocallyOfFiniteType T.hom] {i : S ⟶ T}
    [IsClosedImmersion i.left] {g : S ⟶ Γ} {s' : E'.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {t' : E'.toBasedCategory ⥤ᵇ (schemePoints T).toBasedCategory} (hE' : IsProduct s' t')
    {s'' : E''.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {t'' : E''.toBasedCategory ⥤ᵇ (schemePoints S).toBasedCategory} (hE'' : IsProduct s'' t'')
    {f : E''.toBasedCategory ⥤ᵇ E'.toBasedCategory} (hf : f.comp s' = s'')
    (hf' : f.comp t' = t''.comp (schemeMap i)) {f' : E''.toBasedCategory ⥤ᵇ E.toBasedCategory}
    (hg : f'.comp s = s'') (hg' : f'.comp t = t''.comp (schemeMap g))
    {L : Crystals (schemePoints S)} {G : Crystals E'} {γ : A →ₐ[k] End G}
    (hG : IsPushed f (tensorAction ((Crystals.pull t'').obj L) (mapAction (Crystals.pull f') π)) γ)
    {U : Γ.left.Opens} {K : Crystals (schemePoints (openPart U))}
    (M : LocalModification s t ν π U K)
    {R : CommAlgCat.{u} k} [Algebra.Smooth k R] {r : (algSpec (.of k)).obj (op R) ⟶ T}
    [IsOpenImmersion r.left] {I : Ideal R} {r' : (algSpec (.of k)).obj (op (.of k (R ⧸ I))) ⟶ S}
    (hr : IsPullback r' ((algSpec (.of k)).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op) i r)
    {u : (algSpec (.of k)).obj (op (.of k (R ⧸ I))) ⟶ openPart U} (hu : u ≫ openPartι U = r' ≫ g)
    {e : E'.obj} (he : IsField (E'.p.obj e)) [IsDomain (E'.p.obj e)] (n : schemePoint r ⟶ t'.obj e)
    {ê : M.part.obj} (hê : IsField (M.part.p.obj ê)) (mê : s'.obj e ⟶ (M.inclusion.comp s).obj ê)
    (nê : schemePoint u ⟶ M.type.obj ê)
    (hn : CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) ≫ imageMap M.type nê =
      imageMap t' n ≫ eqToHom (s'.w_obj e).symm ≫ imageMap (M.inclusion.comp s) mê)
    {z : Z.obj} (hz : Z.HasInfinitesimalLifting z) [Algebra.Smooth k (Z.p.obj z)]
    (m : z ⟶ s'.obj e) {χ : A →ₐ[k] Z.p.obj (s'.obj e)} {ξ : Covector (s'.obj e)}
    {η : Covector (t'.obj e)} (h : Crystals.IsCharacteristic γ ((algebraIso s' e).toAlgHom.comp χ)
      (ξ.pullback s' + η.pullback t')) :
    ¬ IsZero ((Crystals.pull (schemeMap u)).obj K) ∧ ∃ w : M.points.obj,
      IsCompatiblePoint M.base M.kind M.result ν χ ξ w ∧ Nonempty (ê ⟶ M.forget.obj w) := by
  have : Algebra.FiniteType k ((schemePoints (openPart U)).p.obj (schemePoint u)) :=
    inferInstanceAs (Algebra.FiniteType k (R ⧸ I))
  obtain ⟨w, m', n', b, l, ⟨h₁, h₂, hP⟩, hb, hbs, ⟨d, ⟨a⟩⟩, v, φ, φ', hv, hv', hm, hn'⟩ :=
    M.isModified.exists_isAdapted M.isProduct hB hB' hz hê (m ≫ mê) nê
  let _ := hv.toField
  obtain ⟨Q, _, _, Φ, Ψ, ω, κ, hQ, hΦ, hΨ, hω, hκ, ⟨q, ⟨c⟩⟩, h₃, h₄, D, hD, hD'⟩ :=
    exists_chart_extension (I := I) a
      (φ := Algebra.TensorProduct.productMap (imageMap M.kind n').hom (imageMap M.base m').hom)
      (ψ := Algebra.TensorProduct.productMap (imageMap M.kind n').hom (imageMap M.result l).hom)
      ((Algebra.TensorProduct.productMap_left _ _).trans
        (Algebra.TensorProduct.productMap_left _ _).symm) h₁ h₂ (M.points.p.map φ).hom
  let φR : R ⟶ .of k Q := CommAlgCat.ofHom (Φ.comp Algebra.TensorProduct.includeLeft)
  let φZ : Z.p.obj z ⟶ .of k Q := CommAlgCat.ofHom (Φ.comp Algebra.TensorProduct.includeRight)
  let ψ : B.p.obj b ⟶ .of k Q := CommAlgCat.ofHom Ψ
  let J : Ideal Q := I.map (Φ.comp Algebra.TensorProduct.includeLeft).toRingHom
  let p : CommAlgCat.of k Q ⟶ .of k (Q ⧸ J) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)
  let ω' : M.points.p.obj w ⟶ .of k (Q ⧸ J) := CommAlgCat.ofHom ω
  have hσ (y : R) : (imageMap M.kind n' ≫ ω').hom (Ideal.Quotient.mk I y) =
      Ideal.Quotient.mk J (φR.hom y) :=
    (congrArg ω (Algebra.TensorProduct.productMap_left_apply (imageMap M.kind n').hom
      (imageMap M.base m').hom (Ideal.Quotient.mk I y)).symm).trans (h₃ y 1)
  have hmω : imageMap M.base m' ≫ ω' = φZ ≫ p := CommAlgCat.hom_ext (AlgHom.ext fun y =>
    (congrArg ω (Algebra.TensorProduct.productMap_right_apply (imageMap M.kind n').hom
      (imageMap M.base m').hom y).symm).trans (h₃ 1 y))
  have hlω : imageMap M.result l ≫ ω' = ψ ≫ p := CommAlgCat.hom_ext (AlgHom.ext fun y =>
    (congrArg ω (Algebra.TensorProduct.productMap_right_apply (imageMap M.kind n').hom
      (imageMap M.result l).hom y).symm).trans (h₄ y))
  obtain ⟨F, hF, hF'⟩ := hE'.exists_lift ((affineMap φZ).comp (pointPrestack z))
    (schemeMap ((algSpec (.of k)).map φR.op ≫ r))
  obtain ⟨V, hV, eV, heV⟩ := M.exists_actionIso hE hE' hE'' hf hf' hg hg' hG hr hu hP
    (isPushout_quotient φR rfl hσ) rfl hmω hlω hF hF'
  -- the point over the larger field
  let κ' : CommAlgCat.of k Q ⟶ M.points.p.obj v := p ≫ CommAlgCat.ofHom κ
  have hκω : ω' ≫ CommAlgCat.ofHom κ = M.points.p.map φ := CommAlgCat.hom_ext hκ
  have hκB : ψ ≫ κ' = imageMap M.result l ≫ M.points.p.map φ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ CommAlgCat.ofHom κ) hlω.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (imageMap M.result l ≫ ·) hκω)))
  let α : s'.obj e ⟶ M.base.obj v := mê ≫ (M.inclusion.comp s).map φ'
  have hmα : m' ≫ M.base.map φ = m ≫ α := hm.symm.trans (Category.assoc _ _ _)
  have hκZ : φZ ≫ κ' = imageMap M.base (m ≫ α) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ CommAlgCat.ofHom κ) hmω.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (imageMap M.base m' ≫ ·) hκω).trans
        ((imageMap_map M.base m' φ).symm.trans (congrArg (imageMap M.base) hmα)))))
  have hκT : φR ≫ κ' = imageMap t' n ≫ eqToHom (s'.w_obj e).symm ≫ imageMap M.base α := by
    let mI : R ⟶ .of k (R ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
    have hα : imageMap M.base α = imageMap (M.inclusion.comp s) mê ≫ imageMap M.forget φ' :=
      imageMap_comp M.forget (M.inclusion.comp s) mê φ'
    have h₅ : imageMap M.kind n' ≫ M.points.p.map φ = imageMap M.type nê ≫ imageMap M.forget φ' :=
      (imageMap_map M.kind n' φ).symm.trans ((congrArg (imageMap M.kind (w := v)) hn'.symm).trans
        (imageMap_comp M.forget M.type nê φ'))
    have h₆ : φR ≫ p = mI ≫ imageMap M.kind n' ≫ ω' :=
      CommAlgCat.hom_ext (AlgHom.ext fun y => (hσ y).symm)
    have h₇ : φR ≫ κ' = mI ≫ imageMap M.kind n' ≫ M.points.p.map φ := by
      rw [← hκω]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ CommAlgCat.ofHom κ) h₆).trans
        ((Category.assoc _ _ _).trans (congrArg (mI ≫ ·) (Category.assoc _ _ _))))
    exact h₇.trans ((congrArg (mI ≫ ·) h₅).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ imageMap M.forget φ') hn).trans ((Category.assoc _ _ _).trans
        (congrArg (imageMap t' n ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (eqToHom (s'.w_obj e).symm ≫ ·) hα.symm)))))))
  have hΦ' : Algebra.TensorProduct.productMap φR.hom φZ.hom = Φ :=
    Algebra.TensorProduct.ext' fun a b =>
      (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
        ((map_mul Φ _ _).symm.trans (congrArg Φ (by simp)))
  have : IsDomain ((affinePoints (.of k Q)).p.obj
    ((affineMap κ').obj (universalPoint (M.points.p.obj v)))) := hv.isDomain
  obtain ⟨ξ₁, ζ, hξ₁, h₅, hζ⟩ := exists_isCharacteristic_chart hE' hZ c hz
    (hΦ' ▸ hΦ.formallySmooth) hF hF' he m n M.base hv α hκZ hκT h
  have h₆ := (Crystals.isCharacteristic_congr eV heV).1 h₅
  have hBv : IsField (B.p.obj (M.result.obj v)) :=
    MulEquiv.isField hv (algebraIso M.result v).toMulEquiv
  have : IsDomain (B.p.obj (M.result.obj v)) := hBv.isDomain
  have hφR : φR.hom.toRingHom.Smooth :=
    (RingHom.smooth_algebraMap.2 (inferInstanceAs (Algebra.Smooth R (R ⊗[k] Z.p.obj z)))).comp hΦ
  obtain ⟨η', hη', hη''⟩ := exists_isCharacteristic_result hB c hb a hφR (ψ := ψ) hΨ hD hD'
    M.result hv φ l hκB h₆
  refine ⟨fun hK => Crystals.not_isCharacteristic_of_isZero' ((tensorRight _).map_isZero
    ((Crystals.pull (affineMap φR)).map_isZero (hV hK))) h₆, v,
      ⟨α, hBv, isAlgClosed_of_ringEquiv (algebraIso M.result v).symm.toRingEquiv hv hv' hBv, this,
        η', isCompatible_of_chart M.isProduct M.isModified.isDetermined hz
        h₁.formallySmooth φ hξ₁ fun E hE₁ => ?_, hη'⟩, ⟨φ'⟩⟩
  obtain ⟨E', hE₂, hE₃⟩ := exists_tangentVector_of_comp hω (Ideal.Quotient.mkₐ k J) κ (D := E.1)
    (by rw [hκ]; exact E.2)
  let y := (affineMap κ').obj (universalPoint (M.points.p.obj v))
  have hy : (affinePoints (.of k Q)).p.map (universalHom y) = κ' := universalHom_affineMap κ'
  let E₁ : tangentVectors ((affinePoints (.of k Q)).p.map (universalHom y)).hom :=
    ⟨E', by rw [hy]; exact hE₂⟩
  have hE₄ (x : R) : E' (φR.hom x) = 0 := (hE₃ _ _ (hσ x)).trans (hE₁ _)
  exact (hη'' E E₁
    (fun x => hE₃ _ _ (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hlω) x)) hE₄).trans
      (hζ φ m' hmα E E₁
        (fun x => hE₃ _ _ (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hmω) x)) hE₄)

end SatakeTheory.Transforms

end
