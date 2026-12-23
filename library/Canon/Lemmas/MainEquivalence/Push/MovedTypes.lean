import Canon.Lemmas.MainEquivalence.Push.GluedPushes
import Canon.Lemmas.MainEquivalence.Torsors.FibreProductBundles

/-!
# Functions on bundles of a moved type

Let a function on the bundles for a Borel subgroup with a given torus bundle be linear on glued
bundles. Then its inverse image along a push is linear on the bundles glued by the moved point of
the torus, with the same coefficients.

## Main definitions

* `MainEquivalence.ofConstant`: torus bundles over the ground field as ones on the curve.
* `MainEquivalence.toConstantType`: the types that they give.

## Main results

* `MainEquivalence.TypePush.eq_sum_of_isGluedBy`
* `MainEquivalence.TypePush.exists_movedFrame`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement TensorProduct
open SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj
open SatakeTheory.PointFibre (ratPoint)
open ClassicalLanglands.Picard (TwoChartCover)

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))}

/-- A bundle for the torus over the ground field, as one on the curve. -/
abbrev ofConstant (T : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))) :
    SchemeTorsor P.torusGroup X :=
  T.pullback (inv (fst X _))

/-- It has the given constant type. -/
def toConstantType (T : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))) :
    (⟨.of k k, T⟩ : BunPoint X P.torusGroup) ⟶ constantType (ofConstant T) where
  map := 𝟙 _
  torsor := (MapOver.ofPullback (ofConstant T) (fst X _)).compOver (.ofPullback T _) (by simp)

instance isIso_toConstantType
    (T : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))) :
    IsIso (toConstantType T) :=
  isIso_of_map _ (inferInstanceAs (IsIso (𝟙 (CommAlgCat.of k k))))

variable [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F}
  {T : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

/-- A frame of a torus bundle over the ground field as one on the curve. -/
theorem exists_sections {C : TwoChartCover X.hom} {g : Multiplicative Λ →* C.toTwoChartCurve.A}
    {v₀ : (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ T.tot}
    {v₁ : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ T.tot}
    (h₀ : v₀ ≫ T.proj = toConstant C.ι₀) (h₁ : v₁ ≫ T.proj = toConstant C.ι₁)
    (h : algHomEquivSpec C.toTwoChartCurve.i₁ ≫ v₁ =
      CartesianMonoidalCategory.lift (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ v₀)
        (algHomEquivSpec (AddMonoidAlgebra.lift k _ Λ g)) ≫ T.act) :
    ∃ (s₀ : (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ (ofConstant T).tot)
      (s₁ : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ (ofConstant T).tot),
      s₀ ≫ T.pullbackFst _ = v₀ ∧ s₁ ≫ T.pullbackFst _ = v₁ ∧ s₀ ≫ (ofConstant T).proj = C.ι₀ ∧
      s₁ ≫ (ofConstant T).proj = C.ι₁ ∧ algHomEquivSpec C.toTwoChartCurve.i₁ ≫ s₁ =
        CartesianMonoidalCategory.lift (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ s₀)
          (algHomEquivSpec (AddMonoidAlgebra.lift k _ Λ g)) ≫ (ofConstant T).act := by
  have hq := T.isPullback_pullbackFst (inv (fst X ((algSpec (.of k)).obj (op (.of k k)))))
  have hj {A : Type u} [CommRing A] [Algebra k A] (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) :
      toConstant j = j ≫ inv (fst X _) :=
    (IsIso.eq_comp_inv (fst X _)).2 (lift_fst _ _)
  refine ⟨hq.lift v₀ C.ι₀ (h₀.trans (hj _)), hq.lift v₁ C.ι₁ (h₁.trans (hj _)), hq.lift_fst _ _ _,
    hq.lift_fst _ _ _, hq.lift_snd _ _ _, hq.lift_snd _ _ _, hq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hq.lift_fst, h, Category.assoc, T.act_pullbackFst, comp_lift_assoc,
      lift_fst_assoc, Category.assoc, hq.lift_fst, lift_snd]
  · rw [Category.assoc, hq.lift_snd, Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc,
      Category.assoc, hq.lift_snd, C.isPullback_ι.w]

variable [Algebra.FiniteType k H] {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup} {I Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H I Λ Y}

omit [IsSmoothProjectiveCurve X.hom] in
/-- The map to the given type of a bundle of constant type. -/
theorem toType_toConstantType (E : BundlesOfType X (groupMap r) (constantType (ofConstant T))) :
    (show BundlesOfType X (groupMap r) ⟨.of k k, T⟩ from
      (StructuredArrow.map (toConstantType T)).obj E).toType =
        (constantTypePoint hinj hr (ofConstant T) E).toFixed ≫ T.pullbackFst _ :=
  ((congrArg (· ≫ T.pullbackFst _) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).symm


/-- **The function of a moved type is linear on glued bundles.** -/
theorem TypePush.eq_sum_of_isGluedBy (hD : D.torus = P.torus) (hc : c.IsCompatible c' (groupMap r))
    {ν : Λ →+ ℤ} (hν : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction))
    (p : TypePush c' ⟨.of k k, T⟩ (constantType F)) {τ : w.curve.Aˣ} {m : ℕ} {s₀ s₁ h₀ h₁ h}
    {z₀ : (Spec (.of w.curve.A₀)).asOver (Spec (.of k)) ⟶ (T.prod p.line).tot}
    {z₁ : (Spec (.of w.curve.A₁)).asOver (Spec (.of k)) ⟶ (T.prod p.line).tot}
    (hz₀ : z₀ ≫ p.map.hom ≫ F.pullbackFst _ = w.sect₀)
    (hz₁ : z₁ ≫ p.map.hom ≫ F.pullbackFst _ = w.sect₁)
    (hs : z₀ ≫ T.prodSnd p.line ≫ p.sec.toFun = 1)
    (hz : (algHomEquivSpec w.curve.i₁ ≫ z₁) ≫ T.prodSnd p.line = CartesianMonoidalCategory.lift
      ((algHomEquivSpec w.curve.i₀ ≫ z₀) ≫ T.prodSnd p.line) (unitPoint k (τ⁻¹ ^ m)) ≫ p.line.act)
    (k₀ : s₀ ≫ T.pullbackFst _ = z₀ ≫ T.prodFst p.line)
    (k₁ : s₁ ≫ T.pullbackFst _ = z₁ ≫ T.prodFst p.line)
    {n : ℕ} {i : Fin n → I} {f : Fin n → w.curve.A} {l : I → Module.Dual k w.curve.A}
    {ψ₀ : ∀ E : BundlesOfType X (groupMap r) (constantType F), E.right.algebra}
    {ψ : ∀ E : BundlesOfType X (groupMap r) ⟨.of k k, T⟩, E.right.algebra}
    (hψ : p.IsPullbackFunction c ψ ψ₀) (hl : ∀ E (x : Fin n → E.right.algebra),
      w.IsGluedBy (constantTypePoint hinj hr F E) (w.gluing D i f x) →
        ψ₀ E = ∑ t, l (i t) (f t) • x t)
    (E : BundlesOfType X (groupMap r) (constantType (ofConstant T))) (x : Fin n → E.right.algebra)
    (hE : (⟨w.cover, s₀, s₁, movePoint w.point τ (m • ν), h₀, h₁, h⟩ :
      TorusFrame (ofConstant T)).IsGluedBy (constantTypePoint hinj hr (ofConstant T) E)
        ((⟨w.cover, s₀, s₁, movePoint w.point τ (m • ν), h₀, h₁, h⟩ :
          TorusFrame (ofConstant T)).gluing D i f x)) :
    ψ ((StructuredArrow.map (toConstantType T)).obj E) = ∑ t, l (i t) (f t) • x t := by
  obtain ⟨g, e₀, e₁, hg, r₀, r₁, t₀, t₁, he⟩ := hE
  have ht {Z Z' : Over (Spec (CommRingCat.of k))} {e : Z ⟶ E.right.torsor.tot} {j : Z ⟶ Z'}
      {s : Z' ⟶ (ofConstant T).tot} {z : Z' ⟶ (T.prod p.line).tot}
      (h : e ≫ (constantTypePoint hinj hr (ofConstant T) E).toFixed = j ≫ s)
      (h' : s ≫ T.pullbackFst _ = z ≫ T.prodFst p.line) :
      e ≫ (show BundlesOfType X (groupMap r) ⟨.of k k, T⟩ from
        (StructuredArrow.map (toConstantType T)).obj E).toType = (j ≫ z) ≫ T.prodFst p.line := by
    rw [Category.assoc, ← h', ← reassoc_of% h]
    exact congrArg (e ≫ ·) (toType_toConstantType hinj hr E)
  obtain ⟨T₁, h', q, hq, hw⟩ := exists_push_isGluedBy hinj hr hD hc hν p hz₀ hz₁ hs hz
    (E := (StructuredArrow.map (toConstantType T)).obj E) x hg r₀ r₁ (ht t₀ k₀) (ht t₁ k₁) he
  have h₂ := hψ _ _ q
  have h₃ := hl (.mk h') x hw
  rw [hq] at h₂
  exact h₂.trans h₃

/-- **A frame of a moved type** for which its function is linear on glued bundles. -/
theorem TypePush.exists_movedFrame (hD : D.torus = P.torus) (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' (groupMap r)) {ν : Λ →+ ℤ}
    (hν' : c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν)) (hν : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction))
    (p : TypePush c' ⟨.of k k, T⟩ (constantType F)) {y : testScheme (CommAlgCat.of k k) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint y))} (ht : IsUniformizerAt (ratPoint y) t)
    {τ : w.curve.Aˣ} (hτ : IsChartCoordinate w.cover t τ) {m : ℕ}
    (hp : p.sec.HasZeros fun _ : Fin m => y) :
    ∃ s₀ s₁ h₀ h₁ h, ∀ {n : ℕ} {i : Fin n → I} {f : Fin n → w.curve.A}
      {l : I → Module.Dual k w.curve.A}
      {ψ₀ : ∀ E : BundlesOfType X (groupMap r) (constantType F), E.right.algebra}
      {ψ : ∀ E : BundlesOfType X (groupMap r) ⟨.of k k, T⟩, E.right.algebra},
      p.IsPullbackFunction c ψ ψ₀ → (∀ E (x : Fin n → E.right.algebra),
        w.IsGluedBy (constantTypePoint hinj hr F E) (w.gluing D i f x) →
          ψ₀ E = ∑ t, l (i t) (f t) • x t) →
      ∀ (E : BundlesOfType X (groupMap r) (constantType (ofConstant T)))
        (x : Fin n → E.right.algebra),
        (⟨w.cover, s₀, s₁, movePoint w.point τ (m • ν), h₀, h₁, h⟩ :
          TorusFrame (ofConstant T)).IsGluedBy (constantTypePoint hinj hr (ofConstant T) E)
            ((⟨w.cover, s₀, s₁, movePoint w.point τ (m • ν), h₀, h₁, h⟩ :
              TorusFrame (ofConstant T)).gluing D i f x) →
          ψ ((StructuredArrow.map (toConstantType T)).obj E) = ∑ t, l (i t) (f t) • x t := by
  obtain ⟨z₀, z₁, p₀, p₁, q₀, q₁, hs, hz⟩ := p.exists_frames hc' hν' ht hτ hp
  obtain ⟨s₀, s₁, k₀, k₁, h₀, h₁, h⟩ := exists_sections (C := w.cover)
    (g := movePoint w.point τ (m • ν)) (v₀ := z₀ ≫ T.prodFst p.line) (v₁ := z₁ ≫ T.prodFst p.line)
    ((Category.assoc _ _ _).trans p₀) ((Category.assoc _ _ _).trans p₁) (by
      rw [← Category.assoc, hz, Category.assoc, T.act_prodFst, comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc, lift_fst, Category.assoc])
  exact ⟨s₀, s₁, h₀, h₁, h, fun hψ hl E x ↦ p.eq_sum_of_isGluedBy hinj hr hD hc hν q₀ q₁ hs (by
    rw [hz, Category.assoc, T.act_prodSnd, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
      lift_snd]) k₀ k₁ hψ hl E x⟩

end MainEquivalence

end
