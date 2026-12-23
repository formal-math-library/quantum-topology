import Canon.Lemmas.MainEquivalence.Chart.FrameTransition
import Canon.Lemmas.MainEquivalence.Push.PushSections
import Canon.Lemmas.MainEquivalence.Push.TypeFrames

/-!
# Pushes of glued bundles

Bundles for a Borel subgroup that are glued by root elements and by a point of the torus have pushes
that are glued by the same root elements. The point of the torus is changed by the power of the
cocharacter that belongs to the zeros of the section.

## Main result

* `MainEquivalence.exists_push_isGluedBy`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement TensorProduct
open BunUnipotent PositiveGradedBialgebra SatakeTheory.MainEquivalence LanglandsTheory.BunPicard
open ClassicalLanglands.Picard (TwoChartCover)
open scoped MonObj

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}

/-- Points of the Borel subgroup times values of a cocharacter of the torus. -/
theorem exists_mul_cocharacter {A R : Type u} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
    {ν : Λ →+ ℤ} {c : lineUnits k ⟶ P.borelGroup}
    (hc : c = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction))
    (j : A →ₐ[k] R) (u : Aˣ) (g : H ⧸ P.borel →ₐ[k] R) :
    ∃ g₁ : H ⧸ P.borel →ₐ[k] R,
      (algHomEquivSpec g₁ : _ ⟶ P.borelGroup) = (algHomEquivSpec g : _ ⟶ P.borelGroup) *
        ((algHomEquivSpec j ≫ unitPoint k u) ≫ c) ∧
      Points.ofAlgHom k H (g₁.comp (Ideal.Quotient.mkₐ k P.borel)) =
        Points.ofAlgHom k H (g.comp (Ideal.Quotient.mkₐ k P.borel)) *
          torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) (j.toMonoidHom.comp
            ((Units.coeHom A).comp ((zpowersHom _ u).comp ν.toMultiplicative))) := by
  subst hc
  let t : AddMonoidAlgebra k Λ →ₐ[k] A := AddMonoidAlgebra.lift k A Λ
    ((Units.coeHom A).comp ((zpowersHom _ u).comp ν.toMultiplicative))
  let s : H ⧸ P.borel →ₐ[k] R :=
    (j.comp t).comp (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ)
  let G : Points k (H ⧸ P.borel) R := Points.ofAlgHom k _ g
  let S : Points k (H ⧸ P.borel) R := Points.ofAlgHom k _ s
  have hs : (algHomEquivSpec s : _ ⟶ P.borelGroup) = (algHomEquivSpec j ≫ unitPoint k u) ≫
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction) := by
    have h : algHomEquivSpec t =
        unitPoint k u ≫ groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν) :=
      (unitPoint_comp_groupMap ν u).symm
    refine (algHomEquivSpec_comp _ _).trans ?_
    refine (congrArg (· ≫ groupMap P.torusRestriction) ((algHomEquivSpec_comp _ _).trans
      (congrArg (algHomEquivSpec j ≫ ·) h))).trans ?_
    have h' : groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction) =
        groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν) ≫ groupMap P.torusRestriction :=
      algHomEquivSpec_comp (AddMonoidAlgebra.mapDomainBialgHom k ν :
        AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k ℤ)
        (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ)
    rw [h', Category.assoc, Category.assoc, Category.assoc]
  refine ⟨pointHom (G * S), ?_, ?_⟩
  · rw [← hs]
    exact algHomEquivSpec_mul G.val S.val
  · have h₁ : Points.ofAlgHom k H ((pointHom (G * S)).comp (Ideal.Quotient.mkₐ k P.borel)) =
        subgroupPoints P.borel (G * S) := Units.ext (WithConv.ext (AlgHom.ext fun _ ↦ rfl))
    have h₂ : subgroupPoints P.borel G =
        Points.ofAlgHom k H (g.comp (Ideal.Quotient.mkₐ k P.borel)) :=
      Units.ext (WithConv.ext (AlgHom.ext fun _ ↦ rfl))
    rw [h₁, map_mul, h₂]
    refine congrArg (_ * ·) (Units.ext (WithConv.ext (AlgHom.ext fun a ↦ ?_)))
    have h₃ : j.comp t = AddMonoidAlgebra.lift k R Λ (j.toMonoidHom.comp
        ((Units.coeHom A).comp ((zpowersHom _ u).comp ν.toMultiplicative))) :=
      algHom_ext_single fun x ↦ by simp [t]
    exact DFunLike.congr_fun h₃ (P.torus a)

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F F' : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {I Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H I Λ Y} {n : ℕ} {i : Fin n → I} {f : Fin n → w.curve.A}

/-- Gluing by a moved point, moved back. -/
theorem gluing_mul_torusPoint (hD : D.torus = P.torus) {R : Type u} [CommRing R] [Algebra k R]
    {τ : w.curve.Aˣ} {m : ℕ} {ν : Λ →+ ℤ} {s₀ s₁ h₀ h₁ h} (x : Fin n → R) :
    (⟨w.cover, s₀, s₁, movePoint w.point τ (m • ν), h₀, h₁, h⟩ : TorusFrame F').gluing D i f x *
      torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
        ((Algebra.TensorProduct.includeRight : w.curve.A →ₐ[k] R ⊗[k] w.curve.A).toMonoidHom.comp
          ((Units.coeHom _).comp ((zpowersHom _ (τ⁻¹ ^ m)).comp ν.toMultiplicative))) =
      w.gluing D i f x := by
  rw [TorusFrame.gluing, TorusFrame.gluing, mul_assoc]
  refine congrArg (_ * ·) ?_
  rw [CellDatum.tor, CellDatum.tor, hD, ← torusPoint_mul]
  exact congrArg (HopfAlgebra.torusPoint _) ((MonoidHom.comp_mul _ _ _).symm.trans
    (congrArg (MonoidHom.comp _) (movePoint_mul w.point τ ν m)))

omit [IsAlgClosed k] in
/-- A chart with parameters, restricted to the overlap. -/
theorem res_includeRight {A₁ A R : Type u} [CommRing A₁] [Algebra k A₁] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (j : A₁ →ₐ[k] A) :
    algHomEquivSpec ((Algebra.TensorProduct.map (.id R R) j).restrictScalars k) ≫
        algHomEquivSpec (Algebra.TensorProduct.includeRight : A₁ →ₐ[k] R ⊗[k] A₁) =
      algHomEquivSpec (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A) ≫
        algHomEquivSpec j := by
  have h : ((Algebra.TensorProduct.map (.id R R) j).restrictScalars k).comp
      (Algebra.TensorProduct.includeRight : A₁ →ₐ[k] R ⊗[k] A₁) =
        (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A).comp j := AlgHom.ext fun a ↦ by simp
  rw [← algHomEquivSpec_comp, h, algHomEquivSpec_comp]

variable [Algebra.FiniteType k H] {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup}
  {T : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

/-- **Pushes of glued bundles are glued.** -/
theorem exists_push_isGluedBy (hD : D.torus = P.torus) (hc : c.IsCompatible c' (groupMap r))
    {ν : Λ →+ ℤ} (hν : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction))
    (p : TypePush c' ⟨.of k k, T⟩ (constantType F)) {τ : w.curve.Aˣ} {m : ℕ} {s₀ s₁ h₀ h₁ h}
    {z₀ : (Spec (.of w.curve.A₀)).asOver (Spec (.of k)) ⟶ (T.prod p.line).tot}
    {z₁ : (Spec (.of w.curve.A₁)).asOver (Spec (.of k)) ⟶ (T.prod p.line).tot}
    (hz₀ : z₀ ≫ p.map.hom ≫ F.pullbackFst _ = w.sect₀)
    (hz₁ : z₁ ≫ p.map.hom ≫ F.pullbackFst _ = w.sect₁)
    (hs : z₀ ≫ T.prodSnd p.line ≫ p.sec.toFun = 1)
    (hz : (algHomEquivSpec w.curve.i₁ ≫ z₁) ≫ T.prodSnd p.line = lift ((algHomEquivSpec w.curve.i₀ ≫
      z₀) ≫ T.prodSnd p.line) (unitPoint k (τ⁻¹ ^ m)) ≫ p.line.act)
    {E : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} (x : Fin n → E.right.algebra)
    {g : H ⧸ P.borel →ₐ[k] E.right.algebra ⊗[k] w.curve.A}
    {e₀ : (Spec (.of (E.right.algebra ⊗[k] w.curve.A₀))).asOver (Spec (.of k)) ⟶ E.right.torsor.tot}
    {e₁ : (Spec (.of (E.right.algebra ⊗[k] w.curve.A₁))).asOver (Spec (.of k)) ⟶ E.right.torsor.tot}
    (hg : Points.ofAlgHom k H (g.comp (Ideal.Quotient.mkₐ k P.borel)) =
      (⟨w.cover, s₀, s₁, movePoint w.point τ (m • ν), h₀, h₁, h⟩ : TorusFrame F').gluing D i f x)
    (hp₀ : e₀ ≫ E.right.torsor.proj = w.cover.chart₀ E.right.algebra)
    (hp₁ : e₁ ≫ E.right.torsor.proj = w.cover.chart₁ E.right.algebra)
    (ht₀ : e₀ ≫ E.toType = (algHomEquivSpec Algebra.TensorProduct.includeRight ≫ z₀) ≫
      T.prodFst p.line)
    (ht₁ : e₁ ≫ E.toType = (algHomEquivSpec Algebra.TensorProduct.includeRight ≫ z₁) ≫
      T.prodFst p.line)
    (he : algHomEquivSpec ((w.curve.res₁ E.right.algebra).restrictScalars k) ≫ e₁ =
      lift (algHomEquivSpec ((w.curve.res₀ E.right.algebra).restrictScalars k) ≫ e₀)
        (algHomEquivSpec g) ≫ E.right.torsor.act) :
    ∃ (T₁ : SchemeTorsor P.borelGroup (X ⊗ (algSpec (.of k)).obj (op E.right.algebra)))
      (h : constantType F ⟶ (LanglandsTheory.BunPicard.inducedFunctor X (groupMap r)).obj
        ⟨E.right.algebra, T₁⟩) (q : p.Push c E (.mk h)), q.base = 𝟙 _ ∧
        w.IsGluedBy (constantTypePoint hinj hr F (.mk h)) (w.gluing D i f x) := by
  obtain ⟨g₁, hg₁, hg₁'⟩ := exists_mul_cocharacter hν (Algebra.TensorProduct.includeRight :
    w.curve.A →ₐ[k] E.right.algebra ⊗[k] w.curve.A) (τ⁻¹ ^ m) g
  obtain ⟨T₁, h, q, x₀, x₁, hq, r₀, r₁, t₀, t₁, ht⟩ := p.exists_push_sections hc E
    (res_includeRight w.curve.i₀) (res_includeRight w.curve.i₁) ht₀ ht₁ he hz hs
  refine ⟨T₁, h, q, hq, g₁, x₀, x₁, hg₁'.trans ((congrArg (· * _) hg).trans
    (gluing_mul_torusPoint hD x)), r₀.trans hp₀, r₁.trans hp₁, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.pullbackFst _) t₀).trans
      ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hz₀))))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.pullbackFst _) t₁).trans
      ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hz₁))))
  · exact ht.trans (congrArg (fun g ↦ CartesianMonoidalCategory.lift _ g ≫ T₁.act) hg₁.symm)

end MainEquivalence

end
