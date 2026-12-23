import Canon.Lemmas.MainEquivalence.Atlas.FramedPoints
import Canon.Lemmas.MainEquivalence.Atlas.RootElements
import Canon.Lemmas.MainEquivalence.Chart.FrameTransition

/-!
# The atlas of bundles along cocycles

Products of root elements of positive roots for functions on the overlap of two charts of a curve
glue bundles with a given torus bundle. If the functions of each positive root span the first
cohomology of its line, then the bundle over the affine space of the parameters is an atlas: it has
a coproduct with every bundle, over a free extension of algebras.

## Main results

* `LanglandsStatement.TorusFrame.exists_isGluedBy_gluing`: root elements glue bundles.
* `LanglandsStatement.TorusFrame.exists_coproduct_gluing`: the atlas, for functions that span.
* `LanglandsStatement.TorusFrame.RootCocycles.exists_atlasPoint`: the atlas, for bases.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent BunUnipotent.Cospan
open PositiveGradedBialgebra
open Multiplicative (ofAdd)
open scoped MonObj

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The charts of the product with an affine scheme, for both orders of the factors. -/
theorem algHomEquivSpec_comm_chartIncl {B K : Type u} [CommRing B] [Algebra k B] [CommRing K]
    [Algebra k K] (j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X) :
    algHomEquivSpec (Algebra.TensorProduct.comm k B K).toAlgHom ≫
      chartIncl (R := .of k B) j (.of k K) = prodChart j K := by
  have h : (Algebra.TensorProduct.comm k B K).toAlgHom.comp
      (Algebra.TensorProduct.comm k K B).toAlgHom = AlgHom.id k _ :=
    AlgHom.ext fun x ↦ (Algebra.TensorProduct.comm k K B).symm_apply_apply x
  have key (m : (Spec (.of (B ⊗[k] K))).asOver (Spec (.of k)) ⟶
      X ⊗ (Spec (.of K)).asOver (Spec (.of k)))
      (hm : algHomEquivSpec (Algebra.TensorProduct.comm k K B).toAlgHom ≫ prodChart j K = m) :
      algHomEquivSpec (Algebra.TensorProduct.comm k B K).toAlgHom ≫ m = prodChart j K := by
    rw [← hm, ← algHomEquivSpec_comp_assoc, h, algHomEquivSpec_id, Category.id_comp]
  exact key _ (algHomEquivSpec_comm_prodChart j)

/-- **A bundle with a transition is glued** by the product of the transition and the point of the
torus. -/
theorem isGluedBy_of_isTransition {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    {a : BunUnipotentPoint P X F} {γ : Points k H (a.borel.algebra ⊗[k] w.curve.A)}
    {n : Points k (H ⧸ P.radical) (w.curve.A ⊗[k] a.borel.algebra)}
    (hn : pointsMap k H (Algebra.TensorProduct.comm k a.borel.algebra w.curve.A).toAlgHom γ =
      subgroupPoints P.radical n * HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
        ((Algebra.TensorProduct.includeLeft :
          w.curve.A →ₐ[k] w.curve.A ⊗[k] a.borel.algebra).toMonoidHom.comp w.point))
    {e₀ : (w.twoCharts.frame a.borel.algebra).piece₀ ⟶ a.borel.torsor.tot}
    {e₁ : (w.twoCharts.frame a.borel.algebra).piece₁ ⟶ a.borel.torsor.tot}
    (h : (w.twoCharts.frame a.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
      P.radicalInclusion a.borel.torsor a.toFixed e₀ e₁ (radicalPoint _ n)) :
    w.IsGluedBy a γ := by
  let K := a.borel.algebra
  let R := w.curve.A ⊗[k] K
  let c (B : Type u) [CommRing B] [Algebra k B] : B ⊗[k] K →ₐ[k] K ⊗[k] B :=
    (Algebra.TensorProduct.comm k B K).toAlgHom
  let t : Multiplicative Λ →* R := (Algebra.TensorProduct.includeLeft :
    w.curve.A →ₐ[k] R).toMonoidHom.comp w.point
  let N' : Points k (H ⧸ P.borel) R := Points.ofAlgHom k _ ((pointHom n).comp
    (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical))
  let T' : Points k (H ⧸ P.borel) R := Points.ofAlgHom k _ ((AddMonoidAlgebra.lift k R Λ t).comp
    (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ))
  have hN : subgroupPoints P.borel N' = subgroupPoints P.radical n :=
    Units.ext (WithConv.ext (AlgHom.ext fun _ ↦ rfl))
  have hT : subgroupPoints P.borel T' =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t :=
    Units.ext (WithConv.ext (AlgHom.ext fun _ ↦ rfl))
  have hK {B : Type u} [CommRing B] [Algebra k B]
      {S : Over (Spec (CommRingCat.of k))} (s : (Spec (.of B)).asOver (Spec (.of k)) ⟶ S) :
      algHomEquivSpec (c B) ≫ algHomEquivSpec Algebra.TensorProduct.includeLeft ≫ s =
        algHomEquivSpec Algebra.TensorProduct.includeRight ≫ s := by
    rw [← algHomEquivSpec_comp_assoc]
    exact congrArg (algHomEquivSpec · ≫ s) (AlgHom.ext fun x ↦ by simp [c])
  refine ⟨(c w.curve.A).comp (pointHom (N' * T')), algHomEquivSpec (c w.curve.A₀) ≫ e₀,
    algHomEquivSpec (c w.curve.A₁) ≫ e₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hγ : pointsMap k H (c w.curve.A) (pointsMap k H
        (Algebra.TensorProduct.comm k K w.curve.A).toAlgHom γ) = γ :=
      Units.ext (WithConv.ext (AlgHom.ext fun x ↦
        (Algebra.TensorProduct.comm k K w.curve.A).symm_apply_apply _))
    rw [← hγ, hn, ← hN, ← hT, ← map_mul]
    exact Units.ext (WithConv.ext (AlgHom.ext fun _ ↦ rfl))
  · exact (Category.assoc _ _ _).trans ((congrArg _ h.lift₀_proj).trans
      (algHomEquivSpec_comm_chartIncl _))
  · exact (Category.assoc _ _ _).trans ((congrArg _ h.lift₁_proj).trans
      (algHomEquivSpec_comm_chartIncl _))
  · exact (Category.assoc _ _ _).trans ((congrArg _ h.lift₀_map).trans (hK _))
  · exact (Category.assoc _ _ _).trans ((congrArg _ h.lift₁_map).trans (hK _))
  · have hp : (w.twoCharts.frame K).point = charPoint t :=
      affineMap_charPoint (chartLeft (.of k w.curve.A) K) w.point
    have key : algHomEquivSpec (pointHom (N' * T')) = (radicalPoint (.of k R) n ≫
        P.radicalInclusion) * ((w.twoCharts.frame K).point ≫ P.torusInclusion) := by
      rw [hp]
      exact (algHomEquivSpec_mul N'.val T'.val).trans
        (congrArg₂ (· * ·) (algHomEquivSpec_comp (pointHom n)
            (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical))
          (algHomEquivSpec_comp (AddMonoidAlgebra.lift k R Λ t)
            (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ)))
    have h₀ : algHomEquivSpec ((w.curve.res₀ K).restrictScalars k) ≫
        algHomEquivSpec (c w.curve.A₀) =
          algHomEquivSpec (c w.curve.A) ≫ (w.twoCharts.frame K).res₀ := by
      have : ((w.curve.res₀ K).restrictScalars k).comp (c w.curve.A₀) =
          (c w.curve.A).comp (Algebra.TensorProduct.map w.curve.i₀ (AlgHom.id k K)) :=
        Algebra.TensorProduct.ext' fun _ _ ↦ rfl
      exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec this).trans
        (algHomEquivSpec_comp _ _))
    have h₁ : algHomEquivSpec ((w.curve.res₁ K).restrictScalars k) ≫
        algHomEquivSpec (c w.curve.A₁) =
          algHomEquivSpec (c w.curve.A) ≫ (w.twoCharts.frame K).res₁ := by
      have : ((w.curve.res₁ K).restrictScalars k).comp (c w.curve.A₁) =
          (c w.curve.A).comp (Algebra.TensorProduct.map w.curve.i₁ (AlgHom.id k K)) :=
        Algebra.TensorProduct.ext' fun _ _ ↦ rfl
      exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec this).trans
        (algHomEquivSpec_comp _ _))
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₁) h₁)).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (algHomEquivSpec (c w.curve.A) ≫ ·)
      h.transition)).trans ?_
    refine (comp_lift_assoc _ _ _ _).trans (congrArg₂
      (CartesianMonoidalCategory.lift · · ≫ a.borel.torsor.act) ?_ ?_)
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ e₀) h₀.symm).trans (Category.assoc _ _ _))
    · exact (congrArg (algHomEquivSpec (c w.curve.A) ≫ ·) key.symm).trans
        (algHomEquivSpec_comp _ _).symm

/-- The lines of the characters have finite cohomology. -/
theorem finiteDimensional_ker_lineDifference (w : TorusFrame F) (χ : Λ) :
    FiniteDimensional k (LinearMap.ker (lineDifference (CommAlgCat.ofHom w.curve.i₀)
      (CommAlgCat.ofHom w.curve.i₁) (w.point (ofAdd χ)))) := by
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let _ := HasDerivedCategory.standard X.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have := w.cover.nonempty_inf
  obtain ⟨d, hd⟩ := BunUnipotent.TwoCharts.exists_characterDegree w.cover.isAffineOpen₀
    w.cover.isAffineOpen₁ (w.cover.basicOpen_t ▸ w.cover.isAffineOpen₀.basicOpen w.cover.t)
    w.cover.sup_eq_top w.twoCharts rfl rfl
  exact (hd χ).2.2.1

variable [CharZero k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {κ Y : Type u} [AddCommGroup Y] {D : CellDatum k H κ Λ Y} (hG : IsReductive k H)
  (hD : D.torus = P.torus) {n : ℕ} {i : Fin n → κ} (hi : ∀ t, D.P.root (i t) ∈ P.positiveRoots)
  {f : Fin n → w.curve.A}

include hG hD hi

omit [Algebra.FinitePresentation k H] in
/-- A point of the radical whose product with the point of the torus glues the bundles along
cocycles. -/
theorem exists_radicalPoint_gluing (f : Fin n → w.curve.A) {R : Type u} [CommRing R] [Algebra k R]
    (x : Fin n → R) : ∃ g : Points k (H ⧸ P.radical) (w.curve.A ⊗[k] R),
      subgroupPoints P.radical g = (List.ofFn fun t ↦ D.x (i t) (f t ⊗ₜ[k] x t)).prod ∧
      pointsMap k H (Algebra.TensorProduct.comm k R w.curve.A).toAlgHom (w.gluing D i f x) =
        subgroupPoints P.radical g * HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
          ((Algebra.TensorProduct.includeLeft :
            w.curve.A →ₐ[k] w.curve.A ⊗[k] R).toMonoidHom.comp w.point) := by
  obtain ⟨g, hg⟩ := CellDatum.exists_subgroupPoints_radical_eq hG hD hi fun t ↦ f t ⊗ₜ[k] x t
  refine ⟨g, hg, ?_⟩
  rw [hg, gluing, map_mul, map_list_prod, List.map_ofFn, D.map_tor, ← hD]
  refine congrArg₂ (· * ·) (congrArg List.prod (congrArg List.ofFn (funext fun t ↦ ?_))) ?_
  · exact (D.map_x _ _ _).trans (congrArg _ (Algebra.TensorProduct.comm_tmul ..))
  · refine congrArg _ (MonoidHom.ext fun y ↦ ?_)
    exact Algebra.TensorProduct.comm_tmul ..

/-- **Root elements glue bundles.** -/
theorem exists_isGluedBy_gluing (f : Fin n → w.curve.A) (R : CommAlgCat.{u} k) (x : Fin n → R) :
    ∃ (a : BunUnipotentPoint P X F) (e : R ≃ₐ[k] a.borel.algebra),
      w.IsGluedBy a (w.gluing D i f fun t ↦ e (x t)) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨g, -, hg⟩ := exists_radicalPoint_gluing hG hD hi f x
  obtain ⟨Y, rfl, hY⟩ := FramedPoint.exists_transition_eq r w.twoCharts hA hinj hr R g
  obtain rfl : g = Y.transition := hY
  exact ⟨Y.point, .refl, isGluedBy_of_isTransition hg Y.isTransition⟩

/-- **Bundles along cocycles that span the cohomology are an atlas**: if the parameters are free,
such a bundle has a coproduct with every bundle, over a free extension. -/
theorem exists_coproduct_gluing (hf : ∀ j, D.P.root j ∈ P.positiveRoots →
      Submodule.span k (f '' {t | i t = j}) ⊔ w.coboundaries (D.P.root j) = ⊤) :
    ∃ N, ∀ {a : BunUnipotentPoint P X F} {x : Fin n → a.borel.algebra},
      Function.Bijective (MvPolynomial.aeval (R := k) x) → w.IsGluedBy a (w.gluing D i f x) →
      ∀ b : BunUnipotentPoint P X F, ∃ (d : BunUnipotentPoint P X F) (m₁ : b ⟶ d) (m₀ : a ⟶ d)
        (y : Fin N → d.borel.algebra), IsFreeExtension m₁.borel.map y ∧
          ∀ {z : BunUnipotentPoint P X F} (f₁ : b ⟶ z) (f₀ : a ⟶ z),
            ∃! t : d ⟶ z, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀ := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  choose s hs hs' using fun (C : CommAlgCat.{u} k) (v : Fin n → C) ↦
    exists_radicalPoint_gluing hG hD hi f v
  have hspan (β) (hβ : β ∈ P.positiveRoots) : Submodule.span k (f '' {t | D.P.root (i t) = β}) ⊔
      LinearMap.range (lineDifference (CommAlgCat.ofHom w.curve.i₀) (CommAlgCat.ofHom w.curve.i₁)
        (w.point (ofAdd β))) = ⊤ := by
    obtain ⟨j, rfl⟩ := D.exists_root_eq hD (P.positiveRoots_subset hβ)
    refine top_unique ((hf j hβ).symm.trans_le (sup_le_sup (Submodule.span_mono
      (Set.image_mono fun t ht ↦ congrArg D.P.root ht)) (sup_le ?_ ?_)))
    · rintro _ ⟨y, rfl⟩
      exact ⟨(y, 0), by simp [lineDifference]⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨(0, -y), by simp [lineDifference]⟩
  obtain ⟨N, hN⟩ := P.exists_isAtlas_radicalCospan hG
    (fun α _ ↦ w.finiteDimensional_ker_lineDifference α) hi (u := fun t ↦ D.root (i t))
    (fun t ↦ hD ▸ D.isRootHom (i t)) hspan hs
  refine ⟨N, fun {a x} hx ha b ↦ ?_⟩
  obtain ⟨e₀, e₁, h⟩ := ha.exists_isTransition hinj hr (hs' _ x)
  let Y : FramedPoint r w.twoCharts := ⟨a, s _ x, e₀, e₁, h⟩
  exact Y.exists_coproduct hA hinj hr (hN hx) b

omit hi in
/-- **The atlas of bundles along bases of the cohomology of the lines of the positive roots.** -/
theorem RootCocycles.exists_atlasPoint (c : w.RootCocycles D) :
    ∃ (N : ℕ) (a : BunUnipotentPoint P X F) (x : Fin c.number → a.borel.algebra),
      Function.Bijective (MvPolynomial.aeval (R := k) x) ∧
      w.IsGluedBy a (w.gluing D c.index c.value x) ∧
      ∀ b : BunUnipotentPoint P X F, ∃ (d : BunUnipotentPoint P X F) (m₁ : b ⟶ d) (m₀ : a ⟶ d)
        (y : Fin N → d.borel.algebra), IsFreeExtension m₁.borel.map y ∧
          ∀ {z : BunUnipotentPoint P X F} (f₁ : b ⟶ z) (f₀ : a ⟶ z),
            ∃! t : d ⟶ z, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀ := by
  obtain ⟨N, hN⟩ := exists_coproduct_gluing hG hD c.root_mem c.span_sup_coboundaries
  obtain ⟨a, e, ha⟩ := exists_isGluedBy_gluing hG hD c.root_mem c.value
    (.of k (MvPolynomial (Fin c.number) k)) MvPolynomial.X
  have hx : MvPolynomial.aeval (fun t ↦ e (MvPolynomial.X t)) = e.toAlgHom :=
    MvPolynomial.algHom_ext fun t ↦ by simp
  have hx' : Function.Bijective (MvPolynomial.aeval (R := k) fun t ↦ e (MvPolynomial.X t)) :=
    hx ▸ e.bijective
  exact ⟨N, a, _, hx', ha, hN hx' ha⟩

end LanglandsStatement.TorusFrame
