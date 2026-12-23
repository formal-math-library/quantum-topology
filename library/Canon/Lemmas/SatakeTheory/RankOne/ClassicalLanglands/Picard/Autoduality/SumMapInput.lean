import Canon.Lemmas.ClassicalLanglands.Picard.Functor.BundleClassMul
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.DetTranslate
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.SumMap
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.UniversalClass

/-!
# Generic injectivity of the sum map from the universal bundle

When the law of `J` is the tensor product of the universal bundle and `f y` is the bundle
`𝒪(y - x)`, the class on the charts of a rational point of `J` is additive and that of `f y` is
the quotient of the classes of `y` and `x`; so two families of rational points with one general
sum differ by a permutation.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.classAt_mul_eq_of_tensorLaw`,
  `classAt_div_eq_of_abelJacobi`: the class of a sum and of a value of `f`.
* `ClassicalLanglands.Picard.TwoChartCover.exists_opens_htrans`.
-/

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite TopologicalSpace
  BeilinsonDrinfeld
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover

open SatakeTheory.RankOne _root_.ClassicalLanglands.Picard
  _root_.ClassicalLanglands.Picard.TwoChartCover
open _root_.ClassicalLanglands.Picard.TwoChartCurve SatakeTheory.RankOne.AlgebraicGeometry.Autoduality
  AlgebraicGeometry.Scheme.LineClass

variable {k : Type u} [Field k] [IsAlgClosed k] {X J : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- The ideal sheaf of the graph of a rational point has the inverse class of its chart point. -/
theorem exists_bundleClass_idealModule_rationalPoint (y : specOver k k ⟶ X) :
    ∃ hL : (Scheme.Modules.idealModule (lift y (𝟙 _)).left).IsInvertible,
      C.bundleClass ⟨_, hL⟩ =
        (BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint y))⁻¹ := by
  by_cases h : ⊤ ≤ y.left ⁻¹ᵁ C.U₁
  · rw [rationalPoint, dif_pos h]
    exact C.exists_bundleClass_idealModule₁ h
  · rw [rationalPoint, dif_neg h]
    exact C.exists_bundleClass_idealModule₀ (C.le_preimage₀ y h)

variable {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
  (r : (picardDegreeFunctor x 0).RepresentableBy J) {M : RigidifiedLineBundle x J}
  (hM : (r.homEquiv (𝟙 J)).1 = Quotient.mk'' M)

include hM in
/-- The class of a rational point is that of the inverse image of the universal bundle. -/
theorem classAt_pullback_universal (a : specOver k k ⟶ J) :
    C.classAt x (C.bundleClass (M.pullback a).bundle) = (r.homEquiv a).1 := by
  rw [classAt_bundleClass, classOf_bundle, UniversalClass.homEquiv_val r hM]

variable [GrpObj J]

include hM in
/-- Where the law is the tensor product, the class of a sum is the product of the classes. -/
theorem classAt_mul_eq_of_tensorLaw
    (hμ : ∀ (S : Over (Spec (CommRingCat.of k))) (a b : S ⟶ J),
      Nonempty ((Scheme.Modules.pullback (X ◁ (a * b)).left).obj M.bundle.1 ≅
        Scheme.Modules.tensorObj ((Scheme.Modules.pullback (X ◁ a).left).obj M.bundle.1)
          ((Scheme.Modules.pullback (X ◁ b).left).obj M.bundle.1)))
    (a b : specOver k k ⟶ J) (c c' : C.toTwoChartCurve.BundleClass k)
    (ha : C.classAt x c = (r.homEquiv a).1) (hb : C.classAt x c' = (r.homEquiv b).1) :
    C.classAt x (c * c') = (r.homEquiv (a * b)).1 := by
  obtain ⟨e⟩ := hμ _ a b
  rw [C.classAt_injective x (ha.trans (C.classAt_pullback_universal r hM a).symm),
    C.classAt_injective x (hb.trans (C.classAt_pullback_universal r hM b).symm),
    ← C.bundleClass_tensorObj _ _ ((M.pullback a).bundle.2.tensorObj (M.pullback b).bundle.2),
    ← C.classAt_pullback_universal r hM (a * b)]
  exact congrArg (C.classAt x) ((C.bundleClass_eq_iff _ (M.pullback (a * b)).bundle).2 ⟨e.symm⟩)

variable {f : X ⟶ J}
  (hf : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
    Nonempty (Scheme.Modules.tensorObj
        ((Scheme.Modules.pullback (X ◁ (y ≫ f)).left).obj M.bundle.1)
        (Scheme.Modules.idealModule (lift y (𝟙 (𝟙_ _))).left) ≅
      Scheme.Modules.idealModule (lift x (𝟙 (𝟙_ _))).left))

include hM hf in
omit [GrpObj J] in
/-- Where `f y` is `𝒪(y - x)`, its class is the quotient of those of `y` and `x`. -/
theorem classAt_div_eq_of_abelJacobi (y : specOver k k ⟶ X) :
    C.classAt x (BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint y) /
        BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint (toUnit _ ≫ x))) =
      (r.homEquiv (y ≫ f)).1 := by
  let u : specOver k k ⟶ 𝟙_ _ := toUnit _
  obtain ⟨s, -, hus⟩ := SatakeTheory.RankOne.exists_groundPoint k
  obtain ⟨e⟩ := hf (s ≫ y)
  have h₁ : along (X ◁ ((s ≫ y) ≫ f)) (Scheme.LineClass.mk M.bundle.1 M.bundle.2) *
      graphIdealClass (s ≫ y) = graphIdealClass x := Scheme.LineClass.mk_eq_mk_iff.2 ⟨e⟩
  have h₂ := congrArg (along (X ◁ u)) h₁
  rw [along_mul, along_along, ← MonoidalCategory.whiskerLeft_comp, along_graphIdealClass,
    along_graphIdealClass, ← Category.assoc u s, hus, Category.id_comp, ← Category.assoc,
    ← Category.assoc u, hus, Category.id_comp] at h₂
  obtain ⟨e'⟩ := Scheme.LineClass.mk_eq_mk_iff.1 h₂
  obtain ⟨hy, hy'⟩ := C.exists_bundleClass_idealModule_rationalPoint y
  obtain ⟨hx, hx'⟩ := C.exists_bundleClass_idealModule_rationalPoint (u ≫ x)
  have key : C.bundleClass (M.pullback (y ≫ f)).bundle * C.bundleClass ⟨_, hy⟩ =
      C.bundleClass ⟨_, hx⟩ := by
    rw [← C.bundleClass_tensorObj _ _ ((M.pullback (y ≫ f)).bundle.2.tensorObj hy)]
    exact (C.bundleClass_eq_iff _ _).2 ⟨e'⟩
  rw [hy', hx', ← div_eq_mul_inv, div_eq_iff_eq_mul, inv_mul_eq_div] at key
  rw [← key, C.classAt_pullback_universal r hM]

variable [IsCommMonObj J] [IrreducibleSpace J.left]

include hM hf in
/-- **Generic injectivity of the sum map**, from the universal bundle: over a non-empty open of
`J` two families of `h¹(O)` rational points with one sum differ by a permutation. -/
theorem exists_opens_htrans {j : ∀ i : C.toTwoChartCurve.ChartIndex 0, specOver k i.ring ⟶ J}
    (hj : ∀ i, IsOpenImmersion (j i).left) (hju : ∀ i, r.homEquiv (j i) = C.chartPoint x i)
    (hμ : ∀ (S : Over (Spec (CommRingCat.of k))) (a b : S ⟶ J),
      Nonempty ((Scheme.Modules.pullback (X ◁ (a * b)).left).obj M.bundle.1 ≅
        Scheme.Modules.tensorObj ((Scheme.Modules.pullback (X ◁ a).left).obj M.bundle.1)
          ((Scheme.Modules.pullback (X ◁ b).left).obj M.bundle.1)))
    (I : Type u) [Fintype I]
    (hI : Fintype.card I = (Bundle.trivial C.toTwoChartCurve k).h1) :
    ∃ U : J.left.Opens, Nonempty U ∧ ∀ z₁ z₂ : 𝟙_ _ ⟶ power X I,
      z₁ ≫ powerSum f I = z₂ ≫ powerSum f I → (∀ p, (z₁ ≫ powerSum f I).left p ∈ U) →
        ∃ e : Equiv.Perm I, z₁ ≫ powerMap X e = z₂ := by
  obtain ⟨U, hU, h⟩ := C.exists_opens_powerSum_injective x f r hj hju
    (C.classAt_mul_eq_of_tensorLaw r hM hμ) (C.classAt_div_eq_of_abelJacobi r hM hf) I hI
  exact ⟨U, hU, fun z₁ z₂ heq hmem ↦ (h z₁ z₂ heq hmem).1⟩

end SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover
