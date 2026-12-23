import Canon.Lemmas.MainEquivalence.Chart.GluedSections
import Canon.Lemmas.MainEquivalence.Chart.SimpleRootForm
import Canon.Lemmas.MainEquivalence.Torsors.GluedCovectors
import Canon.Lemmas.MainEquivalence.VacuumFibre.BundleCovectors
import Canon.MainEquivalence.GluedAtlas

/-!
# Covectors of linear forms at the simple roots

A bundle under a torus on a curve with a frame over two charts gives a bundle of a reductive group.
Linear forms on the cocycles of the lines of the simple roots give a covector of the stack of
bundles there. If the bundle with the forms is a split pair, then this is the covector of the pair.

## Main results

* `SatakeTheory.CoarseFunctor.verticalValue_leftDerivation`: values of derivations in a frame.
* `ClassicalLanglands.BunG.TwoChartTorsor.isGluedFrame_trivialSection`: frames of trivialisations.
* `LanglandsStatement.TorusFrame.IsPair.isSplitCovector`: the covector of a split pair.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
  ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement HopfAlgebra TensorProduct WithConv
  HopfAlgebra.AffineTorsor RightComodule SatakeTheory.CoarseFunctor
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (trivialSection trivialSection_comp trivialSection_translateLeft
  trivialSection_algebraMap trivialSection_mapTrivialisation act_regular)

namespace SatakeTheory.CoarseFunctor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
  (σ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) P)

/-- The value of the derivation of a tangent vector in the frame of the trivialisation. -/
theorem verticalValue_leftDerivation (v : tangentSpace k H B) {κ : P.vertical}
    (hκ : ∀ a, κ.1 a = (leftDerivation σ v).1 a) : verticalValue (trivialSection σ) κ = v := by
  let e := Module.finBasis k (adjointComodule k H)
  obtain ⟨w, rfl⟩ := (rowsEquivVertical e P).surjective κ
  have hs : verticalValue (trivialSection σ) (rowsEquivVertical e P w) =
      adjointValue e (trivialSection σ) w :=
    congrArg (adjointValue e _) ((rowsEquivVertical e P).symm_apply_apply w)
  rw [hs]
  have h₀ : convMap (trivialSection σ) (toConv σ.toAlgHom.toLinearMap) = 1 :=
    WithConv.ext (congrArg AlgHom.toLinearMap (trivialSection_comp σ))
  have h₁ (a : H) : trivialSection σ ((leftDerivation σ v).1 (σ.toAlgHom a)) = v.1 a := by
    refine (congrArg (fun f ↦ (convMap (trivialSection σ) f).ofConv a)
      (toConv_leftDerivation_comp σ v)).trans ?_
    rw [map_mul, h₀, mul_one]
    exact trivialSection_algebraMap σ (v.1 a)
  refine Subtype.ext (LinearMap.ext fun a ↦ ?_)
  have h := act_tangentPoint_adjointValue e (trivialSection σ) w (σ.toAlgHom a)
  rw [hκ, h₁] at h
  have h₂ := DFunLike.congr_fun (σ.act_comp ((inlAlgHom k B).comp (trivialSection σ))
    (tangentPoint (adjointValue e (trivialSection σ) w))) a
  have h₃ : ((inlAlgHom k B).comp (trivialSection σ)).comp σ.toAlgHom =
      (1 : WithConv (H →ₐ[k] DualNumber B)).ofConv := by
    rw [AlgHom.comp_assoc, trivialSection_comp]
    exact AlgHom.ext fun a ↦ by simp
  rw [h₃] at h₂
  have h₄ := h₂.symm.trans h
  have h₅ : (AffineTorsor.unit k H).act (1 : WithConv (H →ₐ[k] DualNumber B)).ofConv
      (tangentPoint (adjointValue e (trivialSection σ) w)) =
        tangentAlgHom (adjointValue e (trivialSection σ) w) :=
    (act_regular _ _).trans (congrArg ofConv (one_mul (M := WithConv (H →ₐ[k] DualNumber B)) _))
  rw [h₅] at h₄
  simpa using congrArg TrivSqZeroExt.snd h₄

end SatakeTheory.CoarseFunctor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R]

/-- **Trivialisations over the charts are frames.** -/
theorem isGluedFrame_trivialSection {T : TwoChartTorsor H C R} {g : Points k H (R ⊗[k] C.A)}
    {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T.P₀}
    {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T.P₁}
    (hT : translateLeft g (T.ι₁.mapTrivialisation τ₁) = T.ι₀.mapTrivialisation τ₀) :
    T.IsGluedFrame (trivialSection (T.ι₀.mapTrivialisation τ₀)) g := by
  refine ⟨trivialSection_algebraMap _, ⟨_, trivialSection_algebraMap τ₀,
    trivialSection_mapTrivialisation T.ι₀ τ₀⟩, ⟨_, trivialSection_algebraMap τ₁, ?_⟩⟩
  refine Eq.trans ?_ (trivialSection_mapTrivialisation T.ι₁ τ₁)
  rw [← hT, trivialSection_translateLeft]
  congr 1
  refine (IsAlgebraCoaction.act_act _ _ _ _).trans ?_
  exact (congrArg _ (congrArg Units.val (inv_mul_cancel g))).trans (IsAlgebraCoaction.act_one _ _)

end ClassicalLanglands.BunG.TwoChartTorsor

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {ι Λ Y : Type*} [Fintype ι] [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base} {C : TwoChartCurve k} {P : AffineTorsor k H (k ⊗[k] C.A)}
  {σ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) P} {l : ι → Module.Dual k C.A}

/-- A linear form at the simple roots, in terms of the values of derivations. -/
theorem eq_contractedForm_verticalValue (hl : ∀ j, l j ≠ 0 → j ∈ b.support)
    {f : Module.Dual k (Module.End k P)}
    (hf : ∀ c a, f (cellDerivation D σ (c, a)).1 =
      ∑ j, l j (Algebra.TensorProduct.lid k C.A (a j))) (κ : P.vertical) :
    f (_root_.MainEquivalence.verticalEnd κ) =
      D.contractedForm b l (0 : k) (AffineTorsor.verticalValue (trivialSection σ) κ) := by
  obtain ⟨⟨c, a⟩, hc⟩ := (cellDerivation D σ).surjective
    ⟨_root_.MainEquivalence.verticalEnd κ, _root_.MainEquivalence.verticalEnd_mem κ⟩
  have h₁ : AffineTorsor.verticalValue (trivialSection σ) κ = bigCellTangent D.isRootHom (c, a) :=
    verticalValue_leftDerivation _ _ fun x ↦ congrArg (fun v ↦ v.1 x) hc.symm
  have h₂ := hf c a
  rw [hc] at h₂
  rw [h₁, h₂]
  refine Eq.trans ?_ (D.rootForm_bigCellTangent _ c a).symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : l i = 0
  · simp [h]
  · have h₃ : (2 * (b.height i - 1)).toNat = 0 := by
      rw [b.height_one_of_mem_support (hl i h), sub_self, mul_zero, Int.toNat_zero]
    rw [h₃, pow_zero, one_smul]
    induction a i with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add]
    | tmul c a => simp [Module.Dual.baseChange_apply_tmul, mul_comm]

end SatakeTheory.CoarseFunctor

namespace LanglandsStatement.TorusFrame.IsPair

open SatakeTheory.MainEquivalence ClassicalLanglands.BunG.TwoChartTorsor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [Algebra.Smooth k H] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {ι Y : Type u} [Fintype ι] [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} {l : ι → Module.Dual k w.curve.A} {p : RootPair X D b}

/-- **The linear forms of a split pair give split covectors.** -/
theorem isSplitCovector (hp : w.IsPair l p) (hl : ∀ j, l j ≠ 0 → j ∈ b.support)
    {T₀ : TwoChartTorsor H w.curve k} {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀}
    {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁}
    (hT : translateLeft (overlapPoint D w.point k) (T₀.ι₁.mapTrivialisation τ₁) =
      T₀.ι₀.mapTrivialisation τ₀) {f : Module.Dual k (Module.End k T₀.P)}
    (hf : ∀ c a, f (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (c, a)).1 =
      ∑ j, l j (Algebra.TensorProduct.lid k w.curve.A (a j)))
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {τ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))} {q₀ : T₀.P₀.torsor.tot ⟶ τ.tot}
    {q₁ : T₀.P₁.torsor.tot ⟶ τ.tot} (hτ : IsRealisation τ T₀ q₀ q₁) {ξ : T₀.AdjointForm}
    (hξ : ∀ κ η, (∀ a, κ.1 a = -η a) → f η = ξ.toFun κ) :
    IsSplitCovector p
      (AdjointForm.covector (b := ⟨.of k k, τ⟩) (B := ⟨T₀, q₀, q₁, hτ⟩) ξ hμ) := by
  have hs := isGluedFrame_trivialSection hT
  refine isSplitCovector_covector (B := ⟨T₀, q₀, q₁, hτ⟩) hs (ℓ := -l)
    (fun i hi ↦ ?_) (fun κ ↦ ?_) (fun y hy ↦ hp.divisor_eq_zero hy)
    (fun y m hy ↦ hp.divisor_eq hy m) (fun i a ↦ hp.eq_finsum i a) hμ
  · by_contra h
    exact hi (b.isPos_of_mem_support (hl i (neg_ne_zero.1 h)))
  · refine (hξ κ (-_root_.MainEquivalence.verticalEnd κ) fun x ↦ (neg_neg (κ.1 x)).symm).symm.trans
      ((map_neg f _).trans (eq_contractedForm_verticalValue (l := -l) (f := -f)
        (fun j h ↦ hl j (neg_ne_zero.1 h)) (fun c a ↦ ?_) κ))
    exact (congrArg Neg.neg (hf c a)).trans (Finset.sum_neg_distrib _).symm

end LanglandsStatement.TorusFrame.IsPair
