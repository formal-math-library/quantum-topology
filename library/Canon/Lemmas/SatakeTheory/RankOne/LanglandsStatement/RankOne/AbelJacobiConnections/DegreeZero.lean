import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.PullbackClass
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeClass
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.BaseChange
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.ConnectionCurve
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.ConnectionForm

/-!
# Line bundles with connection along the curve have degree zero

Let `X` be a smooth projective curve over an algebraically closed field of characteristic zero
and let an invertible module on `X × T` have a connection along `X`. Over a point of `T` with
values in an algebraically closed field the form of a rational section has at each place residue
the order of the section, so the residue theorem makes the degree zero; the degree does not change
on extending the field.

## Main results

* `ClassicalLanglands.hasLineDegree_zero_of_connection`: the curve over an algebraically closed
  field.
* `ClassicalLanglands.hasFibreDegree_zero_of_connection`: families.
-/

noncomputable section

universe u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory MonoidalCategory
  CartesianMonoidalCategory Opposite TopologicalSpace DerivedGeometry AlgebraicSet CurveField
  SatakeTheory.RankOne.CurveField
open ClassicalLanglands.Picard (specOver specOverMap TwoChartCover TwoChartCurve)

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry.Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
  [AlgebraicGeometry.IsIntegral (X ⊗ specOver k K).left]
  [IsSmoothProjectiveCurve (snd X (specOver k K)).left] [Smooth X.hom]

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- **A line bundle with connection on the curve over an algebraically closed field has degree
zero.** -/
theorem hasLineDegree_zero_of_connection {N : (X ⊗ specOver k K).left.Modules}
    (hN : N.IsInvertible)
    (C : ConnectionAlong (fst X (specOver k K)) (snd X (specOver k K)) N) :
    HasLineDegree (snd X (specOver k K)).left N 0 := by
  let f : (X ⊗ specOver k K).left ⟶ Spec (CommRingCat.of K) := (snd X (specOver k K)).left
  have : IsSmoothProjectiveCurve f :=
    ‹IsSmoothProjectiveCurve (snd X (specOver k K)).left›
  have : IsLocallyNoetherian (X ⊗ specOver k K).left :=
    have := SmoothOfRelativeDimension.smooth (n := 1) f
    LocallyOfFiniteType.isLocallyNoetherian f
  let _ := functionFieldAlgebra f
  have := CurveBridge.isCurveField f
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine ⟨inferInstance, inferInstance, hN, fun U₀ s hs => ?_⟩
  obtain ⟨Θ, hΘ⟩ := exists_connectionForm K C hN hs
  obtain ⟨η, hη⟩ := exists_form_ne_zero K (X ⊗ specOver k K).left.functionField
  obtain ⟨δ, hδ⟩ := exists_formDerivation hη
  obtain ⟨cd, hcd⟩ := exists_formDivisor hη
  obtain ⟨θ, hθ⟩ := exists_smul_eq_of_ne_zero hη Θ
  suffices h : ∀ P : Place K (X ⊗ specOver k K).left.functionField,
      ∃ g, placeOrd P g = ((-N.orderAt s ((CurveBridge.placeEquiv f).symm P : _) : ℤ) :
        WithTop ℤ) ∧ ((-cd P : ℤ) : WithTop ℤ) ≤ placeOrd P (θ + δ g / g) by
    have h0 := (degree_eq_zero_of_line_connection hδ hcd θ _ h).2
    rw [finsum_neg_distrib, neg_eq_zero] at h0
    exact (CurveBridge.sectionDegree_eq_finsum_place f N s).trans h0
  intro P
  obtain ⟨x, rfl⟩ := (CurveBridge.placeEquiv f).surjective P
  rw [Equiv.symm_apply_apply]
  -- coordinates and a frame near the point
  obtain ⟨V, hxV, hV, m, ⟨b⟩⟩ :=
    exists_isAffineOpen_coordinateSystem X ((fst X (specOver k K)).left x.1)
  have : Nonempty ((fst X (specOver k K)).left ⁻¹ᵁ V : (X ⊗ specOver k K).left.Opens) :=
    ⟨⟨x.1, hxV⟩⟩
  obtain ⟨W, hW, hxW, t, ht⟩ := hN.exists_isTrivializingSection
    (U := (fst X (specOver k K)).left ⁻¹ᵁ V) (x := x.1) hxV
  have : Nonempty W := ⟨⟨x.1, hxW⟩⟩
  have hcoef : ∀ v : Γ(N, W), ∃ a, v = a • t := fun v => by
    obtain ⟨a, ha⟩ := (ht W le_rfl).2 v
    refine ⟨a, ha.symm.trans ?_⟩
    dsimp only
    exact congrArg (a • ·) (ConcreteCategory.congr_hom (N.presheaf.map_id (op W)) t)
  choose g hg using fun l => hcoef (C.act hW (coordField hV b le_rfl l) t)
  obtain ⟨y₀, hy₀⟩ := nonempty_of_ne_zero hs
  have : Nonempty (W ⊓ U₀ : (X ⊗ specOver k K).left.Opens) := by
    obtain ⟨y, hy⟩ := nonempty_preirreducible_inter W.2 U₀.2 ⟨x.1, hxW⟩ ⟨y₀, hy₀⟩
    exact ⟨⟨y, hy⟩⟩
  let M := W ⊓ U₀
  obtain ⟨a, ha⟩ := (ht M inf_le_left).2 (N.presheaf.map (homOfLE inf_le_right).op s)
  dsimp only at ha
  have ha0 : a ≠ 0 := fun e => hN.map_ne_zero (inf_le_right : M ≤ U₀) hs
    (ha.symm.trans (by rw [e, zero_smul]))
  have htM : N.IsTrivializingSection (N.presheaf.map (homOfLE (inf_le_left : M ≤ W)).op t) :=
    fun W' h' => by
      rw [show (fun c : Γ((X ⊗ specOver k K).left, W') => c • N.presheaf.map (homOfLE h').op
          (N.presheaf.map (homOfLE (inf_le_left : M ≤ W)).op t)) = fun c => c •
          N.presheaf.map (homOfLE (h'.trans inf_le_left)).op t from
        funext fun c => by rw [map_map_apply]]
      exact ht W' _
  have hgM : ∀ l, C.act ((inf_le_left : M ≤ W).trans hW) (coordField hV b le_rfl l)
      (N.presheaf.map (homOfLE (inf_le_left : M ≤ W)).op t) =
      (X ⊗ specOver k K).left.presheaf.map (homOfLE (inf_le_left : M ≤ W)).op (g l) •
        N.presheaf.map (homOfLE (inf_le_left : M ≤ W)).op t := fun l => by
    refine (C.act_map hW inf_le_left _ t).symm.trans ?_
    rw [hg]
    exact Scheme.Modules.map_smul N _ _ _
  have hΘM := hΘ hV b (inf_le_left.trans hW) inf_le_right _ htM _ hgM a ha.symm
  set α := germFF K M a with hαdef
  have hα : α ≠ 0 := (map_ne_zero_iff _ (Scheme.germToFunctionField_injective _ M)).2 ha0
  have hord : N.orderAt s x.1 = Scheme.ord α x.1 :=
    orderAt_eq N ⟨W, t, hxW, ht, M, inf_le_right, inf_le_left, inferInstance, a, ha0, ha.symm, rfl⟩
  refine ⟨α⁻¹, ?_, ?_⟩
  · rw [placeOrd_apply _ (inv_ne_zero hα), hord, CurveBridge.ord_toPlace f x α]
    exact congrArg _ (CurveField.ord_inv _ α)
  · rw [← hcd]
    -- the combination of the coordinates is regular at the point
    have hreg : ∑ l, germFF K W (g l) • coordDifferential b K l ∈
        regularForms (CurveBridge.placeEquiv f x) := by
      have hgerm : ∀ (O : (X ⊗ specOver k K).left.Opens) [Nonempty O], x.1 ∈ O → ∀ c,
          germFF K O c ∈ (CurveBridge.placeEquiv f x).ring := fun O _ hxO c =>
        (CurveBridge.mem_toPlace_ring_iff f x _).2
          ⟨(X ⊗ specOver k K).left.presheaf.germ O x.1 hxO c,
            Scheme.algebraMap_germ_eq_germToFunctionField _ hxO c⟩
      exact Submodule.sum_mem _ fun l _ => smul_mem_regularForms (hgerm W hxW _)
        (D_mem_regularForms (hgerm _ hxV _))
    convert hreg using 1
    have hlog : (δ α⁻¹ / α⁻¹) • η = -(α⁻¹ • KaehlerDifferential.D K _ α) := by
      rw [div_eq_mul_inv, inv_inv, mul_comm, mul_smul, hδ, Derivation.leibniz_inv]
      rw [neg_smul, smul_neg, smul_smul, show α * (α⁻¹ ^ 2) = α⁻¹ by field_simp]
    rw [add_smul, hθ, hlog, ← sub_eq_add_neg, sub_eq_iff_eq_add, hΘM]
    congr 1
    refine Finset.sum_congr rfl fun l _ => congrArg (· • coordDifferential b K l) ?_
    exact Scheme.Modules.germToFunctionField_map _ _

omit [CharZero k] [IsAlgClosed K] [AlgebraicGeometry.IsIntegral (X ⊗ specOver k K).left]
    [IsSmoothProjectiveCurve (snd X (specOver k K)).left] [Smooth X.hom] in
/-- The curve over a field is a smooth projective curve. -/
theorem isSmoothProjectiveCurve_snd [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (D : TwoChartCover X.hom) :
    IsSmoothProjectiveCurve (snd X (specOver k K)).left := by
  have hint : AlgebraicGeometry.IsIntegral (X ⊗ specOver k K).left := (D.model K).isIntegral
  have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{u} 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  have : SmoothOfRelativeDimension 1 (snd X (specOver k K)).left :=
    this.of_isPullback (IsPullback.of_hasPullback X.hom (specOver k K).hom) inferInstance
  have : IsProper (snd X (specOver k K)).left :=
    inferInstanceAs (IsProper (Limits.pullback.snd X.hom (specOver k K).hom))
  exact { connectedSpace := inferInstance }

omit [IsAlgClosed K] [AlgebraicGeometry.IsIntegral (X ⊗ specOver k K).left]
    [IsSmoothProjectiveCurve (snd X (specOver k K)).left] [Smooth X.hom] in
/-- **A family of line bundles with connection along the curve has degree zero on every fibre.** -/
theorem hasFibreDegree_zero_of_connection [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    {T : Over (Spec (CommRingCat.of k))} {N : (X ⊗ T).left.Modules} (hN : N.IsInvertible)
    (C : ConnectionAlong (fst X T) (snd X T) N) : HasFibreDegree N 0 := fun K _ β s => by
  obtain ⟨D⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = β := ⟨_, Spec.map_preimage β⟩
  let := ψ.hom.toAlgebra
  let L := AlgebraicClosure K
  let e : specOver k L ⟶ specOver k K := specOverMap (IsScalarTower.toAlgHom k K L)
  let g : specOver k L ⟶ T := e ≫ s
  let N' := (Scheme.Modules.pullback (X ◁ g).left).obj N
  let χ : N ⟶ (Scheme.Modules.pushforward (X ◁ g).left).obj N' :=
    (pullbackPushforwardAdjunction (X ◁ g).left).unit.app N
  have : IsIso (((pullbackPushforwardAdjunction (X ◁ g).left).homEquiv N N').symm χ) := by
    rw [show ((pullbackPushforwardAdjunction (X ◁ g).left).homEquiv N N').symm χ = 𝟙 N' from
      (Adjunction.homEquiv_counit _ _ _ _).trans (Adjunction.left_triangle_components _ N)]
    infer_instance
  obtain ⟨C', -, -⟩ := existsUnique_baseChangeConnection g χ hN C
  have : IsSmoothProjectiveCurve (snd X (specOver k L)).left := isSmoothProjectiveCurve_snd L D
  have : AlgebraicGeometry.IsIntegral (X ⊗ specOver k L).left := (D.model L).isIntegral
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  let M : (X ⊗ specOver k K).left.LineBundle := ⟨_, hN.pullback (X ◁ s).left⟩
  have hdeg : HasLineDegree (snd X (specOver k L)).left
      ((Scheme.Modules.pullback (X ◁ e).left).obj M.1) 0 :=
    ((hasLineDegree_zero_of_connection L (hN.pullback _) C').of_iso
      ((Scheme.Modules.pullbackCongr (by rw [← Over.comp_left, ← whiskerLeft_comp])).app N)).of_iso
      ((Scheme.Modules.pullbackComp _ _).app N).symm
  refine (D.hasLineDegree_iff M 0).2 ?_
  have h := (D.hasLineDegree_iff ⟨_, M.2.pullback (X ◁ e).left⟩ 0).1 hdeg
  rw [show D.bundleClass ⟨_, M.2.pullback (X ◁ e).left⟩ =
      TwoChartCurve.BundleClass.baseChange L (D.bundleClass M) from D.bundleClass_pullback L M,
    ← map_one (TwoChartCurve.BundleClass.baseChange (C := D.toTwoChartCurve) (R := K) L),
    TwoChartCurve.BundleClass.euler_baseChange, TwoChartCurve.BundleClass.euler_baseChange] at h
  exact h

end SatakeTheory.RankOne.ClassicalLanglands

end
