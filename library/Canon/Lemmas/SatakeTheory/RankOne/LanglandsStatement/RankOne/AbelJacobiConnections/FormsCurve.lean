import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.FrameCoefficients
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.ChartForms
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.Forms

/-!
# The one-forms of a curve are those of its Jacobian

Let `f : X ⟶ J` be a map from a smooth projective curve generating the commutative group `J`, with
the dimension of `J` equal to the genus. A family of linear forms on the vector fields of the
affine opens of `X`, compatible with restriction, is a unique combination with constant
coefficients of the coefficients of the differential of `f` in the invariant frame.

## Main results

* `ClassicalLanglands.eq_zero_of_sum_frameCoeff`: the coefficients are independent.
* `ClassicalLanglands.existsUnique_sum_frameCoeff`: they give all forms.
-/

noncomputable section

universe u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
  DerivedGeometry TensorProduct
open MonoidalCategory CartesianMonoidalCategory MonObj CurveField SatakeTheory.RankOne.CurveField
open AlgebraicSet (functionFieldAlgebra)

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

-- the module of derivations is slow to unify

set_option maxHeartbeats 1000000 in
-- the module of derivations is slow to unify
/-- The pairing with a differential, linearly in the vector field. -/
def differentialPairing {V : X.left.Opens} (w : Ω[Γ(X.left, V)⁄k]) :
    vectorFields X V →ₗ[Γ(X.left, V)] Γ(X.left, V) where
  toFun P := (vectorFieldDerivation P).liftKaehlerDifferential w
  map_add' P Q := by
    have e : vectorFieldDerivation (P + Q) = vectorFieldDerivation P + vectorFieldDerivation Q :=
      Derivation.ext fun _ => rfl
    rw [e]
    exact LinearMap.congr_fun
      (map_add (KaehlerDifferential.linearMapEquivDerivation k Γ(X.left, V)).symm _ _) w
  map_smul' a P := by
    have e : vectorFieldDerivation (a • P) = a • vectorFieldDerivation P :=
      Derivation.ext fun x => by
        change restrictSections X le_rfl a * P.1.1 ⟨V, le_rfl⟩ x = a * P.1.1 ⟨V, le_rfl⟩ x
        rw [restrictSections_self]
    rw [e]
    exact LinearMap.congr_fun
      (map_smul (KaehlerDifferential.linearMapEquivDerivation k Γ(X.left, V)).symm a _) w

variable [CharZero k] (ω : ∀ V : X.left.Opens, IsAffineOpen V →
    (vectorFields X V →ₗ[Γ(X.left, V)] Γ(X.left, V)))
  (hω : ∀ (V V' : X.left.Opens) (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (h : V' ≤ V)
    (P : vectorFields X V),
    restrictSections X h (ω V hV P) = ω V' hV' (restrictVectorField h P))

section Restrict

variable {m m' : ℕ} {V V' : X.left.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
  (c : CoordinateSystem k Γ(X.left, V) (Fin m)) (c' : CoordinateSystem k Γ(X.left, V') (Fin m'))
  [AlgebraicGeometry.IsIntegral X.left] [Nonempty V] [Nonempty V']

-- the module of derivations is slow to unify

set_option maxHeartbeats 1000000 in
-- the module of derivations is slow to unify
include hω hV hV' c c' in
/-- The germs of the differentials of a compatible family on nested charts agree. -/
theorem germDifferential_eq_of_le (h : V' ≤ V) {w : Ω[Γ(X.left, V)⁄k]}
    {w' : Ω[Γ(X.left, V')⁄k]}
    (hw : ∀ P, (vectorFieldDerivation P).liftKaehlerDifferential w = ω V hV P)
    (hw' : ∀ P, (vectorFieldDerivation P).liftKaehlerDifferential w' = ω V' hV' P) :
    germDifferential V' w' = germDifferential V w := by
  let : Algebra Γ(X.left, V) Γ(X.left, V') := (restrictSections X h).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, V) Γ(X.left, V') :=
    IsScalarTower.of_algebraMap_eq' (restrictSections X h).comp_algebraMap.symm
  rw [← germDifferential_map V h (fun _ => rfl) w]
  let z := KaehlerDifferential.map k k Γ(X.left, V) Γ(X.left, V') w
  have hi : ∀ i, differentialPairing z (coordinateField hV c h i) =
      ω V' hV' (coordinateField hV c h i) := fun i => by
    rw [← restrictVectorField_coordinateField hV c le_rfl h i]
    refine (restrictSections_liftKaehlerDifferential h (fun _ => rfl) _ w).symm.trans ?_
    rw [hw]
    exact hω V V' hV hV' h _
  refine congrArg (germDifferential V') ((existsUnique_differential_of_linear hV' c'
    (ω V' hV')).unique hw' fun P => ?_)
  change differentialPairing z P = ω V' hV' P
  rw [eq_sum_coordinateField hV c h P, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hi]

end Restrict

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) (f : X ⟶ G)

omit [CharZero k] in
/-- On an affine open mapping into one a combination of the coefficients pairs the vector field
with the pullback of an invariant form. -/
theorem sum_frameCoeff_eq_lift {W : G.left.Opens} (hW : IsAffineOpen W) {V : X.left.Opens}
    (hV : IsAffineOpen V) (hVW : V ≤ f.left ⁻¹ᵁ W) (c : Fin n → k) (P : vectorFields X V) :
    ∑ i, algebraMap k Γ(X.left, V) (c i) * frameCoeff b j₀ h₀ f P i =
      (vectorFieldDerivation P).liftKaehlerDifferential
        (cotangentPullback (R := Γ(X.left, V)) j₀ h₀ (affineChart hV ≫ f) (∑ i, c i • b i)) := by
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← algebraMap_smul Γ(X.left, V) (c i), map_smul, smul_eq_mul]
  refine congrArg (_ * ·) ?_
  have e := (isFrameDifferential_frameCoeff b j₀ h₀ f P).eq_affineValue b j₀ h₀ f hW hV le_rfl hVW i
  rw [restrictSections_self] at e
  exact e

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsCommMonObj G]
  [AlgebraicGeometry.IsIntegral G.left] {m : ℕ}
  (hgen : ∀ a : 𝟙_ _ ⟶ G, ∃ y : Fin m → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ y i ≫ f).prod = a)

omit [CharZero k] [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X.left] [IsCommMonObj G]
    [AlgebraicGeometry.IsIntegral G.left] [GrpObj G] in
/-- Charts with coordinates inside preimages of affine opens cover the curve. -/
theorem exists_chart_le_preimage {U : X.left.Opens} {x : X.left} (hx : x ∈ U) :
    ∃ (V : X.left.Opens) (W : G.left.Opens) (d : ℕ), IsAffineOpen W ∧ V ≤ f.left ⁻¹ᵁ W ∧
      IsAffineOpen V ∧ V ≤ U ∧ x ∈ V ∧ Nonempty (CoordinateSystem k Γ(X.left, V) (Fin d)) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : G.left.Opens))
    (x := f.left x) trivial
  obtain ⟨d, V, hVU, hxV, hV, hc⟩ :=
    exists_coordinateChart (X := X) (U := U ⊓ f.left ⁻¹ᵁ W) (x := x) ⟨hx, hxW⟩
  exact ⟨V, W, d, hW, fun z hz => (hVU hz).1.2, hV, fun z hz => (hVU hz).1.1, hxV, hc⟩

include hgen in
/-- **The coefficients of the differential are independent over the constants.** -/
theorem eq_zero_of_sum_frameCoeff [Smooth G.hom] (c : Fin n → k)
    (h : ∀ (V : X.left.Opens), IsAffineOpen V → ∀ P : vectorFields X V,
      ∑ i, algebraMap k Γ(X.left, V) (c i) * frameCoeff b j₀ h₀ f P i = 0) : c = 0 := by
  obtain ⟨V, W, d, hW, hVW, hV, -, hxV, ⟨co⟩⟩ :=
    exists_chart_le_preimage f (U := ⊤) (x := genericPoint X.left) trivial
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  let := functionFieldAlgebra X.hom
  have hz : cotangentPullback (R := Γ(X.left, V)) j₀ h₀ (affineChart hV ≫ f) (∑ i, c i • b i) =
      0 :=
    (existsUnique_differential_of_linear hV co 0).unique
      (fun P => (sum_frameCoeff_eq_lift b j₀ h₀ f hW hV hVW c P).symm.trans (h V hV P))
      (fun P => map_zero _)
  have hg := congrArg (germDifferential V) hz
  rw [map_zero, germDifferential_cotangentPullback] at hg
  have hv := injective_cotangentPullback_curve b j₀ h₀ f (curveGenericPoint X)
    curveGenericPoint_apply hgen (hg.trans (map_zero _).symm)
  funext i
  refine (congrFun (b.repr_sum_self c) i).symm.trans ?_
  rw [hv, map_zero]
  rfl

-- morphisms of schemes over the field are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms of schemes over the field are slow to unify
include hω hgen in
/-- **Compatible families of forms on the curve come from the Jacobian.** -/
theorem existsUnique_sum_frameCoeff [Smooth G.hom]
    (hdim : letI := functionFieldAlgebra X.hom
      topologicalKrullDim G.left = (genus k X.left.functionField : ℕ)) :
    ∃! c : Fin n → k, ∀ (V : X.left.Opens) (hV : IsAffineOpen V) (P : vectorFields X V),
      ω V hV P = ∑ i, algebraMap k Γ(X.left, V) (c i) * frameCoeff b j₀ h₀ f P i := by
  let := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  choose V W d hW hVW hV hVU hxV hco using fun x : X.left =>
    exists_chart_le_preimage f (U := ⊤) (x := x) trivial
  let co := fun x => (hco x).some
  have hne : ∀ x, Nonempty (V x) := fun x => ⟨⟨_, hxV x⟩⟩
  choose w hw hwu using fun x =>
    existsUnique_differential_of_linear (hV x) (co x) (ω (V x) (hV x))
  have hsame : ∀ x y, germDifferential (V x) (w x) = germDifferential (V y) (w y) := fun x y => by
    obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (V x).2 (V y).2 ⟨_, hxV x⟩ ⟨_, hxV y⟩
    obtain ⟨V', -, d', -, -, hV', hV'le, hzV', ⟨c'⟩⟩ :=
      exists_chart_le_preimage f (U := V x ⊓ V y) (x := z) hz
    have : Nonempty V' := ⟨⟨_, hzV'⟩⟩
    obtain ⟨w', hw', -⟩ := existsUnique_differential_of_linear hV' c' (ω V' hV')
    exact (germDifferential_eq_of_le ω hω (hV x) hV' (co x) c' (hV'le.trans inf_le_left)
      (hw x) hw').symm.trans
        (germDifferential_eq_of_le ω hω (hV y) hV' (co y) c' (hV'le.trans inf_le_right) (hw y) hw')
  let x₀ : X.left := genericPoint X.left
  let ξ := germDifferential (V x₀) (w x₀)
  have hreg : ξ ∈ everywhereRegularForms k X.left.functionField := by
    refine (Submodule.mem_iInf _).2 fun P => ?_
    obtain ⟨x, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    rw [show ξ = germDifferential (V x.1) (w x.1) from hsame x₀ x.1]
    exact germDifferential_mem_regularForms _ _ (hxV x.1)
  rw [← (range_cotangentPullback_curve b j₀ h₀ f hgen hdim).2] at hreg
  obtain ⟨v, hv⟩ := hreg
  let c : Fin n → k := fun i => b.repr v i
  have hchart : ∀ x, w x =
      cotangentPullback (R := Γ(X.left, V x)) j₀ h₀ (affineChart (hV x) ≫ f) (∑ i, c i • b i) :=
    fun x => by
      have : Module.Free Γ(X.left, V x) Ω[Γ(X.left, V x)⁄k] := .of_basis (co x).basis
      refine germDifferential_injective (V x) ?_
      rw [germDifferential_cotangentPullback, b.sum_repr, hv]
      exact hsame x x₀
  have hpP : ∀ (V' : X.left.Opens) (hV' : IsAffineOpen V') (P : vectorFields X V'),
      ω V' hV' P = ∑ i, algebraMap k Γ(X.left, V') (c i) * frameCoeff b j₀ h₀ f P i := by
    intro V' hV' P
    refine sections_ext_nhds X fun z hz => ?_
    obtain ⟨V'', W'', d'', hW'', hVW'', hV'', hle, hzV'', ⟨c''⟩⟩ :=
      exists_chart_le_preimage f (U := V' ⊓ V z) (x := z) ⟨hz, hxV z⟩
    refine ⟨V'', hle.trans inf_le_left, hzV'', ?_⟩
    have : Nonempty V'' := ⟨⟨_, hzV''⟩⟩
    obtain ⟨w'', hw'', -⟩ := existsUnique_differential_of_linear hV'' c'' (ω V'' hV'')
    have : Module.Free Γ(X.left, V'') Ω[Γ(X.left, V'')⁄k] := .of_basis c''.basis
    have e : w'' = cotangentPullback (R := Γ(X.left, V'')) j₀ h₀ (affineChart hV'' ≫ f)
        (∑ i, c i • b i) := by
      refine germDifferential_injective V'' ?_
      rw [germDifferential_eq_of_le ω hω (hV z) hV'' (co z) c'' (hle.trans inf_le_right) (hw z)
          hw'', hchart, germDifferential_cotangentPullback, germDifferential_cotangentPullback]
    rw [hω V' V'' hV' hV'', map_sum, ← hw'', e,
      ← sum_frameCoeff_eq_lift b j₀ h₀ f hW'' hV'' hVW'' c]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_mul, AlgHom.commutes, frameCoeff_restrict]
  refine ⟨c, hpP, fun c' hc' => ?_⟩
  refine sub_eq_zero.1 (eq_zero_of_sum_frameCoeff b j₀ h₀ f hgen _ fun V' hV' P => ?_)
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, ← hc' V' hV' P]
  exact sub_eq_zero.2 (hpP V' hV' P)

end SatakeTheory.RankOne.ClassicalLanglands

end
