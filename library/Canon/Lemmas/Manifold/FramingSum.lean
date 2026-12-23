/-
Framings of disjoint unions.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Constructions.SumProd
import Canon.Manifold.TangentFraming
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Framings of disjoint unions

Framings of two manifolds with the same model give a framing of their disjoint union.

## Main definitions and results

* `Manifold.continuous_sum_prod_dom`: a map on `(X ⊕ Y) × Z` is continuous when it is so on
  `X × Z` and on `Y × Z`.
* `Manifold.sumFraming F F'`: the family of linear isomorphisms on a disjoint union given by
  families on the two summands.
* `Manifold.isTangentFraming_sumFraming`: it is a framing when both families are.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A map on the product of a disjoint union with a space is continuous as soon as it is
continuous on the product of each summand with the space. -/
theorem continuous_sum_prod_dom {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {f : (X ⊕ Y) × Z → W}
    (h₁ : Continuous fun p : X × Z => f (Sum.inl p.1, p.2))
    (h₂ : Continuous fun p : Y × Z => f (Sum.inr p.1, p.2)) : Continuous f := by
  have h : Continuous (f ∘ (Homeomorph.sumProdDistrib (X := X) (Y := Y) (Z := Z)).symm) :=
    continuous_sum_dom.2 ⟨h₁, h₂⟩
  exact (Homeomorph.sumProdDistrib (X := X) (Y := Y) (Z := Z)).symm.comp_continuous_iff'.1 h

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M']

/-- The family of linear isomorphisms from `ℝⁿ` to the tangent spaces of a disjoint union that
is given by such families on the two summands. -/
def sumFraming (F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p)
    (F' : (p : M') → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) :
    (p : M ⊕ M') → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p
  | Sum.inl x => F x
  | Sum.inr x => F' x

/-- At a point of the left summand the family `sumFraming F F'` is `F`. -/
@[simp]
theorem sumFraming_inl (F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p)
    (F' : (p : M') → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) (x : M) :
    sumFraming F F' (Sum.inl x) = F x :=
  rfl

/-- At a point of the right summand the family `sumFraming F F'` is `F'`. -/
@[simp]
theorem sumFraming_inr (F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p)
    (F' : (p : M') → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) (x : M') :
    sumFraming F F' (Sum.inr x) = F' x :=
  rfl

variable [IsManifold I 1 M] [IsManifold I 1 M']

/-- The inclusion of the tangent bundle of the left summand in the tangent bundle of a
disjoint union is continuous. -/
theorem continuous_totalSpace_inl :
    Continuous fun x : TangentBundle I M => (⟨Sum.inl x.proj, x.2⟩ : TangentBundle I (M ⊕ M')) := by
  have h : Continuous (tangentMap I I (Sum.inl : M → M ⊕ M')) :=
    (ContMDiff.inl (n := 1)).continuous_tangentMap le_rfl
  have h2 : (fun x : TangentBundle I M => (⟨Sum.inl x.proj, x.2⟩ : TangentBundle I (M ⊕ M'))) =
      tangentMap I I (Sum.inl : M → M ⊕ M') := by
    funext x
    change _ = (⟨Sum.inl x.proj, mfderiv I I (Sum.inl : M → M ⊕ M') x.proj x.2⟩ :
      TangentBundle I (M ⊕ M'))
    rw [mfderiv_sumInl (p := (Sum.inl x.proj : M ⊕ M'))]
    rfl
  rw [h2]
  exact h

/-- The inclusion of the tangent bundle of the right summand in the tangent bundle of a
disjoint union is continuous. -/
theorem continuous_totalSpace_inr :
    Continuous fun x : TangentBundle I M' =>
      (⟨Sum.inr x.proj, x.2⟩ : TangentBundle I (M ⊕ M')) := by
  have h : Continuous (tangentMap I I (Sum.inr : M' → M ⊕ M')) :=
    (ContMDiff.inr (n := 1)).continuous_tangentMap le_rfl
  have h2 : (fun x : TangentBundle I M' => (⟨Sum.inr x.proj, x.2⟩ : TangentBundle I (M ⊕ M'))) =
      tangentMap I I (Sum.inr : M' → M ⊕ M') := by
    funext x
    change _ = (⟨Sum.inr x.proj, mfderiv I I (Sum.inr : M' → M ⊕ M') x.proj x.2⟩ :
      TangentBundle I (M ⊕ M'))
    rw [mfderiv_sumInr]
    rfl
  rw [h2]
  exact h

/-- The retraction of the tangent bundle of a disjoint union onto that of its left summand,
which sends the tangent vectors at the points of the right summand to tangent vectors at a
given point `a`, is continuous. -/
theorem continuous_tangentMap_sumElim_id_const (a : M) :
    Continuous (tangentMap I I (Sum.elim id fun _ => a : M ⊕ M' → M)) :=
  (ContMDiff.sumElim (n := 1) contMDiff_id contMDiff_const).continuous_tangentMap le_rfl

/-- The retraction of the tangent bundle of a disjoint union onto that of its right
summand is continuous. -/
theorem continuous_tangentMap_sumElim_const_id (b : M') :
    Continuous (tangentMap I I (Sum.elim (fun _ => b) id : M ⊕ M' → M')) :=
  (ContMDiff.sumElim (n := 1) contMDiff_const contMDiff_id).continuous_tangentMap le_rfl

omit [IsManifold I 1 M] [IsManifold I 1 M'] in
/-- The tangent map of the map `M ⊕ M' → M` that is the identity on `M` and constant on `M'` sends a
tangent vector at a point of `M` to itself. -/
theorem tangentMap_sumElim_id_const_inl (a x : M) (w : TangentSpace I (Sum.inl x : M ⊕ M')) :
    tangentMap I I (Sum.elim id fun _ => a : M ⊕ M' → M)
      (⟨Sum.inl x, w⟩ : TangentBundle I (M ⊕ M')) = (⟨x, w⟩ : TangentBundle I M) := by
  change (⟨x, mfderiv I I (Sum.elim id fun _ => a : M ⊕ M' → M) (Sum.inl x) w⟩ :
    TangentBundle I M) = _
  rw [← mfderiv_comp_inl]
  change (⟨x, mfderiv I I (id : M → M) x w⟩ : TangentBundle I M) = _
  rw [mfderiv_id]
  rfl

omit [IsManifold I 1 M] [IsManifold I 1 M'] in
/-- The tangent map of the map `M ⊕ M' → M'` that is constant on `M` and the identity on `M'` sends
a tangent vector at a point of `M'` to itself. -/
theorem tangentMap_sumElim_const_id_inr (b x : M') (w : TangentSpace I (Sum.inr x : M ⊕ M')) :
    tangentMap I I (Sum.elim (fun _ => b) id : M ⊕ M' → M')
      (⟨Sum.inr x, w⟩ : TangentBundle I (M ⊕ M')) = (⟨x, w⟩ : TangentBundle I M') := by
  change (⟨x, mfderiv I I (Sum.elim (fun _ => b) id : M ⊕ M' → M') (Sum.inr x) w⟩ :
    TangentBundle I M') = _
  rw [← mfderiv_comp_inr]
  change (⟨x, mfderiv I I (id : M' → M') x w⟩ : TangentBundle I M') = _
  rw [mfderiv_id]
  rfl

/-- Framings of two manifolds give a framing of their disjoint union. -/
theorem isTangentFraming_sumFraming
    {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}
    {F' : (p : M') → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}
    (hF : IsTangentFraming F) (hF' : IsTangentFraming F') :
    IsTangentFraming (sumFraming F F') := by
  constructor
  · refine continuous_sum_prod_dom ?_ ?_
    · exact continuous_totalSpace_inl.comp hF.1
    · exact continuous_totalSpace_inr.comp hF'.1
  · refine continuous_iff_continuousAt.2 ?_
    rintro ⟨a | b, w⟩
    · have hG : Continuous (Prod.map (Sum.inl : M → M ⊕ M') id ∘
          (fun x : TangentBundle I M => (x.proj, (F x.proj).symm x.2)) ∘
            tangentMap I I (Sum.elim id fun _ => a : M ⊕ M' → M)) :=
        (continuous_inl.prodMap continuous_id).comp
          (hF.2.comp (continuous_tangentMap_sumElim_id_const a))
      refine hG.continuousAt.congr ?_
      have hU : {x : TangentBundle I (M ⊕ M') | x.proj ∈ Set.range (Sum.inl : M → M ⊕ M')} ∈
          𝓝 (⟨Sum.inl a, w⟩ : TangentBundle I (M ⊕ M')) :=
        (isOpen_range_inl.preimage (FiberBundle.continuous_proj _ _)).mem_nhds ⟨a, rfl⟩
      filter_upwards [hU] with x hx
      obtain ⟨p, v⟩ := x
      obtain ⟨x, rfl⟩ := hx
      change Prod.map (Sum.inl : M → M ⊕ M') id ((fun x : TangentBundle I M =>
        (x.proj, (F x.proj).symm x.2)) (tangentMap I I (Sum.elim id fun _ => a : M ⊕ M' → M)
          (⟨Sum.inl x, v⟩ : TangentBundle I (M ⊕ M')))) = _
      rw [tangentMap_sumElim_id_const_inl]
      rfl
    · have hG : Continuous (Prod.map (Sum.inr : M' → M ⊕ M') id ∘
          (fun x : TangentBundle I M' => (x.proj, (F' x.proj).symm x.2)) ∘
            tangentMap I I (Sum.elim (fun _ => b) id : M ⊕ M' → M')) :=
        (continuous_inr.prodMap continuous_id).comp
          (hF'.2.comp (continuous_tangentMap_sumElim_const_id b))
      refine hG.continuousAt.congr ?_
      have hU : {x : TangentBundle I (M ⊕ M') | x.proj ∈ Set.range (Sum.inr : M' → M ⊕ M')} ∈
          𝓝 (⟨Sum.inr b, w⟩ : TangentBundle I (M ⊕ M')) :=
        (isOpen_range_inr.preimage (FiberBundle.continuous_proj _ _)).mem_nhds ⟨b, rfl⟩
      filter_upwards [hU] with x hx
      obtain ⟨p, v⟩ := x
      obtain ⟨x, rfl⟩ := hx
      change Prod.map (Sum.inr : M' → M ⊕ M') id ((fun x : TangentBundle I M' =>
        (x.proj, (F' x.proj).symm x.2)) (tangentMap I I (Sum.elim (fun _ => b) id : M ⊕ M' → M')
          (⟨Sum.inr x, v⟩ : TangentBundle I (M ⊕ M')))) = _
      rw [tangentMap_sumElim_const_id_inr]
      rfl

end Manifold
