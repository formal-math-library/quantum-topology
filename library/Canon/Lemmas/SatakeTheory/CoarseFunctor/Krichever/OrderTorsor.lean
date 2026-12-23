/-
Torsor orders on two charts of a curve.
-/
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PointEmbedding
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections

/-!
# Torsor orders on two charts of a curve

A torsor order in the functions on the trivial torsor over `K` is a torsor, an inclusion of orders
is a map of torsors, and a derivation of `K` that keeps an order is a connection on it.  So orders
on the two charts of a curve and on their overlap, inside one trivial torsor, are a family of
torsors on the curve with connections.

## Main definitions

* `SatakeTheory.CoarseFunctor.orderTorsor`: the torsor of an order.
* `SatakeTheory.CoarseFunctor.orderTorsorHom`: the map of an inclusion.
* `SatakeTheory.CoarseFunctor.extendDerivation`: the action of a derivation on the trivial torsor.
* `SatakeTheory.CoarseFunctor.twoChartTorsorOfOrders`: the family of orders on two charts.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isConnectionOver_orderTorsor`: the connection of a derivation.
* `SatakeTheory.CoarseFunctor.exists_connections_twoChartTorsorOfOrders`: connections on two charts.
-/

noncomputable section

universe u

open HopfAlgebra RightComodule TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)

namespace SatakeTheory.CoarseFunctor

variable {k H K S S' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K] [Algebra k K]
  [CommRing S] [Algebra k S] [Algebra S K] [IsScalarTower k S K] [FaithfulSMul S K]
  [CommRing S'] [Algebra k S'] [Algebra S' K] [IsScalarTower k S' K] [FaithfulSMul S' K]
  {T : Subalgebra S (K ⊗[k] H)} (hT : IsTorsorOrder T) {T' : Subalgebra S' (K ⊗[k] H)}
  (hT' : IsTorsorOrder T') {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)

/-- The torsor of an order. -/
def orderTorsor : AffineTorsor k H S where
  A := T
  coaction := hT.action
  isAlgebraCoaction := hT.isAlgebraCoaction_action
  isTorsor := hT.isTorsor_action hμ

/-- The map of torsors of an inclusion of orders. -/
def orderTorsorHom {ψ : S →ₐ[k] S'} (hψ : ∀ s, algebraMap S' K (ψ s) = algebraMap S K s)
    (h : ∀ x ∈ T, x ∈ T') : AffineTorsor.Hom ψ (orderTorsor hT hμ) (orderTorsor hT' hμ) where
  toAlgHom := (T.val.restrictScalars k).codRestrict (T'.restrictScalars k) fun x => h x x.2
  isEquivariant := LinearMap.ext fun (a : T) => by
    let f : T →ₐ[k] T' := (T.val.restrictScalars k).codRestrict (T'.restrictScalars k)
      fun x => h x x.2
    have key (z : T ⊗[k] H) : Algebra.TensorProduct.map (T'.val.restrictScalars k) (AlgHom.id k H)
        (f.toLinearMap.rTensor H z) =
          Algebra.TensorProduct.map (T.val.restrictScalars k) (AlgHom.id k H) z := by
      induction z with
      | zero => simp
      | tmul b c => rfl
      | add b c hb hc => rw [map_add, map_add, map_add, hb, hc]
    exact injective_map_val T' ((key _).trans ((hT.map_action_coact a).trans
      (hT'.map_action_coact (f a)).symm))
  map_algebraMap b := Subtype.ext <| by
    change algebraMap S (K ⊗[k] H) b = algebraMap S' (K ⊗[k] H) (ψ b)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply, hψ]

variable (H) in
/-- A derivation of the functions on the base acts on those of the trivial torsor. -/
def extendDerivation (D : Derivation k K K) : Derivation k (K ⊗[k] H) (K ⊗[k] H) :=
  Derivation.mk' ((D : K →ₗ[k] K).rTensor H) fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' =>
      simp only [add_mul, map_add, smul_eq_mul, mul_add] at hx hx' ⊢
      rw [hx, hx']
      ring
    | tmul r a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' =>
        simp only [mul_add, map_add, smul_eq_mul, add_mul] at hy hy' ⊢
        rw [hy, hy']
        ring
      | tmul r' a' =>
        simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.add_tmul]
        rw [mul_comm a' a]

/-- The action of a derivation commutes with translation. -/
theorem rTensor_extendDerivation_coact (D : Derivation k K K) (z : K ⊗[k] H) :
    (extendDerivation H D : K ⊗[k] H →ₗ[k] K ⊗[k] H).rTensor H ((cofree k H K).coact z) =
      (cofree k H K).coact (extendDerivation H D z) := by
  induction z with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  | tmul c f =>
    have hc (c : K) : (cofree k H K).coact (c ⊗ₜ f) = (c ⊗ₜ 1) ⊗ₜ 1 *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H)
          (AlgHom.id k H) (Coalgebra.comul f) := by
      rw [← cofree_coact_one_tmul, ← cofree_coact_tmul_one,
        ← (isAlgebraCoaction_cofree k H K).coact_mul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    change _ = (cofree k H K).coact (D c ⊗ₜ f)
    rw [hc, hc]
    induction Coalgebra.comul (R := k) f with
    | zero => simp
    | tmul a b => simp [extendDerivation]
    | add a b ha hb => rw [map_add, mul_add, mul_add, map_add, ha, hb]

/-- **A derivation that keeps an order is a connection on its torsor.** -/
theorem exists_isConnectionOver_orderTorsor {D : Derivation k K K} {d : Derivation k S S}
    (hd : ∀ s, D (algebraMap S K s) = algebraMap S K (d s))
    (h : ∀ x ∈ T, (D : K →ₗ[k] K).rTensor H x ∈ T) :
    ∃ δ : Derivation k (orderTorsor hT hμ).A (orderTorsor hT hμ).A,
      (orderTorsor hT hμ).IsConnectionOver d δ ∧
        ∀ x, T.val (δ x) = (D : K →ₗ[k] K).rTensor H (T.val x) := by
  let δ : Derivation k T T := Derivation.mk'
    { toFun := fun x => ⟨extendDerivation H D x, h x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (extendDerivation H D) _ _)
      map_smul' := fun c x => Subtype.ext ((extendDerivation H D).map_smul c _) }
    fun x y => Subtype.ext ((extendDerivation H D).leibniz _ _)
  refine ⟨δ, ⟨LinearMap.ext fun (x : T) => injective_map_val T ?_, fun s => Subtype.ext ?_⟩,
    fun x => rfl⟩
  · have key (z : T ⊗[k] H) :
        Algebra.TensorProduct.map (T.val.restrictScalars k) (AlgHom.id k H)
          ((δ : T →ₗ[k] T).rTensor H z) =
        (extendDerivation H D : K ⊗[k] H →ₗ[k] K ⊗[k] H).rTensor H
          (Algebra.TensorProduct.map (T.val.restrictScalars k) (AlgHom.id k H) z) := by
      induction z with
      | zero => simp
      | tmul b c => rfl
      | add b c hb hc => rw [map_add, map_add, map_add, map_add, hb, hc]
    refine (key _).trans (Eq.trans ?_ (hT.map_action_coact (δ x)).symm)
    exact (congrArg _ (hT.map_action_coact x)).trans
      (rTensor_extendDerivation_coact D (x : K ⊗[k] H))
  · change extendDerivation H D (algebraMap S (K ⊗[k] H) s) = algebraMap S (K ⊗[k] H) (d s)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply, ← hd]
    rfl

variable {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  [Algebra (R ⊗[k] C.A₀) K] [IsScalarTower k (R ⊗[k] C.A₀) K] [FaithfulSMul (R ⊗[k] C.A₀) K]
  [Algebra (R ⊗[k] C.A₁) K] [IsScalarTower k (R ⊗[k] C.A₁) K] [FaithfulSMul (R ⊗[k] C.A₁) K]
  [Algebra (R ⊗[k] C.A) K] [IsScalarTower k (R ⊗[k] C.A) K] [FaithfulSMul (R ⊗[k] C.A) K]
  (hr₀ : ∀ s, algebraMap (R ⊗[k] C.A) K (C.res₀ R s) = algebraMap (R ⊗[k] C.A₀) K s)
  (hr₁ : ∀ s, algebraMap (R ⊗[k] C.A) K (C.res₁ R s) = algebraMap (R ⊗[k] C.A₁) K s)
  {T₀ : Subalgebra (R ⊗[k] C.A₀) (K ⊗[k] H)} (hT₀ : IsTorsorOrder T₀)
  {T₁ : Subalgebra (R ⊗[k] C.A₁) (K ⊗[k] H)} (hT₁ : IsTorsorOrder T₁)
  {T : Subalgebra (R ⊗[k] C.A) (K ⊗[k] H)} (hT : IsTorsorOrder T)
  (h₀ : ∀ x ∈ T₀, x ∈ T) (h₁ : ∀ x ∈ T₁, x ∈ T)

/-- The family of torsors of orders on two charts and their overlap. -/
def twoChartTorsorOfOrders : TwoChartTorsor H C R where
  P₀ := orderTorsor hT₀ hμ
  P₁ := orderTorsor hT₁ hμ
  P := orderTorsor hT hμ
  ι₀ := orderTorsorHom hT₀ hT hμ hr₀ h₀
  ι₁ := orderTorsorHom hT₁ hT hμ hr₁ h₁

/-- **Derivations that keep orders on two charts are connections on the family**: `D` and `D₀`
extend the fields of the coordinates. -/
theorem exists_connections_twoChartTorsorOfOrders (F : C.CoordinateFields)
    {D₀ D : Derivation k K K}
    (hD : ∀ s, D (algebraMap (R ⊗[k] C.A) K s) = algebraMap _ K (baseDerivation R F.D s))
    (hD₀ : ∀ x, D x = algebraMap (R ⊗[k] C.A) K (1 ⊗ₜ (F.g : C.A)) * D₀ x)
    (hDT₀ : ∀ x ∈ T₀, (D₀ : K →ₗ[k] K).rTensor H x ∈ T₀)
    (hDT₁ : ∀ x ∈ T₁, (D : K →ₗ[k] K).rTensor H x ∈ T₁)
    (hDT : ∀ x ∈ T, (D : K →ₗ[k] K).rTensor H x ∈ T) :
    letI P := twoChartTorsorOfOrders hμ hr₀ hr₁ hT₀ hT₁ hT h₀ h₁
    ∃ (δ₀ : Derivation k P.P₀.A P.P₀.A) (δ₁ : Derivation k P.P₁.A P.P₁.A)
      (δ : Derivation k P.P.A P.P.A), P.P₀.IsConnectionOver (baseDerivation R F.D₀) δ₀ ∧
      P.P₁.IsConnectionOver (baseDerivation R F.D₁) δ₁ ∧
      P.ι₀.IsRestriction ((1 : R) ⊗ₜ[k] (F.g : C.A)) δ₀ δ ∧ P.ι₁.IsRestriction 1 δ₁ δ ∧
      (∀ x, T₀.val (δ₀ x) = (D₀ : K →ₗ[k] K).rTensor H (T₀.val x)) ∧
      (∀ x, T₁.val (δ₁ x) = (D : K →ₗ[k] K).rTensor H (T₁.val x)) := by
  have hg : IsUnit (algebraMap (R ⊗[k] C.A) K (1 ⊗ₜ (F.g : C.A))) :=
    (F.g.isUnit.map (Algebra.TensorProduct.includeRight : C.A →ₐ[k] R ⊗[k] C.A)).map _
  have hd₀ (s : R ⊗[k] C.A₀) : D₀ (algebraMap _ K s) = algebraMap _ K (baseDerivation R F.D₀ s) :=
    hg.mul_left_cancel <| by
      rw [← hD₀, ← hr₀, hD, ← hr₀, ← map_mul]
      exact congrArg _ (F.baseDerivation_res₀ R s)
  have hd₁ (s : R ⊗[k] C.A₁) :
      D (algebraMap _ K s) = algebraMap _ K (baseDerivation R F.D₁ s) := by
    rw [← hr₁, hD, ← hr₁]
    exact congrArg _ ((F.baseDerivation_res₁ R s).trans (one_mul _))
  have key (z : K ⊗[k] H) : (D : K →ₗ[k] K).rTensor H z =
      algebraMap (R ⊗[k] C.A) (K ⊗[k] H) (1 ⊗ₜ (F.g : C.A)) * (D₀ : K →ₗ[k] K).rTensor H z := by
    rw [Algebra.TensorProduct.algebraMap_apply]
    induction z with
    | zero => simp
    | tmul c f => simp [hD₀]
    | add y z hy hz => rw [map_add, map_add, mul_add, hy, hz]
  obtain ⟨δ₀, c₀, e₀⟩ := exists_isConnectionOver_orderTorsor hT₀ hμ hd₀ hDT₀
  obtain ⟨δ₁, c₁, e₁⟩ := exists_isConnectionOver_orderTorsor hT₁ hμ hd₁ hDT₁
  obtain ⟨δ, -, e⟩ := exists_isConnectionOver_orderTorsor hT hμ hD hDT
  refine ⟨δ₀, δ₁, δ, c₀, c₁, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_, e₀, e₁⟩
  · exact (e _).trans ((key _).trans (congrArg _ (e₀ x).symm))
  · rw [map_one, one_mul]
    exact (e _).trans (e₁ x).symm

end SatakeTheory.CoarseFunctor

end
