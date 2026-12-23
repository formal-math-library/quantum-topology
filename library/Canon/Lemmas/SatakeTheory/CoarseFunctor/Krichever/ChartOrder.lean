import Canon.Lemmas.AffineGroup.Cohomological.Localization
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OrderTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SmallRing

/-!
# Torsor orders on the charts of a curve

A torsor on an affine curve `U` is given as an order in the functions on the trivial torsor over a
ring `K` of series at a point outside `U`.  On a smaller chart the order generates an order over
more functions.  If the chart contains the point and the torsor has a connection, the functions
without pole at the point are an order on the whole chart.

## Main definitions

* `SatakeTheory.CoarseFunctor.regularPart`: the functions without pole of an order.

## Main results

* `SatakeTheory.CoarseFunctor.isTorsorOrder_adjoin`: orders on smaller charts.
* `SatakeTheory.CoarseFunctor.isTorsorOrder_regularPart`: orders across a point.
-/

noncomputable section

universe u

open HopfAlgebra Matrix RightComodule TensorProduct

namespace SatakeTheory.CoarseFunctor

section Orders

variable {k H : Type u} {K S S₁ : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K]
  [Algebra k K] [CommRing S] [Algebra k S] [Algebra S K] [IsScalarTower k S K] [CommRing S₁]
  [Algebra k S₁] [Algebra S₁ K] [IsScalarTower k S₁ K] [Algebra S S₁] [IsScalarTower S S₁ K] {n : ℕ}
  {c : Fin n → Fin n → H} {μ : H →ₗ[k] k}

/-- **Orders on smaller charts**: an order generates one over more functions. -/
theorem isTorsorOrder_adjoin (hμ : IsNormalizedIntegral μ) (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {T : Subalgebra S (K ⊗[k] H)} (hT : IsTorsorOrder T) :
    IsTorsorOrder (Algebra.adjoin S₁ (T : Set (K ⊗[k] H))) := by
  obtain ⟨-, m, v, φ, hv, hφ, hres⟩ := hT.isFrameLattice hμ hc
  set T₁ := Algebra.adjoin S₁ (T : Set (K ⊗[k] H))
  have hle : ∀ z ∈ T, z ∈ T₁ := fun z hz => Algebra.subset_adjoin hz
  refine isTorsorOrder_of_rows (fun z hz => ?_) (fun x hx => ?_) hc hgen (fun a i => hle _ (hv a i))
    (fun a j => hle _ (hφ a j)) hres
  · let j : T₁.restrictScalars k ⊗[k] H →ₐ[k] (K ⊗[k] H) ⊗[k] H :=
      Algebra.TensorProduct.map (T₁.restrictScalars k).val (AlgHom.id k H)
    change (cofree k H K).coact z ∈ j.range
    replace hz : z ∈ T₁ := hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨y, hy⟩ := hT.isStable z hz
      rw [← hy]
      clear hy
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => exact ⟨⟨_, hle _ a.2⟩ ⊗ₜ b, rfl⟩
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | algebraMap s =>
      rw [Algebra.TensorProduct.algebraMap_apply, cofree_coact_tmul_one]
      exact ⟨⟨_, T₁.algebraMap_mem s⟩ ⊗ₜ 1, rfl⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [(isAlgebraCoaction_cofree k H K).coact_mul]; exact mul_mem hx hy
  · have key : ∀ z ∈ T₁, legContract μ z ∈ (algebraMap S₁ K).range := fun z hz => by
      rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span,
        show Submonoid.closure (T : Set (K ⊗[k] H)) = T.toSubsemiring.toSubmonoid from
          Submonoid.closure_eq _] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨s, hs⟩ := hT.mem_range _ (legContract_mem hμ hT.isStable hz)
        exact ⟨algebraMap S S₁ s, by rw [← IsScalarTower.algebraMap_apply, hs]⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul s z _ hz =>
        rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, legContract_tmul_one_mul]
        exact mul_mem ⟨s, rfl⟩ hz
    have := key _ hx
    rwa [legContract_tmul, hμ.map_one, one_smul] at this

/-- The covectors whose coordinates lie in a subalgebra. -/
def rowLatticeOf (c : Fin n → Fin n → H) (T : Subalgebra S (K ⊗[k] H)) :
    Submodule S (Fin n → K) where
  carrier := {φ | ∀ j, rowCoord k c φ j ∈ T}
  add_mem' {φ ψ} hφ hψ j := by
    have : rowCoord k c (φ + ψ) j = rowCoord k c φ j + rowCoord k c ψ j := by
      simp only [rowCoord, vecMul, dotProduct, Pi.add_apply, add_tmul, add_mul,
        Finset.sum_add_distrib]
    rw [this]
    exact add_mem (hφ j) (hψ j)
  zero_mem' j := by simp [rowCoord, vecMul, dotProduct]
  smul_mem' s φ hφ j := by
    have : rowCoord k c (s • φ) j = s • rowCoord k c φ j := by
      simp only [rowCoord, vecMul, dotProduct, Finset.smul_sum, Pi.smul_apply]
      exact Finset.sum_congr rfl fun i _ => smul_mul_assoc s (φ i ⊗ₜ[k] (1 : H)) _
    rw [this]
    exact T.smul_mem (hφ j) s

/-- The functions without pole of an order on a chart without one point: `K₀` are the series
without pole at the point. -/
def regularPart (K₀ : Subalgebra k K) (hK₀ : ∀ s : S, algebraMap S K s ∈ K₀)
    (T : Subalgebra S₁ (K ⊗[k] H)) : Subalgebra S (K ⊗[k] H) where
  carrier := {z | z ∈ T ∧ z ∈ (Algebra.TensorProduct.map K₀.val (AlgHom.id k H)).range}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, mul_mem ha.2 hb.2⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  algebraMap_mem' s := by
    refine ⟨?_, ⟨⟨algebraMap S K s, hK₀ s⟩ ⊗ₜ 1, rfl⟩⟩
    rw [Algebra.TensorProduct.algebraMap_apply, IsScalarTower.algebraMap_apply S S₁ K,
      ← Algebra.TensorProduct.algebraMap_apply]
    exact T.algebraMap_mem _

/-- A derivation that keeps an order and the series without pole keeps the functions without
pole. -/
theorem rTensor_mem_regularPart {K₀ : Subalgebra k K} {hK₀ : ∀ s : S, algebraMap S K s ∈ K₀}
    {T : Subalgebra S₁ (K ⊗[k] H)} {D : K →ₗ[k] K} (hDK : ∀ x ∈ K₀, D x ∈ K₀)
    (hDT : ∀ z ∈ T, D.rTensor H z ∈ T) {z : K ⊗[k] H} (hz : z ∈ regularPart K₀ hK₀ T) :
    D.rTensor H z ∈ regularPart K₀ hK₀ T := by
  refine ⟨hDT _ hz.1, ?_⟩
  obtain ⟨y, rfl⟩ := hz.2
  clear hz
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x h => exact ⟨⟨_, hDK _ x.2⟩ ⊗ₜ h, rfl⟩
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

/-- **Orders across a point**: with a connection the functions without pole of an order on a chart
without one point are an order on the chart.  `g` is a coordinate at the point. -/
theorem isTorsorOrder_regularPart [Algebra ℚ S] (hμ : IsNormalizedIntegral μ)
    (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {K₀ : Subalgebra k K} {hK₀ : ∀ s : S, algebraMap S K s ∈ K₀} {T : Subalgebra S₁ (K ⊗[k] H)}
    (hT : IsTorsorOrder T)
    (hS : ∀ s : S₁, algebraMap S₁ K s ∈ K₀ → algebraMap S₁ K s ∈ (algebraMap S K).range)
    {D : Derivation k K K} {d : Derivation ℤ S S}
    (hD : ∀ s, D (algebraMap S K s) = algebraMap S K (d s)) (hDK : ∀ x ∈ K₀, D x ∈ K₀)
    (hDT : ∀ z ∈ T, (D : K →ₗ[k] K).rTensor H z ∈ T) {g : S} (hg : IsUnit (d g))
    (hgK : ∀ x : K, ∃ N : ℕ, g ^ N • x ∈ K₀) : IsTorsorOrder (regularPart K₀ hK₀ T) := by
  classical
  obtain ⟨-, m, v, φ, hv, hφ, hres⟩ := hT.isFrameLattice hμ hc
  have hpow (x : Fin n → K) : ∃ N : ℕ, ∀ i, g ^ N • x i ∈ K₀ := by
    choose N hN using fun i => hgK (x i)
    refine ⟨∑ i, N i, fun i => ?_⟩
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := N)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [hl, pow_add, mul_comm, mul_smul, Algebra.smul_def]
    exact mul_mem (hK₀ _) (hN i)
  have h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ products (rowLatticeOf c T) (latticeOf k c T) := by
    rw [← transpose_one, ← hres, transpose_sum]
    refine sum_mem fun a _ => ?_
    rw [transpose_vecMulVec]
    exact Submodule.subset_span ⟨_, hφ a, _, hv a, rfl⟩
  have h2 := one_mem_products_of_chart (D := D.restrictScalars ℤ) hD h1
    (V := latticeOf k c (regularPart K₀ hK₀ T)) (W := rowLatticeOf c (regularPart K₀ hK₀ T))
    (fun v hv i => ?_) (fun φ hφ j => ?_) hg (fun v hv => ?_) fun φ hφ => ?_
  · obtain ⟨m, φ, v, hφ, hv, hres⟩ := exists_sum_vecMulVec_eq h2
    refine isTorsorOrder_of_rows ?_ (fun x hx => ?_) hc hgen hv hφ ?_
    · exact hT.isStable.inf
        (IsEquivariant.isStable_range (isEquivariant_map (H := H) K₀.val))
    · obtain ⟨s, hs⟩ := hT.mem_range x hx.1
      refine hs ▸ hS s (hs ▸ ?_)
      obtain ⟨y, hy⟩ := hx.2
      have : x = legContract μ (x ⊗ₜ[k] (1 : H)) := by rw [legContract_tmul, hμ.map_one, one_smul]
      rw [this, ← hy]
      clear hy
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul x h => exact K₀.smul_mem x.2 _
      | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    · rw [← transpose_one, ← hres, transpose_sum]
      exact Finset.sum_congr rfl fun a _ => (transpose_vecMulVec ..).symm
  · have : (D : K →ₗ[k] K).rTensor H (colCoord k c v i) = colCoord k c (D ∘ v) i := by
      simp [colCoord, mulVec, dotProduct, groupMatrixInv]
    exact this ▸ rTensor_mem_regularPart hDK hDT (hv i)
  · have : (D : K →ₗ[k] K).rTensor H (rowCoord k c φ j) = rowCoord k c (D ∘ φ) j := by
      simp [rowCoord, vecMul, dotProduct, groupMatrix]
    exact this ▸ rTensor_mem_regularPart hDK hDT (hφ j)
  · obtain ⟨N, hN⟩ := hpow v
    refine ⟨N, fun i => ⟨?_, ?_⟩⟩
    · rw [← algebraMap_smul S₁]
      exact (latticeOf k c T).smul_mem _ hv i
    · rw [show colCoord k c (g ^ N • v) i = ∑ j, (g ^ N • v j) ⊗ₜ antipode k (c i j) by
        simp [colCoord, mulVec, dotProduct, groupMatrixInv]]
      exact sum_mem fun j _ => ⟨⟨_, hN j⟩ ⊗ₜ _, rfl⟩
  · obtain ⟨N, hN⟩ := hpow φ
    refine ⟨N, fun j => ⟨?_, ?_⟩⟩
    · rw [← algebraMap_smul S₁]
      exact (rowLatticeOf c T).smul_mem _ hφ j
    · rw [show rowCoord k c (g ^ N • φ) j = ∑ i, (g ^ N • φ i) ⊗ₜ c i j by
        simp [rowCoord, vecMul, dotProduct, groupMatrix]]
      exact sum_mem fun i _ => ⟨⟨_, hN i⟩ ⊗ₜ _, rfl⟩

end Orders

/-- **Connections on smaller charts**: a derivation that keeps the functions of the chart and
carries an order into the one it generates keeps the latter. -/
theorem rTensor_mem_adjoin {k H K S S₁ : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing K] [Algebra k K] [CommRing S] [Algebra k S] [Algebra S K] [IsScalarTower k S K]
    [CommRing S₁] [Algebra k S₁] [Algebra S₁ K] [IsScalarTower k S₁ K] {T : Subalgebra S (K ⊗[k] H)}
    {D : Derivation k K K} (hDS : ∀ s : S₁, D (algebraMap S₁ K s) ∈ (algebraMap S₁ K).range)
    (hDT : ∀ z ∈ T, (D : K →ₗ[k] K).rTensor H z ∈ Algebra.adjoin S₁ (T : Set (K ⊗[k] H)))
    {z : K ⊗[k] H} (hz : z ∈ Algebra.adjoin S₁ (T : Set (K ⊗[k] H))) :
    (D : K →ₗ[k] K).rTensor H z ∈ Algebra.adjoin S₁ (T : Set (K ⊗[k] H)) := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact hDT z hz
  | algebraMap s =>
    obtain ⟨s', hs'⟩ := hDS s
    rw [Algebra.TensorProduct.algebraMap_apply, LinearMap.rTensor_tmul]
    change D (algebraMap S₁ K s) ⊗ₜ 1 ∈ _
    rw [← hs', ← Algebra.TensorProduct.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ s'
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    have := (extendDerivation H D).leibniz x y
    rw [smul_eq_mul, smul_eq_mul] at this
    exact this.symm ▸ add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end SatakeTheory.CoarseFunctor

end
