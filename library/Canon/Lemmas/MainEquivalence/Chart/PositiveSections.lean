import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Chart
import Canon.Lemmas.MainEquivalence.Chart.AdaptedChart
import Canon.Lemmas.MainEquivalence.Chart.SimpleRootForm

/-!
# Infinitesimal automorphisms of positive weight

Adapted coordinates of a chart of the stack of bundles come with a basis of the infinitesimal
automorphisms of positive weight of the bundle at the origin. If it is the bundle of a point of the
torus, these are the sections of the lines of the positive roots.

## Main results

* `SatakeTheory.CoarseFunctor.ExponentialChart.IsAdapted.finrank_eq`: the basis.
* `SatakeTheory.CoarseFunctor.finrank_positive_sections`: the sections.
-/

noncomputable section

universe u

open TensorProduct Module RightComodule HopfAlgebra BunUnipotent
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra.AffineTorsor (translateLeft unit)
open Multiplicative (ofAdd)

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

section Adapted

variable {T₀ : TwoChartTorsor H C k}

/-- Infinitesimal automorphisms over the constants extend to both charts. -/
theorem Atiyah.map_mem_extensions {t : Atiyah T₀} (ht : t.base = 0) :
    (t.map : Module.End k T₀.P) ∈ extensions T₀.ι₀ ⊓ extensions T₀.ι₁ := by
  have h := t.isDerivation
  have h₀ := t.isDerivation₀
  have h₁ := t.isDerivation₁
  rw [ht, LinearMap.rTensor_zero] at h h₀ h₁
  have h' : t.map ∈ verticalDerivations T₀.P := ⟨h.leibniz, h.isEquivariant, h.apply_algebraMap⟩
  exact ⟨⟨h', t.map₀, ⟨h₀.leibniz, h₀.isEquivariant, h₀.apply_algebraMap⟩, t.map_ι₀⟩,
    h', t.map₁, ⟨h₁.leibniz, h₁.isEquivariant, h₁.apply_algebraMap⟩, t.map_ι₁⟩

variable [CharZero k] {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ}
  {V : ExponentialChart T₀ R d n} {e : Module.End k T₀.P} {f : Dual k (Module.End k T₀.P)} {s : ℕ}
  {t : Fin s → Atiyah T₀} {J : Fin s ↪ Fin (d + n)}

/-- **The number of automorphisms of positive weight** in adapted coordinates. -/
theorem ExponentialChart.IsAdapted.finrank_eq [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (hV : V.IsAdapted e f t J) :
    finrank k ↥(extensions T₀.ι₀ ⊓ extensions T₀.ι₁ ⊓ e.raising 1) = s := by
  have hi : LinearIndependent k fun j ↦ ((t j).map : Module.End k T₀.P) := by
    refine Fintype.linearIndependent_iff.2 fun c hc j ↦ ?_
    obtain ⟨κ, hκ⟩ := exists_isKodairaSpencer hμ V.toOrigin (V.coordinates.deriv (J j))
    let B : Dual k (Module.End k T₀.P) := f ∘ₗ (LinearMap.mulLeft k κ - LinearMap.mulRight k κ)
    have hB (i) : B (t i).map = if J i = J j then 1 else 0 := hV.apply_lie _ _ hκ i
    have h := congrArg B hc
    rw [map_zero, map_sum, Finset.sum_eq_single j (fun i _ hi ↦ by
      rw [map_smul, hB, if_neg (J.injective.ne hi), smul_zero]) (by simp), map_smul, hB,
      if_pos rfl] at h
    simpa using h
  have hS : Submodule.span k (Set.range fun j ↦ ((t j).map : Module.End k T₀.P)) =
      extensions T₀.ι₀ ⊓ extensions T₀.ι₁ ⊓ e.raising 1 :=
    le_antisymm (Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      exact ⟨Atiyah.map_mem_extensions (hV.base_eq_zero j), hV.map_mem_raising j⟩))
      fun x hx ↦ hV.mem_span x hx.1.1 hx.1.2 hx.2
  rw [← hS, finrank_span_eq_card hi, Fintype.card_fin]

end Adapted

section Lines

variable [CharZero k] [Algebra.FiniteType k H] {ι Λ Y : Type u} [Fintype ι] [AddCommGroup Λ]
  [AddCommGroup Y] (D : CellDatum k H ι Λ Y) {T₀ : TwoChartTorsor H C k}
  {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀}
  {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁} {t : Multiplicative Λ →* C.A}

/-- **The automorphisms of positive weight** of the bundle of a point of the torus are the sections
of the lines of the positive roots. -/
theorem finrank_positive_sections (hT : translateLeft (overlapPoint D t k)
      (T₀.ι₁.mapTrivialisation τ₁) = T₀.ι₀.mapTrivialisation τ₀) {b : D.P.Base} {ν : Λ →+ ℤ}
    (hν : ∀ j, ν (D.P.root j) = -(2 * b.height j)) {e : Module.End k T₀.P} (hgr : IsGrading T₀.P e)
    (he : e = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
      ((Int.castAddHom (k ⊗[k] C.A)).comp ν, 0)).1)
    [∀ j, FiniteDimensional k (LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀)
      (CommAlgCat.ofHom C.i₁) (t (ofAdd (D.P.root j)))))] :
    finrank k ↥(extensions T₀.ι₀ ⊓ extensions T₀.ι₁ ⊓ e.raising 1) =
      ∑ j with 0 < b.height j, finrank k (LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀)
        (CommAlgCat.ofHom C.i₁) (t (ofAdd (D.P.root j))))) := by
  let σ := T₀.ι₀.mapTrivialisation τ₀
  let K (j : ι) := LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁)
    (t (ofAdd (D.P.root j))))
  have hK {j} {x : C.A₀ × C.A₁} : x ∈ K j ↔ C.i₀ x.1 = t (ofAdd (D.P.root j)) * C.i₁ x.2 := by
    simp [K, lineDifference, ← sub_eq_add_neg, sub_eq_zero]
  let φ : (∀ j : {j // 0 < b.height j}, K j) →ₗ[k] ι → k ⊗[k] C.A := LinearMap.pi fun j ↦
    if h : 0 < b.height j then TensorProduct.mk k k C.A 1 ∘ₗ C.i₀.toLinearMap ∘ₗ
      LinearMap.fst k _ _ ∘ₗ (K j).subtype ∘ₗ LinearMap.proj (⟨j, h⟩ : {j // 0 < b.height j}) else 0
  have hφ₁ (x j) (h : 0 < b.height j) : φ x j = 1 ⊗ₜ C.i₀ (x ⟨j, h⟩).1.1 := by simp [φ, h]
  have hφ₀ (x j) (h : ¬ 0 < b.height j) : φ x j = 0 := by simp [φ, h]
  let Φ : (∀ j : {j // 0 < b.height j}, K j) →ₗ[k] Module.End k T₀.P :=
    (verticalDerivations T₀.P).subtype ∘ₗ (cellDerivation D σ).toLinearMap ∘ₗ
      LinearMap.inr k _ _ ∘ₗ φ
  have ht (j) : IsUnit (t (ofAdd (D.P.root j))) := (Group.isUnit _).map t
  have hφ : Function.Injective φ := fun x y hxy ↦ funext fun ⟨j, h⟩ ↦ by
    have h₁ := congrArg (TensorProduct.lid k C.A) (congrFun hxy j)
    rw [hφ₁ x j h, hφ₁ y j h, TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul,
      one_smul] at h₁
    refine Subtype.ext (Prod.ext (C.injective₀ h₁) (C.injective₁ ((ht j).mul_right_injective ?_)))
    exact (hK.1 (x ⟨j, h⟩).2).symm.trans (h₁.trans (hK.1 (y ⟨j, h⟩).2))
  have hΦ : Function.Injective Φ := Subtype.val_injective.comp
    ((cellDerivation D σ).injective.comp (LinearMap.inr_injective.comp hφ))
  let t' : Multiplicative Λ →* k ⊗[k] C.A :=
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A).toMonoidHom.comp t
  have hσ (a : ι → k ⊗[k] C.A) : (cellDerivation D σ (0, fun j ↦ t' (ofAdd (D.P.root j)) * a j)).1 =
      (cellDerivation D (T₀.ι₁.mapTrivialisation τ₁) (0, a)).1 := by
    have h := cellDerivation_translateLeft D (T₀.ι₁.mapTrivialisation τ₁) t' 0 a
    rw [hT] at h
    exact congrArg Subtype.val h
  have hS : LinearMap.range Φ = extensions T₀.ι₀ ⊓ extensions T₀.ι₁ ⊓ e.raising 1 := by
    refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨⟨(cellDerivation_mem_extensions_iff D T₀.ι₀ τ₀ (0, φ x)).2 ⟨0, fun j ↦
        if h : 0 < b.height j then 1 ⊗ₜ (x ⟨j, h⟩).1.1 else 0, Prod.ext (by ext; simp) ?_⟩, ?_⟩, ?_⟩
      · refine funext fun j ↦ ?_
        by_cases h : 0 < b.height j
        · simp [hφ₁ x j h, h, TwoChartCurve.res₀]
        · simp [hφ₀ x j h, h]
      · let a (j : ι) : k ⊗[k] C.A₁ := if h : 0 < b.height j then 1 ⊗ₜ (x ⟨j, h⟩).1.2 else 0
        have h₁ : φ x = fun j ↦ t' (ofAdd (D.P.root j)) * C.res₁ k (a j) := funext fun j ↦ by
          by_cases h : 0 < b.height j
          · simp [hφ₁ x j h, hK.1 (x ⟨j, h⟩).2, a, h, TwoChartCurve.res₁, t']
          · simp [hφ₀ x j h, a, h]
        show (cellDerivation D σ (0, φ x)).1 ∈ extensions T₀.ι₁
        rw [h₁, hσ fun j ↦ C.res₁ k (a j)]
        exact (cellDerivation_mem_extensions_iff D T₀.ι₁ τ₁ _).2 ⟨0, a, Prod.ext (by ext; simp) rfl⟩
      · classical
        show (cellDerivation D σ (0, φ x)).1 ∈ e.raising 1
        have h₁ : ((0, φ x) : (Λ →+ k ⊗[k] C.A) × (ι → k ⊗[k] C.A)) =
            ∑ j, (0, Pi.single j (φ x j)) := by
          refine Prod.ext (by simp [Prod.fst_sum]) ?_
          rw [Prod.snd_sum]
          exact (Finset.univ_sum_single _).symm
        rw [h₁, map_sum, Submodule.coe_sum]
        refine sum_mem fun j _ ↦ ?_
        by_cases h : 0 < b.height j
        · refine Module.End.raising_anti (show (1 : ℤ) ≤ 2 * b.height j by omega)
            (mem_raising_of_mem_weightDerivations
              ((cellDerivation_mem_weightDerivations_iff D σ he _ _ _).2 ⟨smul_zero _, fun i ↦ ?_⟩))
          obtain rfl | hi := eq_or_ne i j
          · rw [hν, add_neg_cancel, Int.cast_zero, zero_smul]
          · rw [Pi.single_eq_of_ne hi, smul_zero]
        · rw [hφ₀ x j h, Pi.single_zero, ← Prod.zero_eq_mk, map_zero]
          exact zero_mem _
    · obtain ⟨a, ha, rfl⟩ := exists_cellDerivation_eq_of_mem_raising he hν hgr hx.1.1.1 hx.2
      let a' (j : ι) : k ⊗[k] C.A := t' (ofAdd (-D.P.root j)) * a j
      have h' (j) : a j = t' (ofAdd (D.P.root j)) * a' j := by
        rw [← mul_assoc, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, one_mul]
      obtain ⟨c₀, a₀, h₀⟩ := (cellDerivation_mem_extensions_iff D T₀.ι₀ τ₀ _).1 hx.1.1
      obtain ⟨c₁, a₁, h₁⟩ := (cellDerivation_mem_extensions_iff D T₀.ι₁ τ₁ (0, a')).1 (by
        rw [← hσ a', ← funext h']
        exact hx.1.2)
      choose u₀ hu₀ using fun j ↦ (Algebra.TensorProduct.lid k C.A₀).symm.surjective (a₀ j)
      choose u₁ hu₁ using fun j ↦ (Algebra.TensorProduct.lid k C.A₁).symm.surjective (a₁ j)
      have h₀ (j) : a j = 1 ⊗ₜ C.i₀ (u₀ j) := (congrFun (Prod.ext_iff.1 h₀).2 j).symm.trans <| by
        simp [← hu₀, TwoChartCurve.res₀]
      have h₁ (j) : a' j = 1 ⊗ₜ C.i₁ (u₁ j) := (congrFun (Prod.ext_iff.1 h₁).2 j).symm.trans <| by
        simp [← hu₁, TwoChartCurve.res₁]
      refine ⟨fun j ↦ ⟨(u₀ j, u₁ j), hK.2 ?_⟩, ?_⟩
      · have h := h' j
        rw [h₀, h₁] at h
        simpa [t'] using congrArg (TensorProduct.lid k C.A) h
      · refine congrArg (fun a ↦ (cellDerivation D σ (0, a)).1) (funext fun j ↦ ?_)
        by_cases h : 0 < b.height j
        · exact (hφ₁ _ j h).trans (h₀ j).symm
        · exact (hφ₀ _ j h).trans (ha j h).symm
  rw [← hS, LinearMap.finrank_range_of_inj hΦ, Module.finrank_pi_fintype]
  exact (Finset.sum_subtype _ (by simp) fun j ↦ finrank k (K j)).symm

end Lines

end SatakeTheory.CoarseFunctor
