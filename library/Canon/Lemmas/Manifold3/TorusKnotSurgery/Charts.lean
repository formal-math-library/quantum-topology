/-
Fibred tubes, their shrinking and transport, and the charts of the projection that they give.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Topology.ThreeManifold.SeifertFibered

/-!
# Tubes and charts of a Seifert projection

A tube of type `(k, n)` of a partition into fibres gives, for every identification of the space
of fibres with a space `B`, a chart of type `(k, n)` of the projection onto `B` at the image of
its core. Tubes can be shrunk towards the core, centred at any regular point, and given with a
negative second invariant.

## Main results

* `Manifold3.SeifertFibration.IsTube.exists_isProjChart`: the chart of a tube.
* `Manifold3.SeifertFibration.IsTube.exists_shrink`: a smaller tube avoiding a union of fibres.
* `Manifold3.SeifertFibration.exists_isTube_one_of_mem_regularPart`: a tube centred at a regular
  point.
* `Manifold3.exists_nat_tubeAct`: orbits with a negative second invariant.
-/

open Set Topology

noncomputable section

namespace Manifold3

/-- `IsProjChart Ψ b n` says that the map `Ψ` has at `b` a chart of multiplicity `n`: an open
neighbourhood of `b` over which it is the model `(z, u) ↦ z ^ n u ^ (-k)`, `k` prime to `n`. -/
def IsProjChart {M B : Type*} [TopologicalSpace M] [TopologicalSpace B] (Ψ : M → B) (b : B)
    (n : ℕ) : Prop :=
  ∃ U : Set B, IsOpen U ∧ ∃ hb : b ∈ U, ∃ k : ℤ, IsCoprime k (n : ℤ) ∧
    ∃ (φ : Ψ ⁻¹' U ≃ₜ ℂ × Circle) (ψ : U ≃ₜ ℂ), ψ ⟨b, hb⟩ = 0 ∧
      ∀ x : Ψ ⁻¹' U, ψ ⟨Ψ x, x.2⟩ = _root_.SeifertFibration.localModel k n (φ x)

/-- Charts are carried along a homeomorphism of the total spaces. -/
theorem IsProjChart.comp_homeomorph {M M' B : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [TopologicalSpace B] {Ψ : M → B} {b : B} {n : ℕ} (h : IsProjChart Ψ b n) (e : M' ≃ₜ M) :
    IsProjChart (Ψ ∘ e) b n := by
  obtain ⟨U, hU, hb, k, hk, φ, ψ, h0, hψ⟩ := h
  exact ⟨U, hU, hb, k, hk, (e.subtype fun x => Iff.rfl).trans φ, ψ, h0,
    fun x => hψ ⟨e x, x.2⟩⟩

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- **The chart of a tube.** -/
theorem SeifertFibration.IsTube.exists_isProjChart {k : ℤ} {n : ℕ} {φ : ℂ × Circle → M}
    (h : S.IsTube k n φ) {B : Type*} [TopologicalSpace B] (β : Quotient S.fibres ≃ₜ B) :
    IsProjChart (β ∘ S.fibreMk) (β (S.fibreMk (φ (0, 1)))) n := by
  obtain ⟨c, hc, hcφ, hcr⟩ := h.exists_chart
  have hc' : IsOpenEmbedding (β ∘ c) := β.isOpenEmbedding.comp hc
  have hpre : β ∘ S.fibreMk ⁻¹' range (β ∘ c) = range φ := by
    rw [← hcr]
    ext x
    exact ⟨fun ⟨v, hv⟩ => ⟨v, β.injective hv⟩, fun ⟨v, hv⟩ => ⟨v, congrArg β hv⟩⟩
  have h0 : (β ∘ c) 0 = β (S.fibreMk (φ (0, 1))) := by
    rw [Function.comp_apply, ← hcφ]
    exact congrArg (fun z => β (c z))
      ((tubeProj_eq_zero_iff (p := k) h.ne_zero).mpr (rfl : ((0, 1) : ℂ × Circle).1 = 0)).symm
  refine ⟨range (β ∘ c), hc'.isOpen_range, ⟨0, h0⟩, k, h.isCoprime,
    (Homeomorph.setCongr hpre).trans h.isOpenEmbedding.isEmbedding.toHomeomorph.symm,
    hc'.isEmbedding.toHomeomorph.symm, ?_, fun x => ?_⟩
  · rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext h0.symm
  · obtain ⟨a, ha⟩ : (x : M) ∈ range φ := hpre ▸ x.2
    have hx : (Homeomorph.setCongr hpre).trans h.isOpenEmbedding.isEmbedding.toHomeomorph.symm x =
        a := by
      rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
      exact Subtype.ext ha.symm
    rw [hx, Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    change β (S.fibreMk x) = β (c (tubeProj k n a))
    rw [hcφ, ha]

/-- A tube precomposed with an equivariant open embedding is a tube. -/
theorem SeifertFibration.IsTube.comp {k : ℤ} {n : ℕ} {φ : ℂ × Circle → M} (h : S.IsTube k n φ)
    {ψ : ℂ × Circle → ℂ × Circle} (hψ : IsOpenEmbedding ψ)
    (heq : ∀ θ a, ψ (tubeAct k n θ a) = tubeAct k n θ (ψ a)) :
    S.IsTube k n (φ ∘ ψ) := by
  refine ⟨h.isOpenEmbedding.comp hψ, h.isCoprime, h.ne_zero, fun a x => ?_⟩
  simp only [Function.comp_apply, h.rel_iff, heq]

/-- A tube whose core misses a closed union of fibres can be shrunk to miss it altogether. -/
theorem SeifertFibration.IsTube.exists_shrink {k : ℤ} {n : ℕ} {φ : ℂ × Circle → M}
    (h : S.IsTube k n φ) {K : Set M} (hK : IsClosed K)
    (hsat : ∀ a ∈ K, ∀ b, S.fibres.r a b → b ∈ K) (h0 : φ (0, 1) ∉ K) :
    ∃ ψ : ℂ × Circle → M, S.IsTube k n ψ ∧ ψ (0, 1) = φ (0, 1) ∧ ∀ a, ψ a ∉ K := by
  have hnhds : {z : ℂ | φ (z, 1) ∉ K} ∈ 𝓝 (0 : ℂ) :=
    (hK.isOpen_compl.preimage
      (h.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))).mem_nhds h0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hD : IsOpenEmbedding (discMap 0 ε) := isOpenEmbedding_discMap 0 hε
  refine ⟨φ ∘ Prod.map (discMap 0 ε) id, h.comp (hD.prodMap IsOpenEmbedding.id) ?_, ?_, ?_⟩
  · intro θ a
    exact Prod.ext (discMap_mul (mul_zero _) a.1) rfl
  · simp [discMap_zero]
  · rintro ⟨z, w⟩ hmem
    obtain ⟨θ, hθ⟩ := exists_zpow_eq (Int.natCast_ne_zero.mpr h.ne_zero) w⁻¹
    rw [zpow_natCast] at hθ
    have hrot : tubeAct k n θ (discMap 0 ε z, w) =
        (discMap 0 ε (((θ ^ k : Circle) : ℂ) * z), 1) := by
      refine Prod.ext (discMap_mul (mul_zero _) z).symm ?_
      change θ ^ n * w = 1
      rw [hθ, inv_mul_cancel]
    have := hsat _ hmem (φ (tubeAct k n θ (discMap 0 ε z, w))) ((h.rel_iff _ _).2 ⟨θ, rfl⟩)
    rw [hrot] at this
    exact hball (discMap_mem_ball 0 hε _) this

/-- Every regular point is the centre of a tube of type `(0, 1)`. -/
theorem SeifertFibration.exists_isTube_one_of_mem_regularPart {x : M}
    (hx : S.fibreMk x ∈ S.regularPart) :
    ∃ φ : ℂ × Circle → M, S.IsTube 0 1 φ ∧ S.fibreMk (φ (0, 1)) = S.fibreMk x := by
  obtain ⟨φ, hφ, _, ⟨⟨z₀, w₀⟩, rfl⟩, hx'⟩ := hx
  refine ⟨φ ∘ Prod.map (· + z₀) id,
    hφ.comp ((Homeomorph.addRight z₀).isOpenEmbedding.prodMap IsOpenEmbedding.id) fun θ a =>
      Prod.ext (by simp [tubeAct]) rfl, ?_⟩
  rw [← hx']
  refine S.fibreMk_eq_iff.2 ((hφ.rel_iff _ _).2 ⟨w₀, ?_⟩)
  congr 1
  refine Prod.ext ?_ ?_ <;> simp [tubeAct]

/-- The orbits of `θ • (z, w) = (θ ^ a z, θ ^ b w)` are those of a type with a natural second
invariant, `|b|`. -/
theorem exists_nat_tubeAct {a b : ℤ} (hab : IsCoprime a b) :
    ∃ k : ℤ, IsCoprime k (b.natAbs : ℤ) ∧ ∀ x y : ℂ × Circle,
      (∃ θ : Circle, y.1 = ((θ ^ a : Circle) : ℂ) * x.1 ∧ y.2 = θ ^ b * x.2) ↔
        ∃ θ, y = tubeAct k b.natAbs θ x := by
  rcases Int.natAbs_eq b with hb | hb
  · refine ⟨a, hb ▸ hab, fun x y => exists_congr fun θ => ?_⟩
    rw [tubeAct, Prod.ext_iff, ← zpow_natCast θ b.natAbs, ← hb]
  · refine ⟨-a, ?_, fun x y => ⟨fun ⟨θ, h⟩ => ⟨θ⁻¹, ?_⟩, fun ⟨θ, h⟩ => ⟨θ⁻¹, ?_⟩⟩⟩
    · rw [hb] at hab
      exact IsCoprime.neg_left ((IsCoprime.neg_right_iff _ _).1 hab)
    · rw [tubeAct, Prod.ext_iff, ← zpow_natCast θ⁻¹ b.natAbs, inv_zpow', inv_zpow', neg_neg,
        ← hb]
      exact h
    · rw [h]
      simp only [tubeAct, ← zpow_natCast θ b.natAbs, inv_zpow']
      constructor
      · trivial
      · conv_rhs => rw [hb, neg_neg]

end Manifold3
