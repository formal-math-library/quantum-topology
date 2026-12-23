import Canon.Lemmas.SatakeTheory.VacuumChart.SmoothLocus
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightLift

/-!
# Rows that span the first cohomology near a point

The first cohomology of the bundle of a representation is finite over the parameters, so rows that
span it at a point span it at all points near it. For torsors induced from torsors of a split torus
the same holds for the rows of given weights.

## Main results

* `SatakeTheory.CoarseFunctor.exists_forall_smul_sub_mem_range_cech`: the whole first cohomology.
* `SatakeTheory.CoarseFunctor.exists_forall_sub_sum_mem`: given weights.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H}

attribute [local instance] AffineTorsor.rowsModule in
/-- **Rows that span the first cohomology at a point span it near the point.** -/
theorem exists_forall_smul_sub_mem_range_cech (hc : FDComod.IsComatrix (k := k) c)
    {f : B →ₐ[k] B'} (hf : Function.Surjective f) {T : TwoChartTorsor H C B}
    {T' : TwoChartTorsor H C B'} (p : TwoChartTorsor.Hom f T T') {J : Type*} [Fintype J]
    (x : J → T.P.rows c) (hspan : ∀ w : T'.P.rows c, ∃ b : J → B,
      w - ∑ i, (f (b i) ⊗ₜ[k] (1 : C.A)) • p.homOverlap.mapRows (x i) ∈
        LinearMap.range (T'.cech c 0)) :
    ∃ g : B, f g = 1 ∧ ∀ w : T.P.rows c, ∃ b : J → B,
      (g ⊗ₜ[k] (1 : C.A)) • w - ∑ i, (b i ⊗ₜ[k] (1 : C.A)) • x i ∈
        LinearMap.range (T.cech c 0) := by
  let : Algebra B B' := f.toRingHom.toAlgebra
  have : IsScalarTower k B B' := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  let N := LinearMap.range (T.cechBase c 0) ⊔ Submodule.span B (Set.range x)
  have : Module.Finite B (T.P.rows c ⧸ N) := by
    obtain ⟨a, ψ, hψ⟩ := T.exists_surjective_coprod hc 0
    refine Module.Finite.of_surjective (N.mkQ ∘ₗ ψ) fun q ↦ ?_
    obtain ⟨y, rfl⟩ := N.mkQ_surjective q
    obtain ⟨⟨y, w⟩, rfl⟩ := hψ y
    refine ⟨w, (Submodule.Quotient.eq _).2 ?_⟩
    rw [LinearMap.coprod_apply, sub_add_cancel_right, N.neg_mem_iff]
    exact Submodule.mem_sup_left ⟨y, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : B' ⊗[B] T.P.rows c ≃ₗ[B'] T'.P.rows c,
      ∀ s v, e (s ⊗ₜ v) = (s ⊗ₜ[k] (1 : C.A)) • p.homOverlap.mapRows v :=
    AffineTorsor.Hom.exists_rowsEquiv (f := p.homOverlap) hc
  obtain ⟨g, hg, hgN⟩ := exists_smul_mem_of_forall_sub_mem (RingHom.ker (algebraMap B B')) N
    fun v ↦ by
      obtain ⟨b, y', hy'⟩ := hspan (p.homOverlap.mapRows v)
      obtain ⟨y₀, hy₀⟩ := surjective_mapRows (TwoChartTorsor.surjective_map_id hf _) hc p.hom₀ y'.1
      obtain ⟨y₁, hy₁⟩ := surjective_mapRows (TwoChartTorsor.surjective_map_id hf _) hc p.hom₁ y'.2
      have hy : p.mapPair (y₀, y₁) = y' := Prod.ext hy₀ hy₁
      refine ⟨T.cechBase c 0 (y₀, y₁) + ∑ i, b i • x i, add_mem (Submodule.mem_sup_left ⟨_, rfl⟩)
        (Submodule.mem_sup_right (sum_mem fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))),
        TensorProduct.mem_ker_smul_top_of_one_tmul_eq_zero hf (e.injective ?_)⟩
      have h (i) : p.homOverlap.mapRows (b i • x i) =
          (f (b i) ⊗ₜ[k] (1 : C.A)) • p.homOverlap.mapRows (x i) :=
        (p.homOverlap.mapRows_smul _ _).trans (by simp)
      rw [he, map_zero, map_sub, map_add, map_sum, T.cechBase_apply, ← p.cech_mapPair, hy, hy']
      simp [h]
  refine ⟨g, ?_, fun w ↦ ?_⟩
  · rw [← sub_eq_zero, ← map_one f, ← map_sub]
    exact hg
  · obtain ⟨_, ⟨y, rfl⟩, v, hv, h⟩ := Submodule.mem_sup.1 (hgN w)
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hv
    refine ⟨b, y, ?_⟩
    rw [← T.cechBase_apply]
    exact eq_sub_of_add_eq h

section Weights

variable {π : H →ₐc[k] AddMonoidAlgebra k Λ}

/-- Rows of the weight of a row are enough to give its class. -/
theorem exists_sub_sum_mem_of_mem_weightRows (hc : FDComod.IsComatrix (k := k) c)
    {T : TwoChartTorsor H C k} {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
    (r : FamilyAlong π T U) {J : Type*} [Fintype J] {χ : J → Λ} {v : J → T.P.rows c}
    (hv : ∀ i, v i ∈ weightRows r.hom c (χ i)) {ψ : Λ} {w : T.P.rows c}
    (hw : w ∈ weightRows r.hom c ψ) {a : J → k}
    (h : w - ∑ i, a i • v i ∈ LinearMap.range (T.cech c 0)) :
    ∃ a' : J → k, (∀ i, χ i ≠ ψ → a' i = 0) ∧
      w - ∑ i, a' i • v i ∈ LinearMap.range (T.cech c 0) := by
  classical
  have h' := sum_filter_mem_range_cech r hc (J := Option J) (χ := fun j ↦ j.elim ψ χ)
    (v := fun j ↦ j.elim (-w) v) (a := fun j ↦ j.elim 1 a)
    (fun j ↦ by cases j; exacts [neg_mem hw, hv _]) (by
      rw [Fintype.sum_option, ← Submodule.neg_mem_iff, neg_add, ← sub_eq_add_neg]
      simpa using h) ψ
  rw [Finset.sum_filter, Fintype.sum_option, ← Submodule.neg_mem_iff, neg_add,
    ← sub_eq_add_neg] at h'
  change -(if ψ = ψ then (1 : k) • -w else 0) - ∑ i, (if χ i = ψ then a i • v i else 0) ∈ _ at h'
  refine ⟨fun i ↦ if χ i = ψ then a i else 0, fun i hi ↦ if_neg hi, ?_⟩
  simpa [ite_smul] using h'

/-- **Rows that span the first cohomology of some weights at a point** span it at all points near
the point. -/
theorem exists_forall_sub_sum_mem (hc : FDComod.IsComatrix (k := k) c) {z : B →ₐ[k] k}
    {T : TwoChartTorsor H C B} {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B}
    (r : FamilyAlong π T U) {T₀ : TwoChartTorsor H C k}
    {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r₀ : FamilyAlong π T₀ U₀)
    {p : TwoChartTorsor.Hom z T T₀} {u : TwoChartTorsor.Hom z U U₀} (hpu : r.Commutes r₀ p u)
    {m : ℕ} {χ : Fin m → Λ} {v : Fin m → T.P.rows c} (hv : ∀ i, v i ∈ weightRows r.hom c (χ i))
    {q : Λ → Prop} (hspan : ∀ ψ, q ψ → ∀ w ∈ weightRows r₀.hom c ψ, ∃ a : Fin m → k,
      w - ∑ i, a i • p.homOverlap.mapRows (v i) ∈ LinearMap.range (T₀.cech c 0)) :
    ∃ g : B, z g = 1 ∧ ∀ (φ : B →ₐ[k] k), φ g ≠ 0 → ∀ {T₁ : TwoChartTorsor H C k}
      {U₁ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r₁ : FamilyAlong π T₁ U₁)
      (p₁ : TwoChartTorsor.Hom φ T T₁) (u₁ : TwoChartTorsor.Hom φ U U₁), r.Commutes r₁ p₁ u₁ →
        ∀ ψ, q ψ → ∀ w ∈ weightRows r₁.hom c ψ, ∃ a : Fin m → k,
          w - ∑ i, a i • p₁.homOverlap.mapRows (v i) ∈ LinearMap.range (T₁.cech c 0) := by
  have hsurj (φ : B →ₐ[k] k) : Function.Surjective φ := fun x ↦ ⟨algebraMap k B x, φ.commutes x⟩
  have hsmul (a : k) {T₁ : TwoChartTorsor H C k} (w : T₁.P.rows c) :
      (a ⊗ₜ[k] (1 : C.A)) • w = a • w := by
    rw [show a ⊗ₜ[k] (1 : C.A) = algebraMap k (k ⊗[k] C.A) a by simp, algebraMap_smul]
  obtain ⟨s, χ', v', hχ', hv', hspan'⟩ := exists_weightBasis r₀ hc fun ψ ↦ ¬ q ψ
  choose x hx hpx using fun i ↦ exists_mem_weightRows
    (TwoChartTorsor.surjective_map_id (hsurj z) _) hc (f := p.homOverlap) (u := u.homOverlap)
      hpu.comp (hv' i)
  obtain ⟨g, hg, hgs⟩ := exists_forall_smul_sub_mem_range_cech hc (hsurj z) p (Sum.elim v x)
    fun w ↦ by
      suffices h : ∃ a : Fin m ⊕ Fin s → k, w - ∑ i, a i • p.homOverlap.mapRows (Sum.elim v x i) ∈
          LinearMap.range (T₀.cech c 0) by
        obtain ⟨a, ha⟩ := h
        exact ⟨fun i ↦ algebraMap k B (a i), by
          simpa only [z.commutes, Algebra.algebraMap_self_apply, hsmul] using ha⟩
      have hw : w ∈ ⨆ χ, weightRows r₀.hom c χ := by rw [iSup_weightRows r₀.hom hc]; trivial
      induction hw using Submodule.iSup_induction' with
      | zero => exact ⟨0, by simp⟩
      | add w w' _ _ h h' =>
        obtain ⟨a, ha⟩ := h
        obtain ⟨a', ha'⟩ := h'
        refine ⟨a + a', ?_⟩
        simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm] using
          add_mem ha ha'
      | mem ψ w hw =>
        by_cases hψ : q ψ
        · obtain ⟨a, ha⟩ := hspan ψ hψ w hw
          exact ⟨Sum.elim a 0, by simpa using ha⟩
        · obtain ⟨a, ⟨-, ha⟩, -⟩ := hspan' ψ hψ w hw
          exact ⟨Sum.elim 0 a, by simpa [hpx] using ha⟩
  refine ⟨g, hg, fun φ hφ T₁ U₁ r₁ p₁ u₁ hpu₁ ψ hψ w hw ↦ ?_⟩
  obtain ⟨w, rfl⟩ := surjective_mapRows (TwoChartTorsor.surjective_map_id (hsurj φ) _) hc
    p₁.homOverlap w
  obtain ⟨b, t, ht⟩ := hgs w
  have hmap (b : B) (w : T.P.rows c) : p₁.homOverlap.mapRows ((b ⊗ₜ[k] (1 : C.A)) • w) =
      φ b • p₁.homOverlap.mapRows w :=
    (p₁.homOverlap.mapRows_smul _ _).trans (by simp [hsmul])
  have h : φ g • p₁.homOverlap.mapRows w - ∑ i, φ (b i) • p₁.homOverlap.mapRows (Sum.elim v x i) ∈
      LinearMap.range (T₁.cech c 0) := ⟨p₁.mapPair t, by
    rw [p₁.cech_mapPair, ht, map_sub, map_sum]
    simp only [hmap]⟩
  have h' := Submodule.smul_mem _ (φ g)⁻¹ h
  rw [smul_sub, inv_smul_smul₀ hφ, Finset.smul_sum] at h'
  simp only [smul_smul] at h'
  obtain ⟨a, ha, h⟩ := exists_sub_sum_mem_of_mem_weightRows hc r₁ (χ := Sum.elim χ χ') (fun j ↦ by
    rcases j with j | j
    exacts [map_mem_weightRows (u := u₁.homOverlap) hpu₁.comp (hv j),
      map_mem_weightRows (u := u₁.homOverlap) hpu₁.comp (hx j)]) hw h'
  have h₀ (j : Fin s) : a (.inr j) = 0 := ha _ fun h ↦ hχ' j ((show χ' j = ψ from h) ▸ hψ)
  exact ⟨fun i ↦ a (.inl i), by simpa [h₀] using h⟩

end Weights

end SatakeTheory.CoarseFunctor
