/-
The kernel of an operator with one parameter that is onto with it.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingFromIndex

/-!
# The kernel with one parameter

An operator of finite index with one more unknown, multiplied by a fixed vector, has one more as
index.  So where it is onto with the parameter, the index is at least minus one, the kernel with
the parameter is zero exactly at index minus one and one line exactly at index zero.

## Main results

* `FarTopology.InstantonClosed.Cylinder.finrank_ker_coprod_eq`: the dimension of the kernel.
* `FarTopology.InstantonClosed.Cylinder.neg_one_le_index_of_onto`: the least index.
* `FarTopology.InstantonClosed.Cylinder.injective_iff_index_eq_neg_one`: no kernel.
* `FarTopology.InstantonClosed.Cylinder.exists_line_iff_index_eq_zero`: one line of kernel.
-/

open Function Module Submodule

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- **One parameter raises the index by one**: where the map with the parameter is onto, its
kernel has the dimension of the index plus one. -/
theorem finrank_ker_coprod_eq {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W]
    [Module ℝ W] (D : U →ₗ[ℝ] W) [FiniteDimensional ℝ D.ker]
    [FiniteDimensional ℝ (W ⧸ D.range)] (c : W)
    (h : Surjective (D.coprod (LinearMap.toSpanSingleton ℝ W c))) :
    FiniteDimensional ℝ (D.coprod (LinearMap.toSpanSingleton ℝ W c)).ker ∧
      (finrank ℝ (D.coprod (LinearMap.toSpanSingleton ℝ W c)).ker : ℤ) = D.index + 1 := by
  set L := D.coprod (LinearMap.toSpanSingleton ℝ W c) with hL
  let i := LinearMap.inl ℝ U ℝ
  have hfin : FiniteDimensional ℝ L.ker := by
    refine Module.Finite.iff_fg.2
      (Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.snd ℝ U ℝ) ?_ ?_)
    · exact IsNoetherian.noetherian _
    · have hD : D.ker.FG := Module.Finite.iff_fg.1 inferInstance
      have heq : L.ker ⊓ (LinearMap.snd ℝ U ℝ).ker = D.ker.map i := by
        ext ⟨u, τ⟩
        simp [L, i, and_comm, eq_comm]
        aesop
      exact heq ▸ hD.map i
  let q : ((U × ℝ) ⧸ i.range) ≃ₗ[ℝ] ℝ :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_inl ℝ U ℝ)).trans
      ((LinearMap.snd ℝ U ℝ).quotKerEquivOfSurjective fun τ => ⟨(0, τ), rfl⟩)
  have : FiniteDimensional ℝ ((U × ℝ) ⧸ i.range) := q.symm.finiteDimensional
  have : FiniteDimensional ℝ i.ker := by
    rw [LinearMap.ker_eq_bot.2 LinearMap.inl_injective]; infer_instance
  have : FiniteDimensional ℝ (W ⧸ L.range) := by
    rw [LinearMap.range_eq_top.2 h]; infer_instance
  have hi : L ∘ₗ i = D := LinearMap.coprod_inl _ _
  have hD := LinearMap.index_comp (f := i) L
  rw [hi, LinearMap.index_of_surjective h,
    LinearMap.index_of_injective (f := i) LinearMap.inl_injective,
    q.finrank_eq, finrank_self, Nat.cast_one] at hD
  exact ⟨hfin, by linarith⟩

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {D : U → T}
  (hD : IsLinearMap ℝ fun u : U0 => D u) (hmaps : ∀ u ∈ U0, D u ∈ T0)
  [FiniteDimensional ℝ (restrictMap hD hmaps).ker]
  [FiniteDimensional ℝ (T0 ⧸ (restrictMap hD hmaps).range)]
  {c : T} (hc : c ∈ T0) (honto : ∀ w ∈ T0, ∃ τ : ℝ, ∃ u ∈ U0, D u + τ • c = w)

omit [FiniteDimensional ℝ (restrictMap hD hmaps).ker]
  [FiniteDimensional ℝ (T0 ⧸ (restrictMap hD hmaps).range)] in
include honto in
/-- The map with the parameter is onto. -/
theorem surjective_coprod_restrictMap :
    Surjective ((restrictMap hD hmaps).coprod (LinearMap.toSpanSingleton ℝ T0 ⟨c, hc⟩)) :=
  fun w => by
    obtain ⟨τ, u, hu, h⟩ := honto w w.2
    exact ⟨(⟨u, hu⟩, τ), Subtype.ext (by simpa using h)⟩

omit [FiniteDimensional ℝ (restrictMap hD hmaps).ker]
  [FiniteDimensional ℝ (T0 ⧸ (restrictMap hD hmaps).range)] in
/-- The kernel with the parameter in the given terms. -/
theorem mem_ker_coprod_restrictMap {u : U0} {τ : ℝ} :
    (u, τ) ∈ ((restrictMap hD hmaps).coprod (LinearMap.toSpanSingleton ℝ T0 ⟨c, hc⟩)).ker ↔
      D u + τ • c = 0 := by
  simp [LinearMap.mem_ker, ← Subtype.coe_inj]

include hc honto

/-- **With the parameter onto, the index is at least minus one.** -/
theorem neg_one_le_index_of_onto : -1 ≤ (restrictMap hD hmaps).index := by
  have h := (finrank_ker_coprod_eq _ _ (surjective_coprod_restrictMap hD hmaps hc honto)).2
  linarith [Int.natCast_nonneg (finrank ℝ
    ((restrictMap hD hmaps).coprod (LinearMap.toSpanSingleton ℝ T0 ⟨c, hc⟩)).ker)]

/-- **No kernel with the parameter** exactly at index minus one. -/
theorem injective_iff_index_eq_neg_one :
    (∀ τ : ℝ, ∀ u ∈ U0, D u + τ • c = 0 → τ = 0 ∧ u = 0) ↔
      (restrictMap hD hmaps).index = -1 := by
  obtain ⟨hfin, h⟩ :=
    finrank_ker_coprod_eq _ _ (surjective_coprod_restrictMap hD hmaps hc honto)
  rw [show (restrictMap hD hmaps).index = -1 ↔ finrank ℝ
      ((restrictMap hD hmaps).coprod (LinearMap.toSpanSingleton ℝ T0 ⟨c, hc⟩)).ker = 0 by omega,
    Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  refine ⟨fun hinj p hp => ?_, fun hbot τ u hu hz => ?_⟩
  · obtain ⟨hτ, hu⟩ := hinj p.2 p.1 p.1.2 ((mem_ker_coprod_restrictMap hD hmaps hc).1 hp)
    exact Prod.ext (Subtype.ext hu) hτ
  · have := hbot _ ((mem_ker_coprod_restrictMap hD hmaps hc (u := ⟨u, hu⟩)).2 hz)
    exact ⟨congrArg Prod.snd this, congrArg (fun p : U0 × ℝ => (p.1 : U)) this⟩

/-- **One line of kernel with the parameter** exactly at index zero. -/
theorem exists_line_iff_index_eq_zero :
    (∃ (τ₀ : ℝ) (v₀ : U), v₀ ∈ U0 ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧ D v₀ + τ₀ • c = 0 ∧
      ∀ τ, ∀ u ∈ U0, D u + τ • c = 0 → ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) ↔
      (restrictMap hD hmaps).index = 0 := by
  obtain ⟨hfin, h⟩ :=
    finrank_ker_coprod_eq _ _ (surjective_coprod_restrictMap hD hmaps hc honto)
  rw [show (restrictMap hD hmaps).index = 0 ↔ finrank ℝ
      ((restrictMap hD hmaps).coprod (LinearMap.toSpanSingleton ℝ T0 ⟨c, hc⟩)).ker = 1 by omega,
    finrank_eq_one_iff']
  constructor
  · rintro ⟨τ₀, v₀, hv, hne, hz, hline⟩
    refine ⟨⟨(⟨v₀, hv⟩, τ₀), (mem_ker_coprod_restrictMap hD hmaps hc).2 hz⟩,
      fun h0 => ?_, fun ⟨⟨u, τ⟩, hp⟩ => ?_⟩
    · simp [Subtype.ext_iff, Prod.ext_iff] at h0
      aesop
    · obtain ⟨s, rfl, hs⟩ := hline τ u u.2 ((mem_ker_coprod_restrictMap hD hmaps hc).1 hp)
      exact ⟨s, Subtype.ext (Prod.ext (Subtype.ext hs.symm) rfl)⟩
  · rintro ⟨⟨⟨v, τ₀⟩, hp⟩, hne, hline⟩
    refine ⟨τ₀, v, v.2, ?_, (mem_ker_coprod_restrictMap hD hmaps hc).1 hp, fun τ u hu hz => ?_⟩
    · by_contra! h0
      exact hne (Subtype.ext (Prod.ext (Subtype.ext h0.2) h0.1))
    · obtain ⟨s, hs⟩ := hline ⟨(⟨u, hu⟩, τ), (mem_ker_coprod_restrictMap hD hmaps hc).2 hz⟩
      exact ⟨s, congrArg (fun p => p.1.2) hs.symm, congrArg (fun p => (p.1.1 : U)) hs.symm⟩

end FarTopology.InstantonClosed.Cylinder

end
