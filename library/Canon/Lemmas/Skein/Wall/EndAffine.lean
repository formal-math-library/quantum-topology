/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Lengthwise
import Canon.Lemmas.Skein.Wall.Ends
import Canon.Lemmas.Skein.TangleBands

/-!
# The ends of a system of bands which runs along another one

Two parametrisations of tangles of one picture of a skein relation run along each other outside
the ball of the picture (`Skein.KRel.RunsAlongAt`): near every parameter, the first is a
lengthwise piece of a band of the second.  This is a local statement, with a band, a parameter
and a speed which depend on the parameter.  Near an end of an arc the local relations fit
together: there the arc is ONE arc of the other system near one of its ends, run through from
the end at ONE speed, on a whole interval.

## Main results

* `Skein.IsBandSystem.exists_end_affine_of_locally_affine`: a family of transversals which
  starts on the boundary and is locally an affinely parametrised family of transversals of arcs
  of a system of bands is the family of transversals of one arc near one of its ends.
* `Skein.KRel.RunsAlongAt.exists_arc_of_notMem_bandSet`: off the closed bands, running along a
  system means running along one of its arcs.
* `Skein.KRel.exists_end_affine_of_runsAlongAt`: the end of an arc of a system of bands in a
  thickened surface which runs along another system outside a closed set off the boundary.

## Implementation notes

The distance `τ` from the end `e` of an arc is the parameter `cond e (1 - τ) τ`: `τ` for the
end `0` (`e = false`) and `1 - τ` for the end `1`.
-/

open scoped Manifold Topology
open Set Filter

namespace Skein

/-- Two affine functions which agree near a point are equal. -/
theorem KRel.eq_of_eventually_affine_eq {α u β w τ₁ : ℝ}
    (h : ∀ᶠ τ in 𝓝 τ₁, α + u * τ = β + w * τ) : α = β ∧ u = w := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h
  have h1 : α + u * τ₁ = β + w * τ₁ := hball (Metric.mem_ball_self hr)
  have h2 : α + u * (τ₁ + r / 2) = β + w * (τ₁ + r / 2) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have h3 : u * (r / 2) = w * (r / 2) := by linarith
  have h4 : u = w := mul_right_cancel₀ (by positivity) h3
  subst h4
  exact ⟨by linarith, rfl⟩

section System

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}

/-- A family of transversals `f τ`, `0 ≤ τ ≤ η`, which starts on the boundary, is continuous at
`τ = 0` and is near every `0 < τ ≤ η` an affinely parametrised family of transversals of an
arc of a system of bands, is on the whole interval the family of transversals of ONE arc near
one of its ends, run through from the end at a constant speed `v`.  (The arc and its parameter
are determined by the point, so the local relations fit together on `0 < τ ≤ η`; the limit of
the parameter at `τ = 0` is a boundary point of the arc, that is, an end.) -/
theorem IsBandSystem.exists_end_affine_of_locally_affine [T2Space M] (h : IsBandSystem J c a)
    {f : ℝ → ℝ → M} {η : ℝ} (hη : 0 < η)
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, Tendsto (fun τ => f τ t) (𝓝[>] 0) (𝓝 (f 0 t)))
    (hbd : f 0 0 ∈ J.boundary M)
    (hloc : ∀ τ ∈ Ioc 0 η, ∃ (j : Fin m) (β w : ℝ), β + w * τ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ᶠ τ₁ in 𝓝 τ, ∀ t ∈ Icc (-1 : ℝ) 1, a j (β + w * τ₁, t) = f τ₁ t) :
    ∃ (j : Fin m) (e : Bool) (v : ℝ), 0 < v ∧ v * η < 1 ∧
      ∀ τ ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
        f τ t = a j (cond e (1 - v * τ) (v * τ), t) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the local relation at a parameter, with the parameter of the arc kept inside
  have hloc' : ∀ τ ∈ Ioc 0 η, ∃ (j : Fin m) (β w : ℝ), ∀ᶠ τ₁ in 𝓝 τ,
      β + w * τ₁ ∈ Ioo (0 : ℝ) 1 ∧ ∀ t ∈ Icc (-1 : ℝ) 1, a j (β + w * τ₁, t) = f τ₁ t := by
    intro τ hτ
    obtain ⟨j, β, w, hmem, hev⟩ := hloc τ hτ
    have hc : ContinuousAt (fun τ₁ : ℝ => β + w * τ₁) τ := by fun_prop
    exact ⟨j, β, w, (hc.eventually (isOpen_Ioo.mem_nhds hmem)).and hev⟩
  obtain ⟨j, α, u, hev₀⟩ := hloc' η (right_mem_Ioc.2 hη)
  -- the set of parameters near which the relation of `η` holds
  set T : Set ℝ := {τ | ∀ᶠ τ₁ in 𝓝 τ, α + u * τ₁ ∈ Ioo (0 : ℝ) 1 ∧
    ∀ t ∈ Icc (-1 : ℝ) 1, a j (α + u * τ₁, t) = f τ₁ t} with hT
  have hTo : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro τ hτ
    exact eventually_eventually_nhds.2 hτ
  have hsub : Ioc 0 η ⊆ T := by
    refine isPreconnected_Ioc.subset_of_closure_inter_subset hTo
      ⟨η, right_mem_Ioc.2 hη, hev₀⟩ ?_
    rintro τ ⟨hτc, hτ⟩
    obtain ⟨j₂, β, w, hev⟩ := hloc' τ hτ
    obtain ⟨τ₂, hτ₂T, hτ₂⟩ :=
      ((mem_closure_iff_frequently.1 hτc).and_eventually (eventually_eventually_nhds.2 hev)).exists
    have hboth := (show ∀ᶠ τ₁ in 𝓝 τ₂, α + u * τ₁ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, a j (α + u * τ₁, t) = f τ₁ t from hτ₂T).and hτ₂
    have hj : j = j₂ :=
      (h.2.2.2.1 j j₂ _ ⟨Ioo_subset_Icc_self hboth.self_of_nhds.1.1, h0⟩ _
        ⟨Ioo_subset_Icc_self hboth.self_of_nhds.2.1, h0⟩
        ((hboth.self_of_nhds.1.2 0 h0).trans (hboth.self_of_nhds.2.2 0 h0).symm)).1
    subst hj
    have haff : ∀ᶠ τ₁ in 𝓝 τ₂, α + u * τ₁ = β + w * τ₁ := by
      filter_upwards [hboth] with τ₁ hτ₁
      have := (h.2.2.2.1 j j _ ⟨Ioo_subset_Icc_self hτ₁.1.1, h0⟩ _
        ⟨Ioo_subset_Icc_self hτ₁.2.1, h0⟩ ((hτ₁.1.2 0 h0).trans (hτ₁.2.2 0 h0).symm)).2
      exact congrArg Prod.fst this
    obtain ⟨rfl, rfl⟩ := KRel.eq_of_eventually_affine_eq haff
    exact hev
  have hon : ∀ τ ∈ Ioc 0 η, α + u * τ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, a j (α + u * τ, t) = f τ t := fun τ hτ =>
    (show ∀ᶠ τ₁ in 𝓝 τ, α + u * τ₁ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, a j (α + u * τ₁, t) = f τ₁ t from hsub hτ).self_of_nhds
  -- the limit at the end
  have hmem : Ioc 0 η ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hη
  have hlin : Tendsto (fun τ : ℝ => α + u * τ) (𝓝[>] 0) (𝓝 α) := by
    have hc : ContinuousAt (fun τ : ℝ => α + u * τ) 0 := by fun_prop
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hα : α ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hlin
      (mem_of_superset hmem fun τ hτ => Ioo_subset_Icc_self (hon τ hτ).1)
  have hend : ∀ t ∈ Icc (-1 : ℝ) 1, a j (α, t) = f 0 t := by
    intro t ht
    have hrect : Tendsto (fun τ : ℝ => ((α + u * τ, t) : ℝ × ℝ)) (𝓝[>] 0)
        (𝓝[bandRect] (α, t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hlin.prodMk_nhds tendsto_const_nhds, ?_⟩
      exact mem_of_superset hmem fun τ hτ => ⟨Ioo_subset_Icc_self (hon τ hτ).1, ht⟩
    have h1 : Tendsto (fun τ : ℝ => a j (α + u * τ, t)) (𝓝[>] 0) (𝓝 (a j (α, t))) :=
      (h.continuousOn_arc j (α, t) ⟨hα, ht⟩).tendsto.comp hrect
    exact tendsto_nhds_unique_of_eventuallyEq h1 (hf t ht)
      (mem_of_superset hmem fun τ hτ => (hon τ hτ).2 t ht)
  have hα01 : α = 0 ∨ α = 1 := by
    have : a j (α, 0) ∈ J.boundary M := by rw [hend 0 h0]; exact hbd
    exact (h.2.2.2.2.1 j (α, 0) ⟨hα, h0⟩).1 this
  have hη' := (hon η (right_mem_Ioc.2 hη)).1
  rcases hα01 with rfl | rfl
  · refine ⟨j, false, u, ?_, by linarith [hη'.2], fun τ hτ t ht => ?_⟩
    · by_contra hu
      have : u * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hu) hη.le
      linarith [hη'.1]
    · rcases hτ.1.eq_or_lt with rfl | hpos
      · simpa using (hend t ht).symm
      · simpa using ((hon τ ⟨hpos, hτ.2⟩).2 t ht).symm
  · refine ⟨j, true, -u, ?_, by linarith [hη'.1], fun τ hτ t ht => ?_⟩
    · by_contra hu
      have : 0 ≤ u * η := mul_nonneg (by linarith) hη.le
      linarith [hη'.2]
    · rcases hτ.1.eq_or_lt with rfl | hpos
      · simpa using (hend t ht).symm
      · have := ((hon τ ⟨hpos, hτ.2⟩).2 t ht).symm
        simpa [sub_eq_add_neg] using this

end System

namespace KRel

section Arc

variable {M : Type*} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
  {c' : Fin n' → ℝ × ℝ → M} {a' : Fin m' → ℝ × ℝ → M}

/-- Where an arc runs along a system of bands at a point which is not on a closed band of the
system, it is near the parameter an affinely reparametrised arc of the system. -/
theorem RunsAlongAt.exists_arc_of_notMem_bandSet {j' : Fin m'} {s : ℝ}
    (hr : RunsAlongAt c' a' c a (Sum.inr j') s) (hs : a' j' (s, 0) ∉ bandSet c) :
    ∃ (j : Fin m) (β w : ℝ), β + w * s ∈ Ioo (0 : ℝ) 1 ∧
      ∀ᶠ s₁ in 𝓝 s, ∀ t ∈ Icc (-1 : ℝ) 1, a j (β + w * s₁, t) = a' j' (s₁, t) := by
  obtain ⟨k, s', hs', w, -, hev⟩ := hr
  rcases k with i | j
  · refine absurd ⟨i, s' + w * (s - s), 0, by simp, ?_⟩ hs
    exact hev.self_of_nhds 0 ⟨by norm_num, by norm_num⟩
  · refine ⟨j, s' - w * s, w, ?_, ?_⟩
    · have : interior (coreDom (n := n) (m := m) (Sum.inr j)) = Ioo (0 : ℝ) 1 := interior_Icc
      rw [this] at hs'
      simpa using hs'
    · filter_upwards [hev] with s₁ hs₁ t ht
      have := hs₁ t ht
      simp only [Sum.elim_inr] at this
      rw [← this]
      congr 2
      ring

end Arc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- **The end of an arc which runs along a system of bands.**  Let the system `(c', a')` run
along `(c, a)` at all parameters whose core point is outside a closed set `K` which does not
meet the boundary.  Then near each of its ends an arc of `a'` is an arc of `a` near one of its
ends, run through from the end at a constant speed `v`: on a whole interval `0 ≤ τ ≤ η` of
distances from the end, with the same transversals. -/
theorem exists_end_affine_of_runsAlongAt [T2Space S]
    (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (h' : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c' a')
    {K : Set (S × ℝ)} (hK : IsClosed K) (hKb : ∀ p ∈ K, p.1 ∉ I.boundary S)
    (hrun : ∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ K →
      (core c' a' x s).1 ∉ I.boundary S → RunsAlongAt c' a' c a x s)
    (j' : Fin m') (e' : Bool) :
    ∃ (j : Fin m) (e : Bool) (v η : ℝ), 0 < v ∧ 0 < η ∧ η ≤ 1 ∧ v * η ≤ 1 ∧
      ∀ τ ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
        a' j' (cond e' (1 - τ) τ, t) = a j (cond e (1 - v * τ) (v * τ), t) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set γ : ℝ → ℝ := fun τ => cond e' (1 - τ) τ with hγ
  have hγc : Continuous γ := by
    cases e'
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  have hγ0 : γ 0 = 0 ∨ γ 0 = 1 := by
    cases e'
    · exact Or.inl rfl
    · exact Or.inr (by simp [hγ])
  have hγmem : ∀ τ ∈ Ioo (0 : ℝ) 1, γ τ ∈ Ioo (0 : ℝ) 1 := by
    intro τ hτ
    cases e'
    · exact hτ
    · exact ⟨by simp only [hγ, cond_true]; linarith [hτ.2],
        by simp only [hγ, cond_true]; linarith [hτ.1]⟩
  have hγI : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ Icc (0 : ℝ) 1 := by
    intro τ hτ
    cases e'
    · exact hτ
    · exact ⟨by simp only [hγ, cond_true]; linarith [hτ.2],
        by simp only [hγ, cond_true]; linarith [hτ.1]⟩
  -- continuity of the transversals at the end
  have hf : ∀ t ∈ Icc (-1 : ℝ) 1,
      Tendsto (fun τ => a' j' (γ τ, t)) (𝓝[≥] 0) (𝓝 (a' j' (γ 0, t))) := by
    intro t ht
    have hrect : Tendsto (fun τ : ℝ => ((γ τ, t) : ℝ × ℝ)) (𝓝[≥] 0) (𝓝[bandRect] (γ 0, t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((hγc.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      · exact mem_of_superset (Icc_mem_nhdsGE one_pos) fun τ hτ => ⟨hγI τ hτ, ht⟩
    exact (h'.continuousOn_arc j' (γ 0, t) ⟨hγI 0 ⟨le_rfl, zero_le_one⟩, ht⟩).tendsto.comp hrect
  -- the end point is a boundary point: it is off `K` and off the closed bands
  have hbd : a' j' (γ 0, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
    (h'.2.2.2.2.1 j' (γ 0, 0) ⟨hγI 0 ⟨le_rfl, zero_le_one⟩, h0⟩).2 hγ0
  have hC : IsClosed (bandSet c) := by
    rw [bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => h.1.isCompact_band i).isClosed
  have hnot : a' j' (γ 0, 0) ∈ (K ∪ bandSet c)ᶜ := by
    rintro (hk | ⟨i, s, t, ht, hc⟩)
    · exact hKb _ hk ((mem_boundary_prod_iff _).1 hbd)
    · have hint := h.1.2.2.2.2 i s t ht
      rw [hc] at hint
      exact ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hbd
  obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    ((hf 0 h0) ((hK.union hC).isOpen_compl.mem_nhds hnot))
  have hδ' : (0 : ℝ) < δ := hδ
  set η : ℝ := min (δ / 2) (1 / 2) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- the local relations
  have hloc : ∀ τ ∈ Ioc 0 η, ∃ (j : Fin m) (β w : ℝ), β + w * τ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ᶠ τ₁ in 𝓝 τ, ∀ t ∈ Icc (-1 : ℝ) 1, a j (β + w * τ₁, t) = a' j' (γ τ₁, t) := by
    intro τ hτ
    have hτ01 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
    have hout := hδsub ⟨hτ.1.le, lt_of_le_of_lt hτ.2 hηδ⟩
    have hγτ := hγmem τ hτ01
    have hrunτ : RunsAlongAt c' a' c a (Sum.inr j') (γ τ) := by
      refine hrun (Sum.inr j') (γ τ) (Ioo_subset_Icc_self hγτ) (fun hk => hout (Or.inl hk)) ?_
      intro hb
      have := (h'.2.2.2.2.1 j' (γ τ, 0) ⟨Ioo_subset_Icc_self hγτ, h0⟩).1
        ((mem_boundary_prod_iff _).2 hb)
      rcases this with h1 | h1
      · exact hγτ.1.ne' h1
      · exact hγτ.2.ne h1
    obtain ⟨j, β, w, hmem, hev⟩ :=
      hrunτ.exists_arc_of_notMem_bandSet fun hc => hout (Or.inr hc)
    have hev' := hγc.continuousAt.eventually hev
    cases e'
    · exact ⟨j, β, w, hmem, hev'⟩
    · refine ⟨j, β + w, -w, ?_, ?_⟩
      · have : β + w + -w * τ = β + w * (1 - τ) := by ring
        rw [this]
        exact hmem
      · filter_upwards [hev'] with τ₁ hτ₁ t ht
        rw [← hτ₁ t ht]
        congr 2
        simp only [hγ, cond_true]
        ring
  obtain ⟨j, e, v, hv, hvη, hall⟩ := h.exists_end_affine_of_locally_affine
    (f := fun τ t => a' j' (γ τ, t)) hη
    (fun t ht => (hf t ht).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) hbd hloc
  exact ⟨j, e, v, η, hv, hη, by linarith, hvη.le, hall⟩

end KRel

end Skein
