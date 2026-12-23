/-
An open set of critical points with connected fibres over the intersection.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.DarbouxCharts
import Mathlib.Topology.UnitInterval

/-!
# Connected fibres of a family of charts

Let a family contain a centre `(t, 0)` for every parameter in an open set `P` over the
intersection, and let `T` be a target for contracting, by segments, the parameters over each
point, in which the segment to it keeps the target. Then the critical points from which the
segment lifts form an open set which maps onto the intersection by an open map with connected
fibres, when the parameters over each point are connected.

## Main results

* `FarTopology.SkeinFloer.ChartFamily.isOpenMap_toIntersection`: families give open maps.
* `FarTopology.SkeinFloer.ChartFamily.exists_open_connected_fibres`
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace FarTopology.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : PairData V}

namespace ChartFamily

variable (c : ChartFamily L)

omit [FiniteDimensional ℂ V] in
/-- The coordinates with zero momentum of a point in a chart are unique. -/
theorem eq_of_map_zeroSection_eq {t : Coord c.paramDim} {q q' : Coord L.halfDim}
    (hq : (t, q) ∈ zeroSection c.domain) (hq' : (t, q') ∈ zeroSection c.domain)
    (h : c.map (t, q, 0) = c.map (t, q', 0)) : q = q' :=
  congrArg Prod.fst (c.injective t (q, 0) (q', 0) hq hq' h)

variable (hamb : ∀ x ∈ L.fst ∩ L.snd, ∃ χ : Coord L.halfDim × Coord L.halfDim → V,
  AnalyticAt ℂ χ 0 ∧ χ 0 = x ∧ Function.Injective (fderiv ℂ χ 0) ∧
    𝓝[L.ambient] x ≤ Filter.map χ (𝓝 0))

include hamb in
/-- Near a critical point the points of the intersection have critical points over them in every
nearby slice, depending continuously. -/
theorem exists_lift (z : c.crit) :
    ∃ q : Coord c.paramDim × V → Coord L.halfDim,
      ContinuousAt q (z.1.1.1, (c.toIntersection z).1) ∧
      q (z.1.1.1, (c.toIntersection z).1) = z.1.1.2 ∧
      ∀ᶠ p in 𝓝 (z.1.1.1, (c.toIntersection z).1), p.2 ∈ L.fst ∩ L.snd →
        (p.1, q p) ∈ zeroSection c.domain ∧ coordGradient c.gen (p.1, q p) = 0 ∧
          c.map (p.1, q p, 0) = p.2 := by
  obtain ⟨χ, hχ, hχ0, hχinj, hle⟩ := hamb _ (c.map_mem_inter z)
  obtain ⟨α, hα, hα0, hαev⟩ := c.exists_inverse hχ hχ0 hχinj hle (t₀ := z.1.1.1)
    (a₀ := (z.1.1.2, 0)) z.1.2 rfl
  refine ⟨fun p => (α p).1, continuous_fst.continuousAt.comp hα.continuousAt,
    congrArg Prod.fst hα0, hαev.mono fun p hp hx => ?_⟩
  obtain ⟨hdom, hmap⟩ := hp (L.fst_subset hx.1)
  change c.map (p.1, (α p).1, (α p).2) = p.2 at hmap
  have hp0 : (α p).2 = 0 := (c.mem_fst_iff p.1 _ _ hdom).1 (hmap.symm ▸ hx.1)
  obtain ⟨hz, hgrad⟩ := (c.mem_snd_iff p.1 _ _ hdom).1 (hmap.symm ▸ hx.2)
  exact ⟨hz, hgrad.symm.trans hp0, by rwa [hp0] at hmap⟩

include hamb in
/-- The map from the critical set of a family to the intersection is open. -/
theorem isOpenMap_toIntersection : IsOpenMap c.toIntersection := by
  refine isOpenMap_iff_nhds_le.2 fun z => Filter.le_def.2 fun A hA => ?_
  rw [Filter.mem_map, mem_nhds_induced] at hA
  obtain ⟨A₁, hA₁, hA₁sub⟩ := hA
  rw [mem_nhds_induced] at hA₁
  obtain ⟨A₂, hA₂, hA₂sub⟩ := hA₁
  obtain ⟨q, hq, hq0, hqev⟩ := c.exists_lift hamb z
  have ht : Tendsto (fun y : L.intersection => (z.1.1.1, y.1)) (𝓝 (c.toIntersection z))
      (𝓝 (z.1.1.1, (c.toIntersection z).1)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hlim : Tendsto (fun y : L.intersection => (z.1.1.1, q (z.1.1.1, y.1)))
      (𝓝 (c.toIntersection z)) (𝓝 z.1.1) := by
    have h := (hq.tendsto.comp ht)
    rw [hq0] at h
    exact tendsto_const_nhds.prodMk_nhds h
  filter_upwards [ht.eventually hqev, hlim.eventually hA₂] with y h₁ h₂
  obtain ⟨hz, hgrad, hmap⟩ := h₁ y.2
  let w : c.crit := ⟨⟨(z.1.1.1, q (z.1.1.1, y.1)), hz⟩, hgrad⟩
  have hmem : w ∈ c.toIntersection ⁻¹' A := hA₁sub (hA₂sub h₂)
  have hw : c.toIntersection w = y := Subtype.ext hmap
  rwa [mem_preimage, hw] at hmem

include hamb in
/-- **An open set with connected fibres.** -/
theorem exists_open_connected_fibres {P : Set (Coord c.paramDim)}
    (hcentre : ∀ t ∈ P, c.map (t, 0) ∈ L.fst ∩ L.snd →
      (t, 0) ∈ zeroSection c.domain ∧ coordGradient c.gen (t, 0) = 0)
    (hdomain : ∀ y ∈ c.domain, y.1 ∈ P)
    (hconn : ∀ x : L.intersection, IsConnected {t ∈ P | c.map (t, 0) = x.1})
    (T : Coord c.paramDim × L.intersection → Coord c.paramDim) (hT : Continuous T)
    (hTcentre : ∀ t x, T (t, x) ∈ P → c.map (T (t, x), 0) = x.1)
    (hTsegment : ∀ t x, ∀ s : I, T ((1 - (s : ℝ)) • t + (s : ℝ) • T (t, x), x) = T (t, x))
    (hTfibre : ∀ t ∈ P, ∀ x : L.intersection, c.map (t, 0) = x.1 → ∀ s : I,
      (1 - (s : ℝ)) • t + (s : ℝ) • T (t, x) ∈ P ∧
        c.map ((1 - (s : ℝ)) • t + (s : ℝ) • T (t, x), 0) = x.1) :
    ∃ S : Set c.crit, IsOpen S ∧
      Function.Surjective (fun z : S => c.toIntersection z.1) ∧
      IsOpenMap (fun z : S => c.toIntersection z.1) ∧
      ∀ x, IsPreconnected ((fun z : S => c.toIntersection z.1) ⁻¹' {x}) := by
  let γ : I → c.crit → Coord c.paramDim := fun s z =>
    (1 - (s : ℝ)) • z.1.1.1 + (s : ℝ) • T (z.1.1.1, c.toIntersection z)
  have hγ : Continuous fun p : I × c.crit => γ p.1 p.2 := by fun_prop
  let G : I → c.crit → c.crit → Prop := fun s z w =>
    w.1.1.1 = γ s z ∧ c.toIntersection w = c.toIntersection z
  let S : Set c.crit := {z | ∀ s, ∃ w, G s z w}
  have huniq : ∀ {s z w w'}, G s z w → G s z w' → w = w' := by
    intro s z w w' hw hw'
    have hmap : c.map (w.1.1.1, w.1.1.2, 0) = c.map (w'.1.1.1, w'.1.1.2, 0) :=
      congrArg Subtype.val (hw.2.trans hw'.2.symm)
    have ht : w.1.1.1 = w'.1.1.1 := hw.1.trans hw'.1.symm
    refine Subtype.ext (Subtype.ext (Prod.ext ht (c.eq_of_map_zeroSection_eq
      (t := w.1.1.1) w.1.2 ?_ ?_)))
    · rw [ht]
      exact w'.1.2
    · rw [hmap, ht]
  -- a lift near a point of a segment
  have hnear : ∀ s z w, G s z w → ∃ ψ : I × c.crit → Coord L.halfDim,
      ContinuousAt ψ (s, z) ∧ ψ (s, z) = w.1.1.2 ∧
      ∀ᶠ p in 𝓝 (s, z), ∃ h : (γ p.1 p.2, ψ p) ∈ zeroSection c.domain,
        ∃ h' : coordGradient c.gen (γ p.1 p.2, ψ p) = 0,
          G p.1 p.2 ⟨⟨(γ p.1 p.2, ψ p), h⟩, h'⟩ := by
    intro s z w hw
    obtain ⟨q, hq, hq0, hqev⟩ := c.exists_lift hamb w
    let β : I × c.crit → Coord c.paramDim × V := fun p => (γ p.1 p.2, (c.toIntersection p.2).1)
    have hβ : Continuous β := hγ.prodMk
      (continuous_subtype_val.comp (c.toIntersection.hom.continuous.comp continuous_snd))
    have hβ0 : β (s, z) = (w.1.1.1, (c.toIntersection w).1) :=
      Prod.ext hw.1.symm (congrArg Subtype.val hw.2.symm)
    refine ⟨fun p => q (β p), ContinuousAt.comp (hβ0.symm ▸ hq) hβ.continuousAt,
      (congrArg q hβ0).trans hq0, ?_⟩
    filter_upwards [(hβ.tendsto' (s, z) _ hβ0).eventually hqev] with p hp
    obtain ⟨h, h', hmap⟩ := hp (c.toIntersection p.2).2
    exact ⟨h, h', rfl, Subtype.ext hmap⟩
  have hSo : IsOpen S := by
    refine isOpen_iff_eventually.2 fun z hz => ?_
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := z)
      (P := fun (z : c.crit) (s : I) => ∃ w, G s z w) fun s _ => ?_
    · exact this.mono fun z' h s => h s trivial
    · obtain ⟨w, hw⟩ := hz s
      obtain ⟨ψ, -, -, hev⟩ := hnear s z w hw
      refine ((continuous_swap.tendsto (z, s)).eventually hev).mono fun p hp => ?_
      obtain ⟨h, h', hG⟩ := hp
      exact ⟨_, hG⟩
  refine ⟨S, hSo, fun x => ?_, (c.isOpenMap_toIntersection hamb).domRestrict hSo, fun x => ?_⟩
  · obtain ⟨t, ht, htx⟩ := (hconn x).nonempty
    obtain ⟨hdom, hgrad⟩ := hcentre t ht (htx ▸ x.2)
    have hzx : c.toIntersection ⟨⟨(t, 0), hdom⟩, hgrad⟩ = x := Subtype.ext htx
    refine ⟨⟨⟨⟨(t, 0), hdom⟩, hgrad⟩, fun s => ?_⟩, hzx⟩
    obtain ⟨hsP, hsx⟩ := hTfibre t ht x htx s
    obtain ⟨hdom', hgrad'⟩ := hcentre _ hsP (hsx ▸ x.2)
    exact ⟨⟨⟨(_, 0), hdom'⟩, hgrad'⟩, by simp only [γ, hzx], (Subtype.ext hsx).trans hzx.symm⟩
  -- the fibre: paths to the centres over the point
  set Q := {t ∈ P | c.map (t, 0) = x.1} with hQdef
  have hQmem : ∀ t : Q, (t.1, (0 : Coord L.halfDim)) ∈ zeroSection c.domain ∧
      coordGradient c.gen (t.1, 0) = 0 := fun t => hcentre _ t.2.1 (t.2.2 ▸ x.2)
  let centre : Q → c.crit := fun t => ⟨⟨(t.1, 0), (hQmem t).1⟩, (hQmem t).2⟩
  have hcentreS : ∀ t, centre t ∈ S := fun t s => by
    obtain ⟨hsP, hsx⟩ := hTfibre t.1 t.2.1 x t.2.2 s
    obtain ⟨hdom', hgrad'⟩ := hcentre _ hsP (hsx ▸ x.2)
    have hzx : c.toIntersection (centre t) = x := Subtype.ext t.2.2
    exact ⟨⟨⟨(_, 0), hdom'⟩, hgrad'⟩, by simp only [γ, hzx]; rfl,
      (Subtype.ext hsx).trans hzx.symm⟩
  let centre' : Q → S := fun t => ⟨centre t, hcentreS t⟩
  have hbase : IsPreconnected (range centre') := by
    have : PreconnectedSpace Q := Subtype.preconnectedSpace (hconn x).isPreconnected
    exact isPreconnected_range
      ((((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _).subtype_mk _)
  obtain ⟨t₀, ht₀⟩ := (hconn x).nonempty
  refine isPreconnected_of_forall (centre' ⟨t₀, ht₀⟩) fun z hz => ?_
  change c.toIntersection z.1 = x at hz
  choose w hw using z.2
  have hwS : ∀ s, w s ∈ S := fun s s' => by
    have hmem : (1 - (s' : ℝ)) * (s : ℝ) + (s' : ℝ) ∈ I := by
      obtain ⟨a, b⟩ := s.2
      obtain ⟨a', b'⟩ := s'.2
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 b') (sub_nonneg.2 b)]
    obtain ⟨v, hv⟩ := z.2 ⟨_, hmem⟩
    refine ⟨v, ?_, hv.2.trans (hw s).2.symm⟩
    rw [hv.1]
    simp only [γ, (hw s).2, (hw s).1]
    rw [hTsegment z.1.1.1.1 (c.toIntersection z.1) s]
    module
  have hwc : Continuous fun s => (⟨w s, hwS s⟩ : S) := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun s => ?_) _
    obtain ⟨ψ, hψ, hψ0, hev⟩ := hnear s z.1 (w s) (hw s)
    have hslice : Tendsto (fun s' : I => (s', z.1)) (𝓝 s) (𝓝 (s, z.1)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    rw [ContinuousAt, tendsto_subtype_rng, tendsto_subtype_rng]
    have hlim : Tendsto (fun s' : I => (γ s' z.1, ψ (s', z.1))) (𝓝 s) (𝓝 (w s).1.1) := by
      have h₁ := ((hγ.tendsto _).comp hslice)
      have h₂ := hψ.tendsto.comp hslice
      rw [← (hw s).1] at h₁
      rw [hψ0] at h₂
      exact h₁.prodMk_nhds h₂
    refine hlim.congr' ((hslice.eventually hev).mono fun s' hp => ?_)
    obtain ⟨h, h', hG⟩ := hp
    exact congrArg (fun v : c.crit => v.1.1) (huniq hG (hw s'))
  have hT1 : γ 1 z.1 = T (z.1.1.1.1, x) := by simp [γ, hz]
  have hTP : T (z.1.1.1.1, x) ∈ P := by
    rw [← hT1, ← (hw 1).1]
    exact hdomain _ (w 1).1.2
  have hend : (⟨w 1, hwS 1⟩ : S) ∈ range centre' := by
    refine ⟨⟨_, hTP, hTcentre _ _ hTP⟩, Subtype.ext (huniq (s := 1) (z := z.1)
      ⟨hT1.symm, ?_⟩ (hw 1))⟩
    exact (Subtype.ext (hTcentre _ _ hTP)).trans hz.symm
  refine ⟨range centre' ∪ range fun s => (⟨w s, hwS s⟩ : S), union_subset ?_ ?_,
    Or.inl ⟨_, rfl⟩, Or.inr ⟨0, Subtype.ext (huniq (hw 0) ⟨by simp [γ], rfl⟩)⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact Subtype.ext t.2.2
  · rintro _ ⟨s, rfl⟩
    exact (hw s).2.trans hz
  · exact hbase.union _ hend ⟨1, rfl⟩ (isPreconnected_range hwc)

end ChartFamily

end FarTopology.SkeinFloer

end
