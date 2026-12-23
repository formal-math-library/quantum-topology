import Canon.Lemmas.Supergeometry.Line.Direction

/-!
# The ends of a bordism

Near a point of an incoming or outgoing core, the core of a bordism lies, on each fibre, in the
future or in the past of this point.

## Main definitions

* `Supermanifold.LineBordism.endPoint`, `Supermanifold.LineBordism.endSign`: the point of the core
  of a bordism at a point of one of its ends, and the direction into the core.

## Main results

* `Supermanifold.LineBordism.eventually_le`, `Supermanifold.LineBordism.eventually_mem_core`: the
  core near its ends, and near its other points.
* `Supermanifold.LineBordism.eq_of_endPoint_eq`: an end is determined by its point and its sign.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}}

namespace LineObject

variable (Y : LineObject S) {Z : LineFamily S} {φ : LocalHom Y.total Z.total}

/-- The positive or the negative side of an object. -/
def side (σ : ℤˣ) : Opens Y.total.space := if σ = 1 then Y.plus else Y.minus

theorem side_one : Y.side 1 = Y.plus := if_pos rfl

theorem side_neg_one : Y.side (-1) = Y.minus := if_neg (by decide)

/-- On each fibre an isometry maps the sides near a point of the core to its future and past. -/
theorem eventually_mem_side (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ) (σ : ℤˣ)
    (y : range Y.incl) (hy : y.1 ∈ φ.domain) {c : LineChart Z.total} (hc : c ∈ Z.atlas)
    (hyc : φ.map ⟨y, hy⟩ ∈ c.domain) : ∀ᶠ v in 𝓝 (⟨y, hy⟩ : φ.domain), Y.proj v.1 = Y.proj y.1 →
      (v.1 ∈ Y.side σ ↔
        0 < ((σ * Y.direction y : ℤˣ) : ℤ) * (c.time (φ.map v) - c.time (φ.map ⟨y, hy⟩))) := by
  obtain ⟨c', hc', hyc'⟩ := Y.exists_chart y.1
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (Y.eventually_mem_side_iff hc' y hyc'), hφ.eventually_time hc' hc hyc' hyc] with v hv hv' h
  rw [hv' h, Y.time_of_mem_core hc' y.2 hyc', sub_zero]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [side_one, hv.1, one_mul]
  · rw [side_neg_one, hv.2]
    simp

/-- The future or past of the image of a point of the core is covered by the image of a side. -/
theorem eventually_exists_mem_side (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ)
    (σ : ℤˣ) (y : range Y.incl) (hy : y.1 ∈ φ.domain) {c : LineChart Z.total} (hc : c ∈ Z.atlas)
    (hyc : φ.map ⟨y, hy⟩ ∈ c.domain) {N : Set φ.domain} (hN : N ∈ 𝓝 (⟨y, hy⟩ : φ.domain)) :
    ∀ᶠ q in 𝓝 (φ.map ⟨y, hy⟩), Z.proj q = Z.proj (φ.map ⟨y, hy⟩) →
      0 < ((σ * Y.direction y : ℤˣ) : ℤ) * (c.time q - c.time (φ.map ⟨y, hy⟩)) →
        ∃ v ∈ N, v.1 ∈ Y.side σ ∧ φ.map v = q := by
  filter_upwards [hφ.isOpenMap.image_mem_nhds (inter_mem hN
    (Y.eventually_mem_side hφ σ y hy hc hyc))]
  rintro _ ⟨v, ⟨hvN, hv⟩, rfl⟩ h h'
  exact ⟨v, hvN, (hv ((hφ.proj_apply v).symm.trans (h.trans (hφ.proj_apply _)))).2 h', rfl⟩

/-- If no point of the core is mapped to `x` in such a way that its side covers the future (or the
past) of `x`, then the side of a neighbourhood of the core does not meet it. -/
theorem exists_opens_image_side (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ)
    (h : range Y.incl ⊆ φ.domain) (σ ε : ℤˣ) {x : Z.total.space} {c : LineChart Z.total}
    (hc : c ∈ Z.atlas) (hx : x ∈ c.domain)
    (hε : ∀ y : range Y.incl, φ.map ⟨y, h y.2⟩ = x → σ * Y.direction y = -ε) :
    ∃ V : Opens Y.total.space, range Y.incl ⊆ V ∧ ∀ᶠ q in 𝓝 x, Z.proj q = Z.proj x →
      q ∈ φ.image (V ∩ Y.side σ) → (ε : ℤ) * (c.time q - c.time x) < 0 := by
  let G : Set φ.domain := {v | Z.proj (φ.map v) = Z.proj x → v.1 ∈ Y.side σ →
    (ε : ℤ) * (c.time (φ.map v) - c.time x) < 0}
  have hG : ∀ y : range Y.incl, φ.map ⟨y, h y.2⟩ = x → (⟨y, h y.2⟩ : φ.domain) ∈ interior G := by
    rintro y rfl
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [Y.eventually_mem_side hφ σ y (h y.2) hc hx] with v hv hvx hvs
    have := (hv ((hφ.proj_apply v).symm.trans (hvx.trans (hφ.proj_apply _)))).1 hvs
    rw [hε y rfl] at this
    simpa using this
  have hT : IsClosed ((fun y => φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩) ''
      {y | (⟨Y.incl y, h ⟨y, rfl⟩⟩ : φ.domain) ∉ interior G}) :=
    (Y.isProperMap_image hφ h).isClosedMap _ (isOpen_interior.isClosed_compl.preimage
      (Y.incl.toContinuousMap.continuous.subtype_mk _))
  obtain ⟨C, hC, hCc, hCT⟩ := exists_mem_nhds_isClosed_subset (hT.isOpen_compl.mem_nhds (x := x) (by
    rintro ⟨y, hy, rfl⟩
    exact hy (hG ⟨_, y, rfl⟩ rfl)))
  refine ⟨subImage ⟨interior G ∪ φ.map ⁻¹' Cᶜ, isOpen_interior.union
    (hCc.isOpen_compl.preimage φ.map.toContinuousMap.continuous)⟩, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨⟨Y.incl y, h ⟨y, rfl⟩⟩, ?_, rfl⟩
    by_cases hy : (⟨Y.incl y, h ⟨y, rfl⟩⟩ : φ.domain) ∈ interior G
    · exact .inl hy
    · exact .inr fun hC => hCT hC ⟨y, hy, rfl⟩
  · filter_upwards [hC]
    rintro q hq hqx ⟨v, ⟨⟨v', hv, e⟩, hvs⟩, rfl⟩
    obtain rfl := Subtype.ext e
    exact interior_subset (hv.resolve_right fun h => h hq) hqx hvs

end LineObject

namespace LineBordism

variable {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁)

/-- The point of the core of a bordism at a point of one of its ends. -/
def endPoint : range Y₀.incl ⊕ range Y₁.incl → B.core :=
  Sum.elim B.incoming.toFun B.outgoing.toFun

/-- The direction of the time from a point of one of the ends of a bordism into its core. -/
def endSign (Y₀ Y₁ : LineObject S) : range Y₀.incl ⊕ range Y₁.incl → ℤˣ :=
  Sum.elim (fun y => -Y₀.direction y) Y₁.direction

theorem endPoint_inl (y : range Y₀.incl) :
    (B.endPoint (.inl y)).1 = B.source.map ⟨y.1, B.core_subset_source y.2⟩ := rfl

theorem endPoint_inr (y : range Y₁.incl) :
    (B.endPoint (.inr y)).1 = B.target.map ⟨y.1, B.core_subset_target y.2⟩ := rfl

/-- Near an end the core of a bordism lies on the side of the end. -/
theorem eventually_le (e : range Y₀.incl ⊕ range Y₁.incl) {c : LineChart B.family.total}
    (hc : c ∈ B.family.atlas) (he : (B.endPoint e).1 ∈ c.domain) :
    ∀ᶠ q in 𝓝 (B.endPoint e).1, B.family.proj q = B.family.proj (B.endPoint e).1 → q ∈ B.core →
      0 ≤ (endSign Y₀ Y₁ e : ℤ) * (c.time q - c.time (B.endPoint e).1) := by
  rcases e with y | y
  · filter_upwards [Y₀.eventually_exists_mem_side B.isIsometry_source 1 y
      (B.core_subset_source y.2) hc he univ_mem] with q hq hp hqc
    by_contra! hn
    obtain ⟨v, -, hv, rfl⟩ := hq hp (by simpa [endSign, endPoint_inl] using hn)
    exact hqc (.inl ⟨v, Y₀.side_one ▸ hv, rfl⟩)
  · filter_upwards [Y₁.eventually_exists_mem_side B.isIsometry_target (-1) y
      (B.core_subset_target y.2) hc he univ_mem] with q hq hp hqc
    by_contra! hn
    obtain ⟨v, -, hv, rfl⟩ := hq hp (by simpa [endSign, endPoint_inr] using hn)
    exact hqc (.inr ⟨v, Y₁.side_neg_one ▸ hv, rfl⟩)

/-- If the core of a bordism does not end at a point `x` in the direction `ε`, then it contains the
points near `x` that lie in this direction. -/
theorem eventually_mem_core {x : B.family.total.space} (hx : x ∈ B.core)
    {c : LineChart B.family.total} (hc : c ∈ B.family.atlas) (hxc : x ∈ c.domain) (ε : ℤˣ)
    (h : ∀ e, (B.endPoint e).1 = x → endSign Y₀ Y₁ e = ε) : ∀ᶠ q in 𝓝 x,
      B.family.proj q = B.family.proj x → 0 ≤ (ε : ℤ) * (c.time q - c.time x) → q ∈ B.core := by
  obtain ⟨V₀, hV₀, h₀⟩ := Y₀.exists_opens_image_side B.isIsometry_source B.core_subset_source 1 ε hc
    hxc fun y hy => by rw [one_mul, ← h (.inl y) hy, endSign, Sum.elim_inl, neg_neg]
  obtain ⟨V₁, hV₁, h₁⟩ := Y₁.exists_opens_image_side B.isIsometry_target B.core_subset_target (-1) ε
    hc hxc fun y hy => by rw [neg_one_mul, ← h (.inr y) hy, endSign, Sum.elim_inr]
  rw [Y₀.side_one] at h₀
  rw [Y₁.side_neg_one] at h₁
  filter_upwards [h₀, h₁, mem_interior_iff_mem_nhds.1 (B.isThickening V₀ V₁ hV₀ hV₁ hx)]
    with q h₀ h₁ h₂ hq hε
  exact (h₂.resolve_right fun h => (h₁ hq h).not_ge hε).resolve_right fun h => (h₀ hq h).not_ge hε

/-- Two points of the incoming core with the same image and the same sign are equal. -/
theorem eq_of_source_eq {y y' : range Y₀.incl} (h : B.endPoint (.inl y) = B.endPoint (.inl y'))
    (hd : Y₀.direction y = Y₀.direction y') : y = y' := by
  obtain ⟨c, hc, hxc⟩ := B.family.exists_chart (B.endPoint (.inl y)).1
  have e := congrArg Subtype.val h
  rw [endPoint_inl] at e hxc
  rw [endPoint_inl] at e
  by_contra hne
  obtain ⟨N, N', hN, hN', hy, hy', hNN'⟩ := t2_separation fun e : (⟨y.1, B.core_subset_source y.2⟩ :
    B.source.domain) = ⟨y'.1, B.core_subset_source y'.2⟩ => hne (Subtype.ext (Subtype.mk.inj e))
  have h₁ := Y₀.eventually_exists_mem_side B.isIsometry_source 1 y _ hc hxc (hN.mem_nhds hy)
  have h₂ := Y₀.eventually_exists_mem_side B.isIsometry_source 1 y' _ hc (e ▸ hxc)
    (hN'.mem_nhds hy')
  rw [← e, ← hd] at h₂
  obtain ⟨q, ⟨hq, hq'⟩, h₁, h₂⟩ := ((B.family.frequently_time hc hxc _).and_eventually
    (h₁.and h₂)).exists
  obtain ⟨v, hvN, hv, e⟩ := h₁ hq hq'
  obtain ⟨v', hvN', hv', e'⟩ := h₂ hq hq'
  rw [Y₀.side_one] at hv hv'
  exact disjoint_left.1 hNN' hvN (B.injOn_source hv hv' (e.trans e'.symm) ▸ hvN')

/-- At a point that belongs to both ends of a bordism the directions of the time agree. -/
theorem direction_eq_of_endPoint_eq {y : range Y₀.incl} {y' : range Y₁.incl}
    (h : B.endPoint (.inl y) = B.endPoint (.inr y')) : Y₀.direction y = Y₁.direction y' := by
  obtain ⟨c, hc, hxc⟩ := B.family.exists_chart (B.endPoint (.inl y)).1
  have e := congrArg Subtype.val h
  rw [endPoint_inl] at e hxc
  rw [endPoint_inr] at e
  by_contra hne
  have hd : -1 * Y₁.direction y' = 1 * Y₀.direction y := by
    rw [neg_one_mul, one_mul]
    exact neg_eq_iff_eq_neg.2 (Int.units_ne_iff_eq_neg.1 fun h => hne h.symm)
  have h₁ := Y₀.eventually_exists_mem_side B.isIsometry_source 1 y _ hc hxc univ_mem
  have h₂ := Y₁.eventually_exists_mem_side B.isIsometry_target (-1) y' _ hc (e ▸ hxc) univ_mem
  rw [← e, hd] at h₂
  obtain ⟨q, ⟨hq, hq'⟩, h₁, h₂⟩ := ((B.family.frequently_time hc hxc _).and_eventually
    (h₁.and h₂)).exists
  obtain ⟨v, -, hv, e⟩ := h₁ hq hq'
  obtain ⟨v', -, hv', e'⟩ := h₂ hq hq'
  exact disjoint_left.1 B.disjoint_source ⟨v, Y₀.side_one ▸ hv, e⟩
    ⟨v', .inl (Y₁.side_neg_one ▸ hv'), e'⟩

/-- An end of a bordism is determined by its point and its sign. -/
theorem eq_of_endPoint_eq {e e' : range Y₀.incl ⊕ range Y₁.incl} (h : B.endPoint e = B.endPoint e')
    (hs : endSign Y₀ Y₁ e = endSign Y₀ Y₁ e') : e = e' := by
  rcases e with y | y <;> rcases e' with y' | y'
  · exact congrArg _ (B.eq_of_source_eq h (neg_injective hs))
  · exact (neg_units_ne_self _ (hs.trans (B.direction_eq_of_endPoint_eq h).symm)).elim
  · exact (neg_units_ne_self _ (hs.symm.trans (B.direction_eq_of_endPoint_eq h.symm).symm)).elim
  · exact congrArg _ (B.injective_outgoing h)

end LineBordism

end Supermanifold

end
