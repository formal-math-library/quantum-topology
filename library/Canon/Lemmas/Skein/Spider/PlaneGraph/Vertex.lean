/-
The vertices of a labelled plane graph that is drawn by layers.
-/
import Canon.Lemmas.Jordan.StarRotation
import Canon.Lemmas.Skein.Spider.Drawing.CarriedEdges
import Canon.Lemmas.Skein.Spider.Drawing.StrandColours
import Canon.Lemmas.Skein.Spider.PlaneGraph.Point

/-!
# The vertices of a layered plane graph

A labelled plane graph is drawn by layers, without its labels. At each of its vertices it has the
labels of a vertex, whose legs begin with the first one on the left, since a homeomorphism of the
plane keeps the order of the legs up to a rotation.

## Main results

* `Skein.PlanarWebSignature.eventually_mem_drawing_iff`: a drawn web near a vertex.
* `Skein.PlanarWebSignature.IsWebPoint.exists_vertex`: the labels of a vertex.
-/

open Complex Set Topology Filter

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S S₀ : PlanarWebSignature} {t : List S.Colour} {t₀ : List S₀.Colour}

/-- Near a vertex a drawn web consists of the legs. -/
theorem eventually_mem_drawing_iff (d : S.Web [] t) {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x)
    {v : S.Vertex} (hv : x.2.1 = .vertex v) : ∀ᶠ w in 𝓝 ((numbers d).point j),
      w ∈ drawing d.1 ↔ w = (numbers d).point j ∨ ∃ i < (S.legs v).length,
        w ∈ segment ℝ ((numbers d).point j)
          ((numbers d).point j + legDirection (S.legs v).length i) := by
  have hj : j < (numbers d).length := (List.getElem?_eq_some_iff.1 hx).1
  have hl : (numbers d).lower j = 0 := by simp [numbers, hx, hv, Piece.dom]
  have hu : (numbers d).upper j = (S.legs v).length := by simp [numbers, hx, hv, Piece.cod]
  have him : ∀ᶠ w in 𝓝 ((numbers d).point j), w.im < ((numbers d).point j).im + 1 :=
    continuous_im.continuousAt.eventually_lt_const (lt_add_one _)
  filter_upwards [Numbers.eventually_point hj, him] with w hw hw'
  rw [drawing_eq, hw, hl, hu]
  refine or_congr_right ?_
  simp only [Nat.not_lt_zero, false_and, exists_false, and_false, false_or, Nat.cast_zero, zero_add,
    mem_segment_legDirection_iff]
  constructor
  · exact fun ⟨h, i, hi, h'⟩ => ⟨i, hi, h, hw'.le, h'⟩
  · exact fun ⟨i, hi, h, _, h'⟩ => ⟨h, i, hi, h'⟩

/-- A homeomorphism of the plane that carries a leg onto a leg goes up along it. -/
theorem exists_strictMonoOn {θ : ℂ ≃ₜ ℂ} {p q : ℂ} (hpq : θ p = q) {m n i i' : ℕ}
    (h : ∀ᶠ w in 𝓝[segment ℝ p (p + legDirection n i)] p,
      θ w ∈ segment ℝ q (q + legDirection m i')) : ∃ δ > 0, δ ≤ 1 ∧
      (∀ s ∈ Icc 0 δ, θ (p + (s : ℝ) * legDirection n i) ∈ segment ℝ q (q + legDirection m i')) ∧
        StrictMonoOn (fun s : ℝ => (θ (p + s * legDirection n i)).im) (Icc 0 δ) := by
  let γ (s : ℝ) : ℂ := p + s * legDirection n i
  have hγ : Continuous γ := by fun_prop
  have hγs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : γ s ∈ segment ℝ p (p + legDirection n i) := by
    rw [segment_eq_image']
    exact ⟨s, hs, by simp [γ]⟩
  have hγi : Function.Injective γ := fun s s' e => by
    have := congrArg im e
    simpa [γ, legDirection] using this
  have h₁ : ∀ᶠ s in 𝓝[≥] (0 : ℝ), θ (γ s) ∈ segment ℝ q (q + legDirection m i') := by
    have ht : Tendsto γ (𝓝[≥] 0) (𝓝[segment ℝ p (p + legDirection n i)] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := hγ.tendsto 0
        simp only [γ, ofReal_zero, zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Icc_mem_nhdsGE one_pos] with s hs using hγs s hs
    exact ht.eventually h
  obtain ⟨δ, hδ, h₂⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h₁
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  have h₃ : ∀ s ∈ Icc 0 (min δ 1), θ (γ s) ∈ segment ℝ q (q + legDirection m i') := fun s hs =>
    h₂ ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  refine ⟨min δ 1, hδ', min_le_right _ _, h₃, ?_⟩
  refine (strictMonoOn_or_strictAntiOn ordConnected_Icc
    (f := fun s => (θ (γ s)).im) (by fun_prop) fun s hs s' hs' e => ?_).resolve_right fun h => ?_
  · have h₄ := mem_segment_legDirection_iff.1 (h₃ s hs)
    have h₅ := mem_segment_legDirection_iff.1 (h₃ s' hs')
    have e : (θ (γ s)).im = (θ (γ s')).im := e
    exact hγi (θ.injective (Complex.ext (by rw [h₄.2.2, h₅.2.2, e]) e))
  · have h₄ := h (left_mem_Icc.2 hδ'.le) (right_mem_Icc.2 hδ'.le) hδ'
    have h₅ := (mem_segment_legDirection_iff.1 (h₃ _ (right_mem_Icc.2 hδ'.le))).1
    simp only [γ, ofReal_zero, zero_mul, add_zero, hpq] at h₄ h₅
    exact h₄.not_ge h₅

/-- A point of a leg of a vertex lies on its strand. -/
theorem exists_strandSet_of_mem_leg (d : S.Web [] t) {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x)
    {v : S.Vertex} (hv : x.2.1 = .vertex v) {i : ℕ} {c : S.Colour} (hc : (S.legs v)[i]? = some c)
    {w : ℂ} (hw : w ∈ segment ℝ ((numbers d).point j)
      ((numbers d).point j + legDirection (S.legs v).length i)) (hne : w ≠ (numbers d).point j) :
    w ∉ (numbers d).points ∧ (levelWord [] d.1 (j + 1))[x.1.length + i]? = some c ∧
      w ∈ (numbers d).strandSet (j + 1) (x.1.length + i) := by
  have hj : j < (numbers d).length := (List.getElem?_eq_some_iff.1 hx).1
  have hi := (List.getElem?_eq_some_iff.1 hc).1
  have ha : (numbers d).left j = x.1.length := by simp [numbers, hx]
  have hl : (numbers d).lower j = 0 := by simp [numbers, hx, hv, Piece.dom]
  have hu : (numbers d).upper j = (S.legs v).length := by simp [numbers, hx, hv, Piece.cod]
  have hre : ((numbers d).point j).re = x.1.length + ((S.legs v).length - 1) / 2 := by
    rw [Numbers.point, Numbers.place_left, ha, hl, hu, Nat.cast_zero, zero_add]
  obtain ⟨h₁, h₂, h₃⟩ := mem_segment_legDirection_iff.1 hw
  have h₄ : ((numbers d).point j).im < w.im := h₁.lt_of_ne fun e =>
    hne (Complex.ext (by rw [h₃, e, sub_self, zero_mul, add_zero]) e.symm)
  refine ⟨Numbers.notMem_points (L := j + 1) ?_ ?_, ?_, ?_⟩
  · simp only [Numbers.point] at h₄
    rw [Numbers.height_succ]
    linarith
  · simp only [Numbers.point] at h₂
    rw [Numbers.height_succ]
    linarith
  · rw [levelWord, hx, Option.elim_some, hv, Piece.cod, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi,
      hc]
  · have := Numbers.mem_strandSet_of_upper (W := numbers d) hj (i := x.1.length + i) (by omega)
      (by omega) (t := w.im - ((numbers d).point j).im) (by linarith) (by linarith)
    convert this using 1
    refine Complex.ext ?_ (by simp)
    rw [h₃, hre]
    push_cast
    ring

/-- The legs of a vertex are part of the drawing. -/
theorem mem_drawing_of_mem_leg (d : S.Web [] t) {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x)
    {v : S.Vertex} (hv : x.2.1 = .vertex v) {i : ℕ} {c : S.Colour} (hc : (S.legs v)[i]? = some c)
    {w : ℂ} (hw : w ∈ segment ℝ ((numbers d).point j)
      ((numbers d).point j + legDirection (S.legs v).length i)) : w ∈ drawing d.1 := by
  have hj : j < (numbers d).length := (List.getElem?_eq_some_iff.1 hx).1
  rw [drawing_eq]
  by_cases hne : w = (numbers d).point j
  · exact hne ▸ ⟨j, hj, .inl rfl⟩
  · obtain ⟨-, h₁, h₂⟩ := exists_strandSet_of_mem_leg d hx hv hc hw hne
    exact Numbers.strandSet_subset_drawing (x := (j + 1, x.1.length + i))
      ⟨hj, (List.getElem?_eq_some_iff.1 h₁).1⟩ h₂

variable {ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)}

/-- The labels of a vertex and of its legs. -/
def IsVertexAt (ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)) (p : ℂ) (v : S.Vertex) : Prop :=
  ν p p = {a | ∃ i, a = .inr (S.turn^[i] v)} ∧
    ∀ i c, (S.legs v)[i]? = some c →
      ∀ᶠ w in 𝓝[segment ℝ p (p + legDirection (S.legs v).length i)] p,
        w ≠ p → ν p w = {.inl c, .inr (S.turn^[i] v)}

/-- **The vertices of a labelled plane graph.** At a vertex of a layered web without labels the
graph has the labels of a vertex whose first leg is the first one on the left. -/
theorem IsWebPoint.exists_vertex (d₀ : S₀.Web [] t₀) {j : ℕ} {x₀ : S₀.Layer}
    (hx₀ : d₀.1[j]? = some x₀) {v₀ : S₀.Vertex} (hv₀ : x₀.2.1 = .vertex v₀)
    (h : IsWebPoint (drawing d₀.1) ν ((numbers d₀).point j))
    (hν : (ν ((numbers d₀).point j) ((numbers d₀).point j)).Nonempty) :
    ∃ v : S.Vertex, (S.legs v).length = (S₀.legs v₀).length ∧
      IsVertexAt ν ((numbers d₀).point j) v ∧ ∀ i c, (S.legs v)[i]? = some c → ∀ c',
        (∃ᶠ s : ℝ in 𝓝[>] 0, HasColour S.dual (drawing d₀.1) ν im
          ((numbers d₀).point j + s * legDirection (S.legs v).length i) c') → c' = c := by
  obtain ⟨t', d, ψ, hψ, hloc⟩ := h
  set p := (numbers d₀).point j with hp
  have hpG : p ∈ drawing d₀.1 := by
    rw [drawing_eq]
    exact ⟨j, (List.getElem?_eq_some_iff.1 hx₀).1, .inl rfl⟩
  have hνp := hloc.self_of_nhds.2 hpG
  have hpp := hνp.self_of_nhdsWithin hpG
  obtain ⟨j', x, v, hx, hv, hq⟩ := (mem_nodes_iff d).1 ((nonempty_view_self_iff d).1 (hpp ▸ hν))
  set q := (numbers d).point j' with hqd
  have hdir (n i : ℕ) (p : ℂ) :
      p + ((i - (n - 1) / 2 : ℝ) : ℂ) + I = p + legDirection n i := by
    rw [legDirection]
    push_cast
    ring
  have hψp : Tendsto ψ (𝓝 p) (𝓝 q) := hq ▸ ψ.continuous.tendsto p
  obtain ⟨hlen, k, hk⟩ := Jordan.exists_rotation (m := (S₀.legs v₀).length)
    (n := (S.legs v).length) (x := fun i => (i : ℝ) - ((S₀.legs v₀).length - 1) / 2)
    (y := fun i => (i : ℝ) - ((S.legs v).length - 1) / 2)
    (strictMono_nat_of_lt_succ fun i => by simp) (strictMono_nat_of_lt_succ fun i => by simp) hψ
    (p := p) hq (by
      filter_upwards [eventually_mem_drawing_iff d₀ hx₀ hv₀,
        hψp.eventually (eventually_mem_drawing_iff d hx hv), hloc] with w h₁ h₂ h₃
      simp only [hdir]
      rw [← h₁, h₃.1, h₂])
  rw [hlen] at hk
  simp only [hdir] at hk
  have hlegs : (S.legs (S.turn^[k] v)).length = (S.legs v).length := by
    rw [legs_turn_iterate, List.length_rotate]
  have hrot {i : ℕ} {c : S.Colour} (hc : (S.legs (S.turn^[k] v))[i]? = some c) :
      i < (S.legs v).length ∧ (S.legs v)[(i + k) % (S.legs v).length]? = some c := by
    have hi : i < (S.legs v).length := hlegs ▸ (List.getElem?_eq_some_iff.1 hc).1
    rw [legs_turn_iterate, List.getElem?_rotate hi] at hc
    exact ⟨hi, hc⟩
  refine ⟨S.turn^[k] v, hlegs.trans hlen.symm, ⟨?_, fun i c hc => ?_⟩, fun i c hc c' hc' => ?_⟩
  · rw [hpp, hq]
    obtain ⟨m, hm⟩ := exists_turn_iterate_eq v k
    ext (a | a)
    · simp [view]
    · rw [inr_mem_view_point_iff d hx, hv]
      constructor
      · rintro ⟨v', e, i, rfl, -⟩
        obtain rfl := Piece.vertex.inj e
        refine ⟨i + m, ?_⟩
        rw [← Function.iterate_add_apply, add_assoc, Function.iterate_add_apply, hm]
      · rintro ⟨i, h⟩
        exact ⟨v, rfl, i + k, by rw [Function.iterate_add_apply, Sum.inr_injective h], .inl rfl⟩
  · obtain ⟨hi, hc⟩ := hrot hc
    rw [hlegs]
    have hsub : segment ℝ p (p + legDirection (S.legs v).length i) ⊆ drawing d₀.1 := fun w hw =>
      mem_drawing_of_mem_leg d₀ hx₀ hv₀ (List.getElem?_eq_getElem (hlen ▸ hi)) (hlen ▸ hw)
    have hψs : Tendsto ψ (𝓝[segment ℝ p (p + legDirection (S.legs v).length i)] p)
        (𝓝[drawing d.1] q) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hψp.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hk i hi] with w hw using mem_drawing_of_mem_leg d hx hv hc hw
    filter_upwards [nhdsWithin_mono p hsub hνp, hk i hi,
      hψs.eventually (eventually_view_vertex d hx hv)] with w h₁ h₂ h₃ hwp
    have hwq : ψ w ≠ q := fun e => hwp (ψ.injective (e.trans hq.symm))
    obtain ⟨i', c', hc', h₄, h₅⟩ := h₃.resolve_left hwq
    obtain rfl : i' = (i + k) % (S.legs v).length := by
      obtain ⟨h₆, -, h₇⟩ := mem_segment_legDirection_iff.1 h₂
      obtain ⟨-, -, h₈⟩ := mem_segment_legDirection_iff.1 h₄
      have h₉ : q.im < (ψ w).im := h₆.lt_of_ne fun e =>
        hwq (Complex.ext (by rw [h₇, e, sub_self, zero_mul, add_zero]) e.symm)
      rw [h₇, add_right_inj, mul_right_inj' (sub_pos.2 h₉).ne', sub_left_inj, Nat.cast_inj] at h₈
      exact h₈.symm
    obtain rfl : c' = c := Option.some_injective _ (hc'.symm.trans hc)
    rw [h₁, hq, h₅, Function.IsPeriodicPt.iterate_mod_apply (S.turn_iterate v),
      Function.iterate_add_apply]
  · obtain ⟨hi, hc⟩ := hrot hc
    rw [hlegs] at hc'
    obtain ⟨δ, hδ, hδ₁, hseg, hmono⟩ := exists_strictMonoOn hq (hk i hi)
    let γ (s : ℝ) : ℂ := p + s * legDirection (S.legs v).length i
    have hγ : Continuous γ := by fun_prop
    have hγi (s : ℝ) : (γ s).im = p.im + s := by simp [γ, legDirection]
    have hγG (s : ℝ) (hs : s ∈ Ioo 0 δ) : γ s ∈ drawing d₀.1 :=
      mem_drawing_of_mem_leg d₀ hx₀ hv₀ (List.getElem?_eq_getElem (hlen ▸ hi)) (by
        rw [hlen, segment_eq_image']
        exact ⟨s, ⟨hs.1.le, hs.2.le.trans hδ₁⟩, by simp [γ, hp]⟩)
    have hγ0 : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
      have := hγ.tendsto 0
      simp only [γ, ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h₁, ⟨h₂, h₃⟩, hs⟩ :=
      (hc'.and_eventually ((hγ0.eventually hloc).and (Ioo_mem_nhdsGT hδ))).exists
    have hlt {s' : ℝ} (hs' : s' ∈ Ioo s δ) : (ψ (γ s)).im < (ψ (γ s')).im :=
      hmono ⟨hs.1.le, hs.2.le⟩ ⟨(hs.1.trans hs'.1).le, hs'.2.le⟩ hs'.1
    have hne {s' : ℝ} (hs' : s' ∈ Ioo 0 δ) : ψ (γ s') ≠ q := fun e => by
      have := hmono (left_mem_Icc.2 hδ.le) ⟨hs'.1.le, hs'.2.le⟩ hs'.1
      simp only [ofReal_zero, zero_mul, add_zero, hq] at this
      exact this.ne (congrArg im e).symm
    have h₄ := exists_strandSet_of_mem_leg d hx hv hc (hseg s ⟨hs.1.le, hs.2.le⟩) (hne hs)
    have h₅ := eventually_view_eq d (fun l hl e => h₄.1 ⟨l, hl, e⟩)
      (List.getElem?_eq_some_iff.1 hx).1 h₄.2.1 h₄.2.2
    have hγs : Tendsto γ (𝓝[>] s) (𝓝[drawing d₀.1] (γ s)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hγ.tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hs.2] with s' hs' using hγG s' ⟨hs.1.trans hs'.1, hs'.2⟩
    have hψγ : Tendsto (ψ ∘ γ) (𝓝[>] s) (𝓝[drawing d.1] (ψ (γ s))) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨((ψ.continuous.comp hγ).tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hs.2] with s' hs'
      exact mem_drawing_of_mem_leg d hx hv hc (hseg s' ⟨(hs.1.trans hs'.1).le, hs'.2.le⟩)
    have hG := hγG s hs
    obtain ⟨s', ⟨⟨h₆, h₇⟩, h₈⟩, hs'⟩ :=
      (((hγs.eventually ((h₁.self_of_nhdsWithin hG).and (h₃ hG))).and (hψγ.eventually h₅)).and
        (Ioo_mem_nhdsGT hs.2)).exists
    have h₉ : .inl c' ∈ ν (γ s) (γ s') := by
      rw [h₆]
      exact .inl ⟨by rw [hγi, hγi]; linarith [hs'.1], rfl⟩
    rw [h₇, show view d.1 (ψ (γ s)) (ψ (γ s')) = _ from h₈] at h₉
    obtain ⟨-, e⟩ | ⟨h, -⟩ := h₉
    exacts [Sum.inl_injective e, absurd h (hlt hs').not_gt]

end Skein.PlanarWebSignature
