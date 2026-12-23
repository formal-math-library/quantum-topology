/-
The labels of a layered plane graph are those of a web.
-/
import Canon.Lemmas.Skein.Spider.Drawing.LabelledIsotopy
import Canon.Lemmas.Skein.Spider.Drawing.Recolour
import Canon.Lemmas.Skein.Spider.PlaneGraph.Vertex

/-!
# The labels of a layered plane graph

A labelled plane graph is drawn by layers, without its labels. Its strands have colours, which go on
beside the pieces, and its vertices have labels. So there is a web with the same layers whose labels
are those of the graph.

## Main results

* `Skein.PlanarWebSignature.exists_view_eq`
-/

open Complex Set Topology Filter

namespace Skein.PlanarWebSignature

open WebDrawing

/-- Two words with the same entries on the left and on the right. -/
theorem exists_common_ends {C : Type*} {u u' : List C} {a m m' b : ℕ} (h : u.length = a + m + b)
    (h' : u'.length = a + m' + b) (h₁ : ∀ i < a, u'[i]? = u[i]?)
    (h₂ : ∀ i < b, u'[a + m' + i]? = u[a + m + i]?) :
    ∃ l v v' r : List C, l.length = a ∧ v.length = m ∧ v'.length = m' ∧ r.length = b ∧
      u = l ++ v ++ r ∧ u' = l ++ v' ++ r := by
  refine ⟨u.take a, (u.drop a).take m, (u'.drop a).take m', u.drop (a + m), by simp; omega,
    by simp; omega, by simp; omega, by simp; omega, ?_, ?_⟩
  · rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
  · have e₁ : u.take a = u'.take a := List.ext_getElem? fun i => by
      simp only [List.getElem?_take]
      split_ifs with hi
      exacts [(h₁ i hi).symm, rfl]
    have e₂ : u.drop (a + m) = u'.drop (a + m') := List.ext_getElem? fun i => by
      simp only [List.getElem?_drop]
      rcases lt_or_ge i b with hi | hi
      · exact (h₂ i hi).symm
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [e₁, e₂, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

variable {S S₀ : PlanarWebSignature} {t : List S.Colour} {t₀ : List S₀.Colour}
  {ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)}

/-- The labels of a plane graph are those of a drawn web when they are so at the vertices and in the
middle of each strand. -/
theorem eventually_eq_view (d : S.Web [] t)
    (hE : ∀ z ∈ drawing d.1, z ∉ nodes d.1 → IsEdgePoint S.dual (drawing d.1) ν z)
    (hc : ∀ L ≤ d.1.length, ∀ i c, (levelWord [] d.1 L)[i]? = some c →
      HasColour S.dual (drawing d.1) ν im ((numbers d).mid (L, i)) c)
    (hv : ∀ j x v, d.1[j]? = some x → x.2.1 = .vertex v → IsVertexAt ν ((numbers d).point j) v)
    {z : ℂ} (hz : z ∈ drawing d.1) : ∀ᶠ w in 𝓝[drawing d.1] z, ν z w = view d.1 z w := by
  by_cases hzn : z ∈ nodes d.1
  · obtain ⟨j, x, v, hx, hxv, rfl⟩ := (mem_nodes_iff d).1 hzn
    obtain ⟨h₁, h₂⟩ := hv j x v hx hxv
    have h₃ : ∀ᶠ w in 𝓝[drawing d.1] (numbers d).point j, ∀ i ∈ {i | i < (S.legs v).length},
        w ∈ segment ℝ ((numbers d).point j)
          ((numbers d).point j + legDirection (S.legs v).length i) → w ≠ (numbers d).point j →
            ∀ c, (S.legs v)[i]? = some c →
              ν ((numbers d).point j) w = {.inl c, .inr (S.turn^[i] v)} := by
      refine nhdsWithin_le_nhds ((finite_lt_nat _).eventually_all.2 fun i hi => ?_)
      have hi := List.getElem?_eq_getElem hi
      filter_upwards [eventually_nhdsWithin_iff.1 (h₂ i _ hi)] with w hw h₃ h₄ c hc
      rw [hw h₃ h₄, Option.some_injective _ (hc.symm.trans hi)]
    filter_upwards [eventually_view_vertex d hx hxv, h₃] with w hw hw'
    by_cases hwp : w = (numbers d).point j
    · rw [hwp, h₁]
      ext (a | a)
      · simp [view]
      · rw [inr_mem_view_point_iff d hx, hxv]
        constructor
        · rintro ⟨i, e⟩
          exact ⟨v, rfl, i, Sum.inr_injective e, .inl rfl⟩
        · rintro ⟨v', e, i, rfl, -⟩
          exact ⟨i, by rw [Piece.vertex.inj e]⟩
    · obtain ⟨i, c, hc, hi, e⟩ := hw.resolve_left hwp
      rw [e, hw' i (List.getElem?_eq_some_iff.1 hc).1 hi hwp c hc]
  · obtain ⟨⟨L, i⟩, hx, hzs⟩ := (isGraph_numbers d).exists_strandSet
      ⟨drawing_eq d ▸ hz, nodes_eq d ▸ hzn⟩
    obtain ⟨A, hA, hAc, h₁, h₂, h₃⟩ := Numbers.exists_isPreconnected hx hzs
    rw [← drawing_eq] at hA
    have hAn : ∀ w ∈ A, w ∉ nodes d.1 := fun w hw hn => by
      obtain rfl | h := h₃ w hw
      · exact hzn hn
      · obtain ⟨j, x, v, hx, -, rfl⟩ := (mem_nodes_iff d).1 hn
        exact h ⟨j, (List.getElem?_eq_some_iff.1 hx).1, rfl⟩
    have hAE : ∀ w ∈ A, IsEdgePoint S.dual (drawing d.1) ν w ∧
        IsEdgePoint S.dual (drawing d.1) (view d.1) w := fun w hw =>
      ⟨hE w (hA hw) (hAn w hw), isEdgePoint d (hA hw) (hAn w hw)⟩
    refine (Meets.eventually_eq S.dual_dual (ψ := .refl ℂ) (image_id _) hAc hA hAE h₁ h₂ ?_).2
    obtain ⟨c, hci⟩ : ∃ c, (levelWord [] d.1 L)[i]? = some c :=
      ⟨_, List.getElem?_eq_getElem hx.2⟩
    have hm : (numbers d).mid (L, i) ∉ (numbers d).points :=
      Numbers.notMem_points (L := L) (by simp [Numbers.mid]) (by simp [Numbers.mid])
    refine (((hAE _ h₁).1.frequently_ne (hA h₁)).and_eventually
      (((hc L hx.1 i c hci).self_of_nhdsWithin (hA h₁)).and
        (eventually_view_eq d (fun j hj e => hm ⟨j, hj, e⟩) hx.1 hci
          (Numbers.mid_mem_strandSet hx)))).mono fun w h => ?_
    exact ⟨h.1, h.2.1.trans h.2.2.symm⟩

/-- **The labels of a layered plane graph** are those of a web with the same layers. -/
theorem exists_view_eq (d₀ : S₀.Web [] t₀)
    (h : ∀ z ∈ drawing d₀.1, IsWebPoint (drawing d₀.1) ν z)
    (hν : ∀ z ∈ drawing d₀.1, (ν z z).Nonempty ↔ z ∈ nodes d₀.1) :
    ∃ (t : List S.Colour) (d : S.Web [] t), drawing d.1 = drawing d₀.1 ∧
      ∀ z ∈ drawing d₀.1, ∀ᶠ w in 𝓝[drawing d₀.1] z, ν z w = view d.1 z w := by
  set W := numbers d₀ with hWd
  have hG : drawing d₀.1 = W.drawing := drawing_eq d₀
  have hτ : Function.Involutive S.dual := S.dual_dual
  have hW : W.drawing ⊆ {z | z.im ≤ 0} := fun z hz => im_nonpos_of_mem_drawing (hG ▸ hz)
  have hE : ∀ z ∈ W.drawing, z ∉ nodes d₀.1 → IsEdgePoint S.dual W.drawing ν z := by
    intro z hz hn
    rw [← hG] at hz ⊢
    exact (h z hz).isEdgePoint hz (not_nonempty_iff_eq_empty.1 fun h' => hn ((hν z hz).1 h'))
  have hE' : ∀ z ∈ W.drawing \ W.points, IsEdgePoint S.dual W.drawing ν z := fun z hz =>
    hE z hz.1 fun hn => hz.2 (by
      obtain ⟨j, x, v, hx, -, rfl⟩ := (mem_nodes_iff d₀).1 hn
      exact ⟨j, (List.getElem?_eq_some_iff.1 hx).1, rfl⟩)
  have hmid {L i : ℕ} (hx : (L, i) ∈ W.strandIndex) : W.mid (L, i) ∈ W.drawing \ W.points := by
    refine ⟨Numbers.strandSet_subset_drawing hx (Numbers.mid_mem_strandSet hx),
      Numbers.notMem_points (L := L) ?_ ?_⟩ <;> simp [Numbers.mid]
  -- the colours of the strands
  have hcol : ∀ L, ∃ u : List S.Colour, u.length = W.width L ∧ ∀ i c, u[i]? = some c →
      L ≤ W.length → HasColour S.dual W.drawing ν im (W.mid (L, i)) c := fun L => by
    by_cases hL : L ≤ W.length
    · choose c hc using fun i : Fin (W.width L) =>
        Numbers.exists_hasColour hτ hW (hmid ⟨hL, i.2⟩) (hE' _ (hmid ⟨hL, i.2⟩))
      refine ⟨List.ofFn c, List.length_ofFn, fun i c' hc' _ => ?_⟩
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc'
      simpa using hc ⟨i, by simpa using hi⟩
    · obtain ⟨L, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
      refine ⟨[], ?_, by simp⟩
      have : d₀.1[L]? = none := List.getElem?_eq_none (Nat.le_of_lt_succ (not_le.1 hL))
      simp [hWd, numbers, levelWord, this]
  choose w hw hwc using hcol
  -- the layers
  obtain ⟨d, hd, hdw, hdP⟩ := exists_recolour d₀ (w := w)
    (P := fun j y => (W.point j ∈ nodes d₀.1 → ∃ v, y.2.1 = .vertex v) ∧
      ∀ v, y.2.1 = .vertex v → IsVertexAt ν (W.point j) v)
    (List.eq_nil_of_length_eq_zero ((hw 0).trans W.width_zero)) fun j x hx => by
      have hj : j < W.length := (List.getElem?_eq_some_iff.1 hx).1
      have ha : W.left j = x.1.length := by simp [hWd, numbers, hx]
      have hb : W.right j = x.2.2.length := by simp [hWd, numbers, hx]
      have hl : W.lower j = x.2.1.dom.length := by simp [hWd, numbers, hx]
      have hu : W.upper j = x.2.1.cod.length := by simp [hWd, numbers, hx]
      have hwj := (hw j).trans (W.width_eq j hj)
      have hwj' := (hw (j + 1)).trans (W.width_succ j hj)
      rw [ha, hl, hb] at hwj
      rw [ha, hu, hb] at hwj'
      have hpG : W.point j ∈ W.drawing := ⟨j, hj, .inl rfl⟩
      have hnode (hn : W.point j ∈ nodes d₀.1) : ∃ v₀, x.2.1 = .vertex v₀ := by
        rw [nodes_eq] at hn
        obtain ⟨x', v₀, hx', hv₀⟩ := (Numbers.eq_of_mem_nodes hn rfl).1
        obtain rfl := Option.some_injective _ (hx.symm.trans hx')
        exact ⟨v₀, hv₀⟩
      have key {i i' : ℕ} (hi : i < (w j).length) (hi' : i' < (w (j + 1)).length)
          (h : merge (W.left j) (W.lower j) i = merge (W.left j) (W.upper j) i')
          (hne : merge (W.left j) (W.lower j) i ≠ W.left j) : (w (j + 1))[i']? = (w j)[i]? := by
        have e := List.getElem?_eq_getElem hi
        have e' := List.getElem?_eq_getElem hi'
        rw [e, e', Numbers.eq_of_merge hτ hW hE' hj (hw j ▸ hi) (hw (j + 1) ▸ hi') h hne
          (hwc j i _ e hj.le) (hwc (j + 1) i' _ e' hj)]
      obtain ⟨l, u, u', r, hll, hul, hul', hrl, e, e'⟩ := exists_common_ends
        (u := w j) (u' := w (j + 1)) (a := x.1.length) (m := x.2.1.dom.length)
        (m' := x.2.1.cod.length) (b := x.2.2.length) (by omega) (by omega)
        (fun i hi => key (by omega) (by omega) (by unfold merge; omega) (by unfold merge; omega))
        (fun i hi => key (by omega) (by omega) (by unfold merge; omega) (by unfold merge; omega))
      have he (hn : ∀ v₀, x.2.1 ≠ .vertex v₀) : IsEdgePoint S.dual W.drawing ν (W.point j) :=
        hE _ hpG fun h => (hnode h).elim hn
      have hget {L i : ℕ} {v : List S.Colour} {c : S.Colour} (hL : L ≤ W.length)
          (hv : w L = l ++ v ++ r) (hi : v[i]? = some c) :
          HasColour S.dual W.drawing ν im (W.mid (L, W.left j + i)) c := by
        refine hwc L _ c ?_ hL
        rw [hv, List.append_assoc, ha, ← hll, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1, hi]
      cases hp : x.2.1 with
      | cup c₀ =>
        rw [hp] at hl hu hul hul'
        obtain rfl := List.eq_nil_of_length_eq_zero hul
        obtain ⟨c, c', rfl⟩ := List.length_eq_two.1 hul'
        obtain rfl : c' = S.dual c := Numbers.eq_of_cup hτ hW hE' hj hl hu (he (by simp [hp]))
          (hget (i := 0) hj e' rfl) (hget (i := 1) hj e' rfl)
        exact ⟨(l, .cup c, r), ⟨hll, rfl, rfl, hrl⟩, ⟨e, e'⟩,
          fun hn => by simpa [hp] using hnode hn, by simp⟩
      | cap c₀ =>
        rw [hp] at hl hu hul hul'
        obtain rfl := List.eq_nil_of_length_eq_zero hul'
        obtain ⟨c, c', rfl⟩ := List.length_eq_two.1 hul
        obtain rfl : c' = S.dual c := Numbers.eq_of_cap hτ hW hE' hj hl hu (he (by simp [hp]))
          (hget (i := 0) hj.le e rfl) (hget (i := 1) hj.le e rfl)
        exact ⟨(l, .cap c, r), ⟨hll, rfl, rfl, hrl⟩, ⟨e, e'⟩,
          fun hn => by simpa [hp] using hnode hn, by simp⟩
      | vertex v₀ =>
        rw [hp] at hl hu hul hul'
        obtain rfl := List.eq_nil_of_length_eq_zero hul
        have hpn : W.point j ∈ nodes d₀.1 := (mem_nodes_iff d₀).2 ⟨j, x, v₀, hx, hp, rfl⟩
        obtain ⟨v, hv, hvp, hvc⟩ := IsWebPoint.exists_vertex d₀ hx hp (h _ (hG ▸ hpG))
          ((hν _ (hG ▸ hpG)).2 hpn)
        obtain rfl : u' = S.legs v := List.ext_getElem (hul'.trans hv.symm) fun i hi hi' => by
          have hi₀ : i < (S₀.legs v₀).length := hv ▸ hi'
          refine hvc i _ (List.getElem?_eq_getElem hi') _ (Eventually.frequently ?_)
          filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
          obtain ⟨h₁, -, h₂⟩ := exists_strandSet_of_mem_leg d₀ hx hp (List.getElem?_eq_getElem hi₀)
            (w := W.point j + s * legDirection (S₀.legs v₀).length i) (by
              rw [segment_eq_image']
              exact ⟨s, ⟨hs.1.le, hs.2.le⟩, by simp [hWd]⟩) (by
              have := hs.1.ne'
              simp [hWd, legDirection, Complex.ext_iff, this])
          rw [hv, hG]
          rw [← ha] at h₂
          have hi₁ : W.left j + i < W.width (j + 1) := by rw [W.width_succ j hj]; omega
          exact Numbers.hasColour_of_mem_strandSet hτ hW hE' ⟨hj, hi₁⟩
            (hget hj e' (List.getElem?_eq_getElem hi)) h₂ h₁
        exact ⟨(l, .vertex v, r), ⟨hll, rfl, hul', hrl⟩, ⟨e, e'⟩, fun _ => ⟨v, rfl⟩,
          fun v' hv' => Piece.vertex.inj hv' ▸ hvp⟩
  have hG' : drawing d.1 = drawing d₀.1 := by rw [drawing_eq, hd, drawing_eq]
  refine ⟨_, d, hG', fun z hz => hG' ▸ eventually_eq_view d (fun z hz hn => ?_)
    (fun L hL i c hi => ?_) (fun j x v hx hv => hd ▸ (hdP j x hx).2 v hv) (hG' ▸ hz)⟩
  · rw [hG'] at hz ⊢
    rw [hG] at hz ⊢
    refine hE z hz fun hn' => hn ?_
    obtain ⟨j, x, v, hx, -, rfl⟩ := (mem_nodes_iff d₀).1 hn'
    obtain ⟨y, hy⟩ : ∃ y, d.1[j]? = some y := ⟨_, List.getElem?_eq_getElem
      ((List.getElem?_eq_some_iff.1 hx).1.trans_eq (congrArg Numbers.length hd).symm)⟩
    obtain ⟨v', hv'⟩ := (hdP j y hy).1 hn'
    exact (mem_nodes_iff d).2 ⟨j, y, v', hy, hv', by rw [hd]⟩
  · have hL' := hL.trans_eq (congrArg Numbers.length hd)
    rw [hdw L hL'] at hi
    rw [hG', hd, hG]
    exact hwc L i c hi hL'

end Skein.PlanarWebSignature
