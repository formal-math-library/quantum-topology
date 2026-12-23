/-
Drawn webs with the same labels are isotopic.
-/
import Canon.Lemmas.Skein.Spider.CarriedWeb
import Canon.Lemmas.Skein.Spider.Drawing.CarriedFaces
import Canon.Lemmas.Skein.Spider.Drawing.CarriedStrands
import Canon.Lemmas.Skein.Spider.Drawing.CarriedSlices
import Canon.Lemmas.Skein.Spider.Drawing.Stars

/-!
# Webs with the same labelled drawing

When a homeomorphism of the plane that fixes the upper half plane carries one drawn web with its
labels onto another, the webs are isotopic: the colourings of their strands and gaps correspond, and
the labels of their vertices are turned as the corners are.

## Main results

* `Skein.WebDrawing.Numbers.IsGraph.exists_cornersCorrespond`: the corners at a vertex are shifted.
* `Skein.PlanarWebSignature.CarriesLabels.exists_turn`: the label of a vertex is turned.
* `Skein.PlanarWebSignature.CarriesLabels.isotopic`: webs with the same labelled drawing are
  isotopic.
* `Skein.PlanarWebSignature.isotopic_iff`: webs are isotopic exactly when a homeomorphism carries
  one drawing with its labels onto the other.
-/

open Complex Set Topology Filter ShadedPlanar PlanarSlices

namespace Skein.WebDrawing.Numbers

open PlanarWebSignature

variable {W W' : Numbers} {V V' : Set ℕ} {ψ : ℂ ≃ₜ ℂ}

/-- A point of a ray near its vertex lies on a leg. -/
theorem add_mul_exp_mem_segment (n : ℕ) (i : ℤ) (z : ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    z + r * exp (rayAngle n (legAngle n) i * I) ∈
      segment ℝ z (z + legDirection n (i % n).toNat) := by
  have h := Real.cos_arctan_pos ((i % n).toNat - ((n : ℝ) - 1) / 2)
  have h' := Real.cos_le_one (Real.arctan ((i % n).toNat - ((n : ℝ) - 1) / 2))
  rw [exp_rayAngle, legAngle, add_mul_exp_slopeAngle, mem_segment_legDirection_iff]
  refine ⟨by simp only; nlinarith [hr.1], by simp only; nlinarith [hr.1, hr.2], ?_⟩
  simp only
  ring

/-- **Homeomorphisms shift the corners at a vertex.** -/
theorem IsGraph.exists_cornersCorrespond (hW : W.IsGraph V) (hW' : W'.IsGraph V')
    (hψ : ∀ z, 0 ≤ z.im → ψ z = z) (hD : ψ '' W.drawing = W'.drawing)
    (hN : ψ '' W.nodes V = W'.nodes V') {j j' : ℕ} (hj : j < W.length) (hj' : j' < W'.length)
    (hV : j ∈ V) (hV' : j' ∈ V') (h : ψ (W.point j) = W'.point j') (hu : W.upper j = W'.upper j')
    (h0 : 0 < W.upper j) {p : ℂ → Prop} (hp : ∀ᶠ w in 𝓝[W.drawing] W.point j, p w) :
    ∃ a < W.upper j, W.CornersCorrespond W' V V' ψ a 0 j j' ∧ ∃ w ≠ W.point j, p w ∧
      w ∈ segment ℝ (W.point j) (W.point j + legDirection (W.upper j) 0) ∧
      ψ w ∈ segment ℝ (W'.point j') (W'.point j' + legDirection (W.upper j) a) := by
  have hl (W : Numbers) (V : Set ℕ) (hW : W.IsGraph V) (j : ℕ) (hj : j < W.length) (hV : j ∈ V) :
      W.lower j = 0 := (hW j hj).elim (fun h => h.2) fun h => absurd hV h.1
  have hs := isStarGerm_point hj (hl W V hW j hj hV) h0
  have hs' := isStarGerm_point hj' (hl W' V' hW' j' hj' hV') (hu ▸ h0)
  have hc := hW.seesComponents_point hj hV h0
  have hc' := hW'.seesComponents_point hj' hV' (hu ▸ h0)
  rw [← hu] at hs' hc'
  rw [← h] at hs' hc'
  obtain ⟨k, hk⟩ := SeesComponents.exists_shift hs hs' (isOrientationPreservingAt_of_fix hψ _) hD
    (by rw [image_sdiff ψ.injective, hD, hN]) (image_outside hψ hD) hc hc'
  -- points of the first leg
  have hp' : ∀ᶠ r : ℝ in 𝓝[>] 0,
      p (W.point j + r * exp (rayAngle (W.upper j) (legAngle (W.upper j)) 0 * I)) := by
    have ht : Tendsto (fun r : ℝ => W.point j +
        r * exp (rayAngle (W.upper j) (legAngle (W.upper j)) 0 * I)) (𝓝[>] 0) (𝓝 (W.point j)) := by
      refine ((Continuous.tendsto' ?_ 0 _ ?_)).mono_left nhdsWithin_le_nhds
      · fun_prop
      · simp
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.1 hp), hs.eventually_iff] with r hr hr'
    exact hr ((hr' _).2 (mem_range_self 0))
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨r, ⟨hψr, hpr⟩, hr⟩ := ((((hk 0).1.eventually (eventually_map.2 (h1.mono fun _ =>
    add_mul_exp_mem_segment (W.upper j) (0 + k) _))).and hp').and h1).exists
  have hn : (0 : ℤ) < W.upper j := by exact_mod_cast h0
  have ha : ((k % W.upper j).toNat : ℤ) = k % W.upper j :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
  have ha' := Int.emod_lt_of_pos k hn
  refine ⟨(k % W.upper j).toNat, by omega, ⟨hu, fun m hm m' hm' e => ?_, fun h => absurd h h0.ne'⟩,
    _, ?_, hpr, add_mul_exp_mem_segment _ 0 _ hr, ?_⟩
  · have e₁ : ((m : ℤ) % W.upper j).toNat = m := by
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    have e₂ : ((m + k) % W.upper j).toNat = m' := by
      have e' : ((k % W.upper j).toNat + m : ℤ) % W.upper j = m' % W.upper j := by
        exact_mod_cast congrArg (Nat.cast (R := ℤ)) (e.trans (by rw [zero_add]))
      rw [ha, Int.emod_add_emod, Int.emod_eq_of_lt (a := m') (by omega) (by omega)] at e'
      rw [add_comm, e', Int.toNat_natCast]
    have h₁ := (hk m).2.1
    have h₂ := (hk (m - 1)).2.2
    rw [sub_add_cancel, show (m : ℤ) - 1 + k + 1 = m + k by ring] at h₂
    rw [e₁, e₂] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · simp [hr.1.ne', exp_ne_zero]
  · rwa [zero_add, h] at hψr

/-- A homeomorphism carries the face around a vertex without legs. -/
theorem cornersCorrespond_zero (hψ : ∀ z, 0 ≤ z.im → ψ z = z) (hD : ψ '' W.drawing = W'.drawing)
    {j j' : ℕ} (hj : j < W.length) (hj' : j' < W'.length) (hl : W.lower j = 0)
    (hl' : W'.lower j' = 0) (hu : W.upper j = 0) (hu' : W'.upper j' = 0)
    (h : ψ (W.point j) = W'.point j') : W.CornersCorrespond W' V V' ψ 0 0 j j' := by
  refine ⟨hu.trans hu'.symm, fun m hm => absurd hm (by omega), fun _ => ?_⟩
  have ht : Tendsto ψ (𝓝[≠] W.point j) (𝓝[≠] W'.point j') :=
    h ▸ tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ψ.continuous.continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun w hw e => hw (ψ.injective e))
  obtain ⟨w, ⟨hw, e⟩, -, e'⟩ := ((eventually_face_eq hj hl hu).and
    (ht.eventually (eventually_face_eq hj' hl' hu'))).exists
  rw [← e, ← e', face, ψ.image_connectedComponentIn hw, image_outside hψ hD]

/-! ### The inverse homeomorphism -/

/-- The image under the inverse homeomorphism. -/
theorem symm_image_eq {A B : Set ℂ} (h : ψ '' A = B) : ψ.symm '' B = A := by
  rw [← h, ← ψ.preimage_symm, ψ.symm.image_preimage]

/-- The strands correspond in both directions. -/
theorem Corresponds.symm {s : Bool} {x x' : ℕ × ℕ} (h : W.Corresponds W' V V' ψ s x x') :
    W'.Corresponds W V' V ψ.symm s x' x := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨h₂, h₁, symm_image_eq h₃, ?_⟩
  cases s
  · exact ⟨symm_image_eq h₅, symm_image_eq h₄⟩
  · exact ⟨symm_image_eq h₄, symm_image_eq h₅⟩

/-- The corners correspond in both directions. -/
theorem CornersCorrespond.symm {a a' j j' : ℕ} (h : W.CornersCorrespond W' V V' ψ a a' j j') :
    W'.CornersCorrespond W V' V ψ.symm a' a j' j :=
  ⟨h.1.symm, fun m hm m' hm' e =>
    (h.2.1 m' (h.1 ▸ hm') m (h.1 ▸ hm) (h.1 ▸ e.symm)).imp symm_image_eq symm_image_eq,
    fun hu => symm_image_eq (h.2.2 (h.1.trans hu))⟩

/-! ### The vertices as discs -/

/-- The discs are the vertices. -/
theorem mem_discs_slices {ι : Type} {f : ℂ → ι} {i : ι} :
    i ∈ discs (W.slices V f) ↔ ∃ z ∈ W.nodes V, f z = i := by
  rw [mem_discs_iff]
  constructor
  · rintro ⟨j, hj, p, h⟩
    by_cases hV : j ∈ V
    · rw [getElem_slices_of_mem hj hV] at h
      exact ⟨_, ⟨j, length_slices (W := W) (V := V) (f := f) ▸ hj, hV, rfl⟩, (Slice.disc_inj.1 h).2⟩
    · rw [getElem_slices_of_notMem hj hV] at h
      split_ifs at h <;> cases h
  · rintro ⟨_, ⟨j, hj, hV, rfl⟩, rfl⟩
    exact ⟨j, length_slices.symm ▸ hj, _, getElem_slices_of_mem _ hV⟩

/-- Different pieces have different points. -/
theorem point_injective : Function.Injective W.point := fun j k h => by
  have e : W.height j + 1 = W.height k + 1 := congrArg im h
  have h' := add_right_cancel e
  exact le_antisymm (height_le_height.1 h'.le) (height_le_height.1 h'.ge)

/-- Different vertices are different discs. -/
theorem nodup_discs_slices {ι : Type} {f : ℂ → ι} (hf : f.Injective) :
    (discs (W.slices V f)).Nodup := by
  refine nodup_discs_iff.2 fun j k hj hk hjk p q i h₁ h₂ => ?_
  have key {j : ℕ} (hj : j < (W.slices V f).length) {p : ℕ} (h : (W.slices V f)[j] = .disc p i) :
      f (W.point j) = i := by
    by_cases hV : j ∈ V
    · rw [getElem_slices_of_mem hj hV] at h
      exact (Slice.disc_inj.1 h).2
    · rw [getElem_slices_of_notMem hj hV] at h
      split_ifs at h <;> cases h
  exact hjk.ne (point_injective (hf ((key hj h₁).trans (key hk h₂).symm)))

end Skein.WebDrawing.Numbers

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {t : List S.Colour} {d d' : S.Web [] t} {ψ : ℂ ≃ₜ ℂ}

/-- **Homeomorphisms that carry the labels turn the vertices.** -/
theorem CarriesLabels.exists_turn (h : CarriesLabels ψ d.1 d'.1) {j j' : ℕ} {x x' : S.Layer}
    {v v' : S.Vertex} (hx : d.1[j]? = some x) (hx' : d'.1[j']? = some x') (hv : x.2.1 = .vertex v)
    (hv' : x'.2.1 = .vertex v') (e : ψ ((numbers d).point j) = (numbers d').point j') :
    ∃ a ≤ (S.legs v').length, v = S.turn^[a] v' ∧ (numbers d).CornersCorrespond (numbers d')
      (vertexLayers d.1) (vertexLayers d'.1) ψ a 0 j j' := by
  have hj := (List.getElem?_eq_some_iff.1 hx).1
  have hj' := (List.getElem?_eq_some_iff.1 hx').1
  have hz : (numbers d).point j ∈ drawing d.1 := by
    rw [drawing_eq]
    exact ⟨j, hj, .inl rfl⟩
  have hD : ψ '' (numbers d).drawing = (numbers d').drawing := by
    rw [← drawing_eq, ← drawing_eq, h.image_drawing]
  have hN : ψ '' (numbers d).nodes (vertexLayers d.1) = (numbers d').nodes (vertexLayers d'.1) := by
    rw [← nodes_eq, ← nodes_eq, h.image_nodes]
  -- the label of the vertex that one sees along a leg
  have key (w : ℂ)
      (hw : view d.1 ((numbers d).point j) w = view d'.1 (ψ ((numbers d).point j)) (ψ w)) (i : ℕ)
      (hi : w = (numbers d).point j ∨ i < (S.legs v).length ∧ w ∈ segment ℝ ((numbers d).point j)
        ((numbers d).point j + legDirection (S.legs v).length i)) :
      ∃ i', S.turn^[i] v = S.turn^[i'] v' ∧ (w = (numbers d).point j ∨ i' < (S.legs v').length ∧
        ψ w ∈ segment ℝ ((numbers d').point j') ((numbers d').point j' +
          legDirection (S.legs v').length i')) := by
    have h₁ := (inr_mem_view_point_iff d hx).2 ⟨v, hv, i, rfl, hi⟩
    rw [hw, e] at h₁
    obtain ⟨v'', hv'', i', e', hi'⟩ := (inr_mem_view_point_iff d' hx').1 h₁
    obtain rfl : v' = v'' := by simpa using hv'.symm.trans hv''
    rw [← e, ψ.injective.eq_iff] at hi'
    rw [← e]
    exact ⟨i', e', hi'⟩
  obtain ⟨i, hi, -⟩ := key _ ((h.view_eq _ hz).self_of_nhdsWithin hz) 0 (.inl rfl)
  have hl : (S.legs v).length = (S.legs v').length := by
    rw [show v = S.turn^[i] v' from hi, legs_turn_iterate, List.length_rotate]
  have hu : (numbers d).upper j = (S.legs v).length := by simp [numbers, hx, hv, Piece.cod]
  have hu' : (numbers d').upper j' = (S.legs v).length := by
    simp [numbers, hx', hv', Piece.cod, hl]
  rcases Nat.eq_zero_or_pos (S.legs v).length with h0 | h0
  · have hv₀ : S.turn v' = v' := (S.turn_orbit v').resolve_right fun h =>
      h.1 (List.length_eq_zero_iff.1 (hl.symm.trans h0))
    refine ⟨0, Nat.zero_le _, hi.trans (Function.iterate_fixed hv₀ i),
      Numbers.cornersCorrespond_zero h.fix hD hj hj' ?_ ?_ (hu.trans h0) (hu'.trans h0) e⟩
    · simp [numbers, hx, hv, Piece.dom]
    · simp [numbers, hx', hv', Piece.dom]
  · obtain ⟨a, ha, hc, w, hne, hw, hw₁, hw₂⟩ := (isGraph_numbers d).exists_cornersCorrespond
      (isGraph_numbers d') h.fix hD hN hj hj' ⟨x, v, hx, hv⟩ ⟨x', v', hx', hv'⟩ e
      (hu.trans hu'.symm) (hu ▸ h0) (drawing_eq d ▸ h.view_eq _ hz)
    rw [hu] at ha hw₁ hw₂
    obtain ⟨i, hi, hi'⟩ := key w hw 0 (.inr ⟨h0, hw₁⟩)
    obtain ⟨hi₁, hi₂⟩ := hi'.resolve_left hne
    refine ⟨a, by omega, ?_, hc⟩
    obtain rfl : i = a := by
      rw [mem_segment_legDirection_iff] at hi₂ hw₂
      rw [← hl] at hi₂
      by_contra hia
      have hia : (i : ℝ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hia)
      have h₀ : (ψ w).im - ((numbers d').point j').im = 0 := by
        refine (mul_eq_zero.1 (?_ : _ * ((i : ℝ) - a) = 0)).resolve_right hia
        linarith [hi₂.2.2, hw₂.2.2]
      refine hne (ψ.injective (e ▸ Complex.ext ?_ (sub_eq_zero.1 h₀)))
      rw [hi₂.2.2, h₀, zero_mul, add_zero]
    exact hi

/-- A web lies over the list of its slices. -/
theorem isOver_slices {ι : Type} (d : S.Web [] t) {f : ℂ → ι} {P : ι → S.Piece}
    (h : ∀ j x v, d.1[j]? = some x → x.2.1 = .vertex v → P (f ((numbers d).point j)) = .vertex v) :
    IsOver P ((numbers d).slices (vertexLayers d.1) f) (slicesOf d.1) := by
  refine List.forall₂_iff_get.2 ⟨Numbers.length_slices.trans (List.length_map _).symm,
    fun j hj hj' => ?_⟩
  have hj₀ : j < d.1.length := by simpa [slicesOf] using hj'
  obtain ⟨x, hx⟩ : ∃ x, d.1[j]? = some x := ⟨_, List.getElem?_eq_getElem hj₀⟩
  have hx' : d.1[j] = x := (List.getElem?_eq_some_iff.1 hx).2
  have hl : (numbers d).left j = x.1.length := by simp [numbers, hx]
  have hV : j ∈ vertexLayers d.1 ↔ ∃ v, x.2.1 = .vertex v := by
    refine ⟨fun ⟨y, v, hy, hv⟩ => ⟨v, ?_⟩, fun ⟨v, hv⟩ => ⟨x, v, hx, hv⟩⟩
    rwa [← Option.some_injective _ (hy.symm.trans hx)]
  simp only [List.get_eq_getElem, slicesOf, List.getElem_map, hx']
  rcases e : x.2.1 with c | c | v
  · rw [Numbers.getElem_slices_of_notMem hj (by simp [hV, e]),
      if_pos (by simp [numbers, hx, e, Piece.cod])]
    exact ⟨hl.symm, c, rfl⟩
  · rw [Numbers.getElem_slices_of_notMem hj (by simp [hV, e]),
      if_neg (by simp [numbers, hx, e, Piece.cod])]
    exact ⟨hl.symm, c, rfl⟩
  · rw [Numbers.getElem_slices_of_mem hj (hV.2 ⟨v, e⟩)]
    exact ⟨hl.symm, (h j x v hx e).symm⟩

/-- **Webs with the same labelled drawing are isotopic.** -/
theorem CarriesLabels.isotopic (h : CarriesLabels ψ d.1 d'.1) : Isotopic d d' := by
  by_cases h₀ : ∃ y : S.Piece, y.dom = []
  swap
  · -- there are no pieces
    have h₁ : IsEmpty S.Piece := ⟨fun y => h₀ <| match y with
      | .cup c => ⟨.cup c, rfl⟩
      | .cap c => ⟨.cup c, rfl⟩
      | .vertex v => ⟨.vertex v, rfl⟩⟩
    have h₂ (d : List S.Layer) : d = [] := List.eq_nil_iff_forall_not_mem.2 fun x => h₁.elim x.2.1
    obtain rfl : d = d' := Subtype.ext ((h₂ d.1).trans (h₂ d'.1).symm)
    exact .refl _
  obtain ⟨y₀, hy₀⟩ := h₀
  have hD : ψ '' (numbers d).drawing = (numbers d').drawing := by
    rw [← drawing_eq, ← drawing_eq, h.image_drawing]
  have hN : ψ '' (numbers d).nodes (vertexLayers d.1) = (numbers d').nodes (vertexLayers d'.1) := by
    rw [← nodes_eq, ← nodes_eq, h.image_nodes]
  -- the pieces at the points
  have key (z : ℂ) : ∃ (a : ℕ) (y : S.Piece), y.dom = [] ∧ a ≤ y.cod.length ∧
      ∀ j j' x x' v v', d.1[j]? = some x → d'.1[j']? = some x' → x.2.1 = .vertex v →
        x'.2.1 = .vertex v' → (numbers d).point j = z → (numbers d').point j' = ψ z →
          y = .vertex v' ∧ Piece.turn^[a] y = .vertex v ∧ (numbers d).CornersCorrespond (numbers d')
            (vertexLayers d.1) (vertexLayers d'.1) ψ a 0 j j' := by
    by_cases hz : z ∈ nodes d.1
    · obtain ⟨j, x, v, hx, hv, e⟩ := (mem_nodes_iff d).1 hz
      obtain ⟨j', x', v', hx', hv', e'⟩ := (mem_nodes_iff d').1
        (h.image_nodes ▸ mem_image_of_mem ψ hz)
      obtain ⟨a, ha, hav, hc⟩ := h.exists_turn hx hx' hv hv' (e ▸ e')
      refine ⟨a, .vertex v', rfl, ha, fun j₁ j₁' x₁ x₁' v₁ v₁' hx₁ hx₁' hv₁ hv₁' e₁ e₁' => ?_⟩
      obtain rfl := Numbers.point_injective (e₁.trans e)
      obtain rfl := Numbers.point_injective (e₁'.trans e')
      obtain rfl := Option.some_injective _ (hx₁.symm.trans hx)
      obtain rfl := Option.some_injective _ (hx₁'.symm.trans hx')
      obtain rfl : v₁ = v := by simpa using hv₁.symm.trans hv
      obtain rfl : v₁' = v' := by simpa using hv₁'.symm.trans hv'
      exact ⟨rfl, by rw [Piece.turn_iterate_vertex, ← hav], hc⟩
    · exact ⟨0, y₀, hy₀, Nat.zero_le _, fun j j' x x' v v' hx _ hv _ e =>
        absurd ((mem_nodes_iff d).2 ⟨j, x, v, hx, hv, e.symm⟩) hz⟩
  choose ρ P hP hρ hv using key
  -- the vertices correspond
  have h₁ : ∀ j x v, d.1[j]? = some x → x.2.1 = .vertex v → ∃ j' x' v', d'.1[j']? = some x' ∧
      x'.2.1 = .vertex v' ∧ (numbers d').point j' = ψ ((numbers d).point j) := by
    intro j x v hx hv
    obtain ⟨j', x', v', hx', hv', e⟩ := (mem_nodes_iff d').1
      (h.image_nodes ▸ mem_image_of_mem ψ ((mem_nodes_iff d).2 ⟨j, x, v, hx, hv, rfl⟩))
    exact ⟨j', x', v', hx', hv', e.symm⟩
  have h₂ : ∀ j' x' v', d'.1[j']? = some x' → x'.2.1 = .vertex v' → ∃ j x v, d.1[j]? = some x ∧
      x.2.1 = .vertex v ∧ (numbers d').point j' = ψ ((numbers d).point j) := by
    intro j' x' v' hx' hv'
    obtain ⟨z, hz, e⟩ := h.image_nodes.symm ▸ (mem_nodes_iff d').2 ⟨j', x', v', hx', hv', rfl⟩
    obtain ⟨j, x, v, hx, hv, rfl⟩ := (mem_nodes_iff d).1 hz
    exact ⟨j, x, v, hx, hv, e.symm⟩
  have hw : (numbers d).width (numbers d).length = (numbers d').width (numbers d').length := by
    simp only [numbers, levelWord_length d.2, levelWord_length d'.2]
  have hν : ∀ j < (numbers d).length, j ∈ vertexLayers d.1 →
      (P ((numbers d).point j)).cod.length = (numbers d).upper j := by
    intro j _ ⟨x, v, hx, hv'⟩
    obtain ⟨j', x', v', hx', hv'', e⟩ := h₁ j x v hx hv'
    obtain ⟨e₁, -, e₂⟩ := hv _ j j' x x' v v' hx hx' hv' hv'' rfl e
    rw [e₁, e₂.1]
    simp [numbers, hx', hv'']
  have hν' : ∀ j < (numbers d').length, j ∈ vertexLayers d'.1 →
      (P (ψ.symm ((numbers d').point j))).cod.length = (numbers d').upper j := by
    intro j' _ ⟨x', v', hx', hv'⟩
    obtain ⟨j, x, v, hx, hv'', e⟩ := h₂ j' x' v' hx' hv'
    rw [e, ψ.symm_apply_apply, (hv _ j j' x x' v v' hx hx' hv'' hv' rfl e).1]
    simp [numbers, hx', hv']
  let R (s : Bool) (x x' : ℕ × ℕ) : Prop :=
    (numbers d).Corresponds (numbers d') (vertexLayers d.1) (vertexLayers d'.1) ψ s x x' ∧
      (levelWord [] d'.1 x'.1)[x'.2]? = bif s then (levelWord [] d.1 x.1)[x.2]? else
        ((levelWord [] d.1 x.1)[x.2]?).map S.dual
  refine isotopic_of_carries (X := (numbers d).slices (vertexLayers d.1) id)
    (X' := (numbers d').slices (vertexLayers d'.1) ψ.symm) (P := fun z => Piece.turn^[ρ z] (P z))
    (R := R) (isOver_slices d fun j x v hx hv' => ?_) (isOver_slices d' fun j' x' v' hx' hv' => ?_)
    (Numbers.nodup_discs_slices Function.injective_id)
    (Numbers.nodup_discs_slices ψ.symm.injective) (fun i => ?_) hP hρ (fun _ => rfl) ?_ ?_
    fun s x x' h => h.2
  · obtain ⟨j', x', v', hx', hv'', e⟩ := h₁ j x v hx hv'
    exact (hv _ j j' x x' v v' hx hx' hv' hv'' rfl e).2.1
  · obtain ⟨j, x, v, hx, hv'', e⟩ := h₂ j' x' v' hx' hv'
    rw [e, ψ.symm_apply_apply]
    exact (hv _ j j' x x' v v' hx hx' hv'' hv' rfl e).1
  · rw [Numbers.mem_discs_slices, Numbers.mem_discs_slices, ← hN]
    simp
  · exact Numbers.carries_slices (f := id) (isGraph_numbers d) (isGraph_numbers d') h.fix hD hN hw
      hν hρ (fun _ => Nat.zero_le _) (fun j' _ ⟨x', v', hx', hv'⟩ => by
        obtain ⟨j, x, v, hx, hv'', e⟩ := h₂ j' x' v' hx' hv'
        exact ⟨j, (List.getElem?_eq_some_iff.1 hx).1, ⟨x, v, hx, hv''⟩, e.symm,
          (hv _ j j' x x' v v' hx hx' hv'' hv' rfl e).2.2⟩)
      (fun s x x' h => h.1) fun x' hx' => h.exists_corresponds hx'
  · have e : ψ.symm ∘ ψ.symm.symm = id := funext ψ.symm_apply_apply
    have key := Numbers.carries_slices (f := ψ.symm) (ρ := fun _ => 0) (ρ' := ρ)
      (R := fun s => flip (R s)) (isGraph_numbers d') (isGraph_numbers d) h.symm.fix
      (Numbers.symm_image_eq hD) (Numbers.symm_image_eq hN) hw.symm hν' (fun _ => Nat.zero_le _) hρ
      (fun j _ ⟨x, v, hx, hv'⟩ => by
        obtain ⟨j', x', v', hx', hv'', e⟩ := h₁ j x v hx hv'
        refine ⟨j', (List.getElem?_eq_some_iff.1 hx').1, ⟨x', v', hx', hv''⟩, ?_, ?_⟩
        · rw [e, ψ.symm_apply_apply]
        · rw [e, ψ.symm_apply_apply]
          exact (hv _ j j' x x' v v' hx hx' hv' hv'' rfl e).2.2.symm)
      (fun s x x' h => h.1.symm) fun x hx => by
        obtain ⟨s, x', h₃, h₄⟩ := h.symm.exists_corresponds hx
        refine ⟨s, x', h₃.symm, ?_⟩
        cases s
        · rw [h₄]
          simp [Function.comp_def, S.dual_dual]
        · exact h₄.symm
    rwa [e] at key

/-- **Isotopy of webs is that of drawings**: two webs are isotopic exactly when a homeomorphism of
the plane that fixes the upper half plane carries one drawing with its labels onto the other. -/
theorem isotopic_iff : Isotopic d d' ↔ ∃ ψ : ℂ ≃ₜ ℂ, CarriesLabels ψ d.1 d'.1 :=
  ⟨fun h => h.exists_carriesLabels, fun ⟨_, h⟩ => h.isotopic⟩

end Skein.PlanarWebSignature
