/-
Isotopic webs have drawings that a homeomorphism carries onto each other with their labels.
-/
import Canon.Lemmas.Skein.Spider.Drawing.CarriedEdges
import Canon.Lemmas.Skein.Spider.Drawing.CarriedLayers
import Canon.Lemmas.Skein.Spider.Drawing.Moves

/-!
# Labelled drawings of isotopic webs

Each of the moves that generate the isotopy of layered webs carries the drawing of a web with its
labels onto that of the moved web, since in one of the two drawings each edge reaches the top or the
part below the layers that change.

## Main definitions

* `Skein.PlanarWebSignature.Reaches`: the edges reach the top or the part below some layers.

## Main results

* `Skein.PlanarWebSignature.Isotopic.exists_carriesLabels`: isotopic webs have the same labelled
  drawing.
-/

open Complex Set Topology

namespace Skein.WebDrawing.Numbers

variable {W : Numbers} {V : Set ℕ}

/-- Each edge has a point at the top or below `K` upper layers when the strands between these layers
belong to edges of other strands. -/
theorem IsGraph.exists_mem_edge (hW : W.IsGraph V) {K : ℕ}
    (H : ∀ L i, L < W.length → W.length < L + K → i < W.width L → ∃ y ∈ W.strandIndex,
      W.component V (L, i) = W.component V y ∧ (y.1 = W.length ∨ y.1 + K ≤ W.length))
    {z : ℂ} (hz : z ∈ W.drawing \ W.nodes V) :
    ∃ a ∈ connectedComponentIn (W.drawing \ W.nodes V) z, a.im = 0 ∨ a.im < -2 * K - 1 / 2 := by
  obtain ⟨x, hx, hzx⟩ := hW.exists_strandSet hz
  have hzx' : W.component V x = connectedComponentIn (W.drawing \ W.nodes V) z :=
    connectedComponentIn_eq (hW.mem_component hx hzx hz.2)
  obtain ⟨y, hy, e, h⟩ : ∃ y ∈ W.strandIndex, W.component V x = W.component V y ∧
      (y.1 = W.length ∨ y.1 + K ≤ W.length) := by
    by_cases h : x.1 = W.length ∨ x.1 + K ≤ W.length
    · exact ⟨x, hx, rfl, h⟩
    · have := hx.1
      exact H x.1 x.2 (by omega) (by omega) hx.2
  rw [← hzx', e]
  rcases h with h | h
  · exact ⟨W.mid y, mem_connectedComponentIn (mid_mem_diff hy), .inl (by simp [mid, h, height])⟩
  · have hN : W.height y.1 ≤ -2 * K := by
      have : (y.1 : ℝ) + K ≤ W.length := by exact_mod_cast h
      simp only [height]
      linarith
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    refine ⟨⟨W.strand y.1 y.2 (-3 / 4), W.height y.1 - 3 / 4⟩,
      hW.mem_component hy ((mem_strandSet_iff hy.2).2 ?_) ?_, .inr ?_⟩
    · have h' : W.height y.1 - 3 / 4 - W.height y.1 = -3 / 4 := by ring
      dsimp only
      rw [h']
      exact ⟨by linarith, by norm_num, by norm_num, rfl⟩
    · rintro ⟨j, -, -, h'⟩
      have him : W.height y.1 - 3 / 4 = W.height j + 1 := congrArg Complex.im h'
      have h₁ : W.height j < W.height y.1 := by linarith
      have h₂ : W.height y.1 < W.height (j + 1) := by rw [height_succ]; linarith
      rw [height_lt_height] at h₁ h₂
      omega
    · dsimp only
      linarith

/-- Between two pieces side by side each strand goes on upwards or downwards. -/
theorem IsGraph.exists_component_eq (hW : W.IsGraph V) {j : ℕ} (hj : j + 2 = W.length)
    (h : W.left j + W.upper j ≤ W.left (j + 1)) (L i : ℕ) (hL : L < W.length)
    (hL' : W.length < L + 2) (hi : i < W.width L) : ∃ y ∈ W.strandIndex,
      W.component V (L, i) = W.component V y ∧ (y.1 = W.length ∨ y.1 + 2 ≤ W.length) := by
  obtain rfl : L = j + 1 := by omega
  have h₁ := W.width_eq j (by omega)
  have h₂ := W.width_succ j (by omega)
  have h₃ := W.width_eq (j + 1) (by omega)
  have h₄ := W.width_succ (j + 1) (by omega)
  rcases lt_or_ge i (W.left (j + 1)) with hlt | hge
  · refine ⟨(j + 1 + 1, i), ⟨by simp only; omega, by simp only; omega⟩,
      ((goesOn_component hW (j + 1) (by omega)).1 i hlt).symm, .inl (by simp only; omega)⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show W.upper j ≤ i by omega)
    exact ⟨(j, r + W.lower j), ⟨by simp only; omega, by simp only; omega⟩,
      (goesOn_component hW j (by omega)).2.1 r (by omega), .inr (by simp only; omega)⟩

end Skein.WebDrawing.Numbers

namespace Skein.PlanarWebSignature

open WebDrawing PresentedBicategory

variable {S : PlanarWebSignature} {t : List S.Colour}

/-- The numbers of the layers with vertices. -/
def vertexLayers (d : List S.Layer) : Set ℕ := {j | ∃ x v, d[j]? = some x ∧ x.2.1 = .vertex v}

/-- The pieces of a web are vertices, cups and caps. -/
theorem isGraph_numbers (d : S.Web [] t) : (numbers d).IsGraph (vertexLayers d.1) := by
  intro j hj
  have hx := List.getElem?_eq_getElem (l := d.1) hj
  obtain ⟨x, hx⟩ : ∃ x, d.1[j]? = some x := ⟨_, hx⟩
  rcases e : x.2.1 with c | c | v
  · refine .inr ⟨?_, .inl ⟨?_, ?_⟩⟩
    · rintro ⟨y, v, hy, hv⟩
      obtain rfl := Option.some_injective _ (hx.symm.trans hy)
      simp [e] at hv
    · simp [numbers, hx, e, Piece.dom]
    · simp [numbers, hx, e, Piece.cod]
  · refine .inr ⟨?_, .inr ⟨?_, ?_⟩⟩
    · rintro ⟨y, v, hy, hv⟩
      obtain rfl := Option.some_injective _ (hx.symm.trans hy)
      simp [e] at hv
    · simp [numbers, hx, e, Piece.dom]
    · simp [numbers, hx, e, Piece.cod]
  · refine .inl ⟨⟨x, v, hx, e⟩, ?_⟩
    simp [numbers, hx, e, Piece.dom]

/-- The vertices of a drawn web. -/
theorem nodes_eq (d : S.Web [] t) : nodes d.1 = (numbers d).nodes (vertexLayers d.1) := by
  ext z
  rw [mem_nodes_iff]
  constructor
  · rintro ⟨j, x, v, hx, hv, rfl⟩
    exact ⟨j, (List.getElem?_eq_some_iff.1 hx).1, ⟨x, v, hx, hv⟩, rfl⟩
  · rintro ⟨j, -, ⟨x, v, hx, hv⟩, rfl⟩
    exact ⟨j, x, v, hx, hv, rfl⟩

/-- The vertices of a web with further layers on top. -/
theorem mem_labels_append {d e : List S.Layer} {T : ℂ × S.Vertex} :
    T ∈ labels (d ++ e) ↔ (T.1 + 2 * e.length * I, T.2) ∈ labels d ∨ T ∈ labels e := by
  induction e using List.reverseRecOn generalizing T with
  | nil => simp [labels]
  | append_singleton e x ih =>
    rw [← List.append_assoc, mem_labels_concat, mem_labels_concat, ← or_assoc]
    refine or_congr_left (ih.trans (or_congr_left (iff_of_eq ?_)))
    congr 2
    simp
    ring

/-- The vertices lie below the top. -/
theorem im_le_of_mem_labels {d : List S.Layer} {T : ℂ × S.Vertex} (h : T ∈ labels d) :
    T.1.im ≤ -1 := by
  induction d using List.reverseRecOn generalizing T with
  | nil => exact h.elim
  | append_singleton d x ih =>
    obtain h | ⟨-, h⟩ := mem_labels_concat.1 h
    · have := ih h
      simp at this
      linarith
    · simp [h, piecePoint]

/-- The points of the vertices. -/
theorem mem_nodes_iff_exists_labels (d : S.Web [] t) {z : ℂ} :
    z ∈ nodes d.1 ↔ ∃ v, (z, v) ∈ labels d.1 := by
  simp only [mem_nodes_iff, mem_labels_iff]
  constructor
  · rintro ⟨j, x, v, h⟩
    exact ⟨v, j, x, h⟩
  · rintro ⟨v, j, x, h⟩
    exact ⟨j, x, v, h⟩

/-- Each edge of a drawn web has a point at the top or below `K` upper layers. -/
def Reaches (d : S.Web [] t) (K : ℕ) : Prop :=
  ∀ z ∈ drawing d.1 \ nodes d.1, ∃ a ∈ connectedComponentIn (drawing d.1 \ nodes d.1) z,
    a.im = 0 ∨ a.im < -2 * K - 1 / 2

namespace CarriesMove

variable {ψ : ℂ ≃ₜ ℂ} {below x y : List S.Layer} {d d' : S.Web [] t}

/-- Below the layers that change the labels are carried. -/
theorem eventually_view_eq (h : CarriesMove ψ below x y) {z : ℂ}
    (hz : z.im < -2 * x.length - 1 / 2) :
    ∀ᶠ w in 𝓝 z, view (below ++ x) z w = view (below ++ y) (ψ z) (ψ w) := by
  filter_upwards [continuous_im.continuousAt.eventually_lt_const hz] with w hw
  rw [h.eq_add z hz.le, h.eq_add w hw.le, view_append _ _ (by linarith),
    view_append _ _ (by simp; linarith)]
  congr 1 <;> ring

/-- The vertices are carried onto the vertices. -/
theorem image_nodes (h : CarriesMove ψ below x y) (hd : d.1 = below ++ x)
    (hd' : d'.1 = below ++ y) : ψ '' nodes d.1 = nodes d'.1 := by
  ext z'
  simp only [mem_image, mem_nodes_iff_exists_labels]
  simp only [hd, hd', mem_labels_append]
  constructor
  · rintro ⟨z, ⟨v, hv | hv⟩, rfl⟩
    · have := im_le_of_mem_labels hv
      simp at this
      refine ⟨v, .inl ?_⟩
      rw [h.eq_add z (by linarith)]
      convert hv using 2
      ring
    · obtain ⟨k, hk, -⟩ := h.vertex _ hv
      exact ⟨_, .inr hk⟩
  · rintro ⟨v, hv | hv⟩
    · have := im_le_of_mem_labels hv
      simp at this
      refine ⟨z' - 2 * (x.length - y.length) * I, ⟨v, .inl ?_⟩, ?_⟩
      · convert hv using 2
        ring
      · rw [h.eq_add _ (by simp; linarith), sub_add_cancel]
    · obtain ⟨T, hT, rfl⟩ := h.exists_vertex _ hv
      exact ⟨T.1, ⟨T.2, .inr hT⟩, rfl⟩

/-- The labels at the vertices are carried. -/
theorem eventually_view_eq_of_mem_nodes (h : CarriesMove ψ below x y) (hd : d.1 = below ++ x)
    (hd' : d'.1 = below ++ y) {z : ℂ} (hz : z ∈ nodes d.1) :
    ∀ᶠ w in 𝓝[drawing d.1] z, view d.1 z w = view d'.1 (ψ z) (ψ w) := by
  have hψ : ψ '' drawing d.1 = drawing d'.1 := by rw [hd, hd', h.image_drawing]
  obtain ⟨v, hv⟩ := (mem_nodes_iff_exists_labels d).1 hz
  rw [hd, mem_labels_append] at hv
  rcases hv with hv | hv
  · have := im_le_of_mem_labels hv
    simp at this
    rw [hd, hd']
    exact nhdsWithin_le_nhds (h.eventually_view_eq (by linarith))
  · obtain ⟨k, hk, -, hlegs⟩ := h.vertex _ hv
    obtain ⟨j, x₀, hx₀, hv₀, hj⟩ := (mem_labels_iff d).1 (hd ▸ mem_labels_append.2 (.inr hv))
    obtain ⟨j', x₁, hx₁, hv₁, hj'⟩ := (mem_labels_iff d').1 (hd' ▸ mem_labels_append.2 (.inr hk))
    simp only at hj hj' hlegs
    subst hj
    rw [hj'] at hlegs
    exact eventually_view_eq_of_legs hψ hx₀ hx₁ hv₀ hv₁ hj' hlegs

/-- The labels are carried when, in one of the two drawings, each edge has a point at the top or
below the layers that change. -/
theorem carriesLabels (h : CarriesMove ψ below x y) (hd : d.1 = below ++ x)
    (hd' : d'.1 = below ++ y) (he : Reaches d x.length ∨ Reaches d' y.length) :
    CarriesLabels ψ d.1 d'.1 := by
  have hψ : ψ '' drawing d.1 = drawing d'.1 := by rw [hd, hd', h.image_drawing]
  have hn := h.image_nodes hd hd'
  refine carriesLabels_of_edges h.fix hψ hn
    (fun z hz => h.eventually_view_eq_of_mem_nodes hd hd' hz) fun z hz => ?_
  have hlow {a : ℂ} (ha : a.im < -2 * x.length - 1 / 2) :
      ∀ᶠ w in 𝓝[drawing d.1] a, view d.1 a w = view d'.1 (ψ a) (ψ w) := by
    rw [hd, hd']
    exact nhdsWithin_le_nhds (h.eventually_view_eq ha)
  rcases he with he | he
  · obtain ⟨a, ha, ha'⟩ := he z hz
    exact ⟨_, connectedComponentIn_subset _ _, isPreconnected_connectedComponentIn,
      mem_connectedComponentIn hz, a, ha, ha'.imp_right hlow⟩
  · have hF : ψ '' (drawing d.1 \ nodes d.1) = drawing d'.1 \ nodes d'.1 := by
      rw [image_sdiff ψ.injective, hψ, hn]
    have hz' := hF ▸ mem_image_of_mem ψ hz
    obtain ⟨a, ha, ha'⟩ := he (ψ z) hz'
    refine ⟨ψ ⁻¹' connectedComponentIn (drawing d'.1 \ nodes d'.1) (ψ z), fun w hw => ?_, ?_,
      mem_connectedComponentIn hz', ψ.symm a, by simpa using ha, ha'.imp (fun h0 => ?_) fun _ => ?_⟩
    · exact ψ.injective.mem_set_image.1 (hF ▸ connectedComponentIn_subset _ _ hw)
    · exact (ψ.isPreconnected_preimage).2 isPreconnected_connectedComponentIn
    · rw [ψ.symm_apply_eq.2 (h.fix a h0.ge).symm, h0]
    · have e : ψ.symm a = a - 2 * (x.length - y.length) * I := by
        rw [ψ.symm_apply_eq, h.eq_add _ (by simp; linarith), sub_add_cancel]
      refine hlow ?_
      rw [e]
      simp
      linarith

end CarriesMove

/-- Each edge reaches the top or the part below one or no layer. -/
theorem reaches (d : S.Web [] t) {K : ℕ} (hK : K < 2) : Reaches d K := fun z hz => by
  rw [drawing_eq, nodes_eq] at hz ⊢
  exact (isGraph_numbers d).exists_mem_edge (fun L i h₁ h₂ => by omega) hz

/-- A move between vertical strands, on top of a web, carries the labels. -/
theorem exists_carriesLabels_of_isotopyMove {l r s t : List S.Colour} {x y below : List S.Layer}
    (h : S.IsotopyMove s t x y) (hx : S.IsWeb s t x) (hy : S.IsWeb s t y)
    (hb : S.IsWeb [] (l ++ s ++ r) below) :
    ∃ ψ, CarriesLabels ψ (below ++ whiskLayers l r x) (below ++ whiskLayers l r y) := by
  obtain ⟨ψ, hψ⟩ := exists_carriesMove h hb
  let d : S.Web [] (l ++ t ++ r) := ⟨_, hb.append (hx.whisk l r)⟩
  let d' : S.Web [] (l ++ t ++ r) := ⟨_, hb.append (hy.whisk l r)⟩
  refine ⟨ψ, hψ.carriesLabels (d := d) (d' := d') rfl rfl ?_⟩
  cases h with
  | exchange a p b p' c =>
    left
    intro z hz
    rw [drawing_eq, nodes_eq] at hz ⊢
    refine (isGraph_numbers d).exists_mem_edge (K := 2)
      ((isGraph_numbers d).exists_component_eq (j := below.length) ?_ ?_) hz
    · simp [d, numbers]
    · simp [d, numbers]
      omega
  | zigzagLeft | zigzagRight | turn => exact .inr (reaches d' (by simp [whiskLayers]))

/-- **Isotopic webs have the same labelled drawing**: a homeomorphism of the plane that does not
move the points above carries the drawings onto each other with their labels. -/
theorem Isotopic.exists_carriesLabels {d d' : S.Web [] t} (h : Isotopic d d') :
    ∃ ψ, CarriesLabels ψ d.1 d'.1 := by
  induction h with
  | rel d d' h =>
    obtain ⟨l, r, s, t, x, y, below, above, h, hx, hy, hb, -, e, e'⟩ := h
    rw [e, e']
    obtain ⟨ψ, hψ⟩ := exists_carriesLabels_of_isotopyMove h hx hy hb
    exact hψ.append above
  | refl d => exact ⟨_, .refl _⟩
  | symm d d' _ ih => exact ih.imp' _ fun _ => CarriesLabels.symm
  | trans d d' d'' _ _ ih ih' =>
    obtain ⟨ψ, hψ⟩ := ih
    obtain ⟨ψ', hψ'⟩ := ih'
    exact ⟨_, hψ.trans hψ'⟩

end Skein.PlanarWebSignature
