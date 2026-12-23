/-
Webs up to isotopy are labelled plane graphs up to isotopy.
-/
import Canon.Lemmas.Skein.Spider.Drawing.SameLabels
import Canon.Lemmas.Skein.Spider.PlaneGraph.Arcs
import Canon.Lemmas.Skein.Spider.PlaneGraph.Lift
import Canon.Lemmas.Skein.Spider.StarGraph.Drawn
import Canon.Lemmas.Skein.Spider.StarGraph.Legs

/-!
# Webs are labelled plane graphs

A web is a list of layers, up to the moves of planar isotopy. These are the labelled plane graphs in
the closed lower half plane with given ends on the real line, up to homeomorphisms of the plane that
fix the upper half plane: every such graph is drawn by layers, and two lists of layers have the same
labelled drawing, up to a homeomorphism, exactly when they are isotopic.

## Main definitions

* `Skein.PlanarWebSignature.IsPlaneGraph`: labelled plane graphs.

## Main results

* `Skein.PlanarWebSignature.IsPlaneGraph.exists_web`: a labelled plane graph is drawn by layers.
* `Skein.PlanarWebSignature.exists_equiv_planeGraph`: webs and plane graphs up to isotopy.
-/

open Set Complex Topology Filter

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {s : List S.Colour} {G : Set ℂ}
  {ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)}

/-- The set `G` in the closed lower half plane, with the labels `ν z w` that one sees from `z` when
one looks at `w`, is a labelled plane graph with the upper ends `s`: it is compact, and near each of
its points it looks like the drawing of a web. So it is there a strand with its two dual colours, a
vertex with its legs in their order, or an end on the real line. -/
structure IsPlaneGraph (s : List S.Colour) (G : Set ℂ) (ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)) :
    Prop where
  /-- The graph is compact. -/
  isCompact : IsCompact G
  /-- Near each of its points the graph is the drawing of a web. -/
  isWebPoint : ∀ z ∈ G, IsWebPoint G ν z
  /-- When one looks down from the end number `k` one sees the dual of its colour. -/
  ends : ∀ (k : ℕ) (c : S.Colour),
    s[k]? = some c ↔ ∃ᶠ w : ℂ in 𝓝[G] k, .inl (S.dual c) ∈ ν k w

/-- A labelled plane graph lies in the closed lower half plane. -/
theorem IsPlaneGraph.im_nonpos (h : IsPlaneGraph s G ν) (z : ℂ) (hz : z ∈ G) : z.im ≤ 0 := by
  obtain ⟨t, d, ψ, hψ, hd⟩ := h.isWebPoint z hz
  by_contra! h0
  have := im_nonpos_of_mem_drawing (hd.self_of_nhds.1.1 hz)
  rw [hψ z h0.le] at this
  exact h0.not_ge this

/-- Near each of its points the drawing of a web is the drawing of a web. -/
theorem isWebPoint_drawing (d : S.Web [] s) (z : ℂ) : IsWebPoint (drawing d.1) (view d.1) z :=
  ⟨s, d, .refl ℂ, fun _ _ => rfl, .of_forall fun _ => ⟨.rfl, fun _ => .of_forall fun _ => rfl⟩⟩

/-- When one looks down from an end of a web one sees the dual of its colour. -/
theorem eventually_view_end (d : S.Web [] s) {k : ℕ} {c : S.Colour} (hc : s[k]? = some c) :
    (k : ℂ) ∈ drawing d.1 ∧
      ∀ᶠ w : ℂ in 𝓝[drawing d.1] k, w ≠ k → view d.1 k w = {.inl (S.dual c)} := by
  have hk : (k : ℂ) ∈ drawing d.1 := by
    have hx : (d.1.length, k) ∈ (numbers d).strandIndex :=
      ⟨le_rfl, by simpa [numbers, levelWord_length d.2] using (List.getElem?_eq_some_iff.1 hc).1⟩
    have := Numbers.strandSet_subset_drawing hx (Numbers.mid_mem_strandSet hx)
    rw [drawing_eq]
    convert this using 1
    exact Complex.ext (by simp [Numbers.mid]) (Numbers.height_length (W := numbers d)).symm
  refine ⟨hk, ?_⟩
  obtain ⟨i, hi, -, c', hc', hV⟩ := exists_top d hk (by simp)
  obtain ⟨k', c'', -, hE⟩ := (isWebPoint_drawing d k).exists_end hk (by simp)
  obtain rfl : k = i := by exact_mod_cast hi
  obtain rfl : c = c' := Option.some_injective _ (hc.symm.trans hc')
  filter_upwards [hV, hE, self_mem_nhdsWithin] with w h₁ h₂ h₃ hne
  have h₄ : .inl (S.dual c'') ∈ view d.1 k w := h₂ hne ▸ rfl
  rw [h₁] at h₄
  obtain ⟨h₅, -⟩ | ⟨-, h₅⟩ := h₄
  · exact absurd h₅ (by simpa using im_nonpos_of_mem_drawing h₃)
  · rw [h₂ hne, h₅]

/-- The drawing of a web is a labelled plane graph. -/
theorem isPlaneGraph_drawing (d : S.Web [] s) : IsPlaneGraph s (drawing d.1) (view d.1) where
  isCompact := isCompact_drawing d.1
  isWebPoint z _ := isWebPoint_drawing d z
  ends k c := by
    have hn (hk : (k : ℂ) ∈ drawing d.1) : (k : ℂ) ∉ nodes d.1 := fun hn =>
      ((finite_vertices (isCompact_drawing d.1) fun z _ => isWebPoint_drawing d z).2 k hk
        ((nonempty_view_self_iff d).2 hn)).ne (by simp)
    constructor
    · intro hc
      obtain ⟨hk, hV⟩ := eventually_view_end d hc
      exact (((isEdgePoint d hk (hn hk)).frequently_ne hk).and_eventually hV).mono
        fun w h => h.2 h.1 ▸ rfl
    · intro h
      have hk : (k : ℂ) ∈ drawing d.1 := by
        rw [← (isCompact_drawing d.1).isClosed.closure_eq, mem_closure_iff_nhdsWithin_neBot]
        exact neBot_iff.2 fun e => by simp [e] at h
      obtain ⟨i, hi, -, c', hc', -⟩ := exists_top d hk (by simp)
      obtain rfl : k = i := by exact_mod_cast hi
      obtain ⟨w, h₁, h₂⟩ := (h.and_eventually (eventually_view_end d hc').2).exists
      by_cases hw : w = k
      · rw [hw, view_self d (hn hk)] at h₁
        exact absurd h₁ (notMem_empty _)
      · rw [h₂ hw] at h₁
        have h₃ : S.dual c = S.dual c' := Sum.inl_injective h₁
        rw [hc', ← S.dual_dual c, h₃, S.dual_dual]

/-- The ends of a labelled plane graph are the numbers of the letters of its word. -/
theorem IsPlaneGraph.mem_iff_of_im_eq_zero (h : IsPlaneGraph s G ν) {z : ℂ} (h0 : z.im = 0) :
    z ∈ G ↔ ∃ k < s.length, z = (k : ℕ) := by
  constructor
  · intro hz
    obtain ⟨k, c, rfl, hc⟩ := (h.isWebPoint z hz).exists_end hz h0
    have hk : ν k k = ∅ := not_nonempty_iff_eq_empty.1 fun h' =>
      ((finite_vertices h.isCompact h.isWebPoint).2 _ hz h').ne h0
    refine ⟨k, (List.getElem?_eq_some_iff.1 ((h.ends k c).2 ?_)).1, rfl⟩
    exact ((((h.isWebPoint _ hz).isEdgePoint hz hk).frequently_ne hz).and_eventually hc).mono
      fun w h => h.2 h.1 ▸ rfl
  · rintro ⟨k, hk, rfl⟩
    have h' := (h.ends k _).1 (List.getElem?_eq_getElem hk)
    rw [← h.isCompact.isClosed.closure_eq, mem_closure_iff_nhdsWithin_neBot]
    exact neBot_iff.2 fun e => by simp [e] at h'

/-- A homeomorphism carries the neighbourhoods in a set onto those in its image. -/
theorem map_nhdsWithin (φ : ℂ ≃ₜ ℂ) (G : Set ℂ) (z : ℂ) : map φ (𝓝[G] z) = 𝓝[φ '' G] (φ z) := by
  simpa using φ.toOpenPartialHomeomorph.map_nhdsWithin_eq (mem_univ z) G

/-- **Every labelled plane graph is drawn by layers.** -/
theorem IsPlaneGraph.exists_web (h : IsPlaneGraph s G ν) :
    ∃ (d : S.Web [] s) (φ : ℂ ≃ₜ ℂ), (∀ z, 0 ≤ z.im → φ z = z) ∧ φ '' G = drawing d.1 ∧
      ∀ z ∈ G, ∀ᶠ w in 𝓝[G] z, ν z w = view d.1 (φ z) (φ w) := by
  obtain ⟨hVf, hV₀⟩ := finite_vertices h.isCompact h.isWebPoint
  obtain ⟨Λ, hΛ, a, c, f, hS, hSG⟩ := exists_isStarGraph h.isCompact h.im_nonpos
    (sep_subset G fun z => (ν z z).Nonempty) hVf (fun z hz => hV₀ z hz.1 hz.2)
    (fun z => h.mem_iff_of_im_eq_zero) fun z hz => by
      obtain ⟨m, γ, h₁, h₂⟩ := (h.isWebPoint z hz).exists_arcs hz
      exact ⟨m, γ, fun hzV => h₁ (not_nonempty_iff_eq_empty.1 fun h' => hzV ⟨hz, h'⟩), h₂⟩
  obtain ⟨d₀, hd₀, φ, hφ, hφG, hφV⟩ := IsStarGraph.isDrawn (s := List.replicate s.length ())
    (by simpa using hS)
  rw [hSG] at hφG
  obtain ⟨t, d, hd, hV⟩ := exists_view_eq (S₀ := plainSignature) ⟨d₀, hd₀⟩
    (ν := fun w w' => ν (φ.symm w) (φ.symm w')) (by
      rw [← hφG]
      rintro _ ⟨z, hz, rfl⟩
      exact (h.isWebPoint z hz).image hφ) (by
      rw [← hφG, ← hφV]
      rintro _ ⟨z, hz, rfl⟩
      simp [φ.injective.mem_set_image, hz])
  have hmap (z : ℂ) : map φ (𝓝[G] z) = 𝓝[drawing d.1] (φ z) := by
    rw [hd, ← hφG, map_nhdsWithin]
  have hφd (z : ℂ) : ∀ᶠ w in 𝓝[G] z, ν z w = view d.1 (φ z) (φ w) := by
    by_cases hz : z ∈ G
    · have := hV (φ z) (hφG ▸ mem_image_of_mem φ hz)
      rw [← hd, ← hmap, eventually_map] at this
      simpa using this
    · rw [← h.isCompact.isClosed.closure_eq, notMem_closure_iff_nhdsWithin_eq_bot] at hz
      simp [hz]
  obtain rfl : t = s := List.ext_getElem? fun k => Option.ext fun c => by
    have hk := hmap k
    rw [hφ k (by simp)] at hk
    rw [h.ends, (isPlaneGraph_drawing d).ends, ← hk, frequently_map]
    refine frequently_congr ?_
    filter_upwards [hφd k] with w hw
    rw [hw, hφ k (by simp)]
  exact ⟨d, φ, hφ, hφG.trans hd.symm, fun z _ => hφd z⟩

/-- The labelled plane graphs with the upper ends `s`. -/
abbrev PlaneGraph (S : PlanarWebSignature) (s : List S.Colour) : Type :=
  {x : Set ℂ × (ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)) // IsPlaneGraph s x.1 x.2}

/-- Some homeomorphism of the plane that fixes the upper half plane carries one labelled plane graph
onto the other one: from corresponding points one sees the same labels nearby. -/
def SamePlaneGraph (x y : S.PlaneGraph s) : Prop :=
  ∃ φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → φ z = z) ∧ φ '' x.1.1 = y.1.1 ∧
    ∀ z ∈ x.1.1, ∀ᶠ w in 𝓝[x.1.1] z, x.1.2 z w = y.1.2 (φ z) (φ w)

/-- This is an equivalence relation. -/
theorem equivalence_samePlaneGraph : Equivalence (@SamePlaneGraph S s) where
  refl x := ⟨.refl ℂ, fun _ _ => rfl, image_id _, fun _ _ => .of_forall fun _ => rfl⟩
  symm := by
    rintro x y ⟨φ, h₁, h₂, h₃⟩
    refine ⟨φ.symm, fun z hz => φ.symm_apply_eq.2 (h₁ z hz).symm, by simp [← h₂, image_image], ?_⟩
    rw [← h₂]
    rintro _ ⟨z, hz, rfl⟩
    rw [← map_nhdsWithin, eventually_map]
    filter_upwards [h₃ z hz] with w hw
    rw [φ.symm_apply_apply, φ.symm_apply_apply, hw]
  trans := by
    rintro x y z ⟨φ, h₁, h₂, h₃⟩ ⟨φ', h₁', h₂', h₃'⟩
    refine ⟨φ.trans φ', fun w hw => ?_, by rw [← h₂', ← h₂, image_image]; rfl, fun w hw => ?_⟩
    · rw [Homeomorph.trans_apply, h₁ w hw, h₁' w hw]
    · have := h₃' (φ w) (h₂ ▸ mem_image_of_mem φ hw)
      rw [← h₂, ← map_nhdsWithin, eventually_map] at this
      filter_upwards [h₃ w hw, this] with w' h h' using h.trans h'

/-- **Webs up to isotopy are labelled plane graphs up to isotopy.** The web made of the layers `d`
corresponds to its drawing, with the labels that one sees. -/
theorem exists_equiv_planeGraph (S : PlanarWebSignature) (s : List S.Colour) :
    ∃ e : S.WebClass [] s ≃ Quot (@SamePlaneGraph S s), ∀ d : S.Web [] s,
      e (Quot.mk _ d) = Quot.mk _ ⟨(drawing d.1, view d.1), isPlaneGraph_drawing d⟩ := by
  let D (d : S.Web [] s) : S.PlaneGraph s := ⟨(drawing d.1, view d.1), isPlaneGraph_drawing d⟩
  have hD (d d' : S.Web [] s) : SamePlaneGraph (D d) (D d') ↔ Isotopic d d' := by
    rw [isotopic_iff]
    exact exists_congr fun φ => ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩
  refine ⟨Equiv.ofBijective (Quot.map D fun d d' h => (hD d d').2 (.rel _ _ h)) ⟨?_, ?_⟩,
    fun _ => rfl⟩
  · rintro ⟨d⟩ ⟨d'⟩ h
    have h := Quot.eqvGen_exact h
    rw [equivalence_samePlaneGraph.eqvGen_iff, hD] at h
    exact Quot.eqvGen_sound h
  · rintro ⟨x⟩
    obtain ⟨d, φ, h₁, h₂, h₃⟩ := x.2.exists_web
    exact ⟨Quot.mk _ d, (Quot.sound ⟨φ, h₁, h₂, h₃⟩).symm⟩

end Skein.PlanarWebSignature
