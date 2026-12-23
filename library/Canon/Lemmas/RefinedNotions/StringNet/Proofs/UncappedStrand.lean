import Canon.Lemmas.RefinedNotions.StringNet.DoubleTurn
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.TurnVertex
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.UncappedLine
import Canon.Lemmas.RefinedNotions.StringNet.PulledLine

/-!
# Legs turned at the marked points and turned back

A graph on a surface with one leg at every boundary circle is continued to the centres of the discs
that are glued to the circles, pushed out of these discs along the collars, and made a graph with
legs again. Then every leg turns twice, so that it has the value of a straight leg.

## Main results

* `RefinedNotions.StringNet.IsFilling.hasValue_uncapped`: the value.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open FurtherNotions.StringNetUnion Published5.StringNet
open scoped Manifold

universe s t v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T}

namespace IsFilling

variable (H : IsFilling c τ ι h) {Y : A → C} {W : A → CircleValue C}
  (hW : ∀ a, (W a).points = [(1 / 2, Y a)])

/-- The vertex of the continued graph where the direction turns, and its edges. The edge `e` comes
from the centre of the disc. -/
theorem exists_turn_capped_edge (Γ : GraphWithLegs σ c.interior (c.value W)) (a : A) : ∃ q d e,
    (H.capped hW Γ).1.vertex q = h a ⟨1 / 2, 5 / 8⟩ ∧
      (H.capped hW Γ).1.halfEdges q = [(d, false), (e, false)] ∧
        HEq ((H.capped hW Γ).1.vertexColour q) (turnOn ((Y a)ᘁ, true)) ∧
          (H.capped hW Γ).1.colour d = Y a ∧ (H.capped hW Γ).1.colour e = (Y a)ᘁ ∧
            (H.capped hW Γ).1.edge e = fun t => h a ⟨1 / 2, capHeight false t⟩ := by
  have hm := H.meetAtLegs hW Γ
  obtain ⟨q, h₁, h₂, h₃⟩ := numbered_vertex (capDrawing h Y) (a, none)
  have k (b : Bool) := numbered_edge (capDrawing h Y) (a, b)
  obtain ⟨q', k₁, k₂, k₃⟩ := exists_vertex_join hm false (v := q) fun hn => by
    replace hn : h a ⟨1 / 2, 5 / 8⟩ ∈ (H.imageOf Γ).support :=
      (congrArg (· ∈ (H.imageOf Γ).support) h₁).mp hn
    rw [support_mapData] at hn
    obtain ⟨x, hx, e⟩ := hn
    obtain ⟨y, hy, e'⟩ := exists_polar_half (s := 1 / 8) (by constructor <;> norm_num)
    rw [show (5 / 8 : ℝ) = 1 / 2 + 1 / 8 by norm_num, ← e',
      ← H.collar a _ (show y ≤ 0 by linarith)] at e
    obtain rfl := H.isSurfaceEmbedding.injective e
    obtain rfl : y = -1 := le_antisymm hy (c.height_of_map_mem Γ hx).1
    have := congrArg Complex.im (polar_half_neg_one.symm.trans e')
    norm_num at this
  refine ⟨q', joinEdge hm false _, joinEdge hm false _, k₁.trans h₁,
    k₂.trans (congrArg (List.map _) h₂), k₃.trans h₃, (colour_joinEdge hm false _).trans (k true).1,
      (colour_joinEdge hm false _).trans (k false).1,
        (edge_joinEdge_of_forall hm false fun i hi => ?_).trans (k false).2⟩
  have e := i.2
  rw [show i.1.2 = _ from hi] at e
  refine H.apply_ne (Γ.edge i.1.1 1) a (e.trans ((congrFun (k false).2 0).trans ?_))
  norm_num [capDrawing, capHeight, squareCentre]

variable {f : ℝ ≃o ℝ} {Γ : GraphWithLegs σ c.interior (c.value W)}
  {G : MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ}
  (e : G.1.toGraphData = mapData (fill ι (c.shift f)) (H.capped hW Γ).1.toGraphData)
  (hG : IsClean h G.1.toGraphData)

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The point where the direction turns comes above the boundary circle. -/
theorem back_pull_turn (h2 : 0 < f (-2)) (a : A) :
    H.back (H.pull (fill ι (c.shift f) (h a ⟨1 / 2, 5 / 8⟩))) = c.map a (proj ⟨1 / 2, f (-2)⟩) := by
  have h4 : radius (-2) = 1 / 4 := by
    have := radius_intCast (-2)
    norm_num at this ⊢
    exact this
  have h5 : polar (proj ⟨1 / 2, -2⟩) = ⟨1 / 2, 5 / 8⟩ := by
    rw [polar_half, h4, lineMap_rim]
    norm_num
  rw [← h5, ← H.collar a _ (show (-2 : ℝ) ≤ 0 by norm_num),
    fill_apply H.isSurfaceEmbedding.injective, c.shift_map]
  exact H.back_pull_of_pos h2

include e in
/-- **The vertex of the trimmed graph where the direction turns**, and its edges. -/
theorem exists_turn_trim (h0 : 0 ≤ f 0) (h2 : 0 < f (-2)) (a : A) : ∃ q d e,
    (H.trim hG).vertex q = c.map a (proj ⟨1 / 2, f (-2)⟩) ∧
      (H.trim hG).halfEdges q = [(d, false), (e, false)] ∧
        HEq ((H.trim hG).vertexColour q) (turnOn ((Y a)ᘁ, true)) ∧
          (H.trim hG).colour d = Y a ∧ (H.trim hG).colour e = (Y a)ᘁ ∧
            (H.trim hG).edge e 0 = c.map a (proj ⟨1 / 2, -1⟩) ∧
              ∀ t ∈ Icc (0 : ℝ) 1, ∃ y ≤ f 0, (H.trim hG).edge e t = c.map a (proj ⟨1 / 2, y⟩) := by
  rw [H.toGraphData_trim, e]
  obtain ⟨q, d, e, h₁, h₂, h₃, h₄, h₅, h₆⟩ := H.exists_turn_capped_edge hW Γ a
  let ψ : T → S := fun x => H.back (H.pull (fill ι (c.shift f) x))
  refine ⟨q, d, e, (congrArg ψ h₁).trans (H.back_pull_turn h2 a), h₂, h₃, h₄, h₅, ?_,
    fun t ht => ?_⟩
  · refine (congrArg ψ (congrFun h₆ 0)).trans ?_
    rw [show capHeight false 0 = 1 / 2 by simp [capHeight]]
    exact H.back_pull_centre _
  · have := capHeight_mem false ht
    obtain ⟨y, hy, e⟩ := H.exists_back_line (a := a) h0 (s := capHeight false t)
      ⟨this.1, this.2.trans (by norm_num)⟩
    exact ⟨y, hy, (congrArg ψ (congrFun h₆ t)).trans e⟩

include e in
/-- **The vertices on the collars** up to the height to which the circles are raised. -/
theorem height_vertex_uncapped (h0 : 0 ≤ f 0) (h2 : 0 < f (-2)) {a : A} {y : Cylinder}
    (hv : c.map a y ∈ range (H.uncapped hW G hG).vertex) (hy : y.2 ≤ squeezeUp (f 0)) :
    y.2 = -1 ∨ y.2 = 1 / 4 ∨ y.2 = squeezeUp (f (-2)) := by
  have hΔ := H.isInward_trim hW hG G.2
  have hne : y.2 ≠ 1 / 2 := fun h => hΔ.turned_vertex_ne h hv
  obtain ⟨u, hu⟩ := hv
  have hu : hΔ.meetAtLegs.join.vertex u = c.map a y := hu
  by_cases hR : c.map a y ∈ (pushed c (H.trim hG)).support
  · obtain ⟨v, hv, -⟩ := hΔ.meetAtLegs.join_agreeOutside_right.1.2 u
      fun hL => hΔ.meetAtLegs.vertex_join_notMem u hL (hu ▸ hR)
    obtain hv' := c.shift_eq_map_iff.1 (hv.trans hu)
    have key : ∀ D : GraphData C S, D = mapData (H.back ∘ H.pull)
        (mapData (fill ι (c.shift f)) (H.capped hW Γ).1.toGraphData) → ∀ v : Fin D.numVertices,
          ∃ w, D.vertex v = H.back (H.pull (fill ι (c.shift f) ((H.capped hW Γ).1.vertex w))) := by
      rintro _ rfl v
      exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := key _ ((H.toGraphData_trim hG).trans (congrArg _ e)) v
    rw [hv'] at hw
    obtain ⟨z, hz, ez⟩ := H.mem_disc_of_back_eq h0 (pull_notMem hG (by
      rw [e, support_mapData]
      exact ⟨_, .inl ⟨w, rfl⟩, rfl⟩)) hw.symm (squeezeUp.symm_apply_le.2 hy)
    rw [← ez] at hw
    obtain rfl | rfl := H.vertex_capped hW Γ hz ez.symm
    · rw [H.back_pull_centre] at hw
      have h1 : squeezeUp.symm y.2 = -1 := congrArg Prod.snd (c.eq_of_map_eq hw).2
      refine (hne ?_).elim
      rw [← squeezeUp.apply_symm_apply y.2, h1, squeezeUp_apply]
      norm_num
    · rw [H.back_pull_turn h2] at hw
      have h1 : squeezeUp.symm y.2 = f (-2) := congrArg Prod.snd (c.eq_of_map_eq hw).2
      rw [← h1, squeezeUp.apply_symm_apply]
      exact .inr (.inr rfl)
  · obtain ⟨v, hv, -⟩ := hΔ.meetAtLegs.join_agreeOutside_left.1.2 u (hu ▸ hR)
    rcases height_vertex_turnPieces ⟨v, hv.trans hu⟩ with h | h | h
    exacts [.inl h, .inr (.inl h), (hne h).elim]

include e in
/-- **The legs that turn twice have the value of straight legs.** -/
theorem hasValue_uncapped (h0 : 0 ≤ f 0) (h2 : 0 < f (-2)) (a : A) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < 1 / 4) : HasValue (H.uncapped hW G hG).toGraphData
      (c.map a ∘ patch (1 / 4) (3 / 4) s₀ (squeezeUp (f 0))) unitSquare
        [⟨⟨1 / 2, 0⟩, (Y a, true)⟩, ⟨⟨1 / 2, 1⟩, (Y a, false)⟩] (turnOn (Y a, true)) := by
  have := σ.t2Space
  have hΔ := H.isInward_trim hW hG G.2
  have hm := hΔ.meetAtLegs
  obtain ⟨p, d, e₂, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := H.exists_turn_trim hW e hG h0 h2 a
  obtain ⟨q, d', q₁, q₂, q₃, q₄, q₅, q₆, -⟩ :=
    hΔ.exists_turn (a := a) (p := (1 / 2, Y a)) (by simp [hW]) p₆
  -- the heights
  have hm1 : squeezeUp (-1) = 1 / 2 := by
    rw [squeezeUp_apply]
    norm_num
  have hu : 1 / 2 < squeezeUp (f (-2)) := hm1 ▸ squeezeUp.lt_iff_lt.2 (by linarith)
  have ht : squeezeUp (f (-2)) < squeezeUp (f 0) :=
    squeezeUp.lt_iff_lt.2 (f.lt_iff_lt.2 (by norm_num))
  have hp₁ : (pushed c (H.trim hG)).vertex p = c.map a (proj ⟨1 / 2, squeezeUp (f (-2))⟩) :=
    (congrArg (c.shift squeezeUp) p₁).trans (c.shift_map _ _ _)
  obtain ⟨p', r₁, r₂, r₃⟩ := exists_vertex_join hm false (v := p) fun hn => by
    obtain ⟨b, x, -, y, hy, e⟩ := exists_of_mem_turnPieces (c := c) (W := W)
      ((congrArg (· ∈ (turnPieces c W).support) hp₁).mp hn)
    exact hy.2.not_gt (hu.trans_eq (congrArg Prod.snd (c.eq_of_map_eq e).2 :))
  set t₀ := squeezeUp (f 0)
  set u := squeezeUp (f (-2))
  set E := c.map a ∘ patch (1 / 4) (3 / 4) s₀ t₀ with hE
  have hst : 0 < t₀ - s₀ := by linarith
  have hline : ∀ y : ℝ, c.map a (proj ⟨1 / 2, y⟩) = E ⟨1 / 2, (y - s₀) / (t₀ - s₀)⟩ := fun y => by
    refine congrArg (c.map a) (Eq.trans (congrArg proj (Complex.ext ?_ ?_))
      (patch_apply _ _ _ _ _).symm)
    · norm_num
    · exact (add_eq_of_eq_sub' (mul_div_cancel₀ _ hst.ne')).symm
  have hbox : ∀ y ∈ Icc s₀ t₀, (⟨1 / 2, (y - s₀) / (t₀ - s₀)⟩ : ℂ) ∈ unitSquare := fun y hy =>
    ⟨by norm_num, div_nonneg (by linarith [hy.1]) hst.le, (div_le_one hst).2 (by linarith [hy.2])⟩
  have hd : IsEmbeddedDisc σ univ E := ((c.isSurfaceEmbedding a).disc (isEmbeddedDisc_patch
    (U := univ) (by norm_num) (by norm_num) (by linarith) fun _ _ _ _ => mem_univ _)).mono
      (subset_univ _)
  have hpts : ∀ x ∈ E '' unitSquare, x ∈ (H.uncapped hW G hG).support → ∃ y ∈ Icc s₀ t₀,
      x = c.map a (proj ⟨1 / 2, y⟩) := by
    rintro _ ⟨z, hz, rfl⟩ hx
    have hz' := (rectMap_mem (x₀ := 1 / 4) (x₁ := 3 / 4) (y₀ := s₀) (y₁ := t₀) (by norm_num)
      (by linarith) hz).2
    exact ⟨_, hz', congrArg (c.map a) (H.exists_of_mem_uncapped hW e hG hx hz'.2)⟩
  have hz : IsZigzag (H.uncapped hW G hG).toGraphData E (1 / 2) ((u - s₀) / (t₀ - s₀))
      ((1 / 4 - s₀) / (t₀ - s₀)) p' q (joinEdge hm false e₂) := by
    have hI : ∀ y ∈ Ioo s₀ t₀, (y - s₀) / (t₀ - s₀) ∈ Ioo (0 : ℝ) 1 := fun y hy =>
      ⟨div_pos (by linarith [hy.1]) hst, (div_lt_one hst).2 (by linarith [hy.2])⟩
    refine ⟨by constructor <;> norm_num, hI u ⟨by linarith, ht⟩, hI _ ⟨hs, by linarith⟩,
      r₁.trans (hp₁.trans (hline u)), q₁.trans (hline _), fun w hw => ?_, fun t ht' => ?_, ?_⟩
    · obtain ⟨y, hy, ey⟩ := hpts _ hw (.inl ⟨w, rfl⟩)
      rcases H.height_vertex_uncapped hW e hG h0 h2 ⟨w, ey⟩ hy.2 with h | h | h <;>
        obtain rfl : y = _ := h
      · linarith [hy.1]
      · exact .inr ((H.uncapped hW G hG).vertex_injective (ey.trans q₁.symm))
      · exact .inl ((H.uncapped hW G hG).vertex_injective (ey.trans (r₁.trans hp₁).symm))
    · suffices h : ∃ y ∈ Icc s₀ t₀, (H.uncapped hW G hG).edge (joinEdge hm false e₂) t =
          c.map a (proj ⟨1 / 2, y⟩) by
        obtain ⟨y, hy, h⟩ := h
        exact ⟨_, hbox y hy, (h.trans (hline y)).symm⟩
      rw [show (H.uncapped hW G hG).edge (joinEdge hm false e₂) = _ from q₆, joinPath]
      split_ifs with h
      · exact ⟨_, ⟨by linarith [ht'.1], by linarith⟩, rfl⟩
      · have h' : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht'.2]⟩
        obtain ⟨y, hy, ey⟩ := p₇ _ h'
        have hy' : -1 ≤ y := (hΔ.height a _ (ey ▸ edge_mem_support _ e₂ h')).1
        refine ⟨squeezeUp y, ⟨?_, squeezeUp.monotone hy⟩,
          (congrArg (c.shift squeezeUp) ey).trans (c.shift_map _ _ _)⟩
        linarith [hm1.symm.trans_le (squeezeUp.monotone hy')]
    · rintro x ⟨hx, hx'⟩
      obtain ⟨y, hy, rfl⟩ := hpts x hx' hx
      exact ⟨_, ⟨hbox y hy, rfl⟩, (hline y).symm⟩
  exact hz.hasValue_down hd (div_lt_div_of_pos_right (by linarith) hst)
    q₄ ((colour_joinEdge hm false d).trans p₄) q₅
    (r₂.trans (congrArg (List.map _) p₂)) (r₃.trans p₃) q₂ q₃

end IsFilling

end RefinedNotions.StringNet
