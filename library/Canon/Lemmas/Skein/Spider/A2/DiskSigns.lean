/-
Bipartite webs in the disc are drawings of A2 webs.
-/
import Canon.Lemmas.Skein.Spider.A2.DiskImage
import Canon.Lemmas.Skein.Spider.A2.DiskLayers
import Canon.Lemmas.Skein.Spider.Drawing.DiskEdges
import Canon.Lemmas.Skein.Spider.Drawing.Orientation
import Canon.Lemmas.Skein.Spider.Drawing.Recolour
import Canon.Skein.Spider.A2Signature

/-!
# Bipartite webs in the disc are drawings of A2 webs

A bipartite trivalent graph in the disc is drawn by layers in the half plane. The bipartition
orients its edges, and the strands with their signs form an A2 web.

## Main results

* `Kuperberg.IsA2BipartiteWeb.exists_web`
-/

open Set Metric Topology Skein Skein.PlanarWebSignature Skein.WebDrawing

namespace Skein.A2Layers

/-- A layered graph whose strands have the signs of an A2 web is the drawing of an A2 web. -/
theorem exists_drawing_eq {S₀ : PlanarWebSignature} {t₀ : List S₀.Colour} (d₀ : S₀.Web [] t₀)
    (hW : (numbers d₀).IsTrivalent) {σ : ℕ → ℕ → ℤˣ}
    (hσ : (numbers d₀).IsEdgeColouring Neg.neg σ)
    (hv : ∀ j < (numbers d₀).length, (numbers d₀).upper j = 3 → ∀ r < 3,
      σ (j + 1) ((numbers d₀).left j + r) = σ (j + 1) ((numbers d₀).left j)) {s : List ℤˣ}
    (hs : s = (List.range t₀.length).map (σ d₀.1.length)) :
    ∃ d : A2.signature.Web [] s, drawing d.1 = drawing d₀.1 := by
  have h := exists_recolour (S := A2.signature) d₀
    (w := fun L => (List.range ((numbers d₀).width L)).map (σ L)) (P := fun _ _ => True)
    (by simp [(numbers d₀).width_zero]) fun j x hx => ?_
  · obtain ⟨d, hd, -⟩ := h
    have e : (numbers d₀).width d₀.1.length = t₀.length :=
      congrArg List.length (levelWord_length d₀.2)
    rw [hs, ← e]
    exact ⟨d, by rw [drawing_eq, hd, drawing_eq]⟩
  · have hj : j < (numbers d₀).length := (List.getElem?_eq_some_iff.1 hx).1
    have ha : (numbers d₀).left j = x.1.length := by simp [numbers, hx]
    have hb : (numbers d₀).right j = x.2.2.length := by simp [numbers, hx]
    have hl : (numbers d₀).lower j = x.2.1.dom.length := by simp [numbers, hx]
    have hu : (numbers d₀).upper j = x.2.1.cod.length := by simp [numbers, hx]
    have e₁ := (numbers d₀).width_eq j hj
    have e₂ := (numbers d₀).width_succ j hj
    have h₁ := hσ j hj
    have h₅ := hv j hj
    have h₆ := hW j hj
    rw [ha, hb, hl] at e₁
    rw [ha, hb, hu] at e₂
    rw [ha, hl, hu] at h₁
    rw [ha, hu] at h₅
    rw [hl, hu] at h₆
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h₁
    simp only [e₁, e₂, List.range_add, List.map_append, List.map_map, List.append_assoc]
    generalize x.1.length = a at *
    generalize x.2.2.length = b at *
    generalize x.2.1.dom.length = l at *
    generalize x.2.1.cod.length = u at *
    obtain ⟨p, hp₁, hp₂⟩ : ∃ p : A2.signature.Piece, p.dom = (List.range l).map (σ j ∘ (a + ·)) ∧
        p.cod = (List.range u).map (σ (j + 1) ∘ (a + ·)) := by
      rcases h₆ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨.cup (σ (j + 1) a), rfl, by simp [Piece.cod, List.range_succ, h₃ rfl]⟩
      · exact ⟨.cap (σ j a), by simp [Piece.dom, List.range_succ, h₄ rfl], rfl⟩
      · exact ⟨.vertex (σ (j + 1) a), rfl, by
          simp [Piece.cod, List.range_succ, h₅ rfl 1, h₅ rfl 2]⟩
    refine ⟨((List.range a).map (σ j), p, (List.range b).map (σ j ∘ (a + l + ·))),
      ⟨by simp, by simp [hp₁], by simp [hp₂], by simp⟩, ⟨by simp [hp₁], ?_⟩, trivial⟩
    simp only [hp₂]
    congr 1
    · exact List.map_congr_left fun i hi => h₁ i (List.mem_range.1 hi)
    · congr 1
      refine List.map_congr_left fun i _ => ?_
      have := h₂ (a + i) (Nat.le_add_right a i)
      rwa [Nat.add_right_comm, Nat.add_right_comm a i] at this

/-- The bipartition of a web in the disc gives signs to the strands. -/
theorem exists_signs {W : Numbers} (hW : W.IsTrivalent) {s : List ℤˣ}
    {φ : OpenPartialHomeomorph ℂ ℂ} {p : ℂ} (hs : {z | z.im ≤ 0} ⊆ φ.source)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0))
    (hk : ∀ k < s.length, φ k = Complex.exp (2 * Real.pi * Complex.I * k / s.length))
    (hw : W.width W.length = s.length)
    (h : Kuperberg.IsA2BipartiteWeb (Kuperberg.a2Word s) (φ '' W.drawing)) :
    ∃ σ : ℕ → ℕ → ℤˣ, W.IsEdgeColouring Neg.neg σ ∧ (∀ j < W.length, W.upper j = 3 → ∀ r < 3,
      σ (j + 1) (W.left j + r) = σ (j + 1) (W.left j)) ∧
        s = (List.range s.length).map (σ W.length) := by
  obtain ⟨-, -, χ, hχ, hE⟩ := h
  let c (q : ℂ) : ℤˣ := if χ q = 1 then 1 else -1
  have hc {q q' : ℂ} (h : χ q * χ q' = -1) : c q' = -c q := by
    have key : ∀ a b : SignType, a * b = -1 →
        (if b = 1 then (1 : ℤˣ) else -1) = -(if a = 1 then 1 else -1) := by decide
    exact key _ _ h
  let P (x : ℕ × ℕ) (δ : ℤˣ) : ℂ := if δ = 1 then φ (W.point (x.1 - 1)) else φ x.2
  have hleg {j r : ℕ} (hj : j < W.length) (hu : W.upper j = 3) (hr : r < 3) :
      (j + 1, W.left j + r) ∈ W.strandIndex ∧
        W.before (fun _ _ => 1) (j + 1, W.left j + r) = none := by
    refine ⟨⟨hj, by simp only [W.width_succ j hj]; omega⟩, ?_⟩
    rw [Numbers.before, if_pos rfl, Numbers.below, if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  have htop {k : ℕ} (hk : k < W.width W.length) : (W.length, k) ∈ W.strandIndex ∧
      W.before (fun _ _ => -1) (W.length, k) = none :=
    ⟨⟨le_rfl, hk⟩, by simp [Numbers.before, Numbers.above]⟩
  obtain ⟨σ, hσ, hσ'⟩ := hW.exists_orientation (v := fun x δ => c (P x δ)) fun x hx δ hδ => by
    have hxE : W.edge x ∈ W.edges := ⟨_, Numbers.mid_mem hx, rfl⟩
    have hend {q : ℂ} := mem_ends_iff hW hs hr hxE (q := q)
    obtain ⟨q, hq, hq'⟩ := hE (φ '' W.edge x) (by
      rw [diskEdges_image hW hs hi hr]
      exact ⟨_, hxE, rfl⟩) (P x δ) (hend.2 (by
        obtain ⟨L, i⟩ := x
        rcases Int.units_eq_one_or δ with rfl | rfl
        · obtain - | j := L
          · exact absurd hx.2 (by simp [W.width_zero])
          have hj := hW j hx.1
          rw [Numbers.before, if_pos rfl, Numbers.below] at hδ
          split_ifs at hδ with h₁ h₂ h₃
          exact .inl ⟨j, hx.1, by omega, rfl, i - W.left j, by omega, by
            rw [Nat.add_sub_cancel' (not_lt.1 h₁)]⟩
        · rw [Numbers.before, if_neg (by decide), Numbers.above] at hδ
          split_ifs at hδ with h₁
          obtain rfl : L = W.length := hx.1.antisymm h₁
          exact .inr ⟨i, hx.2, rfl, rfl⟩))
    rcases hend.1 hq with ⟨j, hj, hu, rfl, r, hr, h⟩ | ⟨k, hk, rfl, h⟩
    · exact ⟨_, (hleg hj hu hr).1, 1, (hleg hj hu hr).2, h, hc hq'⟩
    · exact ⟨_, (htop hk).1, -1, (htop hk).2, h, hc hq'⟩
  refine ⟨σ, hσ, fun j hj hu r hr => ?_, List.ext_getElem (by simp) fun k hks _ => ?_⟩
  · have h₁ := hσ' _ (hleg hj hu hr).1 1 (hleg hj hu hr).2
    have h₂ := hσ' _ (hleg hj hu (r := 0) (by norm_num)).1 1 (hleg hj hu (by norm_num)).2
    exact h₁.trans h₂.symm
  · have h₁ := hσ' _ (htop (hw ▸ hks)).1 (-1) (htop (hw ▸ hks)).2
    have h₂ : χ (φ k) = -SignType.sign (s[k] : ℤ) := by rw [hk k hks]; exact hχ ⟨k, hks⟩
    have key : ∀ u : ℤˣ, u = -1 * if -SignType.sign (u : ℤ) = 1 then (1 : ℤˣ) else -1 := by decide
    simp only [List.getElem_map, List.getElem_range, h₁]
    rw [key s[k], ← h₂]
    rfl

end Skein.A2Layers

/-- **Bipartite webs are layered A2 webs.** The closed disc less a point of the rim is a half plane,
and a bipartite web in the disc is isotopic to the drawing of an A2 web in the half plane. -/
theorem Kuperberg.IsA2BipartiteWeb.exists_web {s : List ℤˣ} {G : Set ℂ}
    (hG : IsA2BipartiteWeb (a2Word s) G) {φ : OpenPartialHomeomorph ℂ ℂ} {p : ℂ}
    (hs : {z | z.im ≤ 0} ⊆ φ.source) (hp : ‖p‖ = 1)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0))
    (hk : ∀ k < s.length, φ k = Complex.exp (2 * Real.pi * Complex.I * k / s.length)) :
    ∃ d : A2.signature.Web [] s, IsIsotopicRelBoundary G (φ '' drawing d.1) := by
  have hE (x : ℂ) (hx : ‖x‖ = 1) : x ∈ G ↔ ∃ k < s.length, φ (k : ℕ) = x := by
    rw [← and_iff_left (mem_sphere_zero_iff_norm.2 hx) (a := x ∈ G), ← mem_inter_iff, hG.2.1]
    exact ⟨fun ⟨k, e⟩ => ⟨k, k.2, (hk k k.2).trans e⟩,
      fun ⟨k, h, e⟩ => ⟨⟨k, h⟩, (hk k h).symm.trans e⟩⟩
  obtain ⟨d₀, hW, hd₀⟩ := hG.1.exists_layers hs hp hi hr (fun h => by
    obtain ⟨k, -, e⟩ := (hE p hp).1 h
    exact (hi.le (mem_image_of_mem φ (show ((k : ℕ) : ℂ).im ≤ 0 by simp))).2 e) hE
  obtain ⟨h, hh, e⟩ := (isIsotopicRelBoundary_iff_exists_homeomorph hG.1.1).1 hd₀
  have hG' := e ▸ hG.image hh
  rw [drawing_eq] at hG'
  obtain ⟨σ, hσ, hv, ht⟩ := A2Layers.exists_signs hW hs hi hr hk
    ((congrArg List.length (levelWord_length d₀.2)).trans (by simp)) hG'
  obtain ⟨d, hd⟩ := A2Layers.exists_drawing_eq d₀ hW hσ hv (s := s) (by
    rw [List.length_replicate]
    exact ht)
  exact ⟨d, hd ▸ hd₀⟩
