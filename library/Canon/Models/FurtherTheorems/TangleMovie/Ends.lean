/-
The two tangles of a cobordism have the same oriented end points.
-/
import Canon.Models.FurtherTheorems.TangleMovie.SameSurface
import Canon.Models.FurtherTheorems.TangleMovie.Surface

/-!
# End points of the tangles of a cobordism

Outside a compact part of the open box a cobordism is the product of its first tangle with the
times, also as an oriented surface.  So its second tangle starts and ends at the same end points.

## Main results

* `FurtherTheorems.TangleMovie.TangleCobordism.wedge_pos_of_notMem`: the orientation beside the box.
* `FurtherTheorems.TangleMovie.TangleCobordism.exists_endPoint_eq_iff`: the end points agree.
-/

open Set
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

variable {k l k' l' : ℕ}

/-- The velocity of an arc with straight ends below the parameter `0`. -/
theorem HasStraightEnds.deriv_arc_of_neg {T : TangleB k l} (hT : HasStraightEnds T) (i : Fin k)
    {s : ℝ} (hs : s < 0) : deriv (T.arc i) s = inward (T.arc i 0) := by
  obtain ⟨δ, hδ, h⟩ := hT
  have he : T.arc i =ᶠ[𝓝 s] fun s => T.arc i 0 + s • inward (T.arc i 0) := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with x hx
    exact (h i x).1 (lt_trans hx hδ)
  have hd : HasDerivAt (fun s : ℝ => T.arc i 0 + s • inward (T.arc i 0))
      ((1 : ℝ) • inward (T.arc i 0)) s := ((hasDerivAt_id s).smul_const _).const_add _
  rw [he.deriv_eq, hd.deriv, one_smul]

/-- The velocity of an arc with straight ends above the parameter `1`. -/
theorem HasStraightEnds.deriv_arc_of_gt {T : TangleB k l} (hT : HasStraightEnds T) (i : Fin k)
    {s : ℝ} (hs : 1 < s) : deriv (T.arc i) s = -inward (T.arc i 1) := by
  obtain ⟨δ, hδ, h⟩ := hT
  have he : T.arc i =ᶠ[𝓝 s] fun s => T.arc i 1 + (1 - s) • inward (T.arc i 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    have hx' : 1 < x := hx
    exact (h i x).2 (by linarith)
  have hd : HasDerivAt (fun s : ℝ => T.arc i 1 + (1 - s) • inward (T.arc i 1))
      ((-1 : ℝ) • inward (T.arc i 1)) s :=
    (((hasDerivAt_id s).const_sub 1).smul_const _).const_add _
  rw [he.deriv_eq, hd.deriv, neg_smul, one_smul]

/-- A parameter outside the box next to the initial or the final point of an arc. -/
def outer (b : Bool) : ℝ := if b then 2 else -1

/-- The outer point next to an end point. -/
theorem HasStraightEnds.arc_outer {T : TangleB k l} (hT : HasStraightEnds T) (e : Fin k × Bool) :
    T.arc e.1 (outer e.2) = T.endPoint e - inward (T.endPoint e) := by
  obtain ⟨δ, hδ, h⟩ := hT
  obtain ⟨i, _ | _⟩ := e
  · show T.arc i (-1) = T.arc i 0 - inward (T.arc i 0)
    rw [(h i (-1)).1 (by linarith), neg_smul, one_smul, sub_eq_add_neg]
  · show T.arc i 2 = T.arc i 1 - inward (T.arc i 1)
    rw [(h i 2).2 (by linarith), show (1 - 2 : ℝ) = -1 by norm_num, neg_smul, one_smul,
      sub_eq_add_neg]

/-- The velocity at the outer point next to an end point. -/
theorem HasStraightEnds.deriv_arc_outer {T : TangleB k l} (hT : HasStraightEnds T)
    (e : Fin k × Bool) : deriv (T.arc e.1) (outer e.2) =
      (if e.2 then -1 else 1 : ℝ) • inward (T.endPoint e) := by
  obtain ⟨i, _ | _⟩ := e
  · exact (hT.deriv_arc_of_neg i (by norm_num [outer])).trans (one_smul ℝ _).symm
  · exact (hT.deriv_arc_of_gt i (by norm_num [outer])).trans (by simp [TangleB.endPoint])

/-- The outer point next to a point of the end lines lies outside the box. -/
theorem sub_inward_notMem {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ TangleB.endLines w h) :
    p - inward p ∉ TangleB.openBox w h := by
  have h1 := sub_smul_inward (r := 1) hp
  rw [one_smul] at h1
  rw [h1]
  rintro ⟨-, -, -, -, h2, h3⟩
  simp only at h2 h3
  split_ifs at h2 h3 <;> linarith

/-- If a prolonged tangle contains the outer point next to a point of the end lines, this is one of
its end points. -/
theorem HasStraightEnds.exists_endPoint_eq {T : TangleB k l} (hT : HasStraightEnds T)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ TangleB.endLines T.width T.height)
    (hx : p - inward p ∈ longCarrier T) : ∃ e, T.endPoint e = p := by
  obtain ⟨i | j, s, hs⟩ := mem_iUnion.1 hx
  · have h1 := sub_smul_inward (r := 1) hp
    rw [one_smul] at h1
    change T.arc i s = _ at hs
    have hsI : s ∉ Icc (0 : ℝ) 1 := by
      intro hsI
      have h2 := arc_mem_Icc T i hsI
      rw [hs, h1] at h2
      simp only at h2
      split_ifs at h2
      · linarith [h2.1]
      · linarith [h2.2]
    obtain ⟨e, r, hr, her, he, h2⟩ := hT.exists_of_notMem i hsI
    rw [hs, h1, sub_smul_inward he] at h2
    obtain ⟨hx, hz⟩ := Prod.ext_iff.1 h2
    have hz := congrArg Prod.snd hz
    simp only at hx hz
    have hh := T.height_pos
    have hpe : T.arc i e = p := by
      refine Prod.ext hx.symm (Prod.ext (he.2.2.1.trans hp.2.2.1.symm) ?_)
      split_ifs at hz with a b b
      · rw [a, b]
      · linarith
      · linarith
      · rw [he.2.2.2.resolve_left b, hp.2.2.2.resolve_left a]
    rcases her with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨(i, false), hpe⟩
    · exact ⟨(i, true), hpe⟩
  · exact (sub_inward_notMem hp (hs ▸ T.circle_mem_openBox j s)).elim

/-- A part of a positive parametrization in an open set parametrizes every surface that agrees with
the given one in this set. -/
theorem isPositiveChart_preimage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S S' O : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E}
    (h : Knot.IsPositiveChart S c V φ) (hO : IsOpen O) (hS : S ∩ O = S' ∩ O) :
    Knot.IsPositiveChart S' c (V ∩ φ ⁻¹' O) φ :=
  (h.mono inter_subset_left
    (h.contDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hO)).of_inter_eq hO hS
    (fun _ hq => hq.2) fun _ _ => rfl

namespace TangleCobordism

variable {T₀ : TangleB k l} {T₁ : TangleB k' l'} (S : TangleCobordism T₀ T₁)

/-- Outside the open box a cobordism has at all times the orientation of the product of its first
tangle with the times. -/
theorem wedge_pos_of_notMem (i : Fin k ⊕ Fin l) {s : ℝ}
    (hs : T₀.curve i s ∉ TangleB.openBox T₀.width T₀.height) (t : ℝ) :
    0 < Knot.wedge (S.coframe (T₀.curve i s, t)) (deriv (T₀.curve i) s, 0) (0, 1) := by
  obtain ⟨K, hKb, hK, hside⟩ := S.side'
  obtain ⟨δ, hδ, h0⟩ := S.bottom'
  have hT := S.hasStraightEnds_bottom
  have hsK : T₀.curve i s ∉ K := fun h => hs (hKb h)
  let O : Set ((ℝ × ℝ × ℝ) × ℝ) := {p | p.1 ∉ K}
  have hO : IsOpen O := hK.isClosed.isOpen_compl.preimage continuous_fst
  let P := product hT
  have hSP : S.carrier ∩ O = P.carrier ∩ O := by
    ext p
    exact ⟨fun h => ⟨(hside p.1 h.2 p.2).1 h.1, h.2⟩, fun h => ⟨(hside p.1 h.2 p.2).2 h.1, h.2⟩⟩
  have hch : ∀ {c : (ℝ × ℝ × ℝ) × ℝ → (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) × (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ)}
      {A : Set ((ℝ × ℝ × ℝ) × ℝ)}, (∀ p ∈ A, ∃ V φ, Knot.IsPositiveChart A c V φ ∧ p ∈ φ '' V) →
      A ∩ O = P.carrier ∩ O →
      ∀ p ∈ P.carrier ∩ O, ∃ V φ, Knot.IsPositiveChart (P.carrier ∩ O) c V φ ∧ p ∈ φ '' V := by
    intro c A h hA p hp
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := h p (hA ▸ hp).1
    exact ⟨_, φ, isPositiveChart_preimage hφ hO (by rw [hA, inter_assoc, inter_self]), q,
      ⟨hq, hp.2⟩, rfl⟩
  -- the product of the curve with the times, as a parametrization
  have hP : ∀ t ∈ (univ : Set ℝ), IsLevel T₀.width T₀.height P.carrier P.coframe T₀ t := fun t _ =>
    ⟨rfl, rfl, hT, fun _ => Iff.rfl, fun i s => by
      show 0 < Knot.wedge (velocityCoframe (velocityAt T₀ (T₀.curve i s))) _ _
      rw [velocityAt_curve hT]
      exact wedge_velocityCoframe_pos (hT.deriv_curve_ne_zero i s) _⟩
  have hPc := isPositiveChart_preimage (S' := P.carrier ∩ O)
    (isPositiveChart_of_isLevel isOpen_univ hP i s) hO (by rw [inter_assoc, inter_self])
  have hSc := isPositiveChart_preimage (S' := P.carrier ∩ O)
    (isPositiveChart_of_isLevel isOpen_Iio (fun t ht => h0 t ht) i s) hO
    (by rw [hSP, inter_assoc, inter_self])
  have hI : s ∈ Ioo (s - 1 / 2) (s + 1 / 2) := ⟨by linarith, by linarith⟩
  have hstart : OrientsAlike (P.carrier ∩ O) P.coframe S.coframe (T₀.curve i s, 0) := by
    refine ⟨_, _, hPc.mono ?_ hSc.isOpen, hSc, (s, 0), ⟨⟨hI, hδ⟩, hsK⟩, rfl⟩
    exact inter_subset_inter_left _ (prod_mono subset_rfl (subset_univ _))
  have hX : ({T₀.curve i s} : Set (ℝ × ℝ × ℝ)) ×ˢ (univ : Set ℝ) ⊆ P.carrier ∩ O := by
    rintro p ⟨hp, -⟩
    rw [mem_singleton_iff] at hp
    refine ⟨?_, fun h => hsK (hp ▸ h)⟩
    show p.1 ∈ longCarrier T₀
    rw [hp]
    exact mem_iUnion.2 ⟨i, s, rfl⟩
  have h1 := OrientsAlike.of_isPreconnected (hch P.exists_chart' rfl) (hch S.exists_chart' hSP)
    (isPreconnected_singleton.prod isPreconnected_univ) hX
    (show (T₀.curve i s, (0 : ℝ)) ∈ _ from ⟨rfl, mem_univ _⟩)
    (show (T₀.curve i s, t) ∈ _ from ⟨rfl, mem_univ _⟩) hstart
  have h2 := OrientsAlike.wedge_pos hPc (q := (s, t)) ⟨⟨hI, mem_univ _⟩, hsK⟩ h1
  rwa [fderiv_traceMap_fst hT.isMotion.isSmoothFamily, fderiv_traceMap_const] at h2

include S in
/-- The two tangles of a cobordism have the same end points, and there their arcs start or end
alike. -/
theorem exists_endPoint_eq_iff (b : Bool) (p : ℝ × ℝ × ℝ) :
    (∃ i, T₀.endPoint (i, b) = p) ↔ ∃ j, T₁.endPoint (j, b) = p := by
  obtain ⟨K, hKb, -, hside⟩ := S.side'
  obtain ⟨δ, hδ, h1⟩ := S.top'
  obtain ⟨hw, hh, -, hl, hpos⟩ := h1 1 (by linarith)
  have hT₀ := S.hasStraightEnds_bottom
  have hT₁ := S.hasStraightEnds_top
  have hend : ∀ {k l : ℕ} (T : TangleB k l) e,
      T.endPoint e ∈ TangleB.endLines T.width T.height := by
    rintro k l T ⟨i, _ | _⟩
    · exact T.arc_zero_mem i
    · exact T.arc_one_mem i
  have hlong : ∀ {p}, p ∈ TangleB.endLines T₀.width T₀.height →
      (p - inward p ∈ longCarrier T₀ ↔ p - inward p ∈ longCarrier T₁) := fun hp =>
    (hside _ (fun h => sub_inward_notMem hp (hKb h)) 1).symm.trans (hl _)
  have hsign : ∀ {e e'}, T₀.endPoint e = T₁.endPoint e' → e.2 = e'.2 := by
    intro e e' he
    have h2 := S.wedge_pos_of_notMem (Sum.inl e.1) (s := outer e.2) (by
      show T₀.arc e.1 (outer e.2) ∉ _
      rw [hT₀.arc_outer]
      exact sub_inward_notMem (hend T₀ e)) 1
    have h3 := hpos (Sum.inl e'.1) (outer e'.2)
    change 0 < Knot.wedge (S.coframe (T₀.arc e.1 _, 1)) (deriv (T₀.arc e.1) _, 0) _ at h2
    change 0 < Knot.wedge (S.coframe (T₁.arc e'.1 _, 1)) (deriv (T₁.arc e'.1) _, 0) _ at h3
    rw [hT₀.arc_outer, hT₀.deriv_arc_outer] at h2
    rw [hT₁.arc_outer, hT₁.deriv_arc_outer, ← he] at h3
    have hm : ∀ (c : (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) × (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) (a : ℝ) v w,
        Knot.wedge c (a • v, 0) w = a * Knot.wedge c (v, 0) w := by
      intro c a v w
      rw [show ((a • v, 0) : (ℝ × ℝ × ℝ) × ℝ) = a • (v, 0) by simp]
      simp only [Knot.wedge, map_smul, smul_eq_mul]
      ring
    rw [hm] at h2 h3
    rcases e with ⟨i, _ | _⟩ <;> rcases e' with ⟨j, _ | _⟩ <;> simp at h2 h3 ⊢ <;> linarith
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨⟨j, b'⟩, he⟩ := hT₁.exists_endPoint_eq (p := T₀.endPoint (i, b))
      (by rw [hw, hh]; exact hend T₀ _) ((hlong (hend T₀ _)).1
        (mem_iUnion.2 ⟨Sum.inl i, outer b, hT₀.arc_outer (i, b)⟩))
    obtain rfl : b = b' := hsign he.symm
    exact ⟨j, he⟩
  · rintro ⟨j, rfl⟩
    have hj := hend T₁ (j, b)
    rw [hw, hh] at hj
    obtain ⟨⟨i, b'⟩, he⟩ := hT₀.exists_endPoint_eq hj ((hlong hj).2
      (mem_iUnion.2 ⟨Sum.inl j, outer b, hT₁.arc_outer (j, b)⟩))
    obtain rfl : b' = b := hsign he
    exact ⟨i, he⟩

end TangleCobordism

end FurtherTheorems.TangleMovie
