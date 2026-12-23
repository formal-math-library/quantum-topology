/-
The arcs of the passages through a strip as chords of a band.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ReturnSlots.Place
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandChords
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Interleave

/-!
# The chords of a strip

The arcs of the passages of a circle through a strip, in the band with the spots blown up, are
disjoint or one. So the heights of their ends are those of chords of a periodic band.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.arcEnds`
* `Manifold3.SeifertIsotopy.LevelFrame.backEnds`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.isBandChords`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}

/-- The heights of the ends of the arcs between the edges `r` and `r'` of the band over `k`. -/
def arcEnds (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (k : ℤ) (r r' : Bool) :
    Set (ℝ × ℝ) :=
  {p | ∃ u w c e, F.IsBandArc γ k u w c e ∧
    (e u = (edgeX k r, p.1) ∧ e w = (edgeX k r', p.2) ∨
      e u = (edgeX k r', p.2) ∧ e w = (edgeX k r, p.1))}

/-- The heights of the ends of the arcs back to the edge `r`, the lower first. -/
def backEnds (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (k : ℤ) (r : Bool) : Set (ℝ × ℝ) :=
  {p | p ∈ F.arcEnds γ k r r ∧ p.1 < p.2}

variable {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {k : ℤ} {u w u' w' : ℝ} {c c' : ℝ → ℂ}
  {e e' : ℝ → ℝ × ℝ} {r r' : Bool}

omit [T2Space M] in
theorem arcEnds_swap {p : ℝ × ℝ} (hp : p ∈ F.arcEnds γ k r r') :
    p.swap ∈ F.arcEnds γ k r' r :=
  let ⟨u, w, c, e, he, h⟩ := hp
  ⟨u, w, c, e, he, h.symm⟩

omit [T2Space M] in
theorem arcEnds_add {p : ℝ × ℝ} (hp : p ∈ F.arcEnds γ k r r') (n : ℤ) :
    (p.1 + n, p.2 + n) ∈ F.arcEnds γ k r r' := by
  obtain ⟨u, w, c, e, he, h⟩ := hp
  exact ⟨u, w, _, _, he.add_height n,
    h.imp (fun g => ⟨by rw [g.1], by rw [g.2]⟩) fun g => ⟨by rw [g.1], by rw [g.2]⟩⟩

/-- The coordinates of the band that make the edge `r` the line `re = 0`. -/
private def edgeCoord (k : ℤ) (r : Bool) (q : ℝ × ℝ) : ℂ :=
  ⟨if r then k + 1 - 2 * q.1 else 2 * q.1 - k, q.2⟩

private theorem continuous_edgeCoord (k : ℤ) (r : Bool) : Continuous (edgeCoord k r) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun q : ℝ × ℝ => (if r then k + 1 - 2 * q.1 else 2 * q.1 - k, q.2))
    (Continuous.prodMk (by cases r <;> simp <;> fun_prop) continuous_snd)

private theorem injective_edgeCoord (k : ℤ) (r : Bool) : Injective (edgeCoord k r) :=
    fun q q' h => by
  simp only [edgeCoord, Complex.mk.injEq] at h
  refine Prod.ext ?_ h.2
  cases r <;> simp at h <;> linarith [h.1]

private theorem edgeCoord_edge (k : ℤ) (r r' : Bool) (y : ℝ) :
    edgeCoord k r (edgeX k r', y) = ⟨if r' = r then 0 else 1, y⟩ := by
  cases r <;> cases r' <;> simp [edgeCoord, edgeX_false, edgeX_true] <;> ring

/-- Arcs that meet have the same ends. -/
theorem IsBandArc.ends_eq (h : F.IsBandArc γ k u w c e) (hγ : IsCrossingCircle (D := D) γ)
    (hcross : ∀ t, (γ t : M) ∈ D' → ∃ d : OpenPartialHomeomorph L ℂ, γ t ∈ d.source ∧
      d (γ t) = 0 ∧ d '' (range γ ∩ d.source) = {z | z.im = 0} ∩ d.target ∧
      d '' ((Subtype.val ⁻¹' D') ∩ d.source) = {z | z.re = 0} ∩ d.target)
    (h' : F.IsBandArc γ k u' w' c' e') {x : ℝ × ℝ} (hx : x ∈ e '' Icc u w)
    (hx' : x ∈ e' '' Icc u' w') : e' u' = e u ∧ e' w' = e w := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨t', ht', he⟩ := hx'
  obtain ⟨j, rfl, rfl, hall⟩ := h.eq_of_meet hγ hcross h' ht ht' he.symm
  have hI : MapsTo (fun x : ℝ => x + j) (Icc u w) (Icc (u + j) (w + j)) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIoo : EqOn (fun x => e' (x + j)) e (Ioo u w) := fun x hx => by
    have hns := h.toIsPassage.notMem_spots hx
    have hc := hall x (Ioo_subset_Icc_self hx)
    show e' (x + j) = e x
    rw [h'.eq_liftPoint (hI (Ioo_subset_Icc_self hx)) (by rw [hc]; exact hns),
      h.eq_liftPoint (Ioo_subset_Icc_self hx) hns, hc]
  have hIcc := hIoo.of_subset_closure (h'.continuousOn_arc.comp (by fun_prop) hI)
    h.continuousOn_arc Ioo_subset_Icc_self (by rw [closure_Ioo h.lt.ne])
  exact ⟨hIcc (left_mem_Icc.2 h.lt.le), hIcc (right_mem_Icc.2 h.lt.le)⟩

variable (hT : F.IsTautCircle γ)
include hT

omit [T2Space M] hT in
/-- An arc in coordinates of the unit strip. -/
private theorem exists_set (r : Bool) {ra rb : Bool} {p : ℝ × ℝ}
    (hp : p ∈ F.arcEnds γ k ra rb) :
    ∃ (u w : ℝ) (c : ℝ → ℂ) (e : ℝ → ℝ × ℝ), F.IsBandArc γ k u w c e ∧
      ((edgeX k ra, p.1) ∈ e '' Icc u w) ∧ ((edgeX k rb, p.2) ∈ e '' Icc u w) ∧
      IsPathConnected (edgeCoord k r '' (e '' Icc u w)) ∧
      IsCompact (edgeCoord k r '' (e '' Icc u w)) ∧
      (∀ z ∈ edgeCoord k r '' (e '' Icc u w), z.re ∈ Icc (0 : ℝ) 1) ∧
      ({e u, e w} : Set (ℝ × ℝ)) = {(edgeX k ra, p.1), (edgeX k rb, p.2)} := by
  obtain ⟨u, w, c, e, he, hends⟩ := hp
  have hl := mem_image_of_mem e (left_mem_Icc.2 he.lt.le)
  have hr := mem_image_of_mem e (right_mem_Icc.2 he.lt.le)
  refine ⟨u, w, c, e, he, ?_, ?_, ?_, (isCompact_Icc.image_of_continuousOn
    he.continuousOn_arc).image (continuous_edgeCoord k r), ?_, ?_⟩
  · rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩
    exacts [g ▸ hl, g' ▸ hr]
  · rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩
    exacts [g' ▸ hr, g ▸ hl]
  · rw [← image_comp]
    exact ((convex_Icc u w).isPathConnected (nonempty_Icc.2 he.lt.le)).image'
      ((continuous_edgeCoord k r).comp_continuousOn he.continuousOn_arc)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨g, g'⟩ := mem_band.1 (he.mem_band hx)
    cases r <;> simp [edgeCoord] <;> constructor <;> linarith
  · rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g, g']
    exact pair_comm _ _

/-- Two arcs with an end apart are disjoint. -/
private theorem disjoint_or (r : Bool) {u w u' w' : ℝ} {c c' : ℝ → ℂ} {e e' : ℝ → ℝ × ℝ}
    (he : F.IsBandArc γ k u w c e) (he' : F.IsBandArc γ k u' w' c' e') {S S' : Set (ℝ × ℝ)}
    (hS : ({e u, e w} : Set (ℝ × ℝ)) = S) (hS' : ({e' u', e' w'} : Set (ℝ × ℝ)) = S')
    (hne : S ≠ S') : Disjoint (edgeCoord k r '' (e '' Icc u w))
      (edgeCoord k r '' (e' '' Icc u' w')) := by
  refine (disjoint_image_iff (injective_edgeCoord k r)).2 (disjoint_left.2 fun x hx hx' => hne ?_)
  obtain ⟨g, g'⟩ := he.ends_eq hT.isCrossingCircle hT.cross_dividing he' hx hx'
  rw [← hS, ← hS', g, g']

/-- **An arc from inside a chord back** ends inside it on its edge. -/
theorem IsTautCircle.end_mem_of_back {a b y z : ℝ} (hab : (a, b) ∈ F.arcEnds γ k r r)
    (hay : a < y) (hyb : y < b) (hyz : (y, z) ∈ F.arcEnds γ k r r') :
    r' = r ∧ a < z ∧ z < b := by
  obtain ⟨u, w, c, e, he, hea, heb, hA, hAc, hAs, hSA⟩ := exists_set r hab
  obtain ⟨u', w', c', e', he', hey, hez, hB, hBc, hBs, hSB⟩ := exists_set r hyz
  have hne : ({(edgeX k r, a), (edgeX k r, b)} : Set (ℝ × ℝ)) ≠
      {(edgeX k r, y), (edgeX k r', z)} := fun g => by
    have : (edgeX k r, y) ∈ ({(edgeX k r, a), (edgeX k r, b)} : Set (ℝ × ℝ)) := g ▸ .inl rfl
    simp at this
    rcases this with h | h <;> linarith
  have hd := disjoint_or hT r he he' hSA hSB hne
  have ma := mem_image_of_mem (edgeCoord k r) hea
  have mb := mem_image_of_mem (edgeCoord k r) heb
  have my := mem_image_of_mem (edgeCoord k r) hey
  have mz := mem_image_of_mem (edgeCoord k r) hez
  rw [edgeCoord_edge, if_pos rfl] at ma mb my
  rw [edgeCoord_edge] at mz
  by_cases hr : r' = r
  · rw [if_pos hr] at mz
    have hza : z ≠ a := fun g => disjoint_left.1 hd ma (g ▸ mz)
    have hzb : z ≠ b := fun g => disjoint_left.1 hd mb (g ▸ mz)
    refine ⟨hr, lt_of_not_ge fun g => ?_, lt_of_not_ge fun g => ?_⟩
    · exact not_interleaved hB hBc hA.isConnected.isPreconnected hAc hBs hAs hd.symm my mz ma mb
        rfl rfl hay (.inl rfl) (.inl rfl) (fun _ => lt_of_le_of_ne g hza) (fun _ => hyb)
        (by simp)
    · exact not_interleaved hA hAc hB.isConnected.isPreconnected hBc hAs hBs hd mb ma my mz
        rfl rfl hyb (.inl rfl) (.inl rfl) (fun _ => hay)
        (fun _ => lt_of_le_of_ne g (Ne.symm hzb)) (by simp)
  · rw [if_neg hr] at mz
    exact (not_interleaved hA hAc hB.isConnected.isPreconnected hBc hAs hBs hd mb ma my mz
      rfl rfl hyb (.inl rfl) (.inr rfl) (fun _ => hay) (by simp) (by simp)).elim

/-- Arcs from one point of an edge are one. -/
theorem IsTautCircle.end_eq {r'' : Bool} {y z z' : ℝ} (h : (y, z) ∈ F.arcEnds γ k r r')
    (h' : (y, z') ∈ F.arcEnds γ k r r'') (hne : r' = r → z ≠ y) : r'' = r' ∧ z' = z := by
  obtain ⟨u, w, c, e, he, hey, -, -, -, -, hS⟩ := exists_set r h
  obtain ⟨u', w', c', e', he', hey', -, -, -, -, hS'⟩ := exists_set r h'
  obtain ⟨g, g'⟩ := he.ends_eq hT.isCrossingCircle hT.cross_dividing he' hey hey'
  rw [g, g', hS] at hS'
  rcases Set.pair_eq_pair_iff.1 hS' with ⟨-, h2⟩ | ⟨-, h2⟩ <;> simp only [Prod.mk.injEq] at h2
  · exact ⟨(edgeX_ne k h2.1).symm, h2.2.symm⟩
  · exact absurd h2.2 (hne (edgeX_ne k h2.1))

/-- Arcs across keep their order. -/
theorem IsTautCircle.across_lt {p q : ℝ × ℝ} (hp : p ∈ F.arcEnds γ k false true)
    (hq : q ∈ F.arcEnds γ k false true) (hlt : p.1 < q.1) : p.2 < q.2 := by
  obtain ⟨u, w, c, e, he, hp0, hp1, hA, hAc, hAs, hSA⟩ := exists_set false hp
  obtain ⟨u', w', c', e', he', hq0, hq1, hB, hBc, hBs, hSB⟩ := exists_set false hq
  have hne : ({(edgeX k false, p.1), (edgeX k true, p.2)} : Set (ℝ × ℝ)) ≠
      {(edgeX k false, q.1), (edgeX k true, q.2)} := fun g => by
    have : (edgeX k false, p.1) ∈ ({(edgeX k false, q.1), (edgeX k true, q.2)} : Set (ℝ × ℝ)) :=
      g ▸ .inl rfl
    simp [edgeX_false, edgeX_true] at this
    linarith
  have hd := disjoint_or hT false he he' hSA hSB hne
  have m0 := mem_image_of_mem (edgeCoord k false) hp0
  have m1 := mem_image_of_mem (edgeCoord k false) hp1
  have n0 := mem_image_of_mem (edgeCoord k false) hq0
  have n1 := mem_image_of_mem (edgeCoord k false) hq1
  rw [edgeCoord_edge] at m0 m1 n0 n1
  simp only [if_true, Bool.true_eq_false, if_false] at m0 m1 n0 n1
  refine lt_of_le_of_ne (le_of_not_gt fun g => ?_) fun g => disjoint_left.1 hd m1 (g ▸ n1)
  exact not_interleaved hB hBc hA.isConnected.isPreconnected hAc hBs hAs hd.symm n0 n1 m0 m1 rfl rfl
    hlt (.inr rfl) (.inr rfl) (by simp) (by simp) fun _ _ => g

/-- **The ends of the arcs are those of chords of a band.** -/
theorem IsTautCircle.isBandChords :
    IsBandChords (F.arcEnds γ k false true) (F.backEnds γ k) where
  across_add _ hp n := F.arcEnds_add hp n
  chord_add _ _ hp n := ⟨F.arcEnds_add hp.1 n, by simpa using hp.2⟩
  across_mono _ hp _ hq := hT.across_lt hp hq
  across_eq p hp q hq he :=
    (hT.end_eq (y := p.1) hp (z' := q.2) (by rw [he]; exact hq) nofun).2.symm
  across_out r p hp q hq := fun h => by
    obtain ⟨r', z, hr, hz⟩ : ∃ (r' : Bool) (z : ℝ), r' ≠ r ∧
        ((bif r then q.2 else q.1), z) ∈ F.arcEnds γ k r r' := by
      cases r
      exacts [⟨true, q.2, nofun, hq⟩, ⟨false, q.1, nofun, F.arcEnds_swap hq⟩]
    rcases h.1.eq_or_lt with g | g
    · exact hr (hT.end_eq hp.1 (g ▸ hz) fun _ => hp.2.ne').1
    rcases h.2.eq_or_lt with g' | g'
    · exact hr (hT.end_eq (F.arcEnds_swap hp.1) (g'.symm ▸ hz) fun _ => hp.2.ne).1
    exact hr (hT.end_mem_of_back hp.1 g g' hz).1
  chord_nest r p hp q hq hlt hle := by
    rcases hle.eq_or_lt with g | g
    · have := (hT.end_eq (y := p.2) (F.arcEnds_swap hp.1) (z' := q.2) (by rw [← g]; exact hq.1)
        fun _ => hp.2.ne).2
      linarith [hq.2]
    · exact (hT.end_mem_of_back hp.1 hlt g hq.1).2.2
  chord_eq r p hp q hq he := (hT.end_eq (y := p.1) hp.1 (z' := q.2) (by rw [he]; exact hq.1)
    fun _ => hp.2.ne').2.symm

end Manifold3.SeifertIsotopy.LevelFrame

end
