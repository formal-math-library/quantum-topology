/-
The pictures met along a slide in general position: at every time the moving vertex lies on at
most one special line, and the picture is then free of incidences or has a single one.
-/
import Canon.Lemmas.Reidemeister.Incidence
import Canon.Lemmas.Reidemeister.OnLine

/-!
# The pictures of a slide in general position

A vertex `m` of a plane picture `y` (see `Canon.Lemmas.Reidemeister.Incidence`) moves while the
other vertices stay fixed.  The *fixed points* are the fixed vertices and the common points of
fixed edges; the *special lines* are the lines through two different fixed points.  Every
incidence that involves the moving vertex or one of the two moving edges puts the moving vertex
on a special line.

`Reidemeister.SlideGeneric` collects the hypotheses of general position: the fixed part has no
incidences, each of the two neighbours of `m` is not collinear with two different far points, and
`m` is not a fixed point and lies on at most one special line.  The main result,
`Reidemeister.SlideGeneric.incidenceFree_or_singleEvent`, says that such a picture has no
incidences or exactly one elementary incidence (`Reidemeister.SingleEvent`), and
`Reidemeister.SlideGeneric.incidenceFree_of_not_onLine` that it has none when `m` lies on no
special line.
-/

open Set Diagram

namespace Reidemeister

variable {ι : Type*} {next : ι → ι} {y : ι → EuclideanSpace ℝ (Fin 2)} {m : ι}

/-- The edge `e` does not contain the vertex `m`: it stays fixed when `m` moves. -/
def FixedEdge (next : ι → ι) (m e : ι) : Prop := e ≠ m ∧ next e ≠ m

/-- The point `p` of the plane is a vertex other than `m`, or a common point of two different
edges that do not contain `m`. -/
def FixedPoint (next : ι → ι) (y : ι → EuclideanSpace ℝ (Fin 2)) (m : ι)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ c, c ≠ m ∧ p = y c) ∨
    ∃ b d, b ≠ d ∧ FixedEdge next m b ∧ FixedEdge next m d ∧
      p ∈ segment ℝ (y b) (y (next b)) ∧ p ∈ segment ℝ (y d) (y (next d))

/-- The point `p` of the plane is a vertex other than `m` and `k`, or a common point of two
different edges that contain neither `m` nor `k`. -/
def FarPoint (next : ι → ι) (y : ι → EuclideanSpace ℝ (Fin 2)) (m k : ι)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ c, c ≠ m ∧ c ≠ k ∧ p = y c) ∨
    ∃ b d, b ≠ d ∧ FixedEdge next m b ∧ FixedEdge next m d ∧
      (b ≠ k ∧ next b ≠ k) ∧ (d ≠ k ∧ next d ≠ k) ∧
      p ∈ segment ℝ (y b) (y (next b)) ∧ p ∈ segment ℝ (y d) (y (next d))

/-- The picture `y` is in general position for a move of the vertex `m`.  The part of the picture
that does not contain `m` has no incidences; each of the two neighbours of `m` is not collinear
with two different far points; the vertex `m` is not a fixed point and lies on at most one line
through two different fixed points. -/
structure SlideGeneric (next : ι → ι) (y : ι → EuclideanSpace ℝ (Fin 2)) (m : ι) : Prop where
  next_inj : Function.Injective next
  next_ne : ∀ a, next a ≠ a
  next_next_ne : ∀ a, next (next a) ≠ a
  inj : ∀ c c', c ≠ m → c' ≠ m → y c = y c' → c = c'
  noVE : ∀ c e, c ≠ m → FixedEdge next m e → ¬ VertexOnEdge next y c e
  noTP : ∀ a b d, FixedEdge next m a → FixedEdge next m b → FixedEdge next m d →
    ¬ TriplePoint next y a b d
  anchor : ∀ k, next k = m ∨ next m = k → ∀ p q, FarPoint next y m k p → FarPoint next y m k q →
    p ≠ q → ¬ OnLine p q (y k)
  off : ¬ FixedPoint next y m (y m)
  oneLine : ∀ p q p' q', FixedPoint next y m p → FixedPoint next y m q →
    FixedPoint next y m p' → FixedPoint next y m q' → p ≠ q → p' ≠ q' →
    OnLine p q (y m) → OnLine p' q' (y m) → OnLine p q p' ∧ OnLine p q q'

theorem FarPoint.fixedPoint {k : ι} {p : EuclideanSpace ℝ (Fin 2)} (h : FarPoint next y m k p) :
    FixedPoint next y m p := by
  rcases h with ⟨c, hc, -, rfl⟩ | ⟨b, d, hbd, hb, hd, -, -, hpb, hpd⟩
  · exact Or.inl ⟨c, hc, rfl⟩
  · exact Or.inr ⟨b, d, hbd, hb, hd, hpb, hpd⟩

theorem fixedPoint_vertex {c : ι} (hc : c ≠ m) : FixedPoint next y m (y c) :=
  Or.inl ⟨c, hc, rfl⟩

theorem farPoint_vertex {c k : ι} (hc : c ≠ m) (hck : c ≠ k) : FarPoint next y m k (y c) :=
  Or.inl ⟨c, hc, hck, rfl⟩

namespace SlideGeneric

variable (hg : SlideGeneric next y m)
include hg

/-- A neighbour of the moving vertex is not the moving vertex. -/
theorem anchor_ne {k : ι} (hk : next k = m ∨ next m = k) : k ≠ m := by
  rintro rfl
  rcases hk with h | h
  · exact hg.next_ne _ h
  · exact hg.next_ne _ h

/-- The moving vertex is not at a fixed vertex. -/
theorem ne_vertex {c : ι} (hc : c ≠ m) : y c ≠ y m := fun h =>
  hg.off (h ▸ fixedPoint_vertex hc)

/-- The end points of a fixed edge are different points. -/
theorem fixedEdge_ne {e : ι} (he : FixedEdge next m e) : y e ≠ y (next e) := fun h =>
  hg.next_ne e (hg.inj e (next e) he.1 he.2 h).symm

/-- A neighbour of the moving vertex is not collinear with two different far points of a line. -/
theorem anchor_false {k : ι} (hk : next k = m ∨ next m = k) {A B p q : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hK : OnLine A B (y k)) (hp : OnLine A B p) (hq : OnLine A B q)
    (fp : FarPoint next y m k p) (fq : FarPoint next y m k q) (hpq : p ≠ q) : False :=
  hg.anchor k hk p q fp fq hpq (OnLine.mono hAB hp hq hK)

/-- A fixed edge whose line passes through a neighbour of the moving vertex ends at that
neighbour. -/
theorem incident_of_onLine {k e : ι} (hk : next k = m ∨ next m = k) (he : FixedEdge next m e)
    (h : OnLine (y e) (y (next e)) (y k)) : e = k ∨ next e = k := by
  by_contra hne
  rw [not_or] at hne
  exact hg.anchor k hk _ _ (farPoint_vertex he.1 hne.1) (farPoint_vertex he.2 hne.2)
    (hg.fixedEdge_ne he) h

/-- A fixed edge that ends at a neighbour `k` of the moving vertex is the segment from `k` to
another fixed vertex. -/
theorem incident_other {k e : ι} (he : FixedEdge next m e) (h : e = k ∨ next e = k) :
    ∃ o, o ≠ m ∧ o ≠ k ∧ (o = e ∨ o = next e) ∧
      segment ℝ (y e) (y (next e)) = segment ℝ (y k) (y o) := by
  rcases h with rfl | rfl
  · exact ⟨next e, he.2, hg.next_ne e, Or.inr rfl, rfl⟩
  · exact ⟨e, he.1, fun h' => hg.next_ne e h'.symm, Or.inl rfl, segment_symm ℝ _ _⟩

/-- There is only one fixed edge at a neighbour of the moving vertex. -/
theorem incident_unique {k b d : ι} (hk : next k = m ∨ next m = k) (hb : FixedEdge next m b)
    (hd : FixedEdge next m d) (hbk : b = k ∨ next b = k) (hdk : d = k ∨ next d = k) : b = d := by
  rcases hk with hk | hk
  · have hb' : next b = k := by
      rcases hbk with rfl | h
      · exact absurd hk hb.2
      · exact h
    have hd' : next d = k := by
      rcases hdk with rfl | h
      · exact absurd hk hd.2
      · exact h
    exact hg.next_inj (hb'.trans hd'.symm)
  · have hb' : b = k := by
      rcases hbk with h | h
      · exact h
      · exact absurd (hg.next_inj (h.trans hk.symm)) hb.1
    have hd' : d = k := by
      rcases hdk with h | h
      · exact h
      · exact absurd (hg.next_inj (h.trans hk.symm)) hd.1
    exact hb'.trans hd'.symm

/-- A fixed edge that contains the moving vertex spans a special line through it. -/
theorem line_of_mem_edge {e : ι} (he : FixedEdge next m e)
    (hx : y m ∈ segment ℝ (y e) (y (next e))) :
    FixedPoint next y m (y e) ∧ FixedPoint next y m (y (next e)) ∧ y e ≠ y (next e) ∧
      OnLine (y e) (y (next e)) (y m) :=
  ⟨fixedPoint_vertex he.1, fixedPoint_vertex he.2, hg.fixedEdge_ne he, onLine_of_mem_segment hx⟩

/-- A fixed point other than the neighbour `k` on the moving edge at `k` spans with `k` a special
line through the moving vertex. -/
theorem line_of_mem_moving {k : ι} (hk : next k = m ∨ next m = k) {p : EuclideanSpace ℝ (Fin 2)}
    (fp : FixedPoint next y m p) (hp : p ∈ segment ℝ (y k) (y m)) (hpk : p ≠ y k) :
    FixedPoint next y m (y k) ∧ FixedPoint next y m p ∧ y k ≠ p ∧ OnLine (y k) p (y m) :=
  ⟨fixedPoint_vertex (hg.anchor_ne hk), fp, Ne.symm hpk, (onLine_of_mem_segment hp).swap⟩

/-- Two special lines through the moving vertex are the same line. -/
theorem same_line {p q p' q' : EuclideanSpace ℝ (Fin 2)}
    (h : FixedPoint next y m p ∧ FixedPoint next y m q ∧ p ≠ q ∧ OnLine p q (y m))
    (h' : FixedPoint next y m p' ∧ FixedPoint next y m q' ∧ p' ≠ q' ∧ OnLine p' q' (y m)) :
    OnLine p q p' ∧ OnLine p q q' :=
  hg.oneLine p q p' q' h.1 h.2.1 h'.1 h'.2.1 h.2.2.1 h'.2.2.1 h.2.2.2 h'.2.2.2

/-- The moving vertex is not on a fixed edge while a fixed vertex is on a moving edge. -/
theorem not_alpha_beta {k e c : ι} (hk : next k = m ∨ next m = k) (he : FixedEdge next m e)
    (hx : y m ∈ segment ℝ (y e) (y (next e))) (hcm : c ≠ m) (hck : c ≠ k)
    (hc : y c ∈ segment ℝ (y k) (y m)) : False := by
  have hkm := hg.anchor_ne hk
  have l1 := hg.line_of_mem_edge he hx
  have l2 := hg.line_of_mem_moving hk (fixedPoint_vertex hcm) hc
    (fun h => hck (hg.inj c k hcm hkm h))
  obtain ⟨hK, hC⟩ := hg.same_line l1 l2
  have hinc := hg.incident_of_onLine hk he hK
  obtain ⟨o, hom, hok, ho, hseg⟩ := hg.incident_other he hinc
  have hO : OnLine (y e) (y (next e)) (y o) := by
    rcases ho with rfl | rfl
    · exact onLine_left _ _
    · exact onLine_right _ _
  have hco : c = o := by
    by_contra hne
    exact hg.anchor_false hk l1.2.2.1 hK hC hO (farPoint_vertex hcm hck) (farPoint_vertex hom hok)
      (fun h => hne (hg.inj c o hcm hom h))
  subst hco
  rw [hseg] at hx
  exact hg.ne_vertex hcm (eq_of_mem_segment_of_mem_segment hc hx)

/-- At most one fixed vertex lies on a given moving edge. -/
theorem beta_unique {k c c' : ι} (hk : next k = m ∨ next m = k) (hcm : c ≠ m) (hck : c ≠ k)
    (hc : y c ∈ segment ℝ (y k) (y m)) (hcm' : c' ≠ m) (hck' : c' ≠ k)
    (hc' : y c' ∈ segment ℝ (y k) (y m)) : c = c' := by
  by_contra hne
  have hkm := hg.anchor_ne hk
  have l1 := hg.line_of_mem_moving hk (fixedPoint_vertex hcm) hc
    (fun h => hck (hg.inj c k hcm hkm h))
  have l2 := hg.line_of_mem_moving hk (fixedPoint_vertex hcm') hc'
    (fun h => hck' (hg.inj c' k hcm' hkm h))
  obtain ⟨-, hC'⟩ := hg.same_line l1 l2
  exact hg.anchor_false hk l1.2.2.1 (onLine_left _ _) (onLine_right _ _) hC'
    (farPoint_vertex hcm hck) (farPoint_vertex hcm' hck') (fun h => hne (hg.inj c c' hcm hcm' h))

/-- Fixed vertices do not lie on both moving edges at the same time. -/
theorem not_beta_beta {k k' c c' : ι} (hk : next k = m ∨ next m = k)
    (hk' : next k' = m ∨ next m = k') (hkk' : k ≠ k') (hcm : c ≠ m) (hck : c ≠ k)
    (hc : y c ∈ segment ℝ (y k) (y m)) (hcm' : c' ≠ m) (hck' : c' ≠ k')
    (hc' : y c' ∈ segment ℝ (y k') (y m)) : False := by
  have hkm := hg.anchor_ne hk
  have hkm' := hg.anchor_ne hk'
  have l1 := hg.line_of_mem_moving hk (fixedPoint_vertex hcm) hc
    (fun h => hck (hg.inj c k hcm hkm h))
  have l2 := hg.line_of_mem_moving hk' (fixedPoint_vertex hcm') hc'
    (fun h => hck' (hg.inj c' k' hcm' hkm' h))
  obtain ⟨hK', -⟩ := hg.same_line l1 l2
  obtain ⟨hK, -⟩ := hg.same_line l2 l1
  have h1 : c = k' := by
    by_contra hne
    exact hg.anchor_false hk l1.2.2.1 (onLine_left _ _) (onLine_right _ _) hK'
      (farPoint_vertex hcm hck) (farPoint_vertex hkm' (Ne.symm hkk'))
      (fun h => hne (hg.inj c k' hcm hkm' h))
  have h2 : c' = k := by
    by_contra hne
    exact hg.anchor_false hk' l2.2.2.1 (onLine_left _ _) (onLine_right _ _) hK
      (farPoint_vertex hcm' hck') (farPoint_vertex hkm hkk')
      (fun h => hne (hg.inj c' k hcm' hkm h))
  subst h1 h2
  exact hkk' (hg.inj _ _ hkm hkm' (eq_of_mem_segment_of_mem_segment' hc hc'))

end SlideGeneric

/-- The edge `e` joins the vertex `m` to its neighbour `k`. -/
def MovingEdge (next : ι → ι) (m k e : ι) : Prop :=
  next k = m ∧ e = k ∨ next m = k ∧ e = m

theorem MovingEdge.anchor {k e : ι} (h : MovingEdge next m k e) : next k = m ∨ next m = k :=
  h.imp And.left And.left

namespace SlideGeneric

variable (hg : SlideGeneric next y m)
include hg

/-- Only one edge joins the moving vertex to a given neighbour. -/
theorem movingEdge_unique {k e e' : ι} (h : MovingEdge next m k e) (h' : MovingEdge next m k e') :
    e = e' := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases h' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
  · rfl
  · exact absurd (by rw [h2, h1]) (hg.next_next_ne e')
  · exact absurd (by rw [h1, h2]) (hg.next_next_ne e)
  · rfl

/-- An incidence of a vertex with an edge is either the moving vertex on a fixed edge or a fixed
vertex on a moving edge. -/
theorem vertexOnEdge_cases {c e : ι} (h : VertexOnEdge next y c e) :
    (c = m ∧ FixedEdge next m e ∧ y m ∈ segment ℝ (y e) (y (next e))) ∨
      ∃ k, MovingEdge next m k e ∧ c ≠ m ∧ c ≠ k ∧ y c ∈ segment ℝ (y k) (y m) := by
  obtain ⟨hce, hcn, hmem⟩ := h
  by_cases he : FixedEdge next m e
  · left
    have hc : c = m := by
      by_contra hc
      exact hg.noVE c e hc he ⟨hce, hcn, hmem⟩
    subst hc
    exact ⟨rfl, he, hmem⟩
  · right
    have he' : e = m ∨ next e = m := by
      by_contra h'
      rw [not_or] at h'
      exact he h'
    rcases he' with rfl | he'
    · exact ⟨next e, Or.inr ⟨rfl, rfl⟩, hce, hcn, segment_symm ℝ (y e) (y (next e)) ▸ hmem⟩
    · exact ⟨e, Or.inl ⟨he', rfl⟩, he' ▸ hcn, hce, he' ▸ hmem⟩

/-- There is at most one incidence of a vertex with an edge. -/
theorem vertexOnEdge_unique {c e c' e' : ι} (h : VertexOnEdge next y c e)
    (h' : VertexOnEdge next y c' e') : c' = c ∧ e' = e := by
  rcases hg.vertexOnEdge_cases h with ⟨rfl, he, hx⟩ | ⟨k, hke, hcm, hck, hc⟩ <;>
    rcases hg.vertexOnEdge_cases h' with ⟨rfl, he', hx'⟩ | ⟨k', hke', hcm', hck', hc'⟩
  · refine ⟨rfl, ?_⟩
    by_contra hne
    exact hg.off (Or.inr ⟨e', e, hne, he', he, hx', hx⟩)
  · exact (hg.not_alpha_beta hke'.anchor he hx hcm' hck' hc').elim
  · exact (hg.not_alpha_beta hke.anchor he' hx' hcm hck hc).elim
  · by_cases hkk : k = k'
    · subst hkk
      exact ⟨(hg.beta_unique hke.anchor hcm hck hc hcm' hck' hc').symm,
        hg.movingEdge_unique hke' hke⟩
    · exact (hg.not_beta_beta hke.anchor hke'.anchor hkk hcm hck hc hcm' hck' hc').elim

/-- A common point of a moving edge and two different fixed edges is a fixed point other than
the neighbour at which the moving edge ends. -/
theorem triple_facts {k b d : ι} (hk : next k = m ∨ next m = k) (hb : FixedEdge next m b)
    (hd : FixedEdge next m d) (hbd : b ≠ d) {p : EuclideanSpace ℝ (Fin 2)}
    (hpb : p ∈ segment ℝ (y b) (y (next b))) (hpd : p ∈ segment ℝ (y d) (y (next d))) :
    FixedPoint next y m p ∧ p ≠ y k := by
  refine ⟨Or.inr ⟨b, d, hbd, hb, hd, hpb, hpd⟩, ?_⟩
  rintro rfl
  have hkm := hg.anchor_ne hk
  have key : ∀ b', FixedEdge next m b' → y k ∈ segment ℝ (y b') (y (next b')) →
      b' = k ∨ next b' = k := by
    intro b' hb' hmem
    by_contra hne
    rw [not_or] at hne
    exact hg.noVE k b' hkm hb' ⟨Ne.symm hne.1, Ne.symm hne.2, hmem⟩
  exact hbd (hg.incident_unique hk hb hd (key b hb hpb) (key d hd hpd))

/-- If the moving vertex lies on the fixed edge `e`, every triple point on a moving edge lies on
`e`. -/
theorem triple_of_alpha {k e b d : ι} (hk : next k = m ∨ next m = k) (he : FixedEdge next m e)
    (hx : y m ∈ segment ℝ (y e) (y (next e))) (hb : FixedEdge next m b) (hd : FixedEdge next m d)
    (hbd : b ≠ d) {p : EuclideanSpace ℝ (Fin 2)} (hpk : p ∈ segment ℝ (y k) (y m))
    (hpb : p ∈ segment ℝ (y b) (y (next b))) (hpd : p ∈ segment ℝ (y d) (y (next d))) :
    b = e ∨ d = e := by
  obtain ⟨fp, hpK⟩ := hg.triple_facts hk hb hd hbd hpb hpd
  have l1 := hg.line_of_mem_edge he hx
  have l2 := hg.line_of_mem_moving hk fp hpk hpK
  obtain ⟨hK, -⟩ := hg.same_line l1 l2
  have hinc := hg.incident_of_onLine hk he hK
  obtain ⟨o, -, -, -, hseg⟩ := hg.incident_other he hinc
  have hpe : p ∈ segment ℝ (y e) (y (next e)) := by
    rw [hseg] at hx ⊢
    exact segment_subset_of_mem_segment hx hpk
  by_contra hne
  rw [not_or] at hne
  exact hg.noTP e b d he hb hd ⟨Ne.symm hne.1, Ne.symm hne.2, hbd, p, hpe, hpb, hpd⟩

/-- If the moving vertex lies on the fixed edge `e`, a fixed edge through a common point of the
two moving edges is `e`. -/
theorem triple_both_of_alpha {k k' e d : ι} (hk : next k = m ∨ next m = k)
    (hk' : next k' = m ∨ next m = k') (hkk' : k ≠ k') (he : FixedEdge next m e)
    (hx : y m ∈ segment ℝ (y e) (y (next e))) (hd : FixedEdge next m d)
    {p : EuclideanSpace ℝ (Fin 2)} (hpk : p ∈ segment ℝ (y k) (y m))
    (hpk' : p ∈ segment ℝ (y k') (y m)) (hpd : p ∈ segment ℝ (y d) (y (next d))) : d = e := by
  have hkm := hg.anchor_ne hk
  have hkm' := hg.anchor_ne hk'
  have hp : p = y m := by
    by_contra hpx
    have hUW : OnLine (y k) (y k') (y m) := onLine_of_mem_segment_of_mem_segment hpk hpk' hpx
    have l1 := hg.line_of_mem_edge he hx
    have l2 : FixedPoint next y m (y k) ∧ FixedPoint next y m (y k') ∧ y k ≠ y k' ∧
        OnLine (y k) (y k') (y m) :=
      ⟨fixedPoint_vertex hkm, fixedPoint_vertex hkm', fun h => hkk' (hg.inj k k' hkm hkm' h), hUW⟩
    obtain ⟨hK, hK'⟩ := hg.same_line l1 l2
    have hinc := hg.incident_of_onLine hk he hK
    have hinc' := hg.incident_of_onLine hk' he hK'
    obtain ⟨o, hom, hok, ho, hseg⟩ := hg.incident_other he hinc
    have hok' : o = k' := by
      rcases ho with rfl | rfl
      · rcases hinc' with h | h
        · exact h
        · rcases hinc with h2 | h2
          · exact absurd h2 hok
          · exact absurd (h2.symm.trans h) hkk'
      · rcases hinc' with h | h
        · rcases hinc with h2 | h2
          · exact absurd (h2.symm.trans h) hkk'
          · exact absurd h2 hok
        · exact h
    rw [hseg, hok'] at hx
    exact hpx (eq_of_mem_segment_of_mem_segment_of_between hx hpk hpk')
  rw [hp] at hpd
  by_contra hne
  exact hg.off (Or.inr ⟨d, e, hne, hd, he, hpd, hx⟩)

/-- If the fixed vertex `c` lies on a moving edge, every triple point on that moving edge lies on
an edge at `c`. -/
theorem triple_of_beta {k c b d : ι} (hk : next k = m ∨ next m = k) (hcm : c ≠ m) (hck : c ≠ k)
    (hc : y c ∈ segment ℝ (y k) (y m)) (hb : FixedEdge next m b) (hd : FixedEdge next m d)
    (hbd : b ≠ d) {p : EuclideanSpace ℝ (Fin 2)} (hpk : p ∈ segment ℝ (y k) (y m))
    (hpb : p ∈ segment ℝ (y b) (y (next b))) (hpd : p ∈ segment ℝ (y d) (y (next d))) :
    b = c ∨ next b = c ∨ d = c ∨ next d = c := by
  obtain ⟨fp, hpK⟩ := hg.triple_facts hk hb hd hbd hpb hpd
  have hkm := hg.anchor_ne hk
  have l1 := hg.line_of_mem_moving hk (fixedPoint_vertex hcm) hc
    (fun h => hck (hg.inj c k hcm hkm h))
  have l2 := hg.line_of_mem_moving hk fp hpk hpK
  obtain ⟨-, hP⟩ := hg.same_line l1 l2
  by_cases hpc : p = y c
  · rw [hpc] at hpb
    by_contra hne
    simp only [not_or] at hne
    exact hg.noVE c b hcm hb ⟨Ne.symm hne.1, Ne.symm hne.2.1, hpb⟩
  · have key : ∀ b', FixedEdge next m b' → p ∈ segment ℝ (y b') (y (next b')) →
        b' = k ∨ next b' = k → b' = c ∨ next b' = c := by
      intro b' hb' hpb' hinc
      obtain ⟨o, hom, hok, ho, hseg⟩ := hg.incident_other hb' hinc
      rw [hseg] at hpb'
      have hO : OnLine (y k) (y c) (y o) :=
        OnLine.anti (Ne.symm hpK) (onLine_left _ _) hP (onLine_of_mem_segment hpb').swap
      have hco : c = o := by
        by_contra hne
        exact hg.anchor_false hk l1.2.2.1 (onLine_left _ _) (onLine_right _ _) hO
          (farPoint_vertex hcm hck) (farPoint_vertex hom hok)
          (fun h => hne (hg.inj c o hcm hom h))
      rcases ho with h | h
      · left; rw [hco, h]
      · right; rw [hco, h]
    by_cases hbk : b = k ∨ next b = k
    · rcases key b hb hpb hbk with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · by_cases hdk : d = k ∨ next d = k
      · rcases key d hd hpd hdk with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · exfalso
        rw [not_or] at hbk hdk
        have fp' : FarPoint next y m k p := Or.inr ⟨b, d, hbd, hb, hd, hbk, hdk, hpb, hpd⟩
        exact hg.anchor_false hk l1.2.2.1 (onLine_left _ _) hP (onLine_right _ _) fp'
          (farPoint_vertex hcm hck) hpc

/-- If a fixed vertex lies on one moving edge, there is no triple point of the other moving edge
with two fixed edges. -/
theorem not_triple_other_of_beta {k k' c b d : ι} (hk : next k = m ∨ next m = k)
    (hk' : next k' = m ∨ next m = k') (hkk' : k ≠ k') (hcm : c ≠ m) (hck : c ≠ k)
    (hc : y c ∈ segment ℝ (y k) (y m)) (hb : FixedEdge next m b) (hd : FixedEdge next m d)
    (hbd : b ≠ d) {p : EuclideanSpace ℝ (Fin 2)} (hpk' : p ∈ segment ℝ (y k') (y m))
    (hpb : p ∈ segment ℝ (y b) (y (next b))) (hpd : p ∈ segment ℝ (y d) (y (next d))) :
    False := by
  obtain ⟨fp, hpK'⟩ := hg.triple_facts hk' hb hd hbd hpb hpd
  have hkm := hg.anchor_ne hk
  have hkm' := hg.anchor_ne hk'
  have l1 := hg.line_of_mem_moving hk (fixedPoint_vertex hcm) hc
    (fun h => hck (hg.inj c k hcm hkm h))
  have l2 := hg.line_of_mem_moving hk' fp hpk' hpK'
  obtain ⟨hK', hP⟩ := hg.same_line l1 l2
  have hck' : c = k' := by
    by_contra hne
    exact hg.anchor_false hk l1.2.2.1 (onLine_left _ _) (onLine_right _ _) hK'
      (farPoint_vertex hcm hck) (farPoint_vertex hkm' (Ne.symm hkk'))
      (fun h => hne (hg.inj c k' hcm hkm' h))
  subst hck'
  have hpK : p ≠ y k := by
    rintro rfl
    exact hkk' (hg.inj k c hkm hcm (eq_of_mem_segment_of_mem_segment' hc hpk'))
  have key : ∀ b', FixedEdge next m b' → p ∈ segment ℝ (y b') (y (next b')) →
      ¬ (b' = k ∨ next b' = k) := by
    intro b' hb' hpb' hinc
    obtain ⟨o, hom, hok, ho, hseg⟩ := hg.incident_other hb' hinc
    rw [hseg] at hpb'
    have hO : OnLine (y k) (y c) (y o) :=
      OnLine.anti (Ne.symm hpK) (onLine_left _ _) hP (onLine_of_mem_segment hpb').swap
    have hoc : o = c := by
      by_contra hne
      exact hg.anchor_false hk l1.2.2.1 (onLine_left _ _) hO (onLine_right _ _)
        (farPoint_vertex hom hok) (farPoint_vertex hcm hck)
        (fun h => hne (hg.inj o c hom hcm h))
    rw [hoc] at hpb'
    exact hpK' (eq_of_mem_segment_of_mem_segment_of_between' hc hpb' hpk')
  have fp' : FarPoint next y m k p :=
    Or.inr ⟨b, d, hbd, hb, hd, not_or.1 (key b hb hpb), not_or.1 (key d hd hpd), hpb, hpd⟩
  exact hg.anchor_false hk l1.2.2.1 (onLine_left _ _) hP (onLine_right _ _) fp'
    (farPoint_vertex hcm hck) hpK'

/-- If the fixed vertex `c` lies on a moving edge and the two moving edges have a common point
with a fixed edge, then `c` is the other neighbour of the moving vertex. -/
theorem beta_eq_of_triple_both {k k' c d : ι} (hk : next k = m ∨ next m = k)
    (hk' : next k' = m ∨ next m = k') (hkk' : k ≠ k') (hcm : c ≠ m) (hck : c ≠ k)
    (hc : y c ∈ segment ℝ (y k) (y m)) (hd : FixedEdge next m d)
    {p : EuclideanSpace ℝ (Fin 2)} (hpk : p ∈ segment ℝ (y k) (y m))
    (hpk' : p ∈ segment ℝ (y k') (y m)) (hpd : p ∈ segment ℝ (y d) (y (next d))) : c = k' := by
  have hkm := hg.anchor_ne hk
  have hkm' := hg.anchor_ne hk'
  by_cases hpx : p = y m
  · rw [hpx] at hpd
    exact (hg.not_alpha_beta hk hd hpd hcm hck hc).elim
  · have hUW : OnLine (y k) (y k') (y m) := onLine_of_mem_segment_of_mem_segment hpk hpk' hpx
    have l1 := hg.line_of_mem_moving hk (fixedPoint_vertex hcm) hc
      (fun h => hck (hg.inj c k hcm hkm h))
    have l2 : FixedPoint next y m (y k) ∧ FixedPoint next y m (y k') ∧ y k ≠ y k' ∧
        OnLine (y k) (y k') (y m) :=
      ⟨fixedPoint_vertex hkm, fixedPoint_vertex hkm', fun h => hkk' (hg.inj k k' hkm hkm' h), hUW⟩
    obtain ⟨-, hK'⟩ := hg.same_line l1 l2
    by_contra hne
    exact hg.anchor_false hk l1.2.2.1 (onLine_left _ _) (onLine_right _ _) hK'
      (farPoint_vertex hcm hck) (farPoint_vertex hkm' (Ne.symm hkk'))
      (fun h => hne (hg.inj c k' hcm hkm' h))

/-- Without incidences of vertices with edges, the two moving edges have no common point with a
fixed edge. -/
theorem not_triple_both {k k' d : ι} (hk : next k = m ∨ next m = k)
    (hk' : next k' = m ∨ next m = k') (hkk' : k ≠ k')
    (hα : ∀ e, FixedEdge next m e → y m ∉ segment ℝ (y e) (y (next e)))
    (hβ : ∀ k, next k = m ∨ next m = k → ∀ c, c ≠ m → c ≠ k → y c ∉ segment ℝ (y k) (y m))
    (hd : FixedEdge next m d) {p : EuclideanSpace ℝ (Fin 2)} (hpk : p ∈ segment ℝ (y k) (y m))
    (hpk' : p ∈ segment ℝ (y k') (y m)) (hpd : p ∈ segment ℝ (y d) (y (next d))) : False := by
  have hkm := hg.anchor_ne hk
  have hkm' := hg.anchor_ne hk'
  by_cases hpx : p = y m
  · rw [hpx] at hpd
    exact hα d hd hpd
  · have hUW : OnLine (y k) (y k') (y m) := onLine_of_mem_segment_of_mem_segment hpk hpk' hpx
    rcases hUW.mem_segment_trichotomy (fun h => hkk' (hg.inj k k' hkm hkm' h)) with h | h | h
    · exact hpx (eq_of_mem_segment_of_mem_segment_of_between h hpk hpk')
    · exact hβ k hk k' hkm' (Ne.symm hkk') h
    · exact hβ k' hk' k hkm hkk' (segment_symm ℝ (y m) (y k') ▸ h)

/-- Without incidences of vertices with edges, a fixed edge through a triple point on a moving
edge does not end at the neighbour at which the moving edge ends. -/
theorem not_incident_of_triple {k b : ι} (hk : next k = m ∨ next m = k)
    (hα : ∀ e, FixedEdge next m e → y m ∉ segment ℝ (y e) (y (next e)))
    (hβ : ∀ k, next k = m ∨ next m = k → ∀ c, c ≠ m → c ≠ k → y c ∉ segment ℝ (y k) (y m))
    (hb : FixedEdge next m b) {p : EuclideanSpace ℝ (Fin 2)} (hpK : p ≠ y k)
    (hpk : p ∈ segment ℝ (y k) (y m)) (hpb : p ∈ segment ℝ (y b) (y (next b))) :
    ¬ (b = k ∨ next b = k) := by
  intro hinc
  obtain ⟨o, hom, hok, ho, hseg⟩ := hg.incident_other hb hinc
  rw [hseg] at hpb
  rcases mem_segment_or_mem_segment hpk hpb hpK with h | h
  · exact hα b hb (hseg ▸ h)
  · exact hβ k hk o hom hok h

/-- Without incidences of vertices with edges, a triple point on a moving edge is a far point. -/
theorem farPoint_of_triple {k b d : ι} (hk : next k = m ∨ next m = k)
    (hα : ∀ e, FixedEdge next m e → y m ∉ segment ℝ (y e) (y (next e)))
    (hβ : ∀ k, next k = m ∨ next m = k → ∀ c, c ≠ m → c ≠ k → y c ∉ segment ℝ (y k) (y m))
    (hb : FixedEdge next m b) (hd : FixedEdge next m d) (hbd : b ≠ d)
    {p : EuclideanSpace ℝ (Fin 2)} (hpk : p ∈ segment ℝ (y k) (y m))
    (hpb : p ∈ segment ℝ (y b) (y (next b))) (hpd : p ∈ segment ℝ (y d) (y (next d))) :
    FarPoint next y m k p := by
  obtain ⟨-, hpK⟩ := hg.triple_facts hk hb hd hbd hpb hpd
  exact Or.inr ⟨b, d, hbd, hb, hd, not_or.1 (hg.not_incident_of_triple hk hα hβ hb hpK hpk hpb),
    not_or.1 (hg.not_incident_of_triple hk hα hβ hd hpK hpk hpd), hpb, hpd⟩

/-- Without incidences of vertices with edges, two triple points on the same moving edge have the
same fixed edges. -/
theorem triple_unique {k b d b' d' : ι} (hk : next k = m ∨ next m = k)
    (hα : ∀ e, FixedEdge next m e → y m ∉ segment ℝ (y e) (y (next e)))
    (hβ : ∀ k, next k = m ∨ next m = k → ∀ c, c ≠ m → c ≠ k → y c ∉ segment ℝ (y k) (y m))
    (hb : FixedEdge next m b) (hd : FixedEdge next m d) (hbd : b ≠ d)
    (hb' : FixedEdge next m b') (hd' : FixedEdge next m d') (hbd' : b' ≠ d')
    {p p' : EuclideanSpace ℝ (Fin 2)} (hpk : p ∈ segment ℝ (y k) (y m))
    (hpb : p ∈ segment ℝ (y b) (y (next b))) (hpd : p ∈ segment ℝ (y d) (y (next d)))
    (hpk' : p' ∈ segment ℝ (y k) (y m)) (hpb' : p' ∈ segment ℝ (y b') (y (next b')))
    (hpd' : p' ∈ segment ℝ (y d') (y (next d'))) :
    (b' = b ∨ b' = d) ∧ (d' = b ∨ d' = d) := by
  obtain ⟨fp, hpK⟩ := hg.triple_facts hk hb hd hbd hpb hpd
  obtain ⟨fp', hpK'⟩ := hg.triple_facts hk hb' hd' hbd' hpb' hpd'
  have l1 := hg.line_of_mem_moving hk fp hpk hpK
  have l2 := hg.line_of_mem_moving hk fp' hpk' hpK'
  obtain ⟨-, hP'⟩ := hg.same_line l1 l2
  have far := hg.farPoint_of_triple hk hα hβ hb hd hbd hpk hpb hpd
  have far' := hg.farPoint_of_triple hk hα hβ hb' hd' hbd' hpk' hpb' hpd'
  have hpp : p = p' := by
    by_contra hne
    exact hg.anchor_false hk l1.2.2.1 (onLine_left _ _) (onLine_right _ _) hP' far far' hne
  rw [← hpp] at hpb' hpd'
  constructor
  · by_contra hne
    rw [not_or] at hne
    exact hg.noTP b d b' hb hd hb' ⟨hbd, Ne.symm hne.1, Ne.symm hne.2, p, hpb, hpd, hpb'⟩
  · by_contra hne
    rw [not_or] at hne
    exact hg.noTP b d d' hb hd hd' ⟨hbd, Ne.symm hne.1, Ne.symm hne.2, p, hpb, hpd, hpd'⟩

/-- Without incidences of vertices with edges, the two moving edges do not both carry a triple
point. -/
theorem not_triple_triple {k k' b d b' d' : ι} (hk : next k = m ∨ next m = k)
    (hk' : next k' = m ∨ next m = k') (hkk' : k ≠ k')
    (hα : ∀ e, FixedEdge next m e → y m ∉ segment ℝ (y e) (y (next e)))
    (hβ : ∀ k, next k = m ∨ next m = k → ∀ c, c ≠ m → c ≠ k → y c ∉ segment ℝ (y k) (y m))
    (hb : FixedEdge next m b) (hd : FixedEdge next m d) (hbd : b ≠ d)
    (hb' : FixedEdge next m b') (hd' : FixedEdge next m d') (hbd' : b' ≠ d')
    {p p' : EuclideanSpace ℝ (Fin 2)} (hpk : p ∈ segment ℝ (y k) (y m))
    (hpb : p ∈ segment ℝ (y b) (y (next b))) (hpd : p ∈ segment ℝ (y d) (y (next d)))
    (hpk' : p' ∈ segment ℝ (y k') (y m)) (hpb' : p' ∈ segment ℝ (y b') (y (next b')))
    (hpd' : p' ∈ segment ℝ (y d') (y (next d'))) : False := by
  have hkm := hg.anchor_ne hk
  have hkm' := hg.anchor_ne hk'
  obtain ⟨fp, hpK⟩ := hg.triple_facts hk hb hd hbd hpb hpd
  obtain ⟨fp', hpK'⟩ := hg.triple_facts hk' hb' hd' hbd' hpb' hpd'
  have l1 := hg.line_of_mem_moving hk fp hpk hpK
  have l2 := hg.line_of_mem_moving hk' fp' hpk' hpK'
  obtain ⟨hK', -⟩ := hg.same_line l1 l2
  have far := hg.farPoint_of_triple hk hα hβ hb hd hbd hpk hpb hpd
  have hne : p ≠ y k' := by
    rintro rfl
    exact hβ k hk k' hkm' (Ne.symm hkk') hpk
  exact hg.anchor_false hk l1.2.2.1 (onLine_left _ _) (onLine_right _ _) hK' far
    (farPoint_vertex hkm' (Ne.symm hkk')) hne

/-- Every edge is fixed or one of the two moving edges. -/
theorem fixedEdge_or {u : ι} (hu : next u = m) (e : ι) : FixedEdge next m e ∨ e = u ∨ e = m := by
  by_cases h1 : e = m
  · exact Or.inr (Or.inr h1)
  · by_cases h2 : next e = m
    · exact Or.inr (Or.inl (hg.next_inj (h2.trans hu.symm)))
    · exact Or.inl ⟨h1, h2⟩

/-- To prove a statement about the three edges of a triple point that does not depend on their
order, it is enough to treat a moving edge with two fixed edges, and the two moving edges with a
fixed edge. -/
theorem triple_elim {u : ι} (hu : next u = m) {C : ι → ι → ι → Prop}
    (hC12 : ∀ a b d, C a b d → C b a d) (hC23 : ∀ a b d, C a b d → C a d b)
    (h1 : ∀ k e b d p, MovingEdge next m k e → FixedEdge next m b → FixedEdge next m d → b ≠ d →
      p ∈ segment ℝ (y k) (y m) → p ∈ segment ℝ (y b) (y (next b)) →
      p ∈ segment ℝ (y d) (y (next d)) → C e b d)
    (h2 : ∀ d p, FixedEdge next m d → p ∈ segment ℝ (y u) (y m) →
      p ∈ segment ℝ (y (next m)) (y m) → p ∈ segment ℝ (y d) (y (next d)) → C u m d)
    {a b d : ι} (h : TriplePoint next y a b d) : C a b d := by
  have core1 : ∀ a b d, TriplePoint next y a b d → a = u ∨ a = m → FixedEdge next m b →
      FixedEdge next m d → C a b d := by
    rintro a b d ⟨-, -, hbd, p, hpa, hpb, hpd⟩ (rfl | rfl) hb hd
    · exact h1 a a b d p (Or.inl ⟨hu, rfl⟩) hb hd hbd (hu ▸ hpa) hpb hpd
    · exact h1 (next a) a b d p (Or.inr ⟨rfl, rfl⟩) hb hd hbd
        (segment_symm ℝ (y a) (y (next a)) ▸ hpa) hpb hpd
  have core2 : ∀ a b d, TriplePoint next y a b d → a = u → b = m → FixedEdge next m d →
      C a b d := by
    rintro a b d ⟨-, -, -, p, hpa, hpb, hpd⟩ rfl rfl hd
    exact h2 d p hd (hu ▸ hpa) (segment_symm ℝ (y b) (y (next b)) ▸ hpb) hpd
  have hum : u ≠ m := fun h' => hg.next_ne m (h' ▸ hu)
  have core3 : ∀ a b d, TriplePoint next y a b d → a = u ∨ a = m → b = u ∨ b = m →
      FixedEdge next m d → C a b d := by
    rintro a b d habd (rfl | rfl) (rfl | rfl) hd
    · exact absurd rfl habd.1
    · exact core2 _ _ _ habd rfl rfl hd
    · exact hC12 _ _ _ (core2 _ _ _ habd.swap₁₂ rfl rfl hd)
    · exact absurd rfl habd.1
  rcases hg.fixedEdge_or hu a with ha | ha <;> rcases hg.fixedEdge_or hu b with hb | hb <;>
    rcases hg.fixedEdge_or hu d with hd | hd
  · exact absurd h (hg.noTP a b d ha hb hd)
  · exact hC23 _ _ _ (hC12 _ _ _ (core1 _ _ _ h.rotate.rotate hd ha hb))
  · exact hC12 _ _ _ (core1 _ _ _ h.swap₁₂ hb ha hd)
  · exact hC12 _ _ _ (hC23 _ _ _ (core3 _ _ _ h.rotate hb hd ha))
  · exact core1 _ _ _ h ha hb hd
  · exact hC23 _ _ _ (core3 _ _ _ h.swap₂₃ ha hd hb)
  · exact core3 _ _ _ h ha hb hd
  · exfalso
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
    · exact h.1 rfl
    · exact h.1 rfl
    · exact h.2.1 rfl
    · exact h.2.2.1 rfl
    · exact h.2.2.1 rfl
    · exact h.2.1 rfl
    · exact h.1 rfl
    · exact h.1 rfl

/-- **The pictures of a slide in general position.**  If the picture `y` is in general position
for a move of the vertex `m`, it has no incidences or exactly one elementary incidence. -/
theorem incidenceFree_or_singleEvent {u : ι} (hu : next u = m) :
    IncidenceFree next y ∨ SingleEvent next y := by
  have hku : next u = m ∨ next m = u := Or.inl hu
  have hkw : next (next m) = m ∨ next m = next m := Or.inr rfl
  have huw : u ≠ next m := fun h => hg.next_next_ne u (by rw [hu]; exact h.symm)
  by_cases hinc : ∃ c e, VertexOnEdge next y c e
  · right; left
    obtain ⟨c, e, hce⟩ := hinc
    refine ⟨c, e, hce, fun c' e' h' => hg.vertexOnEdge_unique hce h', ?_⟩
    intro a b d habd
    refine hg.triple_elim hu (C := fun a b d => (a = e ∨ b = e ∨ d = e) ∧
      (a = c ∨ next a = c ∨ b = c ∨ next b = c ∨ d = c ∨ next d = c)) ?_ ?_ ?_ ?_ habd
    · intro a b d h; tauto
    · intro a b d h; tauto
    · intro k e₁ b d p hke hb hd hbd hpk hpb hpd
      rcases hg.vertexOnEdge_cases hce with ⟨rfl, he, hx⟩ | ⟨k₀, hke₀, hcm, hck, hc⟩
      · constructor
        · rcases hg.triple_of_alpha hke.anchor he hx hb hd hbd hpk hpb hpd with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rcases hke with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inl rfl
      · by_cases hkk : k₀ = k
        · subst hkk
          refine ⟨Or.inl (hg.movingEdge_unique hke hke₀), ?_⟩
          rcases hg.triple_of_beta hke.anchor hcm hck hc hb hd hbd hpk hpb hpd with h | h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact (hg.not_triple_other_of_beta hke₀.anchor hke.anchor hkk hcm hck hc hb hd hbd
            hpk hpb hpd).elim
    · intro d p hd hpu hpw hpd
      rcases hg.vertexOnEdge_cases hce with ⟨rfl, he, hx⟩ | ⟨k₀, hke₀, hcm, hck, hc⟩
      · exact ⟨Or.inr (Or.inr (hg.triple_both_of_alpha hku hkw huw he hx hd hpu hpw hpd)),
          Or.inr (Or.inr (Or.inl rfl))⟩
      · rcases hke₀ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · have hk₀ : e = u := hg.next_inj (h1.trans hu.symm)
          subst hk₀
          have hcw := hg.beta_eq_of_triple_both hku hkw huw hcm hck hc hd hpu hpw hpd
          exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inl hcw.symm)))⟩
        · subst h1
          have hcu := hg.beta_eq_of_triple_both hkw hku (Ne.symm huw) hcm hck hc hd hpw hpu hpd
          exact ⟨Or.inr (Or.inl rfl), Or.inl hcu.symm⟩
  · have hno : ∀ c e, ¬ VertexOnEdge next y c e := fun c e h => hinc ⟨c, e, h⟩
    have hα : ∀ e, FixedEdge next m e → y m ∉ segment ℝ (y e) (y (next e)) :=
      fun e he hx => hno m e ⟨Ne.symm he.1, Ne.symm he.2, hx⟩
    have hβ : ∀ k, next k = m ∨ next m = k → ∀ c, c ≠ m → c ≠ k →
        y c ∉ segment ℝ (y k) (y m) := by
      intro k hk c hcm hck hc
      rcases hk with hk | hk
      · exact hno c k ⟨hck, hk ▸ hcm, hk ▸ hc⟩
      · subst hk
        exact hno c m ⟨hcm, hck, segment_symm ℝ (y (next m)) (y m) ▸ hc⟩
    by_cases htp : ∃ a b d, TriplePoint next y a b d
    · right; right
      obtain ⟨a, b, d, habd⟩ := htp
      refine ⟨hno, a, b, d, habd, ?_⟩
      refine hg.triple_elim hu (C := fun a b d => ∀ a' b' d', TriplePoint next y a' b' d' →
        (a' = a ∨ a' = b ∨ a' = d) ∧ (b' = a ∨ b' = b ∨ b' = d) ∧ (d' = a ∨ d' = b ∨ d' = d))
        ?_ ?_ ?_ ?_ habd
      · intro a b d h a' b' d' h'
        obtain ⟨h1, h2, h3⟩ := h a' b' d' h'
        exact ⟨or_left_comm.1 h1, or_left_comm.1 h2, or_left_comm.1 h3⟩
      · intro a b d h a' b' d' h'
        obtain ⟨h1, h2, h3⟩ := h a' b' d' h'
        exact ⟨h1.imp_right Or.symm, h2.imp_right Or.symm, h3.imp_right Or.symm⟩
      · intro k e₁ b d p hke hb hd hbd hpk hpb hpd a' b' d' h'
        refine hg.triple_elim hu (C := fun a' b' d' => (a' = e₁ ∨ a' = b ∨ a' = d) ∧
          (b' = e₁ ∨ b' = b ∨ b' = d) ∧ (d' = e₁ ∨ d' = b ∨ d' = d)) ?_ ?_ ?_ ?_ h'
        · intro a b d h
          exact ⟨h.2.1, h.1, h.2.2⟩
        · intro a b d h
          exact ⟨h.1, h.2.2, h.2.1⟩
        · intro k' e₂ b' d' p' hke' hb' hd' hbd' hpk' hpb' hpd'
          by_cases hkk : k = k'
          · subst hkk
            obtain ⟨h1, h2⟩ := hg.triple_unique hke.anchor hα hβ hb hd hbd hb' hd' hbd' hpk hpb hpd
              hpk' hpb' hpd'
            exact ⟨Or.inl (hg.movingEdge_unique hke' hke), Or.inr h1, Or.inr h2⟩
          · exact (hg.not_triple_triple hke.anchor hke'.anchor hkk hα hβ hb hd hbd hb' hd' hbd'
              hpk hpb hpd hpk' hpb' hpd').elim
        · intro d' p' hd' hpu hpw hpd'
          exact (hg.not_triple_both hku hkw huw hα hβ hd' hpu hpw hpd').elim
      · intro d p hd hpu hpw hpd
        exact (hg.not_triple_both hku hkw huw hα hβ hd hpu hpw hpd).elim
    · left
      exact ⟨hno, fun a b d h => htp ⟨a, b, d, h⟩⟩

/-- If moreover the moving vertex lies on no line through two different fixed points, the picture
has no incidences. -/
theorem incidenceFree_of_not_onLine {u : ι} (hu : next u = m)
    (hoff : ∀ p q, FixedPoint next y m p → FixedPoint next y m q → p ≠ q → ¬ OnLine p q (y m)) :
    IncidenceFree next y := by
  have hku : next u = m ∨ next m = u := Or.inl hu
  have hkw : next (next m) = m ∨ next m = next m := Or.inr rfl
  have huw : u ≠ next m := fun h => hg.next_next_ne u (by rw [hu]; exact h.symm)
  have hkm := hg.anchor_ne hku
  have hkm' := hg.anchor_ne hkw
  have hα : ∀ e, FixedEdge next m e → y m ∉ segment ℝ (y e) (y (next e)) := by
    intro e he hx
    have l := hg.line_of_mem_edge he hx
    exact hoff _ _ l.1 l.2.1 l.2.2.1 l.2.2.2
  constructor
  · intro c e hce
    rcases hg.vertexOnEdge_cases hce with ⟨rfl, he, hx⟩ | ⟨k, hke, hcm, hck, hc⟩
    · exact hα e he hx
    · have l := hg.line_of_mem_moving hke.anchor (fixedPoint_vertex hcm) hc
        (fun h => hck (hg.inj c k hcm (hg.anchor_ne hke.anchor) h))
      exact hoff _ _ l.1 l.2.1 l.2.2.1 l.2.2.2
  · intro a b d habd
    refine hg.triple_elim hu (C := fun _ _ _ => False) (fun _ _ _ h => h) (fun _ _ _ h => h)
      ?_ ?_ habd
    · intro k e b d p hke hb hd hbd hpk hpb hpd
      obtain ⟨fp, hpK⟩ := hg.triple_facts hke.anchor hb hd hbd hpb hpd
      have l := hg.line_of_mem_moving hke.anchor fp hpk hpK
      exact hoff _ _ l.1 l.2.1 l.2.2.1 l.2.2.2
    · intro d p hd hpu hpw hpd
      by_cases hpx : p = y m
      · rw [hpx] at hpd
        exact hα d hd hpd
      · exact hoff _ _ (fixedPoint_vertex hkm) (fixedPoint_vertex hkm')
          (fun h => huw (hg.inj u (next m) hkm hkm' h))
          (onLine_of_mem_segment_of_mem_segment hpu hpw hpx)

end SlideGeneric

end Reidemeister
