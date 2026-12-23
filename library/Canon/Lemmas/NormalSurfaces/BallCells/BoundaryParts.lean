/-
The two sides of a state on the boundary of a tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.ArcCircles
import Canon.Lemmas.NormalSurfaces.BallCells.FaceRegions

/-!
# The division of the boundary of a tetrahedron by a state

The regions of a state in the four faces of a tetrahedron form one side of a division of the
boundary, those of the other side of the state the other.  The parts of a side belong to the
components of the state on the tetrahedron, and the two sides meet in disjoint circles.

* `NormalSurfaces.State.faceSides`: the two sides.
* `NormalSurfaces.State.boundaryPart`: the part of a component.
* `NormalSurfaces.State.faceSides_inter_faceSet`: a side in one face consists of its regions.
* `NormalSurfaces.State.exists_circles_faceSides`: the sides meet in disjoint circles.
* `NormalSurfaces.State.boundaryPart_subset_closure`: parts are thick.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology NormalSurface BallCut

namespace NormalSurfaces

variable {N : ℕ}

namespace Point

/-- The place of a point on its edge. -/
noncomputable def centre (p : Point N) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => p.1 c / ((N : ℝ) + 1), fun c => by positivity, by
    rw [← Finset.sum_div, ← Nat.cast_sum, p.2.1, Nat.cast_add, Nat.cast_one,
      div_self (by positivity)]⟩

/-- The place of a point is in its arc. -/
theorem centre_mem_arc (p : Point N) : p.centre ∈ p.arc := by
  obtain ⟨a, b, h⟩ := p.2.2
  refine ⟨⟨a, b, fun c ha hb => ?_⟩, fun c => ?_⟩
  · show (p.1 c : ℝ) / _ = 0
    rw [h c ha hb, Nat.cast_zero, zero_div]
  · show |_ * ((p.1 c : ℝ) / _) - _| ≤ _
    rw [mul_div_cancel₀ _ (by positivity), sub_self, abs_zero]
    norm_num

/-- The place of a point is in the faces of the point. -/
theorem centre_mem_faceSet {p : Point N} {a : Fin 4} (h : p.OnFace a) : p.centre ∈ faceSet a := by
  show (p.1 a : ℝ) / _ = 0
  rw [h, Nat.cast_zero, zero_div]

/-- A place on the edges has an edge, which carries every point in whose arc it lies. -/
theorem exists_edge {p : Point N} {x : stdSimplex ℝ (Fin 4)} (hp : x ∈ p.arc) :
    ∃ u v, u ≠ v ∧ (∀ c, c ≠ u → c ≠ v → (x : Fin 4 → ℝ) c = 0) ∧
      ∀ r : Point N, x ∈ r.arc →
        (∀ c, c ≠ u → c ≠ v → r.1 c = 0) ∧ r.1 u + r.1 v = N + 1 := by
  obtain ⟨⟨u₀, v₀, h⟩, -⟩ := hp
  have key : ∀ u v : Fin 4, ∃ u' v', u' ≠ v' ∧ ∀ c, c ≠ u' → c ≠ v' → c ≠ u ∧ c ≠ v := by decide
  obtain ⟨u, v, huv, huv'⟩ := key u₀ v₀
  have hx : ∀ c, c ≠ u → c ≠ v → (x : Fin 4 → ℝ) c = 0 := fun c hu hv =>
    h c (huv' c hu hv).1 (huv' c hu hv).2
  refine ⟨u, v, huv, hx, fun r hr => ?_⟩
  have h0 : ∀ c, c ≠ u → c ≠ v → r.1 c = 0 := fun c hu hv =>
    Point.onFace_of_mem_arc hr (hx c hu hv)
  exact ⟨h0, (Finset.sum_pair huv).symm.trans <| (Finset.sum_subset (Finset.subset_univ _)
    fun c _ hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact h0 c hc.1 hc.2).trans r.2.1⟩

/-- Different points whose arcs meet are neighbours; where they meet lies in no other arc and in
two faces only. -/
theorem adj_of_mem_arc {p q : Point N} {x : stdSimplex ℝ (Fin 4)} (hp : x ∈ p.arc)
    (hq : x ∈ q.arc) (hne : p ≠ q) :
    p.Adj q ∧ (∀ r : Point N, x ∈ r.arc → r = p ∨ r = q) ∧
      ∃ c₁ c₂, c₁ ≠ c₂ ∧ x ∈ faceSet c₁ ∧ x ∈ faceSet c₂ ∧
        ∀ c, x ∈ faceSet c → c = c₁ ∨ c = c₂ := by
  obtain ⟨u, v, huv, hx, hon⟩ := exists_edge hp
  have ext : ∀ {r r' : Point N}, x ∈ r.arc → x ∈ r'.arc → r.1 u = r'.1 u → r = r' :=
    fun {r r'} hr hr' e => Subtype.ext <| funext fun c => by
      obtain ⟨h, hs⟩ := hon r hr
      obtain ⟨h', hs'⟩ := hon r' hr'
      by_cases hu : c = u
      · subst hu; exact e
      by_cases hv : c = v
      · subst hv; omega
      rw [h c hu hv, h' c hu hv]
  obtain ⟨hp0, hps⟩ := hon p hp
  obtain ⟨hq0, hqs⟩ := hon q hq
  have hu : p.1 u ≠ q.1 u := fun e => hne (ext hp hq e)
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hd : ∀ r : Point N, x ∈ r.arc →
      -(1 / 2) ≤ ((N : ℝ) + 1) * (x : Fin 4 → ℝ) u - r.1 u ∧
        ((N : ℝ) + 1) * (x : Fin 4 → ℝ) u - r.1 u ≤ 1 / 2 ∧
        -(1 / 2) ≤ ((N : ℝ) + 1) * (x : Fin 4 → ℝ) v - r.1 v := fun r hr =>
    ⟨(abs_le.1 (hr.2 u)).1, (abs_le.1 (hr.2 u)).2, (abs_le.1 (hr.2 v)).1⟩
  obtain ⟨hp1, hp2, hp3⟩ := hd p hp
  obtain ⟨hq1, hq2, hq3⟩ := hd q hq
  have hstep : p.1 u + 1 = q.1 u ∨ q.1 u + 1 = p.1 u := by
    have h1 : p.1 u ≤ q.1 u + 1 := by exact_mod_cast (show (p.1 u : ℝ) ≤ q.1 u + 1 by linarith)
    have h2 : q.1 u ≤ p.1 u + 1 := by exact_mod_cast (show (q.1 u : ℝ) ≤ p.1 u + 1 by linarith)
    omega
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · rcases hstep with e | e
    · exact ⟨v, u, huv.symm, fun c hv hu => ⟨hp0 c hu hv, hq0 c hu hv⟩, by omega, e⟩
    · exact ⟨u, v, huv, fun c hu hv => ⟨hp0 c hu hv, hq0 c hu hv⟩, e, by omega⟩
  · obtain ⟨hr1, hr2, -⟩ := hd r hr
    by_contra hcon
    push Not at hcon
    have e1 : r.1 u ≠ p.1 u := fun e => hcon.1 (ext hr hp e)
    have e2 : r.1 u ≠ q.1 u := fun e => hcon.2 (ext hr hq e)
    have h1 : r.1 u ≤ p.1 u + 1 := by exact_mod_cast (show (r.1 u : ℝ) ≤ p.1 u + 1 by linarith)
    have h2 : p.1 u ≤ r.1 u + 1 := by exact_mod_cast (show (p.1 u : ℝ) ≤ r.1 u + 1 by linarith)
    have h3 : r.1 u ≤ q.1 u + 1 := by exact_mod_cast (show (r.1 u : ℝ) ≤ q.1 u + 1 by linarith)
    have h4 : q.1 u ≤ r.1 u + 1 := by exact_mod_cast (show (q.1 u : ℝ) ≤ r.1 u + 1 by linarith)
    omega
  · have hpos : 0 < (x : Fin 4 → ℝ) u ∧ 0 < (x : Fin 4 → ℝ) v := by
      have hp0' : (0 : ℝ) ≤ p.1 u := Nat.cast_nonneg _
      have hq0' : (0 : ℝ) ≤ q.1 u := Nat.cast_nonneg _
      rcases hstep with e | e
      · have e' : (p.1 u : ℝ) + 1 = q.1 u := by exact_mod_cast e
        have hv1 : (1 : ℝ) ≤ p.1 v := by exact_mod_cast (show 1 ≤ p.1 v by omega)
        constructor <;> refine (mul_pos_iff_of_pos_left hn).1 ?_ <;> linarith
      · have e' : (q.1 u : ℝ) + 1 = p.1 u := by exact_mod_cast e
        have hv1 : (1 : ℝ) ≤ q.1 v := by exact_mod_cast (show 1 ≤ q.1 v by omega)
        constructor <;> refine (mul_pos_iff_of_pos_left hn).1 ?_ <;> linarith
    have key : ∀ u v : Fin 4, u ≠ v → ∃ c₁ c₂, c₁ ≠ c₂ ∧ c₁ ≠ u ∧ c₁ ≠ v ∧ c₂ ≠ u ∧ c₂ ≠ v ∧
        ∀ c, c = u ∨ c = v ∨ c = c₁ ∨ c = c₂ := by decide
    obtain ⟨c₁, c₂, hc, h1u, h1v, h2u, h2v, hall⟩ := key u v huv
    refine ⟨c₁, c₂, hc, hx c₁ h1u h1v, hx c₂ h2u h2v, fun c hc' => ?_⟩
    rcases hall c with rfl | rfl | h | h
    exacts [absurd hc' hpos.1.ne', absurd hc' hpos.2.ne', .inl h, .inr h]

end Point

/-- The sides of a face are where it meets the other faces. -/
theorem mem_faceBoundary_of_mem {a a' : Fin 4} (h : a' ≠ a) {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ faceSet a) (hx' : x ∈ faceSet a') : x ∈ faceBoundary a :=
  ⟨hx, a', h, hx'⟩

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} (Q : State g N) {t : τ}

/-- The two sides of the division of the boundary of a tetrahedron: on the side `true` the
regions of the state, on the side `false` those of its other side. -/
noncomputable def faceSides (t : τ) (b : Bool) : Set (stdSimplex ℝ (Fin 4)) :=
  ⋃ a, ⋃ p, (bif b then Q else Q.dual).faceRegion (t, a) p

/-- The part of the boundary of a tetrahedron that belongs to the component of `p`. -/
noncomputable def boundaryPart (t : τ) (p : Point N) : Set (stdSimplex ℝ (Fin 4)) :=
  ⋃ q ∈ {q | Q.Conn t p q}, ⋃ a, Q.faceRegion (t, a) q

variable {Q}

/-- The other side of the other side is the first. -/
theorem faceSides_dual (Q : State g N) (t : τ) (b : Bool) :
    Q.dual.faceSides t b = Q.faceSides t !b := by
  cases b <;> simp [faceSides]

/-- A region continues into the faces that it meets. -/
theorem exists_mem_faceRegion_of_mem {a a' : Fin 4} {p : Point N} {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ Q.faceRegion (t, a) p) (hx' : x ∈ faceSet a') :
    ∃ q, Q.rel (t, a) p q ∧ x ∈ Q.faceRegion (t, a') q := by
  rcases eq_or_ne a' a with rfl | h
  · exact ⟨p, rel_self_of_mem_faceRegion hx, hx⟩
  obtain ⟨hxa, hm⟩ := (Q.faceRegion_inter_faceBoundary (t, a) p).subset
    ⟨hx, mem_faceBoundary_of_mem h (Q.faceRegion_subset (t, a) p hx) hx'⟩
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hm
  exact ⟨q, hq, faceSet_inter_arc_subset_faceRegion (f := (t, a')) (Point.onFace_of_mem_arc hxq hx')
    (Q.rel_mem' hq).2.2.2 ⟨hx', hxq⟩⟩

/-- A side consists in each face of its regions there. -/
theorem faceSides_inter_faceSet (Q : State g N) (t : τ) (b : Bool) (a : Fin 4) :
    Q.faceSides t b ∩ faceSet a = ⋃ p, (bif b then Q else Q.dual).faceRegion (t, a) p := by
  refine Subset.antisymm ?_ (subset_inter (fun x hx => mem_iUnion.2 ⟨a, hx⟩)
    (iUnion_subset fun p => faceRegion_subset _ _ p))
  rintro x ⟨hx, hxa⟩
  simp only [faceSides, mem_iUnion] at hx
  obtain ⟨a', p, hp⟩ := hx
  obtain ⟨q, -, hq⟩ := exists_mem_faceRegion_of_mem hp hxa
  exact mem_iUnion.2 ⟨q, hq⟩

/-- Glued faces are divided alike. -/
theorem image_permPoint_faceSides (Q : State g N) (f : τ × Fin 4) (b : Bool) :
    permPoint (g.vertexMap f) '' (Q.faceSides f.1 b ∩ faceSet f.2) =
      Q.faceSides (g.partner f).1 b ∩ faceSet (g.partner f).2 := by
  rw [faceSides_inter_faceSet, faceSides_inter_faceSet, image_iUnion]
  refine Subset.antisymm (iUnion_subset fun p => ?_) (iUnion_subset fun q => ?_)
  · rw [image_permPoint_faceRegion]
    exact subset_iUnion_of_subset _ subset_rfl
  · refine subset_iUnion_of_subset (q.map (g.vertexMap f)⁻¹) ?_
    rw [image_permPoint_faceRegion, ← Point.map_mul, mul_inv_cancel, Point.map_one]

/-- The two sides cover the boundary. -/
theorem faceSides_union (Q : State g N) (t : τ) :
    Q.faceSides t true ∪ Q.faceSides t false = simplexBoundary := by
  refine Subset.antisymm ?_ fun x ⟨a, ha⟩ => ?_
  · refine union_subset ?_ ?_ <;> refine iUnion_subset fun a => iUnion_subset fun p x hx => ?_ <;>
      exact ⟨a, faceRegion_subset _ _ _ hx⟩
  · rcases Q.exists_mem_faceRegion (t, a) ha with ⟨p, hp⟩ | ⟨r, hr⟩
    · exact .inl (mem_iUnion₂.2 ⟨a, p, hp⟩)
    · exact .inr (mem_iUnion₂.2 ⟨a, r, hr⟩)

/-- A part is closed. -/
theorem isClosed_boundaryPart (Q : State g N) (t : τ) (p : Point N) :
    _root_.IsClosed (Q.boundaryPart t p) :=
  (toFinite _).isClosed_biUnion fun q _ => isClosed_iUnion_of_finite fun a =>
    Q.isClosed_faceRegion (t, a) q

/-- A part is in its side. -/
theorem boundaryPart_subset (Q : State g N) (t : τ) (p : Point N) :
    Q.boundaryPart t p ⊆ Q.faceSides t true :=
  iUnion₂_subset fun q _ => iUnion_subset fun a => subset_iUnion₂_of_subset a q subset_rfl

/-- The parts fill the side. -/
theorem iUnion_boundaryPart (Q : State g N) (t : τ) :
    ⋃ p, Q.boundaryPart t p = Q.faceSides t true := by
  refine Subset.antisymm (iUnion_subset (Q.boundaryPart_subset t))
    (iUnion_subset fun a => iUnion_subset fun p x hx => ?_)
  exact mem_iUnion.2 ⟨p, mem_biUnion (show p ∈ {q | Q.Conn t p q} from
    Q.conn_refl (Q.rel_mem' (rel_self_of_mem_faceRegion hx)).2.2.1) (mem_iUnion.2 ⟨a, hx⟩)⟩

/-- Joined points have one part. -/
theorem boundaryPart_congr {p q : Point N} (h : Q.Conn t p q) :
    Q.boundaryPart t p = Q.boundaryPart t q := by
  rw [boundaryPart, boundaryPart, show {r | Q.Conn t p r} = {r | Q.Conn t q r} from
    Set.ext fun r => ⟨h.symm.trans, h.trans⟩]

/-- Parts of different components are disjoint. -/
theorem disjoint_boundaryPart {p q : Point N} (h : ¬ Q.Conn t p q) :
    Disjoint (Q.boundaryPart t p) (Q.boundaryPart t q) := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [boundaryPart, mem_iUnion] at hx hx'
  obtain ⟨p', hp', a, hxp⟩ := hx
  obtain ⟨q', hq', a', hxq⟩ := hx'
  obtain ⟨s, hs, hxs⟩ := exists_mem_faceRegion_of_mem hxp (Q.faceRegion_subset (t, a') q' hxq)
  have hrel : Q.rel (t, a') s q' := by
    by_contra hne
    exact disjoint_left.1 (disjoint_faceRegion hne) hxs hxq
  exact h ((hp'.trans (Q.conn_of_rel hs)).trans ((Q.conn_of_rel hrel).trans hq'.symm))

/-- A part is connected. -/
theorem isConnected_boundaryPart {p : Point N} (hp : p ∈ Q.pts t) :
    IsConnected (Q.boundaryPart t p) := by
  set W : Point N → Set (stdSimplex ℝ (Fin 4)) := fun q => ⋃ a, Q.faceRegion (t, a) q
  have hcentre : ∀ {q : Point N} {a}, q ∈ Q.pts t → q.OnFace a →
      q.centre ∈ Q.faceRegion (t, a) q := fun {q a} hq ha =>
    faceSet_inter_arc_subset_faceRegion (f := (t, a)) ha hq
      ⟨q.centre_mem_faceSet ha, q.centre_mem_arc⟩
  have hface : ∀ q : Point N, ∃ a, q.OnFace a := fun q => by
    obtain ⟨u, v, h⟩ := q.2.2
    have key : ∀ u v : Fin 4, ∃ c, c ≠ u ∧ c ≠ v := by decide
    obtain ⟨c, hu, hv⟩ := key u v
    exact ⟨c, h c hu hv⟩
  have hW : ∀ q, q ∈ Q.pts t → IsPreconnected (W q) := by
    intro q hq
    have hsub : W q = ⋃ a : {a // q.OnFace a}, Q.faceRegion (t, a.1) q := by
      refine Subset.antisymm (iUnion_subset fun a x hx => mem_iUnion.2
        ⟨⟨a, (Q.rel_mem' (rel_self_of_mem_faceRegion hx)).1⟩, hx⟩)
        (iUnion_subset fun a => subset_iUnion_of_subset a.1 subset_rfl)
    rw [hsub]
    exact isPreconnected_iUnion ⟨q.centre, mem_iInter.2 fun a => hcentre hq a.2⟩
      fun a => Q.isPreconnected_faceRegion _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := hface p
    exact ⟨p.centre, mem_biUnion (show p ∈ {q | Q.Conn t p q} from Q.conn_refl hp)
      (mem_iUnion.2 ⟨a, hcentre hp ha⟩)⟩
  refine IsPreconnected.biUnion_of_reflTransGen (s := W) (fun q hq => hW q hq.2.1)
    fun u hu v hv => ?_
  set R : Point N → Point N → Prop := fun i j => (W i ∩ W j).Nonempty ∧ i ∈ {q | Q.Conn t p q}
  have hsym : ∀ i j, R i j → Q.Conn t p j → R j i := fun i j h hj => ⟨inter_comm (W i) _ ▸ h.1, hj⟩
  have step : ∀ x y, Relation.EqvGen (fun x y => ∃ a, Q.rel (t, a) x y) x y →
      ((Q.Conn t p x ∧ Relation.ReflTransGen R u x) ↔
        (Q.Conn t p y ∧ Relation.ReflTransGen R u y)) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨a, ha⟩ := h
      have hxy : (W x ∩ W y).Nonempty := by
        obtain ⟨hxa, -, hxY, -⟩ := Q.rel_mem' ha
        exact ⟨x.centre, mem_iUnion.2 ⟨a, hcentre hxY hxa⟩,
          mem_iUnion.2 ⟨a, faceRegion_congr ha ▸ hcentre hxY hxa⟩⟩
      exact ⟨fun ⟨hc, hr⟩ => ⟨hc.trans (Q.conn_of_rel ha), hr.tail ⟨hxy, hc⟩⟩,
        fun ⟨hc, hr⟩ => ⟨hc.trans (Q.conn_of_rel ha).symm,
          hr.tail ⟨inter_comm (W x) _ ▸ hxy, hc⟩⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact ((step u v ((hu.symm.trans hv).2.2)).1 ⟨hu, .refl⟩).2

/-- **A part is thick: its points off the other side are dense in it.** -/
theorem boundaryPart_subset_closure (Q : State g N) (t : τ) (p : Point N) :
    Q.boundaryPart t p ⊆ closure (Q.boundaryPart t p \ Q.faceSides t false) := by
  intro x hx
  simp only [boundaryPart, mem_iUnion] at hx
  obtain ⟨q, hq, a, hxq⟩ := hx
  have hball := isBallPair_faceRegion (rel_self_of_mem_faceRegion hxq)
  refine closure_mono ?_ ((subset_closure_sdiff_of_isBallPair hball) hxq)
  intro y hy
  refine ⟨mem_biUnion hq (mem_iUnion.2 ⟨a, hy.1⟩), fun hyX => hy.2 ?_⟩
  obtain ⟨r, hr⟩ := mem_iUnion.1 ((Q.faceSides_inter_faceSet t false a).subset
    ⟨hyX, Q.faceRegion_subset (t, a) q hy.1⟩)
  exact .inr (mem_iUnion.2 ⟨r, hy.1, hr⟩)

/-- **The two sides meet in disjoint circles.** -/
theorem exists_circles_faceSides (Q : State g N) (t : τ) :
    ∃ (m : ℕ) (Γ : Fin m → Set (stdSimplex ℝ (Fin 4))),
      (∀ i, ∃ γ : Circle → stdSimplex ℝ (Fin 4),
        Continuous γ ∧ Function.Injective γ ∧ range γ = Γ i) ∧
      (Pairwise fun i j => Disjoint (Γ i) (Γ j)) ∧
      ⋃ i, Γ i = Q.faceSides t true ∩ Q.faceSides t false := by
  classical
  set C : Fin 4 × Point N × Point N → Set (stdSimplex ℝ (Fin 4)) :=
    fun c => Q.faceRegion (t, c.1) c.2.1 ∩ Q.dual.faceRegion (t, c.1) c.2.2
  let κ := {S // S ∈ range C ∧ S.Nonempty}
  have : Finite κ :=
    ((finite_range C).subset fun S (h : S ∈ range C ∧ S.Nonempty) => h.1).to_subtype
  have hex : ∀ k : κ, ∃ e : unitInterval → stdSimplex ℝ (Fin 4), ∃ c, C c = k.1 ∧
      Continuous e ∧ Function.Injective e ∧ range e = k.1 ∧
      ∀ s, e s ∈ faceBoundary c.1 ↔ s = 0 ∨ s = 1 := by
    rintro ⟨_, ⟨c, rfl⟩, hne⟩
    obtain ⟨e, h1, h2, h3, h4⟩ := exists_arc_faceRegion_inter hne
    exact ⟨e, c, rfl, h1, h2, h3, h4⟩
  choose e c hC hc hinj hrange hend using hex
  have hmem : ∀ k s, e k s ∈ Q.faceRegion (t, (c k).1) (c k).2.1 ∧
      e k s ∈ Q.dual.faceRegion (t, (c k).1) (c k).2.2 := fun k s =>
    (hC k).superset ((hrange k).subset (mem_range_self s))
  have hface : ∀ k s, e k s ∈ faceSet (c k).1 := fun k s => Q.faceRegion_subset _ _ (hmem k s).1
  have hsame : ∀ k l s u, (c k).1 = (c l).1 → e k s = e l u → k = l := by
    intro k l s u hf he
    obtain ⟨k1, k2⟩ := hmem k s
    obtain ⟨l1, l2⟩ := hmem l u
    rw [he, hf] at k1 k2
    refine Subtype.ext ((hC k).symm.trans (Eq.trans ?_ (hC l)))
    have h1 : Q.rel (t, (c l).1) (c k).2.1 (c l).2.1 := by
      by_contra hne
      exact disjoint_left.1 (disjoint_faceRegion hne) k1 l1
    have h2 : Q.dual.rel (t, (c l).1) (c k).2.2 (c l).2.2 := by
      by_contra hne
      exact disjoint_left.1 (disjoint_faceRegion hne) k2 l2
    show Q.faceRegion _ _ ∩ Q.dual.faceRegion _ _ = _
    rw [hf, faceRegion_congr h1, faceRegion_congr h2]
  have hoff : ∀ k l, k ≠ l → ∀ s u, e k s = e l u → (s = 0 ∨ s = 1) ∧ (u = 0 ∨ u = 1) := by
    intro k l hkl s u he
    have hf : (c k).1 ≠ (c l).1 := fun hf => hkl (hsame k l s u hf he)
    exact ⟨(hend k s).1 (mem_faceBoundary_of_mem hf.symm (hface k s) (he ▸ hface l u)),
      (hend l u).1 (mem_faceBoundary_of_mem hf (hface l u) (he ▸ hface k s))⟩
  have hlocal : ∀ d : κ × Bool, ∃ q r : Point N, q ∈ Q.pts t ∧ r ∉ Q.pts t ∧
      arcEnd e d ∈ q.arc ∧ arcEnd e d ∈ r.arc := by
    rintro ⟨k, b⟩
    obtain ⟨h1, h2⟩ := hmem k (bif b then 1 else 0)
    have hb : arcEnd e (k, b) ∈ faceBoundary (c k).1 :=
      (hend k _).2 (by cases b <;> simp)
    obtain ⟨-, hq⟩ := (Q.faceRegion_inter_faceBoundary _ _).subset ⟨h1, hb⟩
    obtain ⟨-, hr⟩ := (Q.dual.faceRegion_inter_faceBoundary _ _).subset ⟨h2, hb⟩
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hq
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 hr
    exact ⟨q, r, (Q.rel_mem' hq).2.2.2, (Q.dual.rel_mem' hr).2.2.2, hxq, hxr⟩
  have hends : ∀ d : κ × Bool, ∃! d', d' ≠ d ∧ arcEnd e d' = arcEnd e d := by
    intro d
    obtain ⟨q, r, hq, hr, hxq, hxr⟩ := hlocal d
    obtain ⟨-, -, c₁, c₂, h12, h1, h2, honly⟩ :=
      Point.adj_of_mem_arc hxq hxr fun e' => hr (e' ▸ hq)
    obtain ⟨a, ha, hane, hcases⟩ : ∃ a, arcEnd e d ∈ faceSet a ∧ a ≠ (c d.1).1 ∧
        ∀ a', arcEnd e d ∈ faceSet a' → a' = (c d.1).1 ∨ a' = a := by
      rcases honly _ (hface d.1 _) with e' | e'
      · exact ⟨c₂, h2, e' ▸ h12.symm, fun a' h' => e' ▸ honly a' h'⟩
      · exact ⟨c₁, h1, e' ▸ h12, fun a' h' => e' ▸ (honly a' h').symm⟩
    have hm1 := faceSet_inter_arc_subset_faceRegion (Q := Q) (f := (t, a))
      (Point.onFace_of_mem_arc hxq ha) hq ⟨ha, hxq⟩
    have hm2 := faceSet_inter_arc_subset_faceRegion (Q := Q.dual) (f := (t, a))
      (Point.onFace_of_mem_arc hxr ha) hr ⟨ha, hxr⟩
    set k' : κ := ⟨C (a, q, r), mem_range_self _, _, hm1, hm2⟩
    obtain ⟨s, hs⟩ := (hrange k').superset ⟨hm1, hm2⟩
    have hk : k' ≠ d.1 := by
      intro h
      have hmid : e d.1 ⟨1 / 2, by norm_num, by norm_num⟩ ∈ C (a, q, r) :=
        (congrArg Subtype.val h).superset ((hrange d.1).subset (mem_range_self _))
      rcases (hend d.1 _).1 (mem_faceBoundary_of_mem hane (hface d.1 _)
        (Q.faceRegion_subset (t, a) q hmid.1)) with h' | h' <;>
        have := congrArg Subtype.val h' <;> norm_num at this
    obtain ⟨b, rfl⟩ : ∃ b : Bool, s = bif b then 1 else 0 := by
      rcases (hoff k' d.1 hk s _ hs).1 with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    refine ⟨(k', b), ⟨fun h => hk (congrArg Prod.fst h), hs⟩, fun d' hd' => ?_⟩
    obtain ⟨hne, he⟩ := hd'
    have heq : arcEnd e d' = arcEnd e (k', b) := he.trans hs.symm
    have hfin : ∀ {d₁ d₂ : κ × Bool}, arcEnd e d₁ = arcEnd e d₂ → d₁.1 = d₂.1 → d₁ = d₂ := by
      rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h (rfl : k₁ = k₂)
      have := hinj k₁ h
      cases b₁ <;> cases b₂ <;> simp at this <;> rfl
    have hk'a : (c k').1 = a := by
      rcases hcases _ (hs ▸ hface k' _ : arcEnd e d ∈ faceSet (c k').1) with h | h
      · exact absurd (hsame k' d.1 _ _ h hs) hk
      · exact h
    rcases hcases _ (he ▸ hface d'.1 _ : arcEnd e d ∈ faceSet (c d'.1).1) with h | h
    · exact absurd (hfin he (hsame d'.1 d.1 _ _ h he)) hne
    · exact hfin heq (hsame d'.1 k' _ _ (h.trans hk'a.symm) heq)
  obtain ⟨m, Γ, hΓ, hdisj, hU⟩ := exists_circles_of_arcs hc hinj hoff hends
  refine ⟨m, Γ, hΓ, hdisj, hU.trans (Subset.antisymm ?_ fun x hx => ?_)⟩
  · refine iUnion_subset fun k => ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨mem_iUnion₂.2 ⟨_, _, (hmem k s).1⟩, mem_iUnion₂.2 ⟨_, _, (hmem k s).2⟩⟩
  · obtain ⟨a, ha⟩ := (Q.faceSides_union t).subset (.inl hx.1)
    obtain ⟨p, hp⟩ := mem_iUnion.1 ((Q.faceSides_inter_faceSet t true a).subset ⟨hx.1, ha⟩)
    obtain ⟨r, hr⟩ := mem_iUnion.1 ((Q.faceSides_inter_faceSet t false a).subset ⟨hx.2, ha⟩)
    exact mem_iUnion.2 ⟨⟨C (a, p, r), mem_range_self _, x, hp, hr⟩, (hrange _).superset ⟨hp, hr⟩⟩

end State

end NormalSurfaces
