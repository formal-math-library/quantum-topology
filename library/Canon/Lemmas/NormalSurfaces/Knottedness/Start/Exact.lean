/-
The first stage of an exterior is exact.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.ExteriorData
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.Vertex

/-!
# Exactness of the first stage

A closed level on the first stage is one height for each tetrahedron and vertex, equal at the two
ends of an edge in the boundary.  Its changes along the edges of the tetrahedra are values that
add up round every tetrahedron and vanish on the boundary, so they come from values at the
vertices, and what is left is one number for each tetrahedron.

## Main results

* `IsStageData.isExact_start`.
-/

namespace NormalSurfaces.Knottedness

open Equiv PatternedComplex TruncatedTetrahedron Stage

namespace TruncatedTetrahedron

/-- Every vertex of a face has a dart in its hexagon with tail there. -/
theorem exists_hexagon_tail : ∀ a b : Fin 4, a ≠ b →
    ∃ x, region x = .hexagon b ∧ x.1 = a := by
  decide +kernel

/-- The long edge from a vertex to another lies between two hexagons. -/
theorem exists_long_between : ∀ a b : Fin 4, a ≠ b → ∃ x : Dart, x.1 = a ∧ farEnd x = b ∧
    (flip x).1 = b ∧ x.2.1 = x.2.2 ∧
      ∃ c d, region x = .hexagon c ∧ region (flip x) = .hexagon d := by
  decide +kernel

end TruncatedTetrahedron

namespace PatternedComplex

variable {C : PatternedComplex} {A : Type*} [AddCommGroup A]

/-- A closed level does not change along rims off the gluing. -/
theorem IsClosedLevel.apply_next {h : Fin C.size → A} (hh : C.IsClosedLevel h) {d : Fin C.size}
    (hd : C.kind d ≠ .glued) : h (C.next d) = h d := by
  cases e : C.kind d with
  | glued => exact absurd e hd
  | lake => exact hh.apply_next_lake d e
  | cap => exact hh.apply_next_cap d e

variable {E : Fin C.size → Bool} (hE : C.IsTruncatable E) {h : Fin (truncate hE).size → A}
  (hh : (truncate hE).IsClosedLevel h)
include hh

/-- Off the gluing the level goes on with the next dart. -/
theorem IsClosedLevel.apply_truncNext {u : C.TruncDart E} (hu : truncKind u ≠ .glued) :
    h (truncEquiv E (truncNext hE u)) = h (truncEquiv E u) := by
  rw [← truncate_next hE u]
  exact hh.apply_next (by rwa [truncate_kind])

/-- The level goes on at the tail. -/
theorem IsClosedLevel.apply_truncRot (u : C.TruncDart E) :
    h (truncEquiv E (truncNext hE (truncFlip u))) = h (truncEquiv E u) := by
  rw [← truncate_rot hE u]
  exact hh.apply_rot _

/-- A closed level is equal on the two sides of a truncated edge and round its tails. -/
theorem IsClosedLevel.apply_old_rot (d : Fin C.size) :
    h (truncEquiv E (.old (C.rot d))) = h (truncEquiv E (.old d)) := by
  by_cases hd : E d = true
  · -- through the short edge at the tail
    have h₁ := hh.apply_truncRot hE (.old d)
    simp only [truncFlip, dif_pos hd, truncNext] at h₁
    have h₂ := hh.apply_truncRot hE (.old (C.rot d))
    rw [truncNext_truncFlip_old hE (hE.rot_false hd),
      dif_pos (show E (C.rot (C.rot (C.rot d))) = true by rw [C.rot_rot_rot]; exact hd)] at h₂
    simp only [C.rot_rot_rot] at h₂
    have h₃ := hh.apply_truncRot hE (.across ⟨d, hd⟩)
    simp only [truncFlip, truncNext] at h₃
    have h₄ := hh.apply_truncNext hE (u := .back ⟨d, hd⟩) (hE.third d hd)
    simp only [truncNext] at h₄
    rw [← h₂, ← h₄, h₃, h₁]
  · have h₁ := hh.apply_truncRot hE (.old d)
    rw [truncNext_truncFlip_old hE hd] at h₁
    by_cases h₂ : E (C.rot (C.rot d)) = true
    · rw [dif_pos h₂] at h₁
      have h₃ := hh.apply_truncNext hE (u := .back ⟨_, h₂⟩) (hE.third _ h₂)
      simp only [truncNext, C.rot_rot_rot] at h₃
      rw [h₃, h₁]
    · rwa [dif_neg h₂] at h₁

/-- A closed level is equal at the two ends of a truncated edge. -/
theorem IsClosedLevel.apply_old_flip {d : Fin C.size} (hd : E d = true) :
    h (truncEquiv E (.old (C.flip d))) = h (truncEquiv E (.old d)) := by
  have h₁ := hh.apply_truncRot hE (.old d)
  simp only [truncFlip, dif_pos hd, truncNext] at h₁
  have h₂ := hh.apply_truncNext hE (u := .across ⟨d, hd⟩) (by simp [truncKind])
  simp only [truncNext] at h₂
  have hf : E (C.flip d) = true := (hE.flip d).trans hd
  have h₃ := hh.apply_truncRot hE (.old (C.flip d))
  simp only [truncFlip, dif_pos hf, truncNext] at h₃
  have h₄ := hh.apply_truncNext hE (u := .side ⟨C.flip d, hf⟩) (by simp [truncKind])
  simp only [truncNext] at h₄
  rw [← h₃, h₄, h₂, h₁]

/-- A closed level goes on along old rims off the gluing. -/
theorem IsClosedLevel.apply_old_next {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    h (truncEquiv E (.old (C.next d))) = h (truncEquiv E (.old d)) := by
  have h₁ := hh.apply_truncNext hE (u := .old d) hd
  by_cases h₂ : E (C.rot (C.next d)) = true
  · simp only [truncNext, dif_pos h₂] at h₁
    have h₃ := hh.apply_truncNext hE (u := .back ⟨_, h₂⟩) (hE.third _ h₂)
    simp only [truncNext, C.rot_rot_rot] at h₃
    rw [h₃, h₁]
  · simp only [truncNext, dif_neg h₂] at h₁
    exact h₁

omit hh in
/-- The jump at an old glued dart. -/
theorem levelJump_truncate_old {d : Fin C.size} (hd : C.kind d = .glued) :
    (truncate hE).levelJump h (truncEquiv E (.old d)) =
      h (truncEquiv E (.old (C.next (C.glue d)))) - h (truncEquiv E (.old d)) := by
  have hk : (truncate hE).kind (truncEquiv E (.old d)) = .glued := by rwa [truncate_kind]
  rw [levelJump_of_glued hk, truncate_glue, truncate_next]
  simp only [truncGlue, truncNext_old_of_glued hE ((C.kind_glue d).trans hd)]

/-- The jump is one along an old glued rim. -/
theorem IsClosedLevel.levelJump_old_next {d : Fin C.size} (hd : C.kind d = .glued) :
    (truncate hE).levelJump h (truncEquiv E (.old (C.next d))) =
      (truncate hE).levelJump h (truncEquiv E (.old d)) := by
  rw [← truncNext_old_of_glued hE hd, ← truncate_next hE]
  exact hh.jump_next _ (by rwa [truncate_kind])

end PatternedComplex

namespace IsStageData

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

/-- What is kept round the tails does not change with the next dart at a tail. -/
theorem value_symm_rot {g : Fin (n * 36) → ZMod 2} (hrot : ∀ d, g (turn n d) = g d) (i : Fin n)
    (x : Dart) :
    g ((dartEquiv n).symm (i, TruncatedTetrahedron.rot x)) = g ((dartEquiv n).symm (i, x)) := by
  have := hrot ((dartEquiv n).symm (i, x))
  rwa [show turn n ((dartEquiv n).symm (i, x)) =
    (dartEquiv n).symm (i, TruncatedTetrahedron.rot x) from
      (dartEquiv n).injective (by simp [dartEquiv_lift])] at this

/-- What is kept along the rims off the gluing does not change with the next dart of such a
rim. -/
theorem value_symm_next {g : Fin (n * 36) → ZMod 2}
    (hnext : ∀ d, kindOf v (dartEquiv n d) ≠ .glued → g (turn n (reverse n d)) = g d) {i : Fin n}
    {x : Dart} (hx : kindOf v (i, x) ≠ .glued) :
    g ((dartEquiv n).symm (i, TruncatedTetrahedron.rot (TruncatedTetrahedron.flip x))) =
      g ((dartEquiv n).symm (i, x)) := by
  have := hnext ((dartEquiv n).symm (i, x)) (by simpa using hx)
  rwa [show turn n (reverse n ((dartEquiv n).symm (i, x))) =
    (dartEquiv n).symm (i, TruncatedTetrahedron.rot (TruncatedTetrahedron.flip x)) from
      (dartEquiv n).injective (by simp [dartEquiv_lift])] at this

/-- What is kept round the tails and along the rims off the gluing depends on the tetrahedron
and the vertex alone. -/
theorem value_eq_of_tail (g : Fin (n * 36) → ZMod 2) (hrot : ∀ d, g (turn n d) = g d)
    (hnext : ∀ d, kindOf v (dartEquiv n d) ≠ .glued → g (turn n (reverse n d)) = g d)
    (i : Fin n) (x : Dart) :
    g ((dartEquiv n).symm (i, x)) = g ((dartEquiv n).symm (i, (x.1, 0, 0))) := by
  let G : Fin n → Dart → ZMod 2 := fun i x => g ((dartEquiv n).symm (i, x))
  have hGr : ∀ i x, G i (TruncatedTetrahedron.rot x) = G i x := value_symm_rot hrot
  have hGn : ∀ i x, kindOf v (i, x) ≠ .glued →
      G i (TruncatedTetrahedron.rot (TruncatedTetrahedron.flip x)) = G i x :=
    fun _ _ => value_symm_next hnext
  show G i x = G i (x.1, 0, 0)
  have tri : ∀ x, ∃ y, region y = .triangle x.1 ∧ G i y = G i x := by
    intro x
    obtain ⟨a, ha⟩ := exists_rot_triangle x
    have h₁ := (Prod.ext_iff.1 (tail_rot x)).1
    have h₂ := (Prod.ext_iff.1 (tail_rot (TruncatedTetrahedron.rot x))).1
    simp only at h₁ h₂
    rcases ha with ha | ha | ha
    · exact ⟨x, fst_eq_of_region_eq_triangle _ _ ha ▸ ha, rfl⟩
    · exact ⟨_, ((fst_eq_of_region_eq_triangle _ _ ha).symm.trans h₁) ▸ ha, hGr i x⟩
    · exact ⟨_, ((fst_eq_of_region_eq_triangle _ _ ha).symm.trans (h₂.trans h₁)) ▸ ha,
        (hGr i _).trans (hGr i x)⟩
  have rim : ∀ y z a, region y = .triangle a → region z = .triangle a → G i z = G i y := by
    intro y z a hy hz
    obtain ⟨k, hk⟩ := exists_next_pow_eq y z (hy.trans hz.symm)
    rw [← hk]
    clear hk
    generalize (k : ℕ) = m
    induction m generalizing y with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Perm.mul_apply,
        ih _ ((region_rot_flip y).trans hy)]
      exact hGn i y (by simp [kindOf, hy]; split <;> simp)
  obtain ⟨y, hy, hy'⟩ := tri x
  obtain ⟨z, hz, hz'⟩ := tri (x.1, 0, 0)
  rw [← hy', rim z y _ hz hy, hz']

/-- What is also kept across the edges in the boundary is equal at their two ends. -/
theorem value_eq_of_boundary_edge (g : Fin (n * 36) → ZMod 2) (hrot : ∀ d, g (turn n d) = g d)
    (hnext : ∀ d, kindOf v (dartEquiv n d) ≠ .glued → g (turn n (reverse n d)) = g d)
    (hflip : ∀ d, boundaryBridge v d = true → g (reverse n d) = g d) {p : Fin n × Fin 4}
    (hp : partner v p = none) {a b : Fin 4} (hab : a ≠ b) (ha : v p.1 a ∈ faceSet v p)
    (hb : v p.1 b ∈ faceSet v p) :
    g ((dartEquiv n).symm (p.1, (a, 0, 0))) = g ((dartEquiv n).symm (p.1, (b, 0, 0))) := by
  let G : Fin n → Dart → ZMod 2 := fun i x => g ((dartEquiv n).symm (i, x))
  have hGr : ∀ i x, G i (TruncatedTetrahedron.rot x) = G i x := value_symm_rot hrot
  have hGn : ∀ i x, kindOf v (i, x) ≠ .glued →
      G i (TruncatedTetrahedron.rot (TruncatedTetrahedron.flip x)) = G i x :=
    fun _ _ => value_symm_next hnext
  have hG : ∀ i x, G i x = g ((dartEquiv n).symm (i, (x.1, 0, 0))) :=
    value_eq_of_tail g hrot hnext
  obtain ⟨x, rfl, rfl, hfb, hl, c, c', hc, hc'⟩ := exists_long_between a b hab
  suffices G p.1 (TruncatedTetrahedron.flip x) = G p.1 x by
    rw [hG, hG, hfb] at this
    exact this.symm
  by_cases hk : kindOf v (p.1, x) = .glued
  · by_cases hk' : kindOf v (p.1, TruncatedTetrahedron.flip x) = .glued
    · have hbr : boundaryBridge v ((dartEquiv n).symm (p.1, x)) = true := by
        simp only [boundaryBridge, decide_eq_true_eq, apply_symm_apply, dartEquiv_lift]
        exact ⟨hk, hk', p, hp, ha, hb⟩
      have := hflip _ hbr
      rwa [show reverse n ((dartEquiv n).symm (p.1, x)) =
        (dartEquiv n).symm (p.1, TruncatedTetrahedron.flip x) from
          (dartEquiv n).injective (by simp [dartEquiv_lift])] at this
    · have := hGn p.1 _ hk'
      rw [show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip x) = x from
        flipFun_flipFun x, hGr] at this
      exact this.symm
  · have := hGn p.1 x hk
    rwa [hGr] at this

/-- A closed level that depends on the tetrahedron and the vertex alone has one jump across
each face. -/
theorem jump_eq_of_matched {ℓ : Fin h.start.size → ZMod 2} (hℓ : h.start.IsClosedLevel ℓ)
    {H : Fin n → Fin 4 → ZMod 2}
    (hH : ∀ d, ℓ (truncEquiv (C := stage v h) (boundaryBridge v) (.old d)) =
      H (dartEquiv n d).1 (dartEquiv n d).2.1)
    {p q : Fin n × Fin 4} (e : Matched v p q) {a b : Fin 4} (ha : a ≠ p.2) (hb : b ≠ p.2) :
    H q.1 (matchPerm h e a) - H p.1 a = H q.1 (matchPerm h e b) - H p.1 b := by
  have hE := isTruncatable_boundaryBridge h
  let g : Fin (n * 36) → ZMod 2 := fun d =>
    ℓ (truncEquiv (C := stage v h) (boundaryBridge v) (.old d))
  have hg : ∀ d, g d = H (dartEquiv n d).1 (dartEquiv n d).2.1 := hH
  let J : Dart → ZMod 2 := fun x => h.start.levelJump ℓ
    (truncEquiv (C := stage v h) (boundaryBridge v) (.old ((dartEquiv n).symm (p.1, x))))
  have hJ : ∀ x, region x = .hexagon p.2 →
      J x = H q.1 (matchPerm h e x.1) - H p.1 x.1 := by
    intro x hx
    obtain ⟨hk, hgl, -⟩ := glueFun_of_matched h (d := (p.1, x)) (a := p.2) hx e
    have key := levelJump_truncate_old hE (h := ℓ)
      (d := ((dartEquiv n).symm (p.1, x) : Fin (n * 36)))
      (show kindOf v (dartEquiv n ((dartEquiv n).symm (p.1, x))) = .glued by simpa using hk)
    refine key.trans ?_
    show g (turn n (reverse n (gluePerm h ((dartEquiv n).symm (p.1, x))))) -
      g ((dartEquiv n).symm (p.1, x)) = _
    rw [hg, hg]
    simp only [dartEquiv_lift, dartEquiv_gluePerm, apply_symm_apply, hgl]
    have ht := (Prod.ext_iff.1 (tail_rot (TruncatedTetrahedron.flip
      (mapDart (matchPerm h e) (TruncatedTetrahedron.flip x))))).1
    simp only at ht
    rw [ht, mapDart_flip]
    show H q.1 (TruncatedTetrahedron.flip (TruncatedTetrahedron.flip
      (mapDart (matchPerm h e) x))).1 - H p.1 x.1 = _
    rw [show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip
      (mapDart (matchPerm h e) x)) = mapDart (matchPerm h e) x from flipFun_flipFun _,
      (ends_mapDart _ x).1]
  have hJc : ∀ x y, region x = .hexagon p.2 → region y = .hexagon p.2 → J y = J x := by
    intro x y hx hy
    obtain ⟨k, hk⟩ := exists_next_pow_eq x y (hx.trans hy.symm)
    rw [← hk]
    clear hk
    generalize (k : ℕ) = m
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Perm.mul_apply,
        ih _ ((region_rot_flip x).trans hx)]
      have hk := (glueFun_of_matched h (d := (p.1, x)) (a := p.2) hx e).1
      have := hℓ.levelJump_old_next hE (d := ((dartEquiv n).symm (p.1, x) : Fin (n * 36)))
        (show kindOf v (dartEquiv n ((dartEquiv n).symm (p.1, x))) = .glued by simpa using hk)
      refine (Eq.trans ?_ this)
      show h.start.levelJump ℓ (truncEquiv (C := stage v h) (boundaryBridge v) (.old _)) =
        h.start.levelJump ℓ (truncEquiv (C := stage v h) (boundaryBridge v)
          (.old (turn n (reverse n ((dartEquiv n).symm (p.1, x))))))
      congr 3
      exact (dartEquiv n).injective (by simp [dartEquiv_lift])
  obtain ⟨x, hx, rfl⟩ := exists_hexagon_tail a p.2 ha
  obtain ⟨y, hy, rfl⟩ := exists_hexagon_tail b p.2 hb
  rw [← hJ x hx, ← hJ y hy, hJc y x hy hx]

include h in
/-- **Heights equal on the boundary, with one jump across each face, come from values at the
tetrahedra and at the vertices.** -/
theorem exists_vertex_potentials (hX : IsExteriorData v) (H : Fin n → Fin 4 → ZMod 2)
    (hbd : ∀ p, partner v p = none → ∀ a b, a ≠ b → v p.1 a ∈ faceSet v p →
      v p.1 b ∈ faceSet v p → H p.1 a = H p.1 b)
    (hjump : ∀ p q (e : Matched v p q), ∀ a b, a ≠ p.2 → b ≠ p.2 →
      H q.1 (matchPerm h e a) - H p.1 a = H q.1 (matchPerm h e b) - H p.1 b) :
    ∃ (φ : Fin n → ZMod 2) (f : V → ZMod 2), ∀ i a, H i a = φ i + f (v i a) := by
  classical
  have hsum : ∀ p q, Matched v p q → ∀ a b c d, a ≠ p.2 → b ≠ p.2 → v q.1 c = v p.1 a →
      v q.1 d = v p.1 b → H q.1 c + H q.1 d = H p.1 a + H p.1 b := by
    intro p q e a b c d ha hb hc hd
    obtain rfl : c = matchPerm h e a := h.injective _ (hc.trans (matchFun_spec h e ha).2.symm)
    obtain rfl : d = matchPerm h e b := h.injective _ (hd.trans (matchFun_spec h e hb).2.symm)
    have := hjump p q e a b ha hb
    generalize H q.1 (matchPerm h e a) = A, H q.1 (matchPerm h e b) = B, H p.1 a = A',
      H p.1 b = B' at this ⊢
    revert A B A' B'
    decide
  have hwell : ∀ i a b j c d, v i a = v j c → v i b = v j d →
      H i a + H i b = H j c + H j d := by
    intro i a b j c d hac hbd
    by_cases hab : v i a = v i b
    · obtain rfl : a = b := h.injective i hab
      obtain rfl : c = d := h.injective j (hac.symm.trans hbd)
      rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
    let r : Fin n → Prop := fun k => ∀ a' b', v k a' = v i a → v k b' = v i b →
      H k a' + H k b' = H i a + H i b
    have hself : r i := fun a' b' ha' hb' => by
      rw [h.injective i ha', h.injective i hb']
    refine ((hX.edge_star r _ _ hab (fun p q e hx hy => ?_) i a b j c d rfl rfl hac.symm hbd.symm).1
      hself c d hac.symm hbd.symm).symm
    obtain ⟨a₁, ha₁, hxa⟩ := Finset.mem_image.1 hx
    obtain ⟨b₁, hb₁, hyb⟩ := Finset.mem_image.1 hy
    obtain ⟨a₂, -, hxa'⟩ := Finset.mem_image.1 (e.2.symm ▸ hx)
    obtain ⟨b₂, -, hyb'⟩ := Finset.mem_image.1 (e.2.symm ▸ hy)
    have := hsum p q e a₁ b₁ a₂ b₂ (Finset.mem_erase.1 ha₁).1 (Finset.mem_erase.1 hb₁).1
      (hxa'.trans hxa.symm) (hyb'.trans hyb.symm)
    constructor
    · intro hr a' b' ha' hb'
      rw [h.injective _ (ha'.trans hxa'.symm), h.injective _ (hb'.trans hyb'.symm), this]
      exact hr a₁ b₁ hxa hyb
    · intro hr a' b' ha' hb'
      rw [h.injective _ (ha'.trans hxa.symm), h.injective _ (hb'.trans hyb.symm), ← this]
      exact hr a₂ b₂ hxa' hyb'
  let m : V → V → ZMod 2 := fun x y =>
    if hxy : ∃ t : Fin n × Fin 4 × Fin 4, v t.1 t.2.1 = x ∧ v t.1 t.2.2 = y then
      H hxy.choose.1 hxy.choose.2.1 + H hxy.choose.1 hxy.choose.2.2
    else 0
  have hm : ∀ i a b, m (v i a) (v i b) = H i a + H i b := fun i a b => by
    have hxy : ∃ t : Fin n × Fin 4 × Fin 4, v t.1 t.2.1 = v i a ∧ v t.1 t.2.2 = v i b :=
      ⟨(i, a, b), rfl, rfl⟩
    simp only [m, dif_pos hxy]
    exact hwell _ _ _ _ _ _ hxy.choose_spec.1 hxy.choose_spec.2
  obtain ⟨f, hf⟩ := hX.exact m
    (fun i a b c => by
      simp only [hm]
      generalize H i a = A, H i b = B, H i c = C'
      revert A B C'
      decide)
    fun p hp x hx y hy => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
      rw [hm]
      by_cases hab : a = b
      · rw [hab, CharTwo.add_self_eq_zero]
      · rw [hbd p hp a b hab hx hy, CharTwo.add_self_eq_zero]
  refine ⟨fun i => H i 0 + f (v i 0), f, fun i a => ?_⟩
  have := hf i 0 a
  rw [hm] at this
  show H i a = H i 0 + f (v i 0) + f (v i a)
  generalize H i 0 = A, H i a = B, f (v i 0) = P, f (v i a) = Q at this ⊢
  revert A B P Q
  decide

/-- **The first stage of an exterior is exact modulo two.** -/
theorem isExact_start (hX : IsExteriorData v) : h.start.IsExact (ZMod 2) := by
  classical
  intro ℓ hℓ
  have hE := isTruncatable_boundaryBridge h
  let g : Fin (n * 36) → ZMod 2 := fun d =>
    ℓ (truncEquiv (C := stage v h) (boundaryBridge v) (.old d))
  have hrot : ∀ d, g (turn n d) = g d := fun d => hℓ.apply_old_rot hE d
  have hnext : ∀ d, kindOf v (dartEquiv n d) ≠ .glued → g (turn n (reverse n d)) = g d :=
    fun d hd => hℓ.apply_old_next hE hd
  let H : Fin n → Fin 4 → ZMod 2 := fun i a => g ((dartEquiv n).symm (i, (a, 0, 0)))
  have hg : ∀ d, g d = H (dartEquiv n d).1 (dartEquiv n d).2.1 := fun d => by
    have := value_eq_of_tail g hrot hnext (dartEquiv n d).1 (dartEquiv n d).2
    rwa [Prod.mk.eta, symm_apply_apply] at this
  obtain ⟨φ, f, hφ⟩ := h.exists_vertex_potentials hX H
    (fun p hp a b hab ha hb => value_eq_of_boundary_edge g hrot hnext
      (fun d hd => hℓ.apply_old_flip hE hd) hp hab ha hb)
    fun p q e a b ha hb => h.jump_eq_of_matched hℓ hg e ha hb
  refine ⟨fun u => φ (h.cellIndex u), fun u => ⟨congrArg φ (h.truncVertex_rot u).2,
    congrArg φ (h.cellIndex_eq_of_cellSetoid (StateCircles.circleSetoid_right _ _ u))⟩,
    funext fun u => ?_⟩
  by_cases hu : h.start.kind u = .glued
  swap
  · rw [levelJump_of_ne hu, levelJump_of_ne hu]
  obtain ⟨w, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective u
  rw [show h.start.kind (truncEquiv _ w) = _ from truncate_kind _ w] at hu
  rcases w with d | e | e | e
  · have hk : (stage v h).kind ((stage v h).glue d) = .glued := ((stage v h).kind_glue d).trans hu
    refine (levelJump_truncate_old hE hu).trans ?_
    rw [levelJump_of_glued (show h.start.kind (truncEquiv _ (TruncDart.old d)) = .glued from
        (truncate_kind hE _).trans hu)]
    rw [show h.start.glue (truncEquiv _ (TruncDart.old d)) = _ from truncate_glue hE _,
      show h.start.next (truncEquiv _ _) = _ from truncate_next hE _]
    simp only [truncGlue, truncNext_old_of_glued hE hk]
    have hci : ∀ d, h.cellIndex (truncEquiv (C := stage v h) (boundaryBridge v) (.old d)) =
        (dartEquiv n d).1 := fun d => by
      show (truncVertex v h ((truncEquiv (C := stage v h) (boundaryBridge v)).symm
        (truncEquiv (C := stage v h) (boundaryBridge v) (.old d)))).1 = _
      rw [symm_apply_apply]
      rfl
    revert d
    show ∀ d : Fin (n * 36), _
    intro d hd _
    show g (turn n (reverse n (gluePerm h d))) - g d = φ (h.cellIndex _) - φ (h.cellIndex _)
    erw [hci, hci]
    show g (turn n (reverse n (gluePerm h d))) - g d =
      φ (dartEquiv n (turn n (reverse n (gluePerm h d)))).1 - φ (dartEquiv n d).1
    rw [hg, hg, hφ, hφ]
    obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hd
    have hv : v (dartEquiv n (turn n (reverse n (gluePerm h d)))).1
        (dartEquiv n (turn n (reverse n (gluePerm h d)))).2.1 =
          v (dartEquiv n d).1 (dartEquiv n d).2.1 := by
      simp only [dartEquiv_lift, dartEquiv_gluePerm, (glueFun_of_matched h hr e).2.1]
      have ht := (Prod.ext_iff.1 (tail_rot (TruncatedTetrahedron.flip
        (mapDart (matchPerm h e) (TruncatedTetrahedron.flip (dartEquiv n d).2))))).1
      simp only at ht
      rw [ht, mapDart_flip, show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip
        (mapDart (matchPerm h e) (dartEquiv n d).2)) =
          mapDart (matchPerm h e) (dartEquiv n d).2 from flipFun_flipFun _, (ends_mapDart _ _).1]
      exact (matchFun_spec h e (ne_of_region_eq_hexagon _ _ hr).1).2
    rw [hv]
    abel
  · simp [truncKind] at hu
  · simp [truncKind] at hu
  · exact absurd hu (hE.third e.1 e.2)

end IsStageData

end NormalSurfaces.Knottedness
