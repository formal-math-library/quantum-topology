import Canon.Lemmas.NormalSurfaces.Knottedness.Start.LongDarts
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface

/-!
# Ordered tetrahedra and their complex

Ordered tetrahedra whose vertex sets are, one each, the tetrahedra of a pseudomanifold have as
faces without partner its boundary triangles, and round every edge in the boundary the faces with
partner lead to one of these.

## Main results

* `Knottedness.IsStageData.isBoundaryTriangle_faceSet_iff`.
* `Knottedness.IsStageData.hasOpenEdges`.
-/

namespace NormalSurfaces.Knottedness

open Equiv Stage Canon Canon.TetraComplex

/-- Ordered tetrahedra list the tetrahedra of a complex, each once. -/
structure IsListing {V : Type*} [DecidableEq V] {n : ℕ} (v : Fin n → Fin 4 → V)
    (K : TetraComplex V) : Prop where
  /-- Different numbers, different tetrahedra. -/
  inj : Function.Injective fun i => Finset.univ.image (v i)
  /-- All tetrahedra are listed. -/
  tets_eq : K.tets = Finset.univ.image fun i => Finset.univ.image (v i)

namespace IsStageData

variable {V : Type*} [LinearOrder V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)
  {K : TetraComplex V} (hv : IsListing v K)

include h in
/-- A face has three vertices. -/
theorem card_faceSet (p : Fin n × Fin 4) : (faceSet v p).card = 3 := by
  rw [faceSet, Finset.card_image_of_injective _ (h.injective _),
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

include h in
/-- A tetrahedron has one face opposite to each vertex. -/
theorem faceSet_injective {p q : Fin n × Fin 4} (hc : q.1 = p.1) (hf : faceSet v q = faceSet v p) :
    q = p := by
  refine Prod.ext hc (by_contra fun hne => ?_)
  have hm : v p.1 q.2 ∈ faceSet v p :=
    Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
  rw [← hf] at hm
  obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hm
  rw [hc] at e
  exact (Finset.mem_erase.1 hb).1 (h.injective _ e)

include h in
/-- The face lies in its tetrahedron. -/
theorem mem_tetsAt_faceSet (hv : IsListing v K) (p : Fin n × Fin 4) :
    Finset.univ.image (v p.1) ∈ K.tetsAt (faceSet v p) ∧ faceSet v p ∈ K.triangles := by
  have hs : Finset.univ.image (v p.1) ∈ K.tets :=
    hv.tets_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsub : faceSet v p ⊆ Finset.univ.image (v p.1) :=
    Finset.image_subset_image (Finset.subset_univ _)
  exact ⟨Finset.mem_filter.2 ⟨hs, hsub⟩, K.mem_triangles.2 ⟨_, hs, hsub, h.card_faceSet p⟩⟩

include h in
/-- A triangle in a tetrahedron is one of its faces. -/
theorem exists_faceSet_eq (hv : IsListing v K) {s F : Finset V} (hs : s ∈ K.tetsAt F)
    (hF : F.card = 3) : ∃ p, Finset.univ.image (v p.1) = s ∧ faceSet v p = F := by
  obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
  rw [hv.tets_eq] at hs
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1
    (show (Finset.univ.image (v i) \ F).card = 1 by
      rw [Finset.card_sdiff_of_subset hFs, hF, Finset.card_image_of_injective _ (h.injective i)]
      simp)
  have ha' : a ∈ Finset.univ.image (v i) \ F := ha ▸ Finset.mem_singleton_self a
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 ha').1
  refine ⟨(i, b), rfl, Finset.eq_of_subset_of_card_le (fun x hx => ?_)
    (hF.trans (h.card_faceSet (i, b)).symm).le⟩
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
  by_contra hcF
  have : v i c ∈ Finset.univ.image (v i) \ F :=
    Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hcF⟩
  rw [ha, Finset.mem_singleton] at this
  exact (Finset.mem_erase.1 hc).1 (h.injective i this)

include h hv in
/-- The other tetrahedron at a face is that of its matched face. -/
theorem exists_matched {p : Fin n × Fin 4} {t : Finset V} (ht : t ∈ K.tetsAt (faceSet v p))
    (hne : t ≠ Finset.univ.image (v p.1)) :
    ∃ q, Matched v p q ∧ Finset.univ.image (v q.1) = t := by
  obtain ⟨q, rfl, hq⟩ := h.exists_faceSet_eq hv ht (h.card_faceSet p)
  exact ⟨q, ⟨fun e => hne (by rw [e]), hq⟩, rfl⟩

include h hv in
/-- **The faces without partner are the boundary triangles.** -/
theorem isBoundaryTriangle_faceSet_iff (p : Fin n × Fin 4) :
    K.IsBoundaryTriangle (faceSet v p) ↔ partner v p = none := by
  obtain ⟨hmem, htri⟩ := h.mem_tetsAt_faceSet hv p
  rw [partner_eq_none_iff]
  constructor
  · rintro ⟨-, h1⟩ q hq
    have hq' : Finset.univ.image (v q.1) ∈ K.tetsAt (faceSet v p) :=
      hq.2 ▸ (h.mem_tetsAt_faceSet hv q).1
    exact hq.1 (hv.inj (Finset.card_le_one.1 h1.le _ hq' _ hmem))
  · intro hno
    refine ⟨htri, Finset.card_eq_one.2 ⟨_, Finset.eq_singleton_iff_unique_mem.2
      ⟨hmem, fun t ht => by_contra fun hne => ?_⟩⟩⟩
    obtain ⟨q, hq, -⟩ := h.exists_matched hv ht hne
    exact hno q hq

include h hv in
/-- Round an edge in the boundary the glued faces lead to one without partner. -/
theorem hasOpenEdges (hK : K.IsPseudoManifold) : h.HasOpenEdges := by
  classical
  intro d hd hb
  by_contra hcon
  push Not at hcon
  set f : Perm (Fin (n * 36)) := reverse n * gluePerm h with hf
  have hfk : ∀ k : ℕ, kindOf v (dartEquiv n ((f ^ k) d)) = .glued := fun k => by
    rw [Perm.coe_pow]
    exact hcon k
  have hlong : ∀ k : ℕ, IsLong n ((f ^ k) d) ∧ edgeSet v ((f ^ k) d) = edgeSet v d := by
    intro k
    induction k with
    | zero => exact ⟨hd, rfl⟩
    | succ k ih =>
      have hg := h.isLong_gluePerm (hfk k) ih.1
      rw [pow_succ', Perm.mul_apply, hf, Perm.mul_apply, ← hf]
      exact ⟨isLong_reverse hg,
        (edgeSet_reverse hg).trans ((h.edgeSet_gluePerm (hfk k) ih.1).trans ih.2)⟩
  set e := edgeSet v d with he
  let cellOf : ℕ → Finset V := fun k =>
    Finset.univ.image (v (dartEquiv n ((f ^ k) d)).1)
  let label : Finset V → ZMod 2 := fun t => if ∃ k, cellOf k = t then 1 else 0
  obtain ⟨P, hP, hper⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite f)
  -- both hexagons at the edge in a tetrahedron met are glued to tetrahedra met
  have hnext : ∀ k (y : Fin (n * 36)), IsLong n y →
      (dartEquiv n y).1 = (dartEquiv n ((f ^ k) d)).1 → edgeSet v y = e →
      kindOf v (dartEquiv n y) = .glued ∧
        ∃ j, (dartEquiv n (gluePerm h y)).1 = (dartEquiv n ((f ^ j) d)).1 := by
    intro k y hy hc hey
    rcases (h.eq_or_eq_reverse (hlong k).1 hy hc (hey.trans (hlong k).2.symm)).1 with rfl | rfl
    · refine ⟨hfk k, k + 1, ?_⟩
      rw [pow_succ' f k, Perm.mul_apply, hf, Perm.mul_apply, ← hf, dartEquiv_lift]
    · obtain ⟨j, hj⟩ : ∃ j, (f ^ k) d = reverse n (gluePerm h ((f ^ j) d)) := ⟨k + (P - 1), by
        rw [← Perm.mul_apply (reverse n), ← hf, ← Perm.mul_apply f, ← pow_succ',
          show k + (P - 1) + 1 = k + P by omega, pow_add, hper, mul_one]⟩
      have hrr : reverse n ((f ^ k) d) = gluePerm h ((f ^ j) d) := by
        rw [hj]
        exact (stage v h).flip_flip _
      rw [hrr]
      refine ⟨((stage v h).kind_glue _).trans (hfk j), j, ?_⟩
      rw [show gluePerm h (gluePerm h ((f ^ j) d)) = (f ^ j) d from (stage v h).glue_glue _]
  obtain ⟨p, hp, hp₁, hp₂⟩ := hb
  have hep : e ⊆ faceSet v p := by
    simp only [he, edgeSet, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp₁, hp₂⟩
  have heF : e ⊆ faceOf v d := edgeSet_subset_faceOf hd
  have he2 : e.card = 2 := card_edgeSet h d
  obtain ⟨hmem, htri⟩ := h.mem_tetsAt_faceSet hv (facePlace d)
  have hagree : ∀ F ∈ K.trianglesAt e, ∀ s ∈ K.tetsAt F, ∀ t ∈ K.tetsAt F,
      label s = 1 → label t = 1 := by
    intro F hF s hs t ht h1
    obtain ⟨hF, heF⟩ := Finset.mem_filter.1 hF
    obtain ⟨k, hk⟩ : ∃ k, cellOf k = s := by
      simp only [label] at h1
      split at h1
      · assumption
      · exact absurd h1 zero_ne_one
    by_cases hst : t = s
    · exact hst ▸ if_pos ⟨k, hk⟩
    obtain ⟨q, hqs, hqF⟩ := h.exists_faceSet_eq hv hs (card_of_mem_triangles hF)
    obtain ⟨y, hy, hyq, hye⟩ := exists_long_of_subset (v := v) (p := q) (hqF ▸ heF) he2
    have hc : (dartEquiv n y).1 = (dartEquiv n ((f ^ k) d)).1 :=
      (congrArg Prod.fst hyq).trans (hv.inj (hqs.trans hk.symm))
    obtain ⟨hyk, j, hj⟩ := hnext k y hy hc hye
    have hm := h.facePlace_gluePerm hyk hy
    rw [hyq] at hm
    obtain ⟨r, hr, rfl⟩ := h.exists_matched hv (p := q) (hqF ▸ ht) (hqs ▸ hst)
    exact if_pos ⟨j, by
      simp only [cellOf, ← hj]
      rw [h.matched_unique _ _ _ hr hm]
      rfl⟩
  have h2 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  have hdl : label (Finset.univ.image (v (dartEquiv n d).1)) = 1 := if_pos ⟨0, rfl⟩
  obtain ⟨hsp, -⟩ := h.mem_tetsAt_faceSet hv p
  obtain ⟨hsp, hFp⟩ := Finset.mem_filter.1 hsp
  obtain ⟨hmem, hFd⟩ := Finset.mem_filter.1 hmem
  have hall := hK.star_connected e (K.mem_edges.2 ⟨_, hsp, hep.trans hFp, he2⟩) label
    (fun F hF s hs t ht => by
      by_cases hs1 : label s = 1
      · rw [hs1, hagree F hF s hs t ht hs1]
      · rw [h2 _ hs1, h2 _ fun ht1 => hs1 (hagree F hF t ht s hs ht1)])
    _ (Finset.mem_filter.2 ⟨hmem, heF.trans hFd⟩) _
    (Finset.mem_filter.2 ⟨hsp, hep.trans hFp⟩)
  rw [show (facePlace d).1 = (dartEquiv n d).1 from rfl, hdl] at hall
  simp only [label] at hall
  split at hall
  · next hex =>
    obtain ⟨k, hk⟩ := hex
    obtain ⟨y, hy, hyp, hye⟩ := exists_long_of_subset (v := v) hep he2
    obtain ⟨hyk, -⟩ := hnext k y hy ((congrArg Prod.fst hyp).trans (hv.inj hk.symm)) hye
    rw [kindOf_eq_of_long hy, hyp, hp] at hyk
    simp at hyk
  · exact absurd hall one_ne_zero

end IsStageData

end NormalSurfaces.Knottedness
