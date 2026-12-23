import Canon.Lemmas.Surface.DartPattern.Loop
import Mathlib.Data.Fintype.Lattice

/-!
# Clearing a vertex by flips

Let `v` be a boundary dart of a dart pattern without interior vertices whose head is not its
tail.  Flipping, one after the other, suitable interior darts that leave the vertex of `v`
removes every corner at that vertex except the corner of `v` itself: the vertex becomes an ear,
a vertex at which a single triangle has two boundary sides.

The flips used never touch a triangle that has no corner at the vertex, and they keep the heads
of the boundary darts.
-/

namespace Surface

namespace DartPattern

variable {D : Type*}

section Off

variable {P : DartPattern D} {v : D}

variable (P) in
/-- The triangle of the dart `e` has no corner at the vertex `v`. -/
def Off (v e : D) : Prop :=
  P.out e ≠ v ∧ P.out (P.nx e) ≠ v ∧ P.out (P.nx (P.nx e)) ≠ v

/-- The next dart of a triangle without corner at `v`. -/
theorem Off.nx {e : D} (h : P.Off v e) : P.Off v (P.nx e) :=
  ⟨h.2.1, h.2.2, by rw [P.nx_cube]; exact h.1⟩

/-- A dart of a triangle without corner at `v` is none of the six darts of the two triangles at
an interior dart that leaves `v`. -/
theorem NoPuncture.off_ne (hP : P.NoPuncture) {x e : D} (hx : P.tw x ≠ x) (hv : P.out x = v)
    (h : P.Off v e) : e ≠ x ∧ e ≠ P.nx x ∧ e ≠ P.nx (P.nx x) ∧ e ≠ P.tw x ∧ e ≠ P.nx (P.tw x) ∧
      e ≠ P.nx (P.nx (P.tw x)) := by
  have hr : P.out (P.nx (P.tw x)) = v := by rw [← hv]; exact hP.out_rot hx
  refine ⟨fun h' => h.1 (h' ▸ hv), fun h' => h.2.2 ?_, fun h' => h.2.1 ?_, fun h' => h.2.1 ?_,
    fun h' => h.1 ?_, fun h' => h.2.2 ?_⟩
  · rw [h', P.nx_cube]; exact hv
  · rw [h', P.nx_cube]; exact hv
  · rw [h']; exact hr
  · rw [h']; exact hr
  · rw [h', P.nx_cube]; exact hr

end Off

variable [DecidableEq D]

/-- Finitely many flips, each at an interior dart whose tail is, at that moment, the vertex
named by the boundary dart `v`. -/
inductive FanFlips (v : D) : DartPattern D → DartPattern D → Prop
  | refl (P : DartPattern D) : FanFlips v P P
  | step {P P' : DartPattern D} (x : D) : P.tw x ≠ x → P.out x = v →
      FanFlips v (P.flip x) P' → FanFlips v P P'

variable {P P' : DartPattern D} {v : D}

/-- Flips do not change the gluing. -/
theorem FanFlips.tw_eq (h : FanFlips v P P') : P'.tw = P.tw := by
  induction h with
  | refl P => rfl
  | @step P P' x _ _ _ ih => exact ih

/-- Flips at interior darts create no interior vertex. -/
theorem FanFlips.noPuncture (h : FanFlips v P P') (hP : P.NoPuncture) : P'.NoPuncture := by
  induction h with
  | refl P => exact hP
  | @step P P' x hx _ _ ih => exact ih (hP.flip hx)

/-- Flips keep the head of every boundary dart. -/
theorem FanFlips.out_nx_of_bdry (h : FanFlips v P P') (hP : P.NoPuncture) {b : D}
    (hb : P.tw b = b) : P'.out (P'.nx b) = P.out (P.nx b) := by
  induction h with
  | refl P => rfl
  | @step P P' x hx _ _ ih =>
    have h1 : b ≠ x := fun h => hx (h ▸ hb)
    have h2 : b ≠ P.tw x := fun h => hx (by
      have h3 := hb
      rw [h, P.tw_tw] at h3
      exact h3.symm)
    rw [ih (hP.flip hx) hb, hP.out_flip_nx hx h1 h2]

/-- A flip at an interior dart that leaves `v` does not touch a triangle without corner at
`v`. -/
theorem NoPuncture.off_flip (hP : P.NoPuncture) {x e : D} (hx : P.tw x ≠ x) (hv : P.out x = v)
    (h : P.Off v e) : (P.flip x).nx e = P.nx e ∧ (P.flip x).Off v e := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hP.off_ne hx hv h
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hP.off_ne hx hv h.nx
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hP.off_ne hx hv h.nx.nx
  have n1 : (P.flip x).nx e = P.nx e := flip_nx_of_ne e1 e2 e3 e4 e5 e6
  have n2 : (P.flip x).nx (P.nx e) = P.nx (P.nx e) := flip_nx_of_ne f1 f2 f3 f4 f5 f6
  refine ⟨n1, ?_, ?_, ?_⟩
  · rw [hP.out_flip_of_ne hx e1 e4]; exact h.1
  · rw [n1, hP.out_flip_of_ne hx f1 f4]; exact h.2.1
  · rw [n1, n2, hP.out_flip_of_ne hx g1 g4]; exact h.2.2

/-- Flips at darts that leave `v` do not touch a triangle without corner at `v`. -/
theorem FanFlips.nx_eq (h : FanFlips v P P') (hP : P.NoPuncture) {e : D} (he : P.Off v e) :
    P'.nx e = P.nx e ∧ P'.Off v e := by
  induction h with
  | refl P => exact ⟨rfl, he⟩
  | @step P P' x hx hv _ ih =>
    obtain ⟨h1, h2⟩ := hP.off_flip hx hv he
    obtain ⟨h3, h4⟩ := ih (hP.flip hx) h2
    exact ⟨h3.trans h1, h4⟩

/-- If the vertex of the boundary dart `v` has a corner other than that of `v`, and the head of
`v` is another vertex, then some interior dart leaves the vertex whose flip removes its corner
from the vertex and brings no new corner to it. -/
theorem NoPuncture.exists_good_flip [Finite D] (hP : P.NoPuncture)
    (hne : P.out (P.nx v) ≠ v) (h : ∃ e, P.out e = v ∧ e ≠ v) :
    ∃ x, P.tw x ≠ x ∧ P.out x = v ∧ P.out (P.nx (P.nx x)) ≠ v ∧
      (P.out (P.nx (P.nx (P.tw x))) = v → P.out (P.tw x) = v) := by
  obtain ⟨e₀, he₀, he₀'⟩ := h
  have hi₀ : P.tw e₀ ≠ e₀ := fun h => he₀' (by rw [← he₀, out_of_bdry h])
  have : Nonempty {e : D // P.out e = v} := ⟨⟨e₀, he₀⟩⟩
  obtain ⟨⟨e, he⟩, hmax⟩ := Finite.exists_max (fun e : {e : D // P.out e = v} => P.dist e.1)
  have hd : P.dist e ≠ 0 := by
    have h1 := hmax ⟨e₀, he₀⟩
    have h2 := hP.dist_rot hi₀
    simp only at h1
    omega
  have hi : P.tw e ≠ e := fun h => hd (dist_of_bdry h)
  have hL : P.out (P.nx (P.nx e)) ≠ v := by
    intro hL
    by_cases hb : P.tw (P.nx (P.nx e)) = P.nx (P.nx e)
    · rw [out_of_bdry hb] at hL
      apply hne
      rw [← hL, P.nx_cube]
      exact he.trans hL.symm
    · have hc := P.tw_tw_ne hb
      have hr : P.rot (P.tw (P.nx (P.nx e))) = e := by rw [P.rot_tw, P.nx_cube]
      have h1 := hP.dist_rot hc
      have h2 := hP.out_rot hc
      rw [hr] at h1 h2
      have h3 := hmax ⟨_, h2.symm.trans he⟩
      simp only at h3
      omega
  by_cases hg : P.out (P.nx (P.nx (P.tw e))) = v → P.out (P.tw e) = v
  · exact ⟨e, hi, he, hL, hg⟩
  push Not at hg
  obtain ⟨hR, hH⟩ := hg
  have hf : P.out (P.nx (P.tw e)) = v := by rw [← he]; exact hP.out_rot hi
  have hfi : P.tw (P.nx (P.tw e)) ≠ P.nx (P.tw e) := by
    intro hb
    rw [out_of_bdry hb] at hf
    apply hne
    rw [← hf]
    exact hR.trans hf.symm
  refine ⟨P.nx (P.tw e), hfi, hf, ?_, fun _ => ?_⟩
  · rw [P.nx_cube]
    exact hH
  · rw [hP.out_tw hfi]
    exact hR

/-- **Clearing a vertex.**  If the head of the boundary dart `v` is not its tail, then flips at
interior darts that leave the vertex of `v` lead to a pattern in which the corner of `v` is the
only corner at that vertex. -/
theorem NoPuncture.exists_fanFlips_ear [Finite D] (hP : P.NoPuncture)
    (hne : P.out (P.nx v) ≠ v) :
    ∃ P', FanFlips v P P' ∧ ∀ e, P'.out e = v → e = v := by
  obtain ⟨n, hn⟩ : ∃ n, {e | P.out e = v}.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hall : ∀ e, P.out e = v → e = v
    · exact ⟨P, FanFlips.refl P, hall⟩
    push Not at hall
    obtain ⟨x, hx, hxv, hL, hR⟩ := hP.exists_good_flip hne hall
    have hv : P.tw v = v := by
      rw [← hxv]
      exact hP.tw_out x
    have hvx : v ≠ x := fun h => hx (h ▸ hv)
    have hvx' : v ≠ P.tw x := fun h => hx (by
      have h3 := hv
      rw [h, P.tw_tw] at h3
      exact h3.symm)
    have hsub : {e | (P.flip x).out e = v} ⊂ {e | P.out e = v} := by
      refine ⟨fun e he => ?_, fun hsub => ?_⟩
      · by_cases h1 : e = x
        · rw [h1] at he ⊢
          exact absurd ((hP.out_flip_self hx).symm.trans he) hL
        by_cases h2 : e = P.tw x
        · rw [h2] at he ⊢
          exact hR ((hP.out_flip_tw hx).symm.trans he)
        · exact (hP.out_flip_of_ne hx h1 h2).symm.trans he
      · have h1 : (P.flip x).out x = v := hsub hxv
        exact hL ((hP.out_flip_self hx).symm.trans h1)
    have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
    rw [hn] at hlt
    obtain ⟨P', h1, h2⟩ := ih _ hlt (hP.flip hx)
      (by rw [hP.out_flip_nx hx hvx hvx']; exact hne) rfl
    exact ⟨P', FanFlips.step x hx hxv h1, h2⟩

end DartPattern

end Surface
