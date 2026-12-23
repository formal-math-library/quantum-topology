/-
Soundness of the final test.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EndSides
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Shift

/-!
# Soundness of the final test

In a complex that passes the final test every closed walk in the lakes that crosses the marks at
most three times is trivial. Without crossings it is null as the faces are discs. Two crossed edges
cut off a line and three a line or a vertex of three marks, so the crossings slide to those of a
trivial walk.

## Main results

* `PatternedComplex.PassesEndTest.isPiUseful`: the complex is useful for the fundamental group.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {φ₀ : C.BoundaryFlag} {d x : Fin C.size}

/-- A list with a chosen element splits at the first one. -/
theorem exists_eq_append_cons {α : Type*} {p : α → Bool} {l : List α} (h : 0 < l.countP p) :
    ∃ s e t, l = s ++ e :: t ∧ (∀ z ∈ s, p z = false) ∧ p e = true ∧
      t.countP p + 1 = l.countP p := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases ha : p a
    · obtain ⟨s, e, t, rfl, hs, he, ht⟩ := ih (by simpa [ha] using h)
      exact ⟨a :: s, e, t, rfl, by simpa [ha] using hs, he, by simpa [ha] using ht⟩
    · exact ⟨[], a, l, rfl, by simp, ha, by simp [ha]⟩

/-- Values at the corners of a sector are those of the regions. -/
theorem Sector.faceCorner_eq {L : Fin C.size → C.FacePi} (hnext : ∀ e, L (C.next e) = L e)
    (hL : ∀ e, C.OnSphere φ₀ e → C.mark e = false →
      C.crossing C.faceCorner e = L e * (L (C.boundaryMate e))⁻¹)
    (h : C.Sector d x) (hd : C.OnSphere φ₀ d) :
    C.OnSphere φ₀ x ∧
      C.faceCorner (C.turn d) * (C.faceCorner x)⁻¹ = L (C.boundaryMate d) * (L x)⁻¹ := by
  obtain ⟨-, -, n, hn, rfl, hfree⟩ := h
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hturn : ∀ e, L (C.turn e) = L (C.boundaryMate e) := fun e => by rw [turn_apply, hnext]
  clear hn
  induction n with
  | zero =>
    rw [zero_add, pow_one, hturn, mul_inv_cancel, mul_inv_cancel]
    exact ⟨onSphere_turn_iff.2 hd, rfl⟩
  | succ n ih =>
    obtain ⟨hon, ih⟩ := ih fun i hi hi' => hfree i hi (by omega)
    set z := (C.turn ^ (n + 1)) d
    have hz : C.mark z = false := hfree (n + 1) (by omega) (by omega)
    rw [pow_succ' C.turn (n + 1), Perm.mul_apply]
    refine ⟨onSphere_turn_iff.2 hon, ?_⟩
    have e := hL z hon hz
    rw [crossing] at e
    have e' := congrArg₂ (· * ·) ih e
    simp only [mul_assoc, inv_mul_cancel_left] at e'
    simp only [hturn] at e' ⊢
    exact e'

/-- **Sliding within a sphere** moves by the differences of the values of the regions. -/
theorem Slide.values_eq {L : Fin C.size → C.FacePi} (hnext : ∀ e, L (C.next e) = L e)
    (hL : ∀ e, C.OnSphere φ₀ e → C.mark e = false →
      C.crossing C.faceCorner e = L e * (L (C.boundaryMate e))⁻¹)
    {u v : C.FacePi} (h : C.Slide d u x v) :
    (C.OnSphere φ₀ d ↔ C.OnSphere φ₀ x) ∧ (C.OnSphere φ₀ d →
      u = L d * (L x)⁻¹ ∧ v = L (C.boundaryMate x) * (L (C.boundaryMate d))⁻¹) := by
  induction h with
  | refl d => simp
  | @vertex d x hdx hxd _ =>
    refine ⟨⟨fun hd => onSphere_boundaryMate_iff.2 (hdx.faceCorner_eq hnext hL hd).1,
      fun hx => (hxd.faceCorner_eq hnext hL (onSphere_boundaryMate_iff.1 hx)).1⟩, fun hd => ?_⟩
    obtain ⟨hx, e⟩ := hdx.faceCorner_eq hnext hL hd
    have e' := (hxd.faceCorner_eq hnext hL hx).2
    rw [boundaryMate_boundaryMate]
    exact ⟨by simpa using congrArg (·⁻¹) e', by simpa using congrArg (·⁻¹) e⟩
  | reverse _ ih =>
    refine ⟨by rw [onSphere_boundaryMate_iff, onSphere_boundaryMate_iff, ih.1], fun hd => ?_⟩
    obtain ⟨hu, hv⟩ := ih.2 (onSphere_boundaryMate_iff.1 hd)
    simp [hu, hv, boundaryMate_boundaryMate]
  | symm _ ih =>
    refine ⟨ih.1.symm, fun hd => ?_⟩
    obtain ⟨hu, hv⟩ := ih.2 (ih.1.2 hd)
    simp [hu, hv]
  | trans _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hd => ?_⟩
    obtain ⟨hu, hv⟩ := ih.2 hd
    obtain ⟨hu', hv'⟩ := ih'.2 (ih.1.1 hd)
    simp only [hu, hv, hu', hv']
    constructor <;> group

/-- **A path off the marks** stays in a face and moves by the values of its end regions. -/
theorem IsPath.values_eq {L : Fin C.size → C.FacePi} (hnext : ∀ e, L (C.next e) = L e)
    (hL : ∀ e, C.OnSphere φ₀ e → C.mark e = false →
      C.crossing C.faceCorner e = L e * (L (C.boundaryMate e))⁻¹)
    {y : Fin C.size} {l : List (Fin C.size)} (h : C.IsPath x l y)
    (hl : ∀ e ∈ l, C.mark e = false) (hx : C.OnSphere φ₀ x) :
    C.OnSphere φ₀ y ∧ C.faceClass x = C.faceClass y ∧ C.faceValue l = L x * (L y)⁻¹ := by
  have hreg : ∀ {u v}, C.SameRegion u v →
      L v = L u ∧ C.faceClass v = C.faceClass u ∧ (C.OnSphere φ₀ v ↔ C.OnSphere φ₀ u) :=
    fun huv => ⟨eq_of_sameCycle hnext huv, eq_of_sameCycle faceClass_next huv,
      iff_of_eq (eq_of_sameCycle (fun e => propext onSphere_next_iff) huv)⟩
  induction l generalizing x with
  | nil =>
    obtain ⟨h₁, h₂, h₃⟩ := hreg h
    exact ⟨h₃.2 hx, h₂.symm, by rw [faceValue_nil, h₁, mul_inv_cancel]⟩
  | cons e l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨h₁, h₂, h₃⟩ := hreg h.1
    have he : C.OnSphere φ₀ e := h₃.2 hx
    obtain ⟨hy, hF, hv⟩ := ih h.2 hl.2 (onSphere_boundaryMate_iff.2 he)
    refine ⟨hy, by rw [← h₂, ← faceClass_boundaryMate hl.1, hF], ?_⟩
    rw [faceValue_cons, hv]
    change C.crossing C.faceCorner e * _ = _
    rw [hL e he hl.1, ← h₁]
    group

/-- The darts of a path are on one sphere. -/
theorem IsPath.onSphere_iff {m : List (Fin C.size)} {u v : Fin C.size} (h : C.IsPath u m v) :
    (C.OnSphere φ₀ v ↔ C.OnSphere φ₀ u) ∧
      ∀ e ∈ m, (C.OnSphere φ₀ e ↔ C.OnSphere φ₀ u) := by
  have hreg : ∀ {u v}, C.SameRegion u v → (C.OnSphere φ₀ v ↔ C.OnSphere φ₀ u) := fun huv =>
    iff_of_eq (eq_of_sameCycle (fun e => propext onSphere_next_iff) huv)
  induction m generalizing u v with
  | nil => exact ⟨hreg h, by simp⟩
  | cons e m ih =>
    obtain ⟨h₁, h₂⟩ := ih h.2
    have he : C.OnSphere φ₀ e ↔ C.OnSphere φ₀ u := hreg h.1
    rw [onSphere_boundaryMate_iff, he] at h₁
    simp only [onSphere_boundaryMate_iff, he] at h₂
    exact ⟨h₁, List.forall_mem_cons.2 ⟨he, h₂⟩⟩

namespace PassesEndTest

variable (hP : C.PassesEndTest)
include hP

/-- **Soundness of the final test**: walks that cross the marks at most three times are
trivial. -/
theorem isTrivialWalk {l : List (Fin C.size)} (hl : C.IsWalk l) (hc : l.countP C.mark ≤ 3) :
    C.IsTrivialWalk l := by
  rcases eq_or_ne l [] with rfl | hne
  · exact .null (by simp) faceValue_nil
  obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil l hne
  have hy₀k : C.kind y₀ = .lake := hl.1 y₀ hy₀
  let φ₀ : C.BoundaryFlag := (⟨y₀, by rw [hy₀k]; decide⟩, false)
  obtain ⟨L, hnext, hL⟩ := hP.exists_faceConstants (φ₀ := φ₀) hy₀k
  have hroot : C.OnSphere φ₀ y₀ := ⟨φ₀.1.2, Setoid.refl' _ _⟩
  obtain ⟨x, hx⟩ := (isWalk_iff.1 hl).2.resolve_left hne
  have hall : ∀ e ∈ l, C.OnSphere φ₀ e := fun e he =>
    (hx.onSphere_iff.2 e he).2 ((hx.onSphere_iff.2 y₀ hy₀).1 hroot)
  rcases Nat.eq_zero_or_pos (l.countP C.mark) with h0 | hpos
  · have hun : ∀ e ∈ l, C.mark e = false := fun e he =>
      Bool.eq_false_iff.2 (List.countP_eq_zero.1 h0 e he)
    refine .null hun ?_
    rw [(hx.values_eq hnext hL hun ((hx.onSphere_iff.2 y₀ hy₀).1 hroot)).2.2, mul_inv_cancel]
  -- begin at a marked crossing
  obtain ⟨s₀, d, t₀, rfl, -, hd, ht₀⟩ := exists_eq_append_cons hpos
  have hrot : (s₀ ++ d :: t₀).rotate s₀.length = d :: (t₀ ++ s₀) := by
    rw [List.rotate_append_length_eq, List.cons_append]
  have hcount : (t₀ ++ s₀).countP C.mark ≤ 2 := by
    have := (List.rotate_perm (s₀ ++ d :: t₀) s₀.length).countP_eq C.mark
    rw [hrot, List.countP_cons_of_pos (by exact hd)] at this
    omega
  have hwalk := hl.rotate s₀.length
  rw [hrot] at hwalk
  generalize hr : t₀ ++ s₀ = r at hrot hcount hwalk
  have hrall : ∀ e ∈ d :: r, C.OnSphere φ₀ e ∧ (C.mark e = true → C.IsLineDart e) := fun e he =>
    have he' : e ∈ s₀ ++ d :: t₀ := List.mem_rotate.1 (hrot ▸ he)
    ⟨hall e he', fun hm => ⟨hm, hl.1 e he'⟩⟩
  obtain ⟨hdK, hdl⟩ := hrall d (by simp)
  have hmdK : C.OnSphere φ₀ (C.boundaryMate d) := onSphere_boundaryMate_iff.2 hdK
  have hdl := hdl hd
  obtain ⟨z, hz⟩ := (isWalk_iff.1 hwalk).2.resolve_left (List.cons_ne_nil _ _)
  have hpath : C.IsPath (C.boundaryMate d) r d := hz.2.congr_right hz.1
  rcases Nat.eq_zero_or_pos (r.countP C.mark) with h1 | hpos
  · have := (hpath.values_eq hnext hL
      (fun e he => Bool.eq_false_iff.2 (List.countP_eq_zero.1 h1 e he)) hmdK).2.1
    exact absurd this (hP.faceClass_boundaryMate_ne hdl)
  obtain ⟨s, e, t, rfl, hs, he, ht⟩ := exists_eq_append_cons hpos
  obtain ⟨u, hsu, hu⟩ := isPath_append.1 hpath
  have hsP : C.IsPath (C.boundaryMate d) s e := hsu.congr_right hu.1
  obtain ⟨heK, hsF, hsV⟩ := hsP.values_eq hnext hL hs hmdK
  have hel : C.IsLineDart e := (hrall e (by simp)).2 he
  have hmeK : C.OnSphere φ₀ (C.boundaryMate e) := onSphere_boundaryMate_iff.2 heK
  rcases Nat.eq_zero_or_pos (t.countP C.mark) with h2 | hpos'
  · have htun : ∀ z ∈ t, C.mark z = false :=
      fun z hz => Bool.eq_false_iff.2 (List.countP_eq_zero.1 h2 z hz)
    obtain ⟨-, htF, htV⟩ := hu.2.values_eq hnext hL htun hmeK
    obtain ⟨a, b, hab⟩ := hP.isLine_of_faces hdl hel hdK heK hy₀k hsF htF
    obtain ⟨ha, hb⟩ := (hab.values_eq hnext hL).2 hdK
    refine .line s₀.length (d := d) (x := C.boundaryMate e) (s := s) (t := t) (a := a) (b := b)
      ?_ hd ((mark_boundaryMate e).trans he) (fun z hz => ?_) hab ?_ ?_
    · rw [hrot, boundaryMate_boundaryMate, List.cons_append]
    · exact (List.mem_append.1 hz).elim (hs z) (htun z)
    · rw [hb, hsV, boundaryMate_boundaryMate]
      group
    · rw [ha, htV]
      group
  obtain ⟨s₁, f, s₂, rfl, hs₁, hf, hs₂⟩ := exists_eq_append_cons hpos'
  have hs₂un : ∀ z ∈ s₂, C.mark z = false := by
    refine fun z hz => Bool.eq_false_iff.2 (List.countP_eq_zero.1 ?_ z hz)
    rw [List.countP_append, List.countP_cons_of_pos (by exact he)] at hcount
    omega
  obtain ⟨v, hs₁v, hv⟩ := isPath_append.1 hu.2
  obtain ⟨hfK, hs₁F, hs₁V⟩ := (hs₁v.congr_right hv.1).values_eq hnext hL hs₁ hmeK
  have hfl : C.IsLineDart f := (hrall f (by simp)).2 hf
  obtain ⟨-, hs₂F, hs₂V⟩ := hv.2.values_eq hnext hL hs₂un (onSphere_boundaryMate_iff.2 hfK)
  let D : Fin 3 → Fin C.size := ![d, e, f]
  let S : Fin 3 → List (Fin C.size) := ![s, s₁, s₂]
  have hDK : ∀ i, C.OnSphere φ₀ (D i) := fun i => by fin_cases i <;> assumption
  have hDl : ∀ i, C.IsLineDart (D i) := fun i => by fin_cases i <;> assumption
  have hV : ∀ i, C.faceValue (S i) = L (C.boundaryMate (D i)) * (L (D (i + 1)))⁻¹ := fun i => by
    fin_cases i <;> assumption
  obtain ⟨x, hxinj, hx⟩ := hP.exists_tripod D hy₀k hDl hDK fun i => by fin_cases i <;> assumption
  have hshape : (s₀ ++ d :: t₀).rotate s₀.length = D 0 :: S 0 ++ D 1 :: S 1 ++ D 2 :: S 2 := by
    rw [hrot]
    simp [D, S]
  have hSun : ∀ i, ∀ z ∈ S i, C.mark z = false := fun i => by fin_cases i <;> assumption
  rcases hx with hx | hx
  · choose hsec a b hab using hx
    refine .tripod s₀.length D x S a b hshape (fun i => (hDl i).1) hSun hxinj
      (Or.inl fun i => ⟨hsec i, hab i, ?_⟩)
    obtain ⟨hon₁, hv₁⟩ := (hab i).values_eq hnext hL
    rw [((hsec i).faceCorner_eq hnext hL (hon₁.1 (hDK i))).2, (hv₁ (hDK i)).2, hV,
      (((hab (i + 1)).values_eq hnext hL).2 (hDK _)).1]
    group
  · choose hsec a b hab using hx
    refine .tripod s₀.length D x S a b hshape (fun i => (hDl i).1) hSun hxinj
      (Or.inr fun i => ⟨hsec i, hab i, ?_⟩)
    obtain ⟨-, hv₁⟩ := (hab i).values_eq hnext hL
    obtain ⟨hon₂, hv₂⟩ := (hab (i + 1)).values_eq hnext hL
    have h := ((hsec i).faceCorner_eq hnext hL
      (onSphere_boundaryMate_iff.1 (hon₂.1 (hDK _)))).2
    have h' := congrArg (·⁻¹) h
    simp only [mul_inv_rev, inv_inv] at h'
    rw [h', (hv₁ (hDK i)).2, hV, (hv₂ (hDK _)).1, boundaryMate_boundaryMate]
    group

/-- **The final test is sound.** -/
theorem isPiUseful : C.IsPiUseful :=
  fun _ hl hc _ => hP.isTrivialWalk hl hc

end PassesEndTest

end NormalSurfaces.Knottedness.PatternedComplex
