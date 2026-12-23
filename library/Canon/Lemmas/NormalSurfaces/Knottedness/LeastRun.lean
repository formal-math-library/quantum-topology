/-
No curve of a least surface runs parallel to a rim along lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Compression
import Canon.Lemmas.NormalSurfaces.Knottedness.Pushed

/-!
# Curves parallel to a rim

When a curve of a least surface runs along a rim from an edge to another over lakes, so does the
curve of the last point on the first edge, or it runs along fewer edges. That curve may be taken
to cross the seam at the first corner, by a compression there, and pushed over that corner it runs
along one edge less.

## Main results

* `PatternedComplex.Pattern.IsLeastSurface.exists_seam_crossed`: the compression at the corner.
* `PatternedComplex.Pattern.IsLeastSurface.not_parallelRun`.
* `PatternedComplex.Pattern.IsLeastSurface.isNormal`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

/-- A crossed region has a point of the curve. -/
theorem exists_of_crosses {p : Point P.count} {a : Fin C.size}
    (h : C.Crosses (P.curveDarts p) a) : ∃ z, P.SameCurve p z ∧ C.SameRegion a z.1 := by
  obtain ⟨e, he, hr⟩ := h
  obtain ⟨j, hj⟩ := mem_curveDarts.1 he
  exact ⟨⟨e, j⟩, hj, hr⟩

namespace IsLeastSurface

variable (h : P.IsLeastSurface) (hC : C.IsSpherical) {r : Point P.count}
  {ℓ : Place P.count → ZMod 2} (hℓ : P.IsSideLabel (P.SameCurve r) ℓ)
include h hC hℓ

omit h hC in
/-- The side is kept along an edge that is not crossed. -/
theorem apply_next_of_notMem {d : Fin C.size} (hd : d ∉ P.curveDarts r) :
    ℓ ⟨C.next d, 0⟩ = ℓ ⟨d, 0⟩ := by
  rw [hℓ.corner]
  rcases Nat.eq_zero_or_pos (P.count d) with e | e
  · exact congrArg ℓ (Place.ext_val rfl (by simp [e]))
  · let z : Point P.count := ⟨d, ⟨P.count d - 1, by omega⟩⟩
    have hz : (⟨d, Fin.last _⟩ : Place P.count) = z.place := Place.ext_val rfl (by
      simp [Point.place, z]; omega)
    rw [hz]
    by_contra hne
    obtain ⟨u, hu, hua, hle⟩ := hℓ.exists_before (Perm.SameCycle.refl _ _) hne
    have hud : u.1 = d := fst_eq_of_rimPos_le hua
      (hle.trans (by rw [rimPos_self z]; simp [z]; omega))
    exact hd (hud ▸ fst_mem_curveDarts hu)

/-- The side changes along a crossed edge. -/
theorem apply_next_of_sameCurve {d : Fin C.size} {i : Fin (P.count d)}
    (hi : P.SameCurve r ⟨d, i⟩) : ℓ ⟨C.next d, 0⟩ ≠ ℓ ⟨d, 0⟩ := by
  have := i.2
  rw [hℓ.corner, show (⟨d, Fin.last _⟩ : Place P.count) =
    Point.place (⟨d, ⟨P.count d - 1, by omega⟩⟩ : Point P.count) from
    Place.ext_val rfl (by simp [Point.place]; omega)]
  exact h.ne_of_dart hC hℓ (Fin.le_def.2 (show i.1 ≤ P.count d - 1 by omega)) hi

omit h hC in
/-- Up to the first crossed edge the corners are on the side of the head. -/
theorem apply_iterate_next {x : Fin C.size} {m : ℕ}
    (hno : ∀ l < m, C.next^[l + 1] x ∉ P.curveDarts r) :
    ℓ ⟨C.next^[m + 1] x, 0⟩ = ℓ ⟨C.next x, 0⟩ := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [iterate_succ_apply' C.next (m + 1)]
    exact (apply_next_of_notMem hℓ (hno m (by omega))).trans
      (ihm fun l hl => hno l (by omega))

end IsLeastSurface

/-- The flipped last point of an edge is the first one seen from the other end. -/
theorem val_flipPoint_last {x : Fin C.size} {i : Fin (P.count x)} (hi : i.1 + 1 = P.count x) :
    (P.flipPoint ⟨x, i⟩).2.1 = 0 :=
  (val_flipPoint P ⟨x, i⟩).trans (show P.count x - 1 - i.1 = 0 by omega)

/-- **The curve of the last point on an edge has a point before every point of the curves
crossing the edge**, seen from a corner on the side of the head of the edge. -/
theorem IsLeastSurface.exists_sameCurve_of_last (h : P.IsLeastSurface) (hC : C.IsSpherical)
    {x : Fin C.size} {i k : Fin (P.count x)} (hi : i.1 + 1 = P.count x)
    {ℓ : Place P.count → ZMod 2} (hℓ : P.IsSideLabel (P.SameCurve ⟨x, i⟩) ℓ) {a : Fin C.size}
    (ha : ℓ ⟨a, 0⟩ = ℓ ⟨C.next x, 0⟩) {u : Point P.count} (hku : P.SameCurve ⟨x, k⟩ u)
    (hu : C.SameRegion a u.1) :
    ∃ v, P.SameCurve ⟨x, i⟩ v ∧ C.SameRegion a v.1 ∧ rimPos a v ≤ rimPos a u := by
  by_cases hsame : P.SameCurve ⟨x, i⟩ u
  · exact ⟨u, hsame, hu, le_rfl⟩
  refine hℓ.exists_before hu ?_
  have hk : ¬ P.SameCurve ⟨x, i⟩ ⟨x, k⟩ := fun e => hsame (e.trans hku)
  let z := P.flipPoint ⟨x, i⟩
  let w := P.flipPoint ⟨x, k⟩
  have hzw : z.1 = w.1 := (fst_flipPoint P ⟨x, i⟩).trans (fst_flipPoint P ⟨x, k⟩).symm
  have hz0 : z.2.1 = 0 := val_flipPoint_last hi
  have e₁ : ℓ w.place ≠ ℓ ⟨w.1, 0⟩ := by
    refine h.ne_of_dart hC hℓ (j := ⟨0, w.2.pos⟩) (Nat.zero_le _) ?_
    have e : (⟨w.1, ⟨0, w.2.pos⟩⟩ : Point P.count) = z := Point.ext_val hzw.symm hz0.symm
    exact e ▸ P.sameCurve_flipPoint _
  rw [hℓ.eq_of_sameCurve' hk hku, ha]
  have e₂ : ℓ w.place = ℓ (Point.place (⟨x, k⟩ : Point P.count)) :=
    hℓ.eq_of_sameCurve' hk (P.sameCurve_flipPoint _)
  rw [← e₂]
  refine fun e => e₁ (e.trans ?_)
  refine hℓ.apply_tail_eq ?_
  rw [fst_flipPoint P ⟨x, k⟩, next_apply]
  exact sameCycle_rot_iff.2 (Or.inr (Or.inl rfl))

/-- **The curve of the last point on an edge runs along a rim that another curve runs along**,
when no curve runs along fewer edges from that edge, and it crosses the seam at the first corner
if the other one does. -/
theorem IsLeastSurface.exists_last_crosses {Q : C.Pattern} (hQ : Q.IsLeastSurface)
    (hC : C.IsSpherical) {x : Fin C.size} {n : ℕ}
    (hmid : ∀ {r : Point Q.count}, x ∈ Q.curveDarts r → ∀ i < n,
      (∀ l ≤ i + 1, C.Crosses (Q.curveDarts r) (C.flip (C.next^[l] x))) →
        C.next^[i + 1] x ∉ Q.curveDarts r)
    {r : Point Q.count} (hxr : x ∈ Q.curveDarts r) (hlr : C.next^[n + 1] x ∈ Q.curveDarts r)
    (hcr : ∀ l ≤ n + 1, C.Crosses (Q.curveDarts r) (C.flip (C.next^[l] x))) :
    ∃ i : Fin (Q.count x), i.1 + 1 = Q.count x ∧
      C.next^[n + 1] x ∈ Q.curveDarts ⟨x, i⟩ ∧
      (∀ l ≤ n + 1, C.Crosses (Q.curveDarts ⟨x, i⟩) (C.flip (C.next^[l] x))) ∧
      (∀ l < n, C.next^[l + 1] x ∉ Q.curveDarts ⟨x, i⟩) ∧
      (C.rot (C.next x) ∈ Q.curveDarts r → C.rot (C.next x) ∈ Q.curveDarts ⟨x, i⟩) := by
  classical
  simp only [curveDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hxr hlr
  obtain ⟨k, hrk⟩ := hxr
  obtain ⟨j, hrj⟩ := hlr
  let i : Fin (Q.count x) := ⟨Q.count x - 1, by have := k.2; omega⟩
  have hi : i.1 + 1 = Q.count x := by have := k.2; simp only [i]; omega
  have hxi : x ∈ Q.curveDarts ⟨x, i⟩ := fst_mem_curveDarts (SameCurve.refl _)
  obtain ⟨ℓ, hℓ⟩ := exists_curveLabel hC (P := Q) ⟨x, i⟩
  have hlake : ∀ m ≤ n, (∀ l < m, C.next^[l + 1] x ∉ Q.curveDarts ⟨x, i⟩) →
      ∀ l ≤ m, C.Crosses (Q.curveDarts ⟨x, i⟩) (C.flip (C.next^[l] x)) := by
    intro m hm hno l hl
    obtain ⟨u, hru, hua⟩ := exists_of_crosses (hcr l (by omega))
    have ha : ℓ ⟨C.flip (C.next^[l] x), 0⟩ = ℓ ⟨C.next x, 0⟩ := by
      refine (Eq.trans ?_
        (IsLeastSurface.apply_iterate_next hℓ (m := l) fun l' hl' => hno l' (by omega)))
      rw [iterate_succ_apply', next_apply]
      exact (hℓ.apply_tail_eq (sameCycle_rot_iff.2 (Or.inr (Or.inl rfl)))).symm
    obtain ⟨v, hv, hva, -⟩ := hQ.exists_sameCurve_of_last hC hi hℓ ha
      (hrk.symm.trans hru) hua
    exact ⟨v.1, fst_mem_curveDarts hv, hva⟩
  -- and some edge up to the last is crossed
  have hno : ∀ l < n, C.next^[l + 1] x ∉ Q.curveDarts ⟨x, i⟩ := by
    intro l hl
    induction l using Nat.strong_induction_on with
    | _ l ihl =>
    intro hmem
    refine hmid hxi l hl (fun m hm => ?_) hmem
    rcases hm.lt_or_eq with e | rfl
    · exact hlake l hl.le (fun l' hl' => ihl l' hl' (by omega)) m (by omega)
    · exact ⟨C.flip (C.next^[l + 1] x), flip_mem_curveDarts hmem, Perm.SameCycle.refl _ _⟩
  obtain ⟨v, hv, hva, hle⟩ := hQ.exists_sameCurve_of_last hC hi hℓ
    (a := C.next x) rfl (hrk.symm.trans hrj)
    (by show C.SameRegion _ (C.next^[n + 1] x)
        rw [iterate_succ_apply]
        exact sameRegion_iterate_next n _)
  have hd : dartDist (C.next x) v.1 ≤ n := by
    by_contra hlt
    obtain ⟨hl, he⟩ := dartDist_spec
      (show C.SameRegion (C.next x) (C.next^[n] (C.next x)) from sameRegion_iterate_next n _)
    have hn : dartDist (C.next x) (C.next^[n] (C.next x)) ≤ n := by
      by_contra hlt'
      have := iterate_injOn_Iio_minimalPeriod (show n ∈ Set.Iio _ from
          lt_trans (not_le.1 hlt') hl)
        (show dartDist (C.next x) (C.next^[n] (C.next x)) ∈ Set.Iio _ from hl) he.symm
      omega
    refine absurd hle (not_le.2 (rimPos_lt_rimPos_of_dartDist_lt
      (p := (⟨C.next^[n + 1] x, j⟩ : Point Q.count)) ?_ ?_))
    · show C.SameRegion _ (C.next^[n + 1] x)
      rw [iterate_succ_apply]
      exact sameRegion_iterate_next n _
    · show dartDist _ (C.next^[n + 1] x) < _
      rw [iterate_succ_apply]
      omega
  have hv' : v.1 = C.next^[dartDist (C.next x) v.1 + 1] x := by
    rw [iterate_succ_apply]
    exact (dartDist_spec hva).2.symm
  have hlast' : C.next^[n + 1] x ∈ Q.curveDarts ⟨x, i⟩ := by
    rcases hd.lt_or_eq with e | e
    · exact absurd (hv' ▸ fst_mem_curveDarts hv) (hno _ e)
    · rw [← e, ← hv']
      exact fst_mem_curveDarts hv
  refine ⟨i, hi, hlast', fun l hl => ?_, hno, fun hT => ?_⟩
  · rcases hl.lt_or_eq with e | rfl
    · exact hlake n le_rfl hno l (by omega)
    · exact ⟨_, flip_mem_curveDarts hlast', Perm.SameCycle.refl _ _⟩
  simp only [curveDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  obtain ⟨q, hrq⟩ := hT
  obtain ⟨v, hv, hva, hle⟩ := hQ.exists_sameCurve_of_last hC hi hℓ
    (a := C.rot (C.next x)) (hℓ.tail _) (hrk.symm.trans hrq) (Perm.SameCycle.refl _ _)
  have hvT : v.1 = C.rot (C.next x) := fst_eq_of_rimPos_le hva
    (hle.trans (by rw [rimPos_self (⟨_, q⟩ : Point Q.count)]; exact q.2))
  exact hvT ▸ fst_mem_curveDarts hv

/-- **A curve running along a rim may be taken to cross the seam at the first corner**, by a
compression there. -/
theorem IsLeastSurface.exists_seam_crossed (h : P.IsLeastSurface) (hC : C.IsGoodStage)
    {x : Fin C.size} {n : ℕ} (hk : C.kind x = .glued)
    (hlakes : ∀ l ≤ n + 1, C.kind (C.flip (C.next^[l] x)) = .lake)
    (hmid : ∀ {Q : C.Pattern} {r : Point Q.count}, Q.IsLeastSurface → x ∈ Q.curveDarts r →
      ∀ i < n, (∀ l ≤ i + 1, C.Crosses (Q.curveDarts r) (C.flip (C.next^[l] x))) →
        C.next^[i + 1] x ∉ Q.curveDarts r)
    {i : Fin (P.count x)} (hi : i.1 + 1 = P.count x)
    (hlast₁ : C.next^[n + 1] x ∈ P.curveDarts ⟨x, i⟩)
    (hcross₁ : ∀ l ≤ n + 1, C.Crosses (P.curveDarts ⟨x, i⟩) (C.flip (C.next^[l] x))) :
    ∃ (Q : C.Pattern) (j : Fin (Q.count x)),
      Q.IsLeastSurface ∧ j.1 + 1 = Q.count x ∧ C.next^[n + 1] x ∈ Q.curveDarts ⟨x, j⟩ ∧
      (∀ l ≤ n + 1, C.Crosses (Q.curveDarts ⟨x, j⟩) (C.flip (C.next^[l] x))) ∧
      (∀ l < n, C.next^[l + 1] x ∉ Q.curveDarts ⟨x, j⟩) ∧
      C.rot (C.next x) ∈ Q.curveDarts ⟨x, j⟩ := by
  classical
  have hkT : C.kind (C.rot (C.next x)) = .lake := by
    rw [kind_rot]
    exact hlakes 1 (by omega)
  have hrrT : C.rot (C.rot (C.next x)) = C.flip x := by
    rw [next_apply, C.rot_rot_rot]
  have hkfT : C.kind (C.flip (C.rot (C.next x))) = .lake := by
    rw [← kind_rot, hrrT]
    exact hlakes 0 (by omega)
  set T := C.rot (C.next x) with hTdef
  set z₀ : Point P.count := ⟨x, i⟩
  obtain ⟨u₀, hu₀, hTu₀⟩ := exists_of_crosses
    (crosses_rot_iff.2 (hcross₁ 1 (by omega)) : C.Crosses (P.curveDarts z₀) T)
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun r => P.SameCurve z₀ r ∧ C.SameRegion T r.1) (rimPos T)
    ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₀, hTu₀⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hmin
  obtain ⟨hsc, hca⟩ := hc
  have hw1 : (P.flipPoint z₀).1 = C.flip x := fst_flipPoint P z₀
  have hw0 : (P.flipPoint z₀).2.1 = 0 := val_flipPoint_last hi
  have hfirst : P.IsFirst T c := ⟨hca, fun r hr hlt => by
    by_contra hle
    have hS : ¬ P.SameCurve r c := fun e =>
      (not_le.2 hlt) (hmin r ⟨hsc.trans e.symm, hr⟩)
    obtain ⟨ℓ, hℓ⟩ := exists_curveLabel hC.spherical r
    have hne' : rimPos T c < rimPos T (P.arc r) := by
      refine lt_of_le_of_ne (not_lt.1 hle) fun e => hS ?_
      rw [eq_of_rimPos_eq hca (hr.trans (P.sameRegion_arc r)) e]
      exact P.sameCurve_arc r
    refine h.ne_of_lake hC.spherical hℓ hkT hca hr (SameCurve.refl r) hlt.le hne' ?_
    have hS' : ¬ P.SameCurve r (P.flipPoint z₀) := fun e =>
      hS ((e.trans (P.sameCurve_flipPoint z₀).symm).trans hsc)
    rw [← hℓ.eq_of_sameCurve' hS ((hsc.symm.trans (P.sameCurve_flipPoint z₀))),
      hℓ.pass _ hS']
    rw [show P.gapBefore (P.flipPoint z₀) = ⟨(P.flipPoint z₀).1, 0⟩ from
      Place.ext_val rfl (by simpa [gapBefore] using hw0)]
    refine (hℓ.apply_tail_eq (hw1.symm ▸ ?_))
    rw [← hrrT]
    exact sameCycle_rot_iff.2 (Or.inr (Or.inl rfl))⟩
  have hfirst' : P.IsFirst (C.rot T) (P.flipPoint z₀) := by
    rw [hrrT]
    refine ⟨hw1 ▸ Perm.SameCycle.refl _ _, fun r _ hlt => absurd hlt (not_lt.2 ?_)⟩
    rw [← hw1, rimPos_self, hw0]
    unfold rimPos
    omega
  obtain ⟨Q, r, u, hQ, hTu, hfu, hTr, hkeep⟩ := h.exists_compress hC hkT hkfT hfirst hfirst'
    (hsc.symm.trans (P.sameCurve_flipPoint z₀))
  have hku : C.kind u = .lake := (C.kind_eq_of_sameRegion hTu).trans hkT
  have hkfu : C.kind (C.flip u) = .lake := by
    rw [C.kind_eq_of_sameRegion hfu, hrrT]
    exact hlakes 0 (by omega)
  have hTr := mem_curveDarts.2 hTr
  have hkept : ∀ {d}, d ∈ P.curveDarts z₀ → d ≠ u → d ≠ C.flip u → d ∈ Q.curveDarts r := by
    intro d hd e₁ e₂
    obtain ⟨k, hk⟩ := mem_curveDarts.1 hd
    exact mem_curveDarts.2 (hkeep ⟨d, k⟩ (hsc.symm.trans hk) e₁ e₂)
  have hglued : ∀ {d}, C.kind d = .glued → d ∈ P.curveDarts z₀ → d ∈ Q.curveDarts r :=
    fun {d} hd hdX => hkept hdX (fun e => by rw [e, hku] at hd; simp at hd)
      fun e => by rw [e, hkfu] at hd; simp at hd
  have hxr : x ∈ Q.curveDarts r := hglued hk (fst_mem_curveDarts (SameCurve.refl _))
  have hlr : C.next^[n + 1] x ∈ Q.curveDarts r :=
    hglued ((kind_iterate_next _ _).trans hk) hlast₁
  have hcr : ∀ l ≤ n + 1, C.Crosses (Q.curveDarts r) (C.flip (C.next^[l] x)) := by
    intro l hl
    obtain ⟨w, hwX, hlw⟩ := hcross₁ l hl
    by_cases e₁ : w = u
    · exact ⟨T, hTr, (e₁ ▸ hlw).trans hTu.symm⟩
    by_cases e₂ : w = C.flip u
    · refine ⟨C.flip x, flip_mem_curveDarts hxr, (e₂ ▸ hlw).trans ?_⟩
      rw [← hrrT]
      exact hfu.symm
    exact ⟨w, hkept hwX e₁ e₂, hlw⟩
  obtain ⟨j, hj, hlast₂, hcross₂, hno₂, hT⟩ :=
    hQ.exists_last_crosses hC.spherical (hmid hQ) hxr hlr hcr
  exact ⟨Q, j, hQ, hj, hlast₂, hcross₂, hno₂, hT hTr⟩

/-- **No later lake along the run is the first one**, when the curve of the last point crosses
the seam at the first corner. -/
theorem IsLeastSurface.not_sameRegion_of_seam {Q : C.Pattern} (hQ : Q.IsLeastSurface)
    (hC : C.IsSpherical) {x : Fin C.size} (hk : C.kind x = .glued) {j : Fin (Q.count x)}
    {q : Fin (Q.count (C.rot (C.next x)))} (hq : Q.SameCurve ⟨x, j⟩ ⟨C.rot (C.next x), q⟩)
    (hlake₀ : C.kind (C.flip x) = .lake) (hlake₁ : C.kind (C.flip (C.next x)) = .lake) {l : ℕ}
    (hl1 : 1 ≤ l) (hno₂ : ∀ i, i + 1 < l → C.next^[i + 1] x ∉ Q.curveDarts ⟨x, j⟩) :
    ¬ C.SameRegion (C.flip x) (C.flip (C.next^[l] x)) := by
  classical
  intro hreg
  set z₀ : Point Q.count := ⟨x, j⟩
  have hkT : C.kind (C.rot (C.next x)) = .lake := by rwa [kind_rot]
  have hrrT : C.rot (C.rot (C.next x)) = C.flip x := by rw [next_apply, C.rot_rot_rot]
  have hregfT : C.SameRegion (C.flip x) (C.flip (C.rot (C.next x))) := by
    rw [← hrrT]
    exact (sameRegion_flip_rot _).symm
  obtain ⟨ℓ, hℓ⟩ := exists_curveLabel hC z₀
  set d := C.next^[l] x with hd
  set b := C.rot d with hb
  have hbreg : C.SameRegion (C.flip x) b := hreg.trans (sameRegion_flip_rot d)
  obtain ⟨hlt, he⟩ := dartDist_spec hbreg
  have hbne : b ≠ C.flip x := fun e => by
    have hd' : d = C.rot (C.next x) := by
      rw [next_apply, ← e, hb, C.rot_rot_rot]
    have := (kind_iterate_next l x).trans hk
    rw [← hd, hd', hkT] at this
    simp at this
  have hb0 : ℓ ⟨b, 0⟩ = ℓ ⟨C.flip x, 0⟩ := by
    rw [hb, hℓ.tail, hd, ← Nat.sub_add_cancel hl1,
      IsLeastSurface.apply_iterate_next hℓ (x := x) (m := l - 1) fun l' hl' => hno₂ l' (by omega),
      next_apply, hℓ.tail]
  set w := Q.flipPoint z₀
  have hw1 : w.1 = C.flip x := fst_flipPoint Q z₀
  set w' := Q.flipPoint (⟨C.rot (C.next x), q⟩ : Point Q.count)
  have hw'1 : w'.1 = C.flip (C.rot (C.next x)) := fst_flipPoint Q _
  have honly : ∀ {e}, C.SameRegion (C.flip x) e → e ∈ Q.curveDarts z₀ →
      e = C.flip x ∨ e = C.flip (C.rot (C.next x)) := by
    intro e he' heX
    simp only [curveDarts, Finset.mem_filter, Finset.mem_univ, true_and] at heX
    obtain ⟨k, hk'⟩ := heX
    by_cases e₁ : w = ⟨e, k⟩
    · exact Or.inl ((congrArg Sigma.fst e₁.symm).trans hw1)
    have harc := hQ.eq_arc_of_sameCurve hC (hw1 ▸ hlake₀)
      (hw1 ▸ he') e₁ ((Q.sameCurve_flipPoint z₀).symm.trans hk')
    by_cases e₂ : w = w'
    · have : (C.flip x) = C.flip (C.rot (C.next x)) := hw1 ▸ (e₂ ▸ hw'1)
      have := congrArg C.kind (C.flip.injective this)
      rw [hk, hkT] at this
      simp at this
    have harc' := hQ.eq_arc_of_sameCurve hC (hw1 ▸ hlake₀)
      (hw1.symm ▸ hw'1.symm ▸ hregfT) e₂
      ((Q.sameCurve_flipPoint z₀).symm.trans (hq.trans (Q.sameCurve_flipPoint _)))
    exact Or.inr ((congrArg Sigma.fst (harc.symm.trans harc')).trans hw'1)
  have hcr : ℓ ⟨C.next (C.flip x), 0⟩ ≠ ℓ ⟨C.flip x, 0⟩ := by
    rw [← hw1]
    exact hQ.apply_next_of_sameCurve hC hℓ (i := w.2) (Q.sameCurve_flipPoint z₀)
  have hwalk : ∀ k, k + 1 ≤ dartDist (C.flip x) b →
      ℓ ⟨C.next^[k + 1] (C.flip x), 0⟩ = ℓ ⟨C.next (C.flip x), 0⟩ := by
    intro k hkb
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [iterate_succ_apply' C.next (k + 1)]
      refine (IsLeastSurface.apply_next_of_notMem hℓ fun hmem => ?_).trans (ihk (by omega))
      rcases honly (sameRegion_iterate_next _ _) hmem with e | e
      · have := iterate_injOn_Iio_minimalPeriod (show k + 1 ∈ Set.Iio _ from (by
          simp only [Set.mem_Iio]; omega)) (show 0 ∈ Set.Iio _ from minimalPeriod_next_pos _) e
        omega
      · have hnext' : C.next^[k + 2] (C.flip x) = C.flip x := by
          rw [iterate_succ_apply', e, C.next_flip, hrrT]
        have := IsPeriodicPt.minimalPeriod_le (Nat.succ_pos _) hnext'
        omega
  rcases Nat.eq_zero_or_pos (dartDist (C.flip x) b) with e | e
  · rw [e] at he
    exact hbne he.symm
  · have := hwalk (dartDist (C.flip x) b - 1) (by omega)
    rw [Nat.sub_add_cancel e, he, hb0] at this
    exact hcr this.symm

/-- A run along a curve whose inner edges are not crossed is less than once round. -/
private theorem IsLeastSurface.runLength_lt_period (h : P.IsLeastSurface) (hC : C.IsGoodStage)
    {p : Point P.count} {x : Fin C.size} {n : ℕ} (hx : x ∈ P.curveDarts p)
    (hcross : ∀ l ≤ n + 1, C.Crosses (P.curveDarts p) (C.flip (C.next^[l] x)))
    (hmid : ∀ i < n, (∀ l ≤ i + 1, C.Crosses (P.curveDarts p) (C.flip (C.next^[l] x))) →
      C.next^[i + 1] x ∉ P.curveDarts p) :
    n + 1 < minimalPeriod C.next x := by
  by_contra hle
  simp only [curveDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨k, hpk⟩ := hx
  let w := P.arc ⟨x, k⟩
  have hw : P.SameCurve p w := hpk.trans (P.sameCurve_arc _)
  obtain ⟨hlt, he⟩ : dartDist x w.1 < minimalPeriod C.next x ∧
    C.next^[dartDist x w.1] x = w.1 := dartDist_spec (P.sameRegion_arc ⟨x, k⟩)
  rcases Nat.eq_zero_or_pos (dartDist x w.1) with e | e
  · rw [e] at he
    have hwx : w.1 = x := he.symm
    refine P.arc_ne ⟨x, k⟩ (Point.ext_val hwx ?_)
    let j : Fin (P.count x) := ⟨w.2.1, lt_of_lt_of_eq w.2.2 (congrArg P.count hwx)⟩
    have hwj : w = ⟨x, j⟩ := Point.ext_val hwx rfl
    have := h.eq_of_sameCurve hC.spherical (i := k) (j := j) (hwj ▸ hpk.symm.trans hw)
    exact (congrArg Fin.val this).symm
  · refine hmid (dartDist x w.1 - 1) (by omega)
      (fun l hl => hcross l (by omega)) ?_
    rw [Nat.sub_add_cancel e, he]
    exact fst_mem_curveDarts hw

/-- **No curve of a least surface runs parallel to a rim along lakes.** -/
theorem IsLeastSurface.not_parallelRun (h : P.IsLeastSurface) (hC : C.IsGoodStage)
    (p : Point P.count) (x : Fin C.size) (n : ℕ) :
    ¬ C.IsParallelRun (P.curveDarts p) x n := by
  classical
  induction n using Nat.strong_induction_on generalizing P p x with
  | _ n ih =>
  rintro ⟨hk, hx, hlast, hlakes, -, hcross⟩
  -- the edges between are not crossed, as fewer would be passed
  have hmid : ∀ {Q : C.Pattern} {r : Point Q.count}, Q.IsLeastSurface → x ∈ Q.curveDarts r →
      ∀ i < n, (∀ l ≤ i + 1, C.Crosses (Q.curveDarts r) (C.flip (C.next^[l] x))) →
        C.next^[i + 1] x ∉ Q.curveDarts r := by
    intro Q r hQ hxQ i hi
    induction i using Nat.strong_induction_on with
    | _ i ihi =>
    intro hl hmem
    exact ih i hi hQ r x ⟨hk, hxQ, hmem, fun l hl' => hlakes l (by omega),
      fun l hl' => ihi l hl' (by omega) fun m hm => hl m (by omega), hl⟩
  -- so the run is less than once round
  have hper := h.runLength_lt_period hC hx hcross fun i => hmid h hx i
  have hne : C.next^[n + 1] x ≠ x := fun e => absurd
    (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos n) e) (not_le.2 hper)
  -- the seam at the first corner
  have hx₁ : C.kind (C.next x) = .glued := by
    rw [next_apply, C.kind_next, hk]
  have hflT : C.SameRegion (C.flip (C.next x)) (C.rot (C.next x)) := sameRegion_flip_rot _
  have hkT : C.kind (C.rot (C.next x)) = .lake := by
    rw [kind_rot]
    exact hlakes 1 (by omega)
  have hrrT : C.rot (C.rot (C.next x)) = C.flip x := by
    rw [next_apply, C.rot_rot_rot]
  have hkfT : C.kind (C.flip (C.rot (C.next x))) = .lake := by
    rw [← kind_rot, hrrT]
    exact hlakes 0 (by omega)
  have hregfT : C.SameRegion (C.flip x) (C.flip (C.rot (C.next x))) := by
    rw [← hrrT]
    exact (sameRegion_flip_rot _).symm
  obtain ⟨i, hi, hlast₁, hcross₁, -, -⟩ :=
    h.exists_last_crosses hC.spherical (hmid h) hx hlast hcross
  -- the curve crosses that seam after a compression
  obtain ⟨Q, j, hQ, hj, hlast₂, hcross₂, hno₂, hT⟩ :=
    h.exists_seam_crossed hC hk hlakes hmid hi hlast₁ hcross₁
  -- pushed over the corner it runs along one edge less
  simp only [curveDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  obtain ⟨q, hq⟩ := hT
  set z₀ : Point Q.count := ⟨x, j⟩
  obtain ⟨hx₁', R, r, hR, hnext, hkeep⟩ :=
    hQ.exists_pushed hC hk (hlakes 0 (by omega)) (hlakes 1 (by omega)) hj rfl hq
  rcases n with - | m
  · exact hx₁' hlast₂
  have hflip₁ : C.flip (C.next x) ∈ R.curveDarts r := flip_mem_curveDarts hnext
  have hcrR : ∀ l ≤ m + 1, C.Crosses (R.curveDarts r) (C.flip (C.next^[l] (C.next x))) := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact crosses_of_mem hflip₁
    obtain ⟨w, hwX, hlw⟩ := hcross₂ (l + 1) (by omega)
    rw [iterate_succ_apply] at hlw
    have hkl : C.kind (C.flip (C.next^[l] (C.next x))) = .lake := by
      rw [← iterate_succ_apply]
      exact hlakes (l + 1) (by omega)
    have hnot : ¬ C.SameRegion (C.flip x) (C.flip (C.next^[l] (C.next x))) := by
      rw [← iterate_succ_apply]
      exact hQ.not_sameRegion_of_seam hC.spherical hk hq (hlakes 0 (by omega))
        (hlakes 1 (by omega)) (by omega) fun i hi => hno₂ i (by omega)
    by_cases e₁ : w = C.rot (C.next x)
    · exact ⟨_, hflip₁, (e₁ ▸ hlw).trans hflT.symm⟩
    have hkw : C.kind w = .lake := (C.kind_eq_of_sameRegion hlw).trans hkl
    exact ((hkeep w hwX (fun e => by rw [e, hk] at hkw; simp at hkw)
      (fun e => hnot (e ▸ hlw).symm) e₁ (fun e => hnot (hregfT.trans (e ▸ hlw).symm))).2 hkw).congr
        hlw.symm
  have hend : C.next^[m + 1] (C.next x) ∈ R.curveDarts r := by
    rw [← iterate_succ_apply]
    have hkd : C.kind (C.next^[m + 2] x) = .glued := (kind_iterate_next _ _).trans hk
    refine (hkeep _ hlast₂ hne (fun e => ?_) (fun e => ?_) fun e => ?_).1
      (sameRegion_iterate_next _ _) <;> rw [e] at hkd
    · exact absurd (hkd.symm.trans (hlakes 0 (by omega))) (by decide)
    · rw [hkT] at hkd; simp at hkd
    · rw [hkfT] at hkd; simp at hkd
  -- the run shrinks to its first crossed edge
  obtain ⟨k, hkm, hkX, hkno⟩ : ∃ k ≤ m, C.next^[k + 1] (C.next x) ∈ R.curveDarts r ∧
      ∀ l < k, C.next^[l + 1] (C.next x) ∉ R.curveDarts r := by
    classical
    have hex : ∃ k, C.next^[k + 1] (C.next x) ∈ R.curveDarts r := ⟨m, hend⟩
    exact ⟨Nat.find hex, Nat.find_min' hex hend, Nat.find_spec hex,
      fun l hl => Nat.find_min hex hl⟩
  exact ih k (by omega) hR r (C.next x) ⟨hx₁, hnext, hkX, fun l hl => by
    rw [← iterate_succ_apply]; exact hlakes (l + 1) (by omega), hkno,
    fun l hl => hcrR l (by omega)⟩

/-- **A least surface of a good stage is normal.** -/
theorem IsLeastSurface.isNormal (h : P.IsLeastSurface) (hC : C.IsGoodStage) : P.IsNormal :=
  h.isNormal_of_not_parallelRun hC (h.not_parallelRun hC)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
